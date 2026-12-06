module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Miguel Abadi, "Large Deviation inequalities for sums of positive correlated variables with
clustering", arXiv:2512.10085, https://arxiv.org/abs/2512.10085. Original paper copyright (c) 2025
the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Lagrange

/-!
# Vandermonde Matrix Inverse Bounds and Constant Estimates

This file formalizes the Vandermonde linear system, Gautschi's row-sum infinity-norm bound for the
inverse Vandermonde matrix, explicit formulas and bounds for the decomposition `C = C' + C''` of
the linear-recurrence constants, and the repaired corollary specialized to the characteristic
polynomial `a_p(z) = z ^ q - z ^ (q - 1) - d`, together with a counterexample demonstrating a
numerator transposition in the corollary statement of the source paper.

## Main declarations

* `Papers.arxiv_2512_10085.colVandermonde`: column-oriented Vandermonde matrix
  `(Matrix.vandermonde z)ᵀ` with `(i, j)`-entry `z j ^ (i : ℕ)`.
* `Papers.arxiv_2512_10085.matrixInfNorm`: maximum absolute row-sum (`ℓ∞`-operator) norm of a
  complex `q × q` matrix, with nonnegativity, row-sum domination, characterization, and vector-norm
  bound.
* `Papers.arxiv_2512_10085.isUnit_det_colVandermonde` and
  `Papers.arxiv_2512_10085.colVandermonde_inv_apply`:
  invertibility of `colVandermonde z` for injective nodes `z` and identification of row `j` of
  `(colVandermonde z)⁻¹` with the coefficients of the `j`-th Lagrange basis polynomial.
* `Papers.arxiv_2512_10085.matrixInfNorm_colVandermonde_inv_le`: Gautschi's (1962) bound on the
  infinity norm of `(colVandermonde z)⁻¹`.
* `Papers.arxiv_2512_10085.colVandermonde_inv_mulVec_pow`: Lagrange product formula for
  `C'_j = ((colVandermonde z)⁻¹ *ᵥ (fun i ↦ x₁ ^ (i : ℕ))) j`, its polynomial-derivative rewrite
  `colVandermonde_inv_mulVec_pow_eq_eval_div`, the mean-value representations
  `exists_mean_value_const1`, and the bounds `const1_zero_bounds` and `const1_bounds_of_ne_zero`.
* `Papers.arxiv_2512_10085.colVandermonde_inv_mulVec_eq_cramer_div` and
  `Papers.arxiv_2512_10085.norm_colVandermonde_inv_mulVec_le`: Cramer's rule formula and
  infinity-norm bound for `C'' = V⁻¹ (I - I')`.
* `Papers.arxiv_2512_10085.matrixInfNorm_colVandermonde_inv_charPoly_le`: repaired corollary
  bounding `matrixInfNorm (colVandermonde z)⁻¹` for the roots of
  `X ^ q - X ^ (q - 1) - C (d : ℂ)`.
* `Papers.arxiv_2512_10085.vandermondeCor_literal_counterexample`: explicit counterexample at
  `q = 3`, `d = 121 / 1000` refuting the literal corollary bound with swapped numerators.

## Source correspondence

Formalizes the constant-estimation arguments and Vandermonde appendix of Miguel Abadi,
"Large Deviation inequalities for sums of positive correlated variables with clustering",
`arXiv:2512.10085v1` (`2021-06-25.tex`):

* Matrix `V` and `C' = V⁻¹ I'`: Eqs. (14)–(16) (lines 1013–1065).
* Perturbation `C'' = V⁻¹ (I - I')`: Eqs. (17)–(18) (lines 1076–1087).
* Theorem 3 (Gautschi 1962, lines 1503–1509):
  `Papers.arxiv_2512_10085.matrixInfNorm_colVandermonde_inv_le`.
* Corollary 1 (lines 1513–1536): repaired as
  `Papers.arxiv_2512_10085.matrixInfNorm_colVandermonde_inv_charPoly_le`.
-/

public section

namespace Papers.arxiv_2512_10085

open scoped BigOperators
open Finset Matrix Polynomial

/-! ### Column-oriented Vandermonde matrix and infinity norm -/

/-- The column-oriented Vandermonde matrix `(Matrix.vandermonde z)ᵀ` with `(i, j)`-entry
`z j ^ (i : ℕ)`. -/
@[expose, nolint defsWithUnderscore]
def colVandermonde {q : ℕ} (z : Fin q → ℂ) : Matrix (Fin q) (Fin q) ℂ :=
  (Matrix.vandermonde z)ᵀ

@[simp]
theorem colVandermonde_apply {q : ℕ} (z : Fin q → ℂ) (i j : Fin q) :
    colVandermonde z i j = z j ^ (i : ℕ) :=
  rfl

/-- The maximum absolute row-sum (`ℓ∞`-operator) norm of a complex `q × q` matrix, defined to be
`0` when `q = 0`. -/
@[nolint defsWithUnderscore]
noncomputable def matrixInfNorm {q : ℕ} (A : Matrix (Fin q) (Fin q) ℂ) : ℝ :=
  if h : 0 < q then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun j : Fin q ↦ ∑ i : Fin q, ‖A j i‖)
  else 0

/-- The infinity norm of a complex `q × q` matrix is nonnegative. -/
theorem matrixInfNorm_nonneg {q : ℕ} (A : Matrix (Fin q) (Fin q) ℂ) :
    0 ≤ matrixInfNorm A := by
  unfold matrixInfNorm
  split_ifs with h
  · exact le_trans (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (Finset.le_sup' (fun j : Fin q ↦ ∑ i : Fin q, ‖A j i‖) (Finset.mem_univ ⟨0, h⟩))
  · exact le_rfl

/-- Every absolute row sum of `A` is bounded above by `matrixInfNorm A`. -/
theorem row_sum_le_matrixInfNorm {q : ℕ} (A : Matrix (Fin q) (Fin q) ℂ) (j : Fin q) :
    ∑ i : Fin q, ‖A j i‖ ≤ matrixInfNorm A := by
  have hq : 0 < q := Nat.pos_of_ne_zero (Fin.pos j).ne'
  unfold matrixInfNorm
  rw [dite_eq_left hq]
  exact Finset.le_sup' (fun k : Fin q ↦ ∑ i : Fin q, ‖A k i‖) (Finset.mem_univ j)

/-- For `0 < q`, `matrixInfNorm A ≤ B` holds if and only if every absolute row sum is at most `B`.
-/
theorem matrixInfNorm_le_iff {q : ℕ} (hq : 0 < q) (A : Matrix (Fin q) (Fin q) ℂ) (B : ℝ) :
    matrixInfNorm A ≤ B ↔ ∀ j : Fin q, ∑ i : Fin q, ‖A j i‖ ≤ B := by
  unfold matrixInfNorm
  rw [dite_eq_left hq]
  constructor
  · intro h j
    exact (Finset.le_sup' (fun k : Fin q ↦ ∑ i : Fin q, ‖A k i‖) (Finset.mem_univ j)).trans h
  · intro h
    exact Finset.sup'_le _ _ fun j _ ↦ h j

/-- Each entry of `A *ᵥ v` has norm at most `matrixInfNorm A` times the maximum entry norm of `v`.
-/
theorem norm_mulVec_le_matrixInfNorm_mul {q : ℕ} (hq : 0 < q) (A : Matrix (Fin q) (Fin q) ℂ)
    (v : Fin q → ℂ) (j : Fin q) :
    ‖(A *ᵥ v) j‖ ≤
      matrixInfNorm A *
        Finset.univ.sup' ⟨⟨0, hq⟩, Finset.mem_univ _⟩ (fun k : Fin q ↦ ‖v k‖) := by
  set M := Finset.univ.sup' ⟨⟨0, hq⟩, Finset.mem_univ _⟩ (fun k : Fin q ↦ ‖v k‖)
  have hM : 0 ≤ M := le_trans (norm_nonneg _)
    (Finset.le_sup' (fun k : Fin q ↦ ‖v k‖) (Finset.mem_univ ⟨0, hq⟩))
  calc
    ‖(A *ᵥ v) j‖ = ‖∑ i : Fin q, A j i * v i‖ := by simp only [Matrix.mulVec, dotProduct]
    _ ≤ ∑ i : Fin q, ‖A j i * v i‖ := norm_sum_le _ _
    _ = ∑ i : Fin q, ‖A j i‖ * ‖v i‖ := by simp_rw [norm_mul]
    _ ≤ ∑ i : Fin q, ‖A j i‖ * M := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun k : Fin q ↦ ‖v k‖) (Finset.mem_univ i)) (norm_nonneg _)
    _ = (∑ i : Fin q, ‖A j i‖) * M := (Finset.sum_mul _ _ _).symm
    _ ≤ matrixInfNorm A * M := mul_le_mul_of_nonneg_right (row_sum_le_matrixInfNorm A j) hM

/-! ### Invertibility and Lagrange polynomial entries of `(colVandermonde z)⁻¹` -/

/-- If `z : Fin q → ℂ` is injective, then `colVandermonde z` has unit determinant. -/
theorem isUnit_det_colVandermonde {q : ℕ} {z : Fin q → ℂ} (hz : Function.Injective z) :
    IsUnit (colVandermonde z).det := by
  rw [colVandermonde, Matrix.det_transpose, isUnit_iff_ne_zero, Matrix.det_vandermonde_ne_zero_iff]
  exact hz

/-- The polynomial product `∏ i ∈ univ.erase j, (X - C (z i)) / C (z j - z i)` equals Mathlib's
Lagrange basis polynomial `Lagrange.basis Finset.univ z j`. -/
private theorem lagrange_basis_eq_prod_div {q : ℕ} (z : Fin q → ℂ) (j : Fin q) :
    (∏ i ∈ Finset.univ.erase j, (X - C (z i)) / C (z j - z i)) =
      Lagrange.basis Finset.univ z j := by
  rw [Lagrange.basis]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Lagrange.basisDivisor, Polynomial.div_C, mul_comm]

/-- For injective `z : Fin q → ℂ`, the `(j, k)`-entry of `(colVandermonde z)⁻¹` is the `k`-th
coefficient of the `j`-th Lagrange basis polynomial
`∏ i ∈ Finset.univ.erase j, (X - C (z i)) / C (z j - z i)`. -/
theorem colVandermonde_inv_apply {q : ℕ} {z : Fin q → ℂ} (hz : Function.Injective z)
    (j k : Fin q) :
    (colVandermonde z)⁻¹ j k =
      (∏ i ∈ Finset.univ.erase j, (X - C (z i)) / C (z j - z i)).coeff (k : ℕ) := by
  let L : Matrix (Fin q) (Fin q) ℂ :=
    Matrix.of fun r s ↦ (Lagrange.basis Finset.univ z r).coeff (s : ℕ)
  have hLV : L * colVandermonde z = 1 := by
    ext r s
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hdeg : (Lagrange.basis Finset.univ z r).natDegree < q := by
      rw [Lagrange.natDegree_basis hz.injOn (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
      exact Nat.sub_lt (Nat.pos_of_ne_zero (Fin.pos r).ne') Nat.zero_lt_one
    have heval :
        ∑ t : Fin q, (Lagrange.basis Finset.univ z r).coeff (t : ℕ) * z s ^ (t : ℕ) =
          (Lagrange.basis Finset.univ z r).eval (z s) := by
      rw [Polynomial.eval_eq_sum_range' hdeg, Finset.sum_range]
    change ∑ t : Fin q, (Lagrange.basis Finset.univ z r).coeff (t : ℕ) * z s ^ (t : ℕ) = _
    rw [heval]
    by_cases hrs : r = s
    · subst hrs
      simp [Lagrange.eval_basis_self hz.injOn (Finset.mem_univ r)]
    · simp [hrs, Lagrange.eval_basis_of_ne hrs (Finset.mem_univ s)]
  have hinv : (colVandermonde z)⁻¹ = L := by
    have h1 := congrArg (fun M ↦ M * (colVandermonde z)⁻¹) hLV
    simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_det_colVandermonde hz)] using
      h1.symm
  rw [hinv, lagrange_basis_eq_prod_div]
  rfl

/-! ### Gautschi's (1962) bound on `‖V⁻¹‖_∞` -/

/-- The sum of norms of coefficients of a product of polynomials is at most the product of the sums
of norms of their coefficients. -/
private theorem sum_norm_coeff_mul_le (p r : ℂ[X]) (m n : ℕ)
    (hp : p.natDegree < m) (hr : r.natDegree < n) :
    ∑ k ∈ Finset.range (m + n), ‖(p * r).coeff k‖ ≤
      (∑ i ∈ Finset.range m, ‖p.coeff i‖) * (∑ j ∈ Finset.range n, ‖r.coeff j‖) := by
  have hcoeff_p : ∀ i, m ≤ i → p.coeff i = 0 := fun i hi ↦
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hp hi)
  have hcoeff_r : ∀ j, n ≤ j → r.coeff j = 0 := fun j hj ↦
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hr hj)
  have h1 :
      ∑ k ∈ Finset.range (m + n), ‖(p * r).coeff k‖ ≤
        ∑ k ∈ Finset.range (m + n), ∑ x ∈ Finset.antidiagonal k, ‖p.coeff x.1‖ * ‖r.coeff x.2‖ := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [Polynomial.coeff_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ by rw [norm_mul])
  have h2 :
      ∑ k ∈ Finset.range (m + n), ∑ x ∈ Finset.antidiagonal k, ‖p.coeff x.1‖ * ‖r.coeff x.2‖ ≤
        ∑ x ∈ Finset.range m ×ˢ Finset.range n, ‖p.coeff x.1‖ * ‖r.coeff x.2‖ := by
    rw [← Finset.sum_biUnion]
    · have hzero :
          ∀ x ∈ (Finset.range (m + n)).biUnion Finset.antidiagonal,
            x ∉ Finset.range m ×ˢ Finset.range n → ‖p.coeff x.1‖ * ‖r.coeff x.2‖ = 0 := by
        intro x _ hx_not
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range, not_and_or, not_lt, not_lt]
          at hx_not
        rcases hx_not with hx1 | hx2
        · simp [hcoeff_p x.1 hx1]
        · simp [hcoeff_r x.2 hx2]
      calc
        ∑ x ∈ (Finset.range (m + n)).biUnion Finset.antidiagonal, ‖p.coeff x.1‖ * ‖r.coeff x.2‖
          = ∑ x ∈ ((Finset.range (m + n)).biUnion Finset.antidiagonal) ∩
                (Finset.range m ×ˢ Finset.range n),
              ‖p.coeff x.1‖ * ‖r.coeff x.2‖ := by
            rw [← Finset.sum_inter_add_sum_sdiff
              ((Finset.range (m + n)).biUnion Finset.antidiagonal)
              (Finset.range m ×ˢ Finset.range n)
              (fun x ↦ ‖p.coeff x.1‖ * ‖r.coeff x.2‖)]
            rw [Finset.sum_eq_zero fun x hx ↦ hzero x (Finset.mem_sdiff.mp hx).1
              (Finset.mem_sdiff.mp hx).2, add_zero]
        _ ≤ ∑ x ∈ Finset.range m ×ˢ Finset.range n, ‖p.coeff x.1‖ * ‖r.coeff x.2‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
              fun _ _ _ ↦ by positivity
    · intro k₁ _ k₂ _ hne
      exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
        hne ((Finset.mem_antidiagonal.mp hx₁).symm.trans (Finset.mem_antidiagonal.mp hx₂))
  have hprod :
      ∑ x ∈ Finset.range m ×ˢ Finset.range n, ‖p.coeff x.1‖ * ‖r.coeff x.2‖ =
        (∑ i ∈ Finset.range m, ‖p.coeff i‖) * (∑ j ∈ Finset.range n, ‖r.coeff j‖) := by
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
  exact (h1.trans h2).trans_eq hprod

/-- For any finite set `s` and points `z : ι → ℂ`, the sum of norms of coefficients of
`∏ i ∈ s, (X - C (z i))` is bounded above by `∏ i ∈ s, (1 + ‖z i‖)`. -/
private theorem sum_norm_coeff_prod_X_sub_C_le {ι : Type*} (s : Finset ι) (z : ι → ℂ) :
    ∑ k ∈ Finset.range (s.card + 1), ‖(∏ i ∈ s, (X - C (z i))).coeff k‖ ≤
      ∏ i ∈ s, (1 + ‖z i‖) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, Finset.prod_insert ha]
    set P := ∏ i ∈ s, (X - C (z i))
    have hP_deg : P.natDegree < s.card + 1 := by
      have hle : P.natDegree ≤ s.card := by
        calc
          P.natDegree ≤ ∑ i ∈ s, (X - C (z i)).natDegree := Polynomial.natDegree_prod_le s _
          _ = ∑ _i ∈ s, 1 := Finset.sum_congr rfl fun _ _ ↦ Polynomial.natDegree_X_sub_C _
          _ = s.card := by simp
      omega
    have hlin_deg : (X - C (z a)).natDegree < 2 := by
      rw [Polynomial.natDegree_X_sub_C]
      omega
    have hsum_lin : ∑ k ∈ Finset.range 2, ‖(X - C (z a)).coeff k‖ = 1 + ‖z a‖ := by
      simp [Finset.sum_range_succ, add_comm]
    have hrange_le :
        ∑ k ∈ Finset.range (s.card + 1 + 1), ‖((X - C (z a)) * P).coeff k‖ ≤
          ∑ k ∈ Finset.range (2 + (s.card + 1)), ‖((X - C (z a)) * P).coeff k‖ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) ?_
      intro _ _ _
      exact norm_nonneg _
    calc
      ∑ k ∈ Finset.range (s.card + 1 + 1), ‖((X - C (z a)) * P).coeff k‖
        ≤ ∑ k ∈ Finset.range (2 + (s.card + 1)), ‖((X - C (z a)) * P).coeff k‖ := hrange_le
      _ ≤ (∑ k ∈ Finset.range 2, ‖(X - C (z a)).coeff k‖) *
            (∑ k ∈ Finset.range (s.card + 1), ‖P.coeff k‖) :=
        sum_norm_coeff_mul_le (X - C (z a)) P 2 (s.card + 1) hlin_deg hP_deg
      _ = (1 + ‖z a‖) * ∑ k ∈ Finset.range (s.card + 1), ‖P.coeff k‖ := by rw [hsum_lin]
      _ ≤ (1 + ‖z a‖) * ∏ i ∈ s, (1 + ‖z i‖) :=
        mul_le_mul_of_nonneg_left ih (by positivity)

/-- For injective `z : Fin q → ℂ`, the `j`-th row sum of `|(colVandermonde z)⁻¹|` is bounded above
by `∏ i ∈ univ.erase j, (1 + ‖z i‖) / ‖z j - z i‖`. -/
theorem row_sum_colVandermonde_inv_le {q : ℕ} {z : Fin q → ℂ} (hz : Function.Injective z)
    (j : Fin q) :
    ∑ k : Fin q, ‖(colVandermonde z)⁻¹ j k‖ ≤
      ∏ i ∈ Finset.univ.erase j, (1 + ‖z i‖) / ‖z j - z i‖ := by
  have hL :
      (∏ i ∈ Finset.univ.erase j, (X - C (z i)) / C (z j - z i)) =
        C ((∏ i ∈ Finset.univ.erase j, (z j - z i))⁻¹) *
          ∏ i ∈ Finset.univ.erase j, (X - C (z i)) := by
    calc
      (∏ i ∈ Finset.univ.erase j, (X - C (z i)) / C (z j - z i))
        = ∏ i ∈ Finset.univ.erase j, (C (z j - z i)⁻¹ * (X - C (z i))) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [Polynomial.div_C, mul_comm]
      _ = (∏ i ∈ Finset.univ.erase j, C (z j - z i)⁻¹) *
            ∏ i ∈ Finset.univ.erase j, (X - C (z i)) := Finset.prod_mul_distrib
      _ = C ((∏ i ∈ Finset.univ.erase j, (z j - z i))⁻¹) *
            ∏ i ∈ Finset.univ.erase j, (X - C (z i)) := by
          rw [← map_prod, Finset.prod_inv_distrib]
  have hcard : (Finset.univ.erase j).card + 1 = q := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    have hq : 0 < q := Nat.pos_of_ne_zero (Fin.pos j).ne'
    omega
  have hsum :
      ∑ k : Fin q, ‖(colVandermonde z)⁻¹ j k‖ =
        (∏ i ∈ Finset.univ.erase j, ‖z j - z i‖)⁻¹ *
          ∑ k ∈ Finset.range ((Finset.univ.erase j).card + 1),
            ‖(∏ i ∈ Finset.univ.erase j, (X - C (z i))).coeff k‖ := by
    simp_rw [colVandermonde_inv_apply hz j, hL, Polynomial.coeff_C_mul, norm_mul, norm_inv,
      norm_prod]
    rw [← Finset.mul_sum, hcard, Finset.sum_range]
  rw [hsum, Finset.prod_div_distrib, div_eq_mul_inv,
    mul_comm (∏ i ∈ Finset.univ.erase j, ‖z j - z i‖)⁻¹]
  have hnonneg : 0 ≤ (∏ i ∈ Finset.univ.erase j, ‖z j - z i‖)⁻¹ :=
    inv_nonneg.mpr (Finset.prod_nonneg fun i _ ↦ norm_nonneg (z j - z i))
  exact mul_le_mul_of_nonneg_right
    (sum_norm_coeff_prod_X_sub_C_le (Finset.univ.erase j) z) hnonneg

/-- Gautschi's (1962) bound on the infinity norm of the inverse Vandermonde matrix: for `0 < q`
and injective nodes `z : Fin q → ℂ`,
`matrixInfNorm (colVandermonde z)⁻¹ ≤ max_j ∏_{i ≠ j} (1 + ‖z i‖) / ‖z j - z i‖`. -/
theorem matrixInfNorm_colVandermonde_inv_le {q : ℕ} (hq : 0 < q) {z : Fin q → ℂ}
    (hz : Function.Injective z) :
    matrixInfNorm (colVandermonde z)⁻¹ ≤
      Finset.univ.sup' ⟨⟨0, hq⟩, Finset.mem_univ _⟩
        (fun j : Fin q ↦ ∏ i ∈ Finset.univ.erase j, (1 + ‖z i‖) / ‖z j - z i‖) := by
  rw [matrixInfNorm_le_iff hq]
  intro j
  exact (row_sum_colVandermonde_inv_le hz j).trans
    (Finset.le_sup' (fun k : Fin q ↦ ∏ i ∈ Finset.univ.erase k, (1 + ‖z i‖) / ‖z k - z i‖)
      (Finset.mem_univ j))

/-! ### Explicit formula and bounds for `C' = V⁻¹ I'` -/

/-- For injective `z : Fin q → ℂ` and any `x₁ : ℂ`, the `j`-th coordinate of
`(colVandermonde z)⁻¹ *ᵥ (fun i ↦ x₁ ^ (i : ℕ))` equals the Lagrange product
`∏ i ∈ univ.erase j, (x₁ - z i) / (z j - z i)`. -/
theorem colVandermonde_inv_mulVec_pow {q : ℕ} {z : Fin q → ℂ} (hz : Function.Injective z)
    (x₁ : ℂ) (j : Fin q) :
    ((colVandermonde z)⁻¹ *ᵥ (fun i : Fin q ↦ x₁ ^ (i : ℕ))) j =
      ∏ i ∈ Finset.univ.erase j, (x₁ - z i) / (z j - z i) := by
  have hdeg : (Lagrange.basis Finset.univ z j).natDegree < q := by
    rw [Lagrange.natDegree_basis hz.injOn (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    exact Nat.sub_lt (Nat.pos_of_ne_zero (Fin.pos j).ne') Nat.zero_lt_one
  calc
    ((colVandermonde z)⁻¹ *ᵥ (fun i : Fin q ↦ x₁ ^ (i : ℕ))) j
      = ∑ k : Fin q, (Lagrange.basis Finset.univ z j).coeff (k : ℕ) * x₁ ^ (k : ℕ) := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [colVandermonde_inv_apply hz j k, lagrange_basis_eq_prod_div]
    _ = (Lagrange.basis Finset.univ z j).eval x₁ := by
        rw [Polynomial.eval_eq_sum_range' hdeg, Finset.sum_range]
    _ = ∏ i ∈ Finset.univ.erase j, (x₁ - z i) / (z j - z i) := by
        rw [← lagrange_basis_eq_prod_div, Polynomial.eval_prod]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Polynomial.div_C, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C, div_eq_mul_inv]

/-- If `P = ∏ i : Fin q, (X - C (z i))`, then `P'(z j) = ∏ i ∈ univ.erase j, (z j - z i)`. -/
theorem eval_derivative_prod_X_sub_C {q : ℕ} (z : Fin q → ℂ) {P : ℂ[X]}
    (hP : P = ∏ i : Fin q, (X - C (z i))) (j : Fin q) :
    P.derivative.eval (z j) = ∏ i ∈ Finset.univ.erase j, (z j - z i) := by
  subst hP
  rw [Polynomial.derivative_prod_finset, Polynomial.eval_finsetSum]
  rw [Finset.sum_eq_single j]
  · simp [Polynomial.eval_prod]
  · intro b _ hbj
    rw [Polynomial.eval_mul, Polynomial.eval_prod]
    have hj_mem : j ∈ Finset.univ.erase b := Finset.mem_erase.mpr ⟨hbj.symm, Finset.mem_univ j⟩
    have hzero : ∏ i ∈ Finset.univ.erase b, (X - C (z i)).eval (z j) = 0 :=
      Finset.prod_eq_zero hj_mem (by simp)
    rw [hzero, zero_mul]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- For `P = ∏ i : Fin q, (X - C (z i))` with injective `z` and `x₁ ≠ z j`,
`((colVandermonde z)⁻¹ *ᵥ (fun i ↦ x₁ ^ (i : ℕ))) j = P(x₁) / ((x₁ - z j) * P'(z j))`. -/
theorem colVandermonde_inv_mulVec_pow_eq_eval_div {q : ℕ} {z : Fin q → ℂ}
    (hz : Function.Injective z) {P : ℂ[X]} (hP : P = ∏ i : Fin q, (X - C (z i)))
    {x₁ : ℂ} (j : Fin q) (hx : x₁ ≠ z j) :
    ((colVandermonde z)⁻¹ *ᵥ (fun i : Fin q ↦ x₁ ^ (i : ℕ))) j =
      P.eval x₁ / ((x₁ - z j) * P.derivative.eval (z j)) := by
  rw [colVandermonde_inv_mulVec_pow hz x₁ j, eval_derivative_prod_X_sub_C z hP j,
    Finset.prod_div_distrib]
  have hnum : P.eval x₁ = (x₁ - z j) * ∏ i ∈ Finset.univ.erase j, (x₁ - z i) := by
    rw [hP, Polynomial.eval_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    simp
  have hne : x₁ - z j ≠ 0 := sub_ne_zero.mpr hx
  rw [hnum, mul_div_mul_left _ _ hne]

/-- The real polynomial function `x ↦ x ^ q - x ^ (q - 1) - d` has derivative
`q * x ^ (q - 1) - (q - 1) * x ^ (q - 2)` for `q ≥ 2`. -/
private theorem hasDerivAt_charReal {q : ℕ} (_hq : 2 ≤ q) (d x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t ^ q - t ^ (q - 1) - d)
      ((q : ℝ) * x ^ (q - 1) - ((q - 1 : ℕ) : ℝ) * x ^ (q - 2)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ q) ((q : ℝ) * x ^ (q - 1)) x := hasDerivAt_pow q x
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ (q - 1)) (((q - 1 : ℕ) : ℝ) * x ^ (q - 2)) x := by
    simpa [Nat.sub_sub] using hasDerivAt_pow (q - 1) x
  have h3 : HasDerivAt (fun t : ℝ ↦ t ^ q - t ^ (q - 1))
      ((q : ℝ) * x ^ (q - 1) - ((q - 1 : ℕ) : ℝ) * x ^ (q - 2)) x := h1.sub h2
  simpa using h3.sub_const d

/-- On `(1, ∞)`, the derivative `q * x ^ (q - 1) - (q - 1) * x ^ (q - 2)` is strictly increasing
for `q ≥ 2`. -/
private theorem charRealDeriv_strictMono {q : ℕ} (hq : 2 ≤ q) {a b : ℝ}
    (ha : 1 ≤ a) (hab : a < b) :
    (q : ℝ) * a ^ (q - 1) - (q - 1 : ℝ) * a ^ (q - 2) <
      (q : ℝ) * b ^ (q - 1) - (q - 1 : ℝ) * b ^ (q - 2) := by
  have hpow : ∀ x : ℝ, (q : ℝ) * x ^ (q - 1) - (q - 1 : ℝ) * x ^ (q - 2) =
      ((q : ℝ) * x - (q - 1 : ℝ)) * x ^ (q - 2) := by
    intro x
    have hq_eq : q - 1 = (q - 2) + 1 := by omega
    rw [hq_eq, pow_succ]
    ring
  rw [hpow a, hpow b]
  have ha0 : 0 ≤ a := by linarith
  have hb0 : 0 < b := by linarith
  have hlin_a : 0 < (q : ℝ) * a - (q - 1 : ℝ) := by
    have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    nlinarith
  have hlin_lt : (q : ℝ) * a - (q - 1 : ℝ) < (q : ℝ) * b - (q - 1 : ℝ) := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    nlinarith
  have hpow_le : a ^ (q - 2) ≤ b ^ (q - 2) := pow_le_pow_left₀ ha0 hab.le (q - 2)
  have hpow_pos : 0 < b ^ (q - 2) := pow_pos hb0 (q - 2)
  nlinarith

/-- On `[1, ∞)`, the derivative `q * x ^ (q - 1) - (q - 1) * x ^ (q - 2)` is strictly positive for
`q ≥ 2`. -/
private theorem charRealDeriv_pos {q : ℕ} (hq : 2 ≤ q) {x : ℝ} (hx : 1 ≤ x) :
    0 < (q : ℝ) * x ^ (q - 1) - (q - 1 : ℝ) * x ^ (q - 2) := by
  have hq_eq : q - 1 = (q - 2) + 1 := by omega
  have hfac : (q : ℝ) * x ^ (q - 1) - (q - 1 : ℝ) * x ^ (q - 2) =
      ((q : ℝ) * x - (q - 1 : ℝ)) * x ^ (q - 2) := by
    rw [hq_eq, pow_succ]
    ring
  rw [hfac]
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hx0 : 0 < x := by linarith
  exact mul_pos (by nlinarith) (pow_pos hx0 (q - 2))

/-- The derivative of `P = X ^ q - X ^ (q - 1) - C (d : ℂ)` evaluated at `z : ℂ` is
`(q : ℂ) * z ^ (q - 1) - ((q - 1 : ℕ) : ℂ) * z ^ (q - 2)` for `q ≥ 2`. -/
private theorem eval_derivative_charPoly {q : ℕ} (hq : 2 ≤ q) (d : ℝ) (z : ℂ) :
    (X ^ q - X ^ (q - 1) - C (d : ℂ) : ℂ[X]).derivative.eval z =
      (q : ℂ) * z ^ (q - 1) - ((q : ℂ) - 1) * z ^ (q - 2) := by
  have h1 : (q - 1 : ℕ) - 1 = q - 2 := by omega
  have hcast : ((q - 1 : ℕ) : ℂ) = (q : ℂ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  simp [Polynomial.derivative_sub, Polynomial.derivative_X_pow, h1, hcast]

/-- Mean value formula for the constants `C'_j` (`j ≠ 0`) associated with the characteristic
polynomial `P = X ^ q - X ^ (q - 1) - C (d : ℂ)` (`q ≥ 2`, `d > 0`): there exists `ζ ∈ (x₁, z₀)`
such that `C'_j = (a_p'(ζ) * (x₁ - z₀)) / (P'(z_j) * (x₁ - z_j))`. -/
theorem exists_mean_value_const1 {q : ℕ} (hq : 2 ≤ q) {d x₁ z₀ : ℝ}
    {z : Fin q → ℂ} (hz : Function.Injective z)
    (hP : (X ^ q - X ^ (q - 1) - C (d : ℂ) : ℂ[X]) = ∏ i : Fin q, (X - C (z i)))
    (hz₀ : z ⟨0, by omega⟩ = (z₀ : ℂ)) (hx₁_lt : x₁ < z₀)
    (hroot : z₀ ^ q - z₀ ^ (q - 1) - d = 0) :
    ∃ ζ ∈ Set.Ioo x₁ z₀,
      (∀ j : Fin q, (x₁ : ℂ) ≠ z j →
        ((colVandermonde z)⁻¹ *ᵥ (fun i : Fin q ↦ (x₁ : ℂ) ^ (i : ℕ))) j =
          (((q : ℝ) * ζ ^ (q - 1) - (q - 1 : ℝ) * ζ ^ (q - 2) : ℝ) * ((x₁ : ℂ) - (z₀ : ℂ))) /
            ((X ^ q - X ^ (q - 1) - C (d : ℂ) : ℂ[X]).derivative.eval (z j) *
              ((x₁ : ℂ) - z j))) ∧
      ((colVandermonde z)⁻¹ *ᵥ (fun i : Fin q ↦ (x₁ : ℂ) ^ (i : ℕ))) ⟨0, by omega⟩ =
        ((((q : ℝ) * ζ ^ (q - 1) - (q - 1 : ℝ) * ζ ^ (q - 2)) /
          ((q : ℝ) * z₀ ^ (q - 1) - (q - 1 : ℝ) * z₀ ^ (q - 2)) : ℝ) : ℂ) := by
  let f : ℝ → ℝ := fun t ↦ t ^ q - t ^ (q - 1) - d
  have hcont : ContinuousOn f (Set.Icc x₁ z₀) := by
    fun_prop
  have hdiff : DifferentiableOn ℝ f (Set.Ioo x₁ z₀) := by
    intro t _
    exact (hasDerivAt_charReal hq d t).differentiableAt.differentiableWithinAt
  obtain ⟨ζ, hζ_mem, hζ_deriv⟩ := exists_deriv_eq_slope f hx₁_lt hcont hdiff
  have hderiv_val : deriv f ζ = (q : ℝ) * ζ ^ (q - 1) - (q - 1 : ℝ) * ζ ^ (q - 2) := by
    rw [(hasDerivAt_charReal hq d ζ).deriv, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  have hf_eq : f x₁ = ((q : ℝ) * ζ ^ (q - 1) - (q - 1 : ℝ) * ζ ^ (q - 2)) * (x₁ - z₀) := by
    have hne : z₀ - x₁ ≠ 0 := sub_ne_zero.mpr hx₁_lt.ne'
    have hslope : f z₀ - f x₁ = deriv f ζ * (z₀ - x₁) := by
      rw [hζ_deriv, div_mul_cancel₀ _ hne]
    rw [hderiv_val] at hslope
    have hfz₀ : f z₀ = 0 := hroot
    linarith
  have hPeval : (X ^ q - X ^ (q - 1) - C (d : ℂ) : ℂ[X]).eval (x₁ : ℂ) =
      (((q : ℝ) * ζ ^ (q - 1) - (q - 1 : ℝ) * ζ ^ (q - 2) : ℝ) : ℂ) * ((x₁ : ℂ) - (z₀ : ℂ)) := by
    have h1 : (X ^ q - X ^ (q - 1) - C (d : ℂ) : ℂ[X]).eval (x₁ : ℂ) = (f x₁ : ℂ) := by
      simp [f]
    rw [h1, hf_eq]
    push_cast
    ring
  refine ⟨ζ, hζ_mem, ?_, ?_⟩
  · intro j hxj
    rw [colVandermonde_inv_mulVec_pow_eq_eval_div hz hP j hxj, hPeval, mul_comm ((x₁ : ℂ) - z j)]
  · have hx0 : (x₁ : ℂ) ≠ z ⟨0, by omega⟩ := by
      rw [hz₀]
      exact_mod_cast hx₁_lt.ne
    rw [colVandermonde_inv_mulVec_pow_eq_eval_div hz hP ⟨0, by omega⟩ hx0, hPeval, hz₀,
      eval_derivative_charPoly hq d (z₀ : ℂ)]
    have hne : (x₁ : ℂ) - (z₀ : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hx₁_lt.ne)
    rw [mul_comm _ ((x₁ : ℂ) - (z₀ : ℂ)), mul_div_mul_left _ _ hne]
    push_cast
    rfl

/-- Bounds (Eq. (15)): for `q ≥ 2`, `1 < x₁ < z₀`, and `z₀` a root of `X ^ q - X ^ (q - 1) - d`,
the `0`-th constant `C'_0` is real and satisfies
`a_p'(x₁) / a_p'(z₀) < (C'_0).re < 1`. -/
theorem const1_zero_bounds {q : ℕ} (hq : 2 ≤ q) {d x₁ z₀ : ℝ}
    {z : Fin q → ℂ} (hz : Function.Injective z)
    (hP : (X ^ q - X ^ (q - 1) - C (d : ℂ) : ℂ[X]) = ∏ i : Fin q, (X - C (z i)))
    (hz₀ : z ⟨0, by omega⟩ = (z₀ : ℂ)) (hx₁_gt : 1 < x₁) (hx₁_lt : x₁ < z₀)
    (hroot : z₀ ^ q - z₀ ^ (q - 1) - d = 0) :
    let c0 := ((colVandermonde z)⁻¹ *ᵥ (fun i : Fin q ↦ (x₁ : ℂ) ^ (i : ℕ))) ⟨0, by omega⟩
    ((q : ℝ) * x₁ ^ (q - 1) - (q - 1 : ℝ) * x₁ ^ (q - 2)) /
      ((q : ℝ) * z₀ ^ (q - 1) - (q - 1 : ℝ) * z₀ ^ (q - 2)) < c0.re ∧
    c0.re < 1 ∧ c0.im = 0 := by
  obtain ⟨ζ, ⟨hx₁ζ, hζz₀⟩, _, hc0⟩ := exists_mean_value_const1 hq hz hP hz₀ hx₁_lt hroot
  have hden_pos : 0 < (q : ℝ) * z₀ ^ (q - 1) - (q - 1 : ℝ) * z₀ ^ (q - 2) :=
    charRealDeriv_pos hq (by linarith)
  have hlow : (q : ℝ) * x₁ ^ (q - 1) - (q - 1 : ℝ) * x₁ ^ (q - 2) <
      (q : ℝ) * ζ ^ (q - 1) - (q - 1 : ℝ) * ζ ^ (q - 2) :=
    charRealDeriv_strictMono hq hx₁_gt.le hx₁ζ
  have hhigh : (q : ℝ) * ζ ^ (q - 1) - (q - 1 : ℝ) * ζ ^ (q - 2) <
      (q : ℝ) * z₀ ^ (q - 1) - (q - 1 : ℝ) * z₀ ^ (q - 2) :=
    charRealDeriv_strictMono hq (by linarith) hζz₀
  dsimp only
  rw [hc0, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨div_lt_div_of_pos_right hlow hden_pos, (div_lt_one hden_pos).mpr hhigh, rfl⟩

/-- Bounds (Eq. (16), with norms on the complex denominator): for `q ≥ 2`, `1 < x₁ < z₀`,
and `j ≠ 0` with `(x₁ : ℂ) ≠ z j`, `‖C'_j‖` is sandwiched between
`(a_p'(x₁) * (z₀ - x₁)) / (‖P'(z_j)‖ * ‖x₁ - z_j‖)` and
`(a_p'(z₀) * (z₀ - x₁)) / (‖P'(z_j)‖ * ‖x₁ - z_j‖)`. -/
theorem const1_bounds_of_ne_zero {q : ℕ} (hq : 2 ≤ q) {d x₁ z₀ : ℝ}
    {z : Fin q → ℂ} (hz : Function.Injective z)
    (hP : (X ^ q - X ^ (q - 1) - C (d : ℂ) : ℂ[X]) = ∏ i : Fin q, (X - C (z i)))
    (hz₀ : z ⟨0, by omega⟩ = (z₀ : ℂ)) (hx₁_gt : 1 < x₁) (hx₁_lt : x₁ < z₀)
    (hroot : z₀ ^ q - z₀ ^ (q - 1) - d = 0)
    (j : Fin q) (hxj : (x₁ : ℂ) ≠ z j) :
    let P : ℂ[X] := X ^ q - X ^ (q - 1) - C (d : ℂ)
    let cj := ((colVandermonde z)⁻¹ *ᵥ (fun i : Fin q ↦ (x₁ : ℂ) ^ (i : ℕ))) j
    (((q : ℝ) * x₁ ^ (q - 1) - (q - 1 : ℝ) * x₁ ^ (q - 2)) * (z₀ - x₁)) /
      (‖P.derivative.eval (z j)‖ * ‖(x₁ : ℂ) - z j‖) ≤ ‖cj‖ ∧
    ‖cj‖ ≤
      (((q : ℝ) * z₀ ^ (q - 1) - (q - 1 : ℝ) * z₀ ^ (q - 2)) * (z₀ - x₁)) /
        (‖P.derivative.eval (z j)‖ * ‖(x₁ : ℂ) - z j‖) := by
  obtain ⟨ζ, ⟨hx₁ζ, hζz₀⟩, hcj, _⟩ := exists_mean_value_const1 hq hz hP hz₀ hx₁_lt hroot
  have hlow : (q : ℝ) * x₁ ^ (q - 1) - (q - 1 : ℝ) * x₁ ^ (q - 2) ≤
      (q : ℝ) * ζ ^ (q - 1) - (q - 1 : ℝ) * ζ ^ (q - 2) :=
    (charRealDeriv_strictMono hq hx₁_gt.le hx₁ζ).le
  have hhigh : (q : ℝ) * ζ ^ (q - 1) - (q - 1 : ℝ) * ζ ^ (q - 2) ≤
      (q : ℝ) * z₀ ^ (q - 1) - (q - 1 : ℝ) * z₀ ^ (q - 2) :=
    (charRealDeriv_strictMono hq (by linarith) hζz₀).le
  have hζ_pos : 0 ≤ (q : ℝ) * ζ ^ (q - 1) - (q - 1 : ℝ) * ζ ^ (q - 2) :=
    (charRealDeriv_pos hq (by linarith)).le
  have hdiff_pos : 0 ≤ z₀ - x₁ := by linarith
  have hnorm_diff : ‖(x₁ : ℂ) - (z₀ : ℂ)‖ = z₀ - x₁ := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    ring
  have hnorm_cj :
      ‖((colVandermonde z)⁻¹ *ᵥ (fun i : Fin q ↦ (x₁ : ℂ) ^ (i : ℕ))) j‖ =
        (((q : ℝ) * ζ ^ (q - 1) - (q - 1 : ℝ) * ζ ^ (q - 2)) * (z₀ - x₁)) /
          (‖(X ^ q - X ^ (q - 1) - C (d : ℂ) : ℂ[X]).derivative.eval (z j)‖ *
            ‖(x₁ : ℂ) - z j‖) := by
    rw [hcj j hxj, Complex.norm_div, Complex.norm_mul, Complex.norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hζ_pos, hnorm_diff]
  dsimp only
  rw [hnorm_cj]
  constructor
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hlow hdiff_pos) (by positivity)
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hhigh hdiff_pos) (by positivity)

/-! ### Cramer's rule and infinity-norm bound for `C'' = V⁻¹ (I - I')` -/

/-- Cramer's rule formula for `C'' = (colVandermonde z)⁻¹ *ᵥ (I - I')` (Eq. (17)):
the `j`-th entry equals `det (V.updateCol j (I - I')) / det V`. -/
theorem colVandermonde_inv_mulVec_eq_cramer_div {q : ℕ} {z : Fin q → ℂ}
    (hz : Function.Injective z) (I I' : Fin q → ℂ) (j : Fin q) :
    ((colVandermonde z)⁻¹ *ᵥ (I - I')) j =
      ((colVandermonde z).updateCol j (I - I')).det / (colVandermonde z).det := by
  have hdet : IsUnit (colVandermonde z).det := isUnit_det_colVandermonde hz
  have hcr := congrFun (Matrix.det_smul_inv_mulVec_eq_cramer (colVandermonde z) (I - I') hdet) j
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply] at hcr
  rw [eq_div_iff hdet.ne_zero, mul_comm]
  exact hcr

/-- Infinity-norm bound for `C'' = (colVandermonde z)⁻¹ *ᵥ (I - I')` (Eq. (18), corrected
from `=` to `≤`): `‖C''_j‖ ≤ matrixInfNorm (colVandermonde z)⁻¹ * max_k ‖I k - I' k‖`. -/
theorem norm_colVandermonde_inv_mulVec_le {q : ℕ} (hq : 0 < q) (z : Fin q → ℂ)
    (I I' : Fin q → ℂ) (j : Fin q) :
    ‖((colVandermonde z)⁻¹ *ᵥ (I - I')) j‖ ≤
      matrixInfNorm (colVandermonde z)⁻¹ *
        Finset.univ.sup' ⟨⟨0, hq⟩, Finset.mem_univ _⟩ (fun k : Fin q ↦ ‖I k - I' k‖) :=
  norm_mulVec_le_matrixInfNorm_mul hq (colVandermonde z)⁻¹ (I - I') j

/-! ### Repaired Corollary 1 -/

/-- Repaired Corollary 1: for `q ≥ 2`, `d > 0`, `r₁ ≥ 0`, injective roots
`z : Fin q → ℂ` of `P = X ^ q - X ^ (q - 1) - C (d : ℂ)` satisfying `‖z 0‖ < 1 + d` and
`‖z j‖ ≤ r₁` for `j ≠ 0`, `matrixInfNorm (colVandermonde z)⁻¹` is at most
`(1 + r₁) ^ (q - 2) * max ((1 + r₁) / ‖P'(z₀)‖) (sup_{j ≠ 0} (2 + d) / ‖P'(z_j)‖)`. -/
theorem matrixInfNorm_colVandermonde_inv_charPoly_le {q : ℕ} (hq : 2 ≤ q) {d r₁ : ℝ}
    (hr₁ : 0 ≤ r₁) {z : Fin q → ℂ} (hz : Function.Injective z)
    (hP : (X ^ q - X ^ (q - 1) - C (d : ℂ) : ℂ[X]) = ∏ i : Fin q, (X - C (z i)))
    (hz₀ : ‖z ⟨0, by omega⟩‖ < 1 + d)
    (hz_rest : ∀ j : Fin q, j ≠ ⟨0, by omega⟩ → ‖z j‖ ≤ r₁) :
    let P : ℂ[X] := X ^ q - X ^ (q - 1) - C (d : ℂ)
    let j0 : Fin q := ⟨0, by omega⟩
    let j1 : {j : Fin q // j ≠ j0} := ⟨⟨1, by omega⟩, by intro h; simp [Fin.ext_iff] at h⟩
    matrixInfNorm (colVandermonde z)⁻¹ ≤
      (1 + r₁) ^ (q - 2) *
        max ((1 + r₁) / ‖P.derivative.eval (z j0)‖)
          (Finset.univ.sup' ⟨j1, Finset.mem_univ _⟩
            (fun j : {j : Fin q // j ≠ j0} ↦ (2 + d) / ‖P.derivative.eval (z j.1)‖)) := by
  have hq0 : 0 < q := by omega
  dsimp only
  set P : ℂ[X] := X ^ q - X ^ (q - 1) - C (d : ℂ)
  set j0 : Fin q := ⟨0, hq0⟩
  set j1 : {j : Fin q // j ≠ j0} := ⟨⟨1, by omega⟩, by intro h; simp [Fin.ext_iff] at h⟩
  have h1r₁ : 0 ≤ 1 + r₁ := by linarith
  have h2d : 0 ≤ 2 + d := by linarith [norm_nonneg (z j0)]
  rw [matrixInfNorm_le_iff hq0]
  intro j
  have hrow := row_sum_colVandermonde_inv_le hz j
  have hden : ∏ i ∈ Finset.univ.erase j, ‖z j - z i‖ = ‖P.derivative.eval (z j)‖ := by
    rw [eval_derivative_prod_X_sub_C z hP j, Complex.norm_prod]
  rw [Finset.prod_div_distrib, hden] at hrow
  refine hrow.trans ?_
  by_cases hj : j = j0
  · subst hj
    have hnum : ∏ i ∈ Finset.univ.erase j0, (1 + ‖z i‖) ≤ (1 + r₁) ^ (q - 1) := by
      calc
        ∏ i ∈ Finset.univ.erase j0, (1 + ‖z i‖)
          ≤ ∏ _i ∈ Finset.univ.erase j0, (1 + r₁) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
            exact add_le_add_right (hz_rest i (Finset.mem_erase.mp hi).1) 1
        _ = (1 + r₁) ^ (Finset.univ.erase j0).card := Finset.prod_const _
        _ = (1 + r₁) ^ (q - 1) := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ j0), Finset.card_univ, Fintype.card_fin]
    have hpow : (1 + r₁) ^ (q - 1) = (1 + r₁) ^ (q - 2) * (1 + r₁) := by
      have hq_eq : q - 1 = (q - 2) + 1 := by omega
      rw [hq_eq, pow_succ]
    calc
      (∏ i ∈ Finset.univ.erase j0, (1 + ‖z i‖)) / ‖P.derivative.eval (z j0)‖
        ≤ ((1 + r₁) ^ (q - 2) * (1 + r₁)) / ‖P.derivative.eval (z j0)‖ := by
          rw [← hpow]
          exact div_le_div_of_nonneg_right hnum (norm_nonneg _)
      _ = (1 + r₁) ^ (q - 2) * ((1 + r₁) / ‖P.derivative.eval (z j0)‖) := mul_div_assoc _ _ _
      _ ≤ (1 + r₁) ^ (q - 2) *
            max ((1 + r₁) / ‖P.derivative.eval (z j0)‖)
              (Finset.univ.sup' ⟨j1, Finset.mem_univ _⟩
                (fun k : {k : Fin q // k ≠ j0} ↦ (2 + d) / ‖P.derivative.eval (z k.1)‖)) :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (pow_nonneg h1r₁ _)
  · have hj0_mem : j0 ∈ Finset.univ.erase j :=
      Finset.mem_erase.mpr ⟨Ne.symm hj, Finset.mem_univ j0⟩
    have hcard : ((Finset.univ.erase j).erase j0).card = q - 2 := by
      rw [Finset.card_erase_of_mem hj0_mem, Finset.card_erase_of_mem (Finset.mem_univ j),
        Finset.card_univ, Fintype.card_fin]
      omega
    have hnum : ∏ i ∈ Finset.univ.erase j, (1 + ‖z i‖) ≤ (1 + r₁) ^ (q - 2) * (2 + d) := by
      rw [← Finset.mul_prod_erase _ _ hj0_mem, mul_comm]
      have hprod_rest :
          ∏ i ∈ (Finset.univ.erase j).erase j0, (1 + ‖z i‖) ≤ (1 + r₁) ^ (q - 2) := by
        calc
          ∏ i ∈ (Finset.univ.erase j).erase j0, (1 + ‖z i‖)
            ≤ ∏ _i ∈ (Finset.univ.erase j).erase j0, (1 + r₁) := by
              refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
              exact add_le_add_right (hz_rest i (Finset.mem_erase.mp hi).1) 1
          _ = (1 + r₁) ^ ((Finset.univ.erase j).erase j0).card := Finset.prod_const _
          _ = (1 + r₁) ^ (q - 2) := by rw [hcard]
      exact mul_le_mul hprod_rest (by linarith) (by positivity) (pow_nonneg h1r₁ _)
    calc
      (∏ i ∈ Finset.univ.erase j, (1 + ‖z i‖)) / ‖P.derivative.eval (z j)‖
        ≤ ((1 + r₁) ^ (q - 2) * (2 + d)) / ‖P.derivative.eval (z j)‖ :=
          div_le_div_of_nonneg_right hnum (norm_nonneg _)
      _ = (1 + r₁) ^ (q - 2) * ((2 + d) / ‖P.derivative.eval (z j)‖) := mul_div_assoc _ _ _
      _ ≤ (1 + r₁) ^ (q - 2) *
            max ((1 + r₁) / ‖P.derivative.eval (z j0)‖)
              (Finset.univ.sup' ⟨j1, Finset.mem_univ _⟩
                (fun k : {k : Fin q // k ≠ j0} ↦ (2 + d) / ‖P.derivative.eval (z k.1)‖)) := by
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg h1r₁ _)
        exact le_max_of_le_right
          (Finset.le_sup' (fun k : {k : Fin q // k ≠ j0} ↦ (2 + d) / ‖P.derivative.eval (z k.1)‖)
            (Finset.mem_univ ⟨j, hj⟩))

/-! ### Counterexample for the literal statement of Corollary 1 -/

/-- Counterexample nodes for `q = 3, d = 121 / 1000`:
`z 0 = 11 / 10`, `z 1 = -1/20 + i * √43 / 20`, `z 2 = -1/20 - i * √43 / 20`. -/
private noncomputable def cexRoots : Fin 3 → ℂ
  | ⟨0, _⟩ => (11 / 10 : ℂ)
  | ⟨1, _⟩ => (-1 / 20 : ℂ) + (Real.sqrt 43 / 20 : ℝ) * Complex.I
  | ⟨2, _⟩ => (-1 / 20 : ℂ) - (Real.sqrt 43 / 20 : ℝ) * Complex.I

private theorem cexRoots_injective : Function.Injective cexRoots := by
  intro i j hij
  have h01 : cexRoots 0 ≠ cexRoots 1 := by
    intro h
    have hre := congrArg Complex.re h
    simp [cexRoots] at hre
    norm_num at hre
  have h02 : cexRoots 0 ≠ cexRoots 2 := by
    intro h
    have hre := congrArg Complex.re h
    simp [cexRoots] at hre
    norm_num at hre
  have h12 : cexRoots 1 ≠ cexRoots 2 := by
    intro h
    have him := congrArg Complex.im h
    simp [cexRoots] at him
    linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 43 by norm_num)]
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd hij h01
  · exact absurd hij h02
  · exact absurd hij.symm h01
  · rfl
  · exact absurd hij h12
  · exact absurd hij.symm h02
  · exact absurd hij.symm h12
  · rfl

private theorem cexRoots_factorization :
    (X ^ 3 - X ^ 2 - C ((121 / 1000 : ℝ) : ℂ) : ℂ[X]) =
      ∏ i : Fin 3, (X - C (cexRoots i)) := by
  rw [Fin.prod_univ_three]
  have hsq : ((Real.sqrt 43 : ℝ) : ℂ) ^ 2 = (43 : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hsum : cexRoots 0 + cexRoots 1 + cexRoots 2 = 1 := by
    simp only [cexRoots]
    ring
  have hpair : cexRoots 0 * cexRoots 1 + cexRoots 0 * cexRoots 2 + cexRoots 1 * cexRoots 2 = 0 := by
    simp only [cexRoots]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    calc
      (11 / 10 : ℂ) * (-1 / 20 + ↑(√43 / 20) * Complex.I) +
          (11 / 10 : ℂ) * (-1 / 20 - ↑(√43 / 20) * Complex.I) +
          (-1 / 20 + ↑(√43 / 20) * Complex.I) * (-1 / 20 - ↑(√43 / 20) * Complex.I)
        = (-43 / 400 : ℂ) - ((Real.sqrt 43 : ℝ) : ℂ) ^ 2 * Complex.I ^ 2 / 400 := by
          push_cast
          ring
      _ = 0 := by
          rw [hsq, hI]
          norm_num
  have hprod : cexRoots 0 * cexRoots 1 * cexRoots 2 = ((121 / 1000 : ℝ) : ℂ) := by
    simp only [cexRoots]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    calc
      (11 / 10 : ℂ) * (-1 / 20 + ↑(√43 / 20) * Complex.I) * (-1 / 20 - ↑(√43 / 20) * Complex.I)
        = (11 / 4000 : ℂ) - (11 / 4000 : ℂ) * ((Real.sqrt 43 : ℝ) : ℂ) ^ 2 * Complex.I ^ 2 := by
          push_cast
          ring
      _ = ((121 / 1000 : ℝ) : ℂ) := by
          rw [hsq, hI]
          norm_num
  have hexp :
      (X - C (cexRoots 0)) * (X - C (cexRoots 1)) * (X - C (cexRoots 2)) =
        X ^ 3 - C (cexRoots 0 + cexRoots 1 + cexRoots 2) * X ^ 2 +
          C (cexRoots 0 * cexRoots 1 + cexRoots 0 * cexRoots 2 + cexRoots 1 * cexRoots 2) * X -
          C (cexRoots 0 * cexRoots 1 * cexRoots 2) := by
    simp only [map_add, map_mul]
    ring
  rw [hexp, hsum, hpair, hprod]
  simp

private theorem norm_cexRoots_one : ‖cexRoots 1‖ = Real.sqrt (11 / 100) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp only [cexRoots]
  have hre : ((-1 / 20 : ℂ) + (Real.sqrt 43 / 20 : ℝ) * Complex.I).re = -1 / 20 := by
    simp
  have him : ((-1 / 20 : ℂ) + (Real.sqrt 43 / 20 : ℝ) * Complex.I).im = Real.sqrt 43 / 20 := by
    simp
  rw [hre, him]
  congr 1
  have h43 : Real.sqrt 43 * Real.sqrt 43 = 43 := Real.mul_self_sqrt (by norm_num)
  nlinarith

private theorem norm_cexRoots_two : ‖cexRoots 2‖ = Real.sqrt (11 / 100) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp only [cexRoots]
  have hre : ((-1 / 20 : ℂ) - (Real.sqrt 43 / 20 : ℝ) * Complex.I).re = -1 / 20 := by
    simp
  have him : ((-1 / 20 : ℂ) - (Real.sqrt 43 / 20 : ℝ) * Complex.I).im = -(Real.sqrt 43 / 20) := by
    simp
  rw [hre, him]
  congr 1
  have h43 : Real.sqrt 43 * Real.sqrt 43 = 43 := Real.mul_self_sqrt (by norm_num)
  nlinarith

/-- Counterexample for the literal bound of Corollary 1: at `q = 3` and
`d = 121 / 1000`, the polynomial `P = X ^ 3 - X ^ 2 - C (d : ℂ)` factors over the three distinct
roots `z 0 = 11 / 10`, `z 1 = -1/20 + i * √43 / 20`, `z 2 = -1/20 - i * √43 / 20` with
`r₁ = ‖z 1‖ = ‖z 2‖ = √(11 / 100)`, and the paper's literal RHS
`(1 + r₁) ^ (3 - 2) * max ((1 + r₁) / ‖P'(z 1)‖) ((2 + d) / ‖P'(z 0)‖)` is strictly smaller than
`matrixInfNorm (colVandermonde z)⁻¹`. -/
theorem vandermondeCor_literal_counterexample :
    ∃ (z : Fin 3 → ℂ),
      let d : ℝ := 121 / 1000
      let r₁ : ℝ := Real.sqrt (11 / 100)
      let P : ℂ[X] := X ^ 3 - X ^ (3 - 1) - C (d : ℂ)
      Function.Injective z ∧
      P = ∏ i : Fin 3, (X - C (z i)) ∧
      r₁ = ‖z 1‖ ∧ ‖z 2‖ = r₁ ∧
      (1 + r₁) ^ (3 - 2) *
        max ((1 + r₁) / ‖P.derivative.eval (z 1)‖) ((2 + d) / ‖P.derivative.eval (z 0)‖) <
        matrixInfNorm (colVandermonde z)⁻¹ := by
  refine ⟨cexRoots, cexRoots_injective, cexRoots_factorization, norm_cexRoots_one.symm,
    norm_cexRoots_two, ?_⟩
  set d : ℝ := 121 / 1000
  set r₁ : ℝ := Real.sqrt (11 / 100)
  set P : ℂ[X] := X ^ 3 - X ^ (3 - 1) - C (d : ℂ)
  have hP0 : ‖P.derivative.eval (cexRoots 0)‖ = 143 / 100 := by
    have hval : P.derivative.eval (cexRoots 0) = ((143 / 100 : ℝ) : ℂ) := by
      have hderiv := eval_derivative_charPoly (show 2 ≤ 3 by omega) d (cexRoots 0)
      change P.derivative.eval (cexRoots 0) = _ at hderiv
      rw [hderiv]
      simp only [cexRoots]
      norm_num
    rw [hval, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hP1 : ‖P.derivative.eval (cexRoots 1)‖ = Real.sqrt (6149 / 10000) := by
    have hderiv := eval_derivative_charPoly (show 2 ≤ 3 by omega) d (cexRoots 1)
    change P.derivative.eval (cexRoots 1) = _ at hderiv
    have hsq : ((Real.sqrt 43 : ℝ) : ℂ) ^ 2 = (43 : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    have hval : P.derivative.eval (cexRoots 1) =
        (-43 / 200 : ℂ) - (23 * Real.sqrt 43 / 200 : ℝ) * Complex.I := by
      rw [hderiv]
      simp only [cexRoots]
      calc
        (3 : ℂ) * (-1 / 20 + ↑(√43 / 20) * Complex.I) ^ (3 - 1) -
            ((3 : ℂ) - 1) * (-1 / 20 + ↑(√43 / 20) * Complex.I) ^ (3 - 2)
          = (43 / 400 : ℂ) + (3 / 400 : ℂ) * ((Real.sqrt 43 : ℝ) : ℂ) ^ 2 * Complex.I ^ 2 -
              ((23 * Real.sqrt 43 / 200 : ℝ) : ℂ) * Complex.I := by
            push_cast
            ring
        _ = (-43 / 200 : ℂ) - (23 * Real.sqrt 43 / 200 : ℝ) * Complex.I := by
            rw [hsq, hI]
            ring
    rw [hval, Complex.norm_def, Complex.normSq_apply]
    have hre : ((-43 / 200 : ℂ) - (23 * Real.sqrt 43 / 200 : ℝ) * Complex.I).re = -43 / 200 := by
      simp
    have him : ((-43 / 200 : ℂ) - (23 * Real.sqrt 43 / 200 : ℝ) * Complex.I).im =
        -(23 * Real.sqrt 43 / 200) := by
      simp
    rw [hre, him]
    congr 1
    have h43 : Real.sqrt 43 * Real.sqrt 43 = 43 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  have hL1 :
      (∏ i ∈ Finset.univ.erase (1 : Fin 3), (X - C (cexRoots i)) / C (cexRoots 1 - cexRoots i)) =
        C ((P.derivative.eval (cexRoots 1))⁻¹) *
          (X ^ 2 - C (cexRoots 0 + cexRoots 2) * X + C (cexRoots 0 * cexRoots 2)) := by
    have herase : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
    have hden : (cexRoots 1 - cexRoots 0) * (cexRoots 1 - cexRoots 2) =
        P.derivative.eval (cexRoots 1) := by
      rw [eval_derivative_prod_X_sub_C cexRoots cexRoots_factorization 1, herase]
      simp
    rw [herase, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2), Polynomial.div_C,
      Polynomial.div_C]
    calc
      (X - C (cexRoots 0)) * C (cexRoots 1 - cexRoots 0)⁻¹ *
          ((X - C (cexRoots 2)) * C (cexRoots 1 - cexRoots 2)⁻¹)
        = (C (cexRoots 1 - cexRoots 0)⁻¹ * C (cexRoots 1 - cexRoots 2)⁻¹) *
            ((X - C (cexRoots 0)) * (X - C (cexRoots 2))) := by ring
      _ = C ((P.derivative.eval (cexRoots 1))⁻¹) *
            (X ^ 2 - C (cexRoots 0 + cexRoots 2) * X + C (cexRoots 0 * cexRoots 2)) := by
          rw [← map_mul, ← mul_inv, hden]
          congr 1
          simp only [map_add, map_mul]
          ring
  have hrow1_sum :
      ∑ k : Fin 3, ‖(colVandermonde cexRoots)⁻¹ 1 k‖ =
        (11 / 10 * r₁ + 11 / 10 + 1) / ‖P.derivative.eval (cexRoots 1)‖ := by
    have hc0 : (colVandermonde cexRoots)⁻¹ 1 0 =
        (P.derivative.eval (cexRoots 1))⁻¹ * (cexRoots 0 * cexRoots 2) := by
      rw [colVandermonde_inv_apply cexRoots_injective 1 0, hL1]
      simp [Polynomial.coeff_X_pow]
    have hc1 : (colVandermonde cexRoots)⁻¹ 1 1 =
        (P.derivative.eval (cexRoots 1))⁻¹ * (-(cexRoots 0 + cexRoots 2)) := by
      rw [colVandermonde_inv_apply cexRoots_injective 1 1, hL1]
      simp [Polynomial.coeff_X_pow]
    have hc2 : (colVandermonde cexRoots)⁻¹ 1 2 = (P.derivative.eval (cexRoots 1))⁻¹ := by
      rw [colVandermonde_inv_apply cexRoots_injective 1 2, hL1]
      simp [Polynomial.coeff_X_pow]
    have hnorm_sum : ‖cexRoots 0 + cexRoots 2‖ = 11 / 10 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      have hre : (cexRoots 0 + cexRoots 2).re = 21 / 20 := by
        simp [cexRoots]; norm_num
      have him : (cexRoots 0 + cexRoots 2).im = -(Real.sqrt 43 / 20) := by
        simp [cexRoots]
      rw [hre, him]
      have h43 : Real.sqrt 43 * Real.sqrt 43 = 43 := Real.mul_self_sqrt (by norm_num)
      have hsq : (21 / 20 : ℝ) * (21 / 20) + -(Real.sqrt 43 / 20) * -(Real.sqrt 43 / 20) =
          (11 / 10 : ℝ) ^ 2 := by nlinarith
      rw [hsq, Real.sqrt_sq (by norm_num)]
    have hnorm_prod : ‖cexRoots 0 * cexRoots 2‖ = 11 / 10 * r₁ := by
      rw [norm_mul, norm_cexRoots_two]
      have h0 : ‖cexRoots 0‖ = 11 / 10 := by
        simp only [cexRoots]
        rw [show (11 / 10 : ℂ) = ((11 / 10 : ℝ) : ℂ) by norm_num, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by norm_num)]
      rw [h0]
    have hneg : ‖-(cexRoots 0 + cexRoots 2)‖ = ‖cexRoots 0 + cexRoots 2‖ := Complex.norm_neg' _
    have hc1n : ‖(P.derivative.eval (cexRoots 1))⁻¹ * -(cexRoots 0 + cexRoots 2)‖ =
        ‖(P.derivative.eval (cexRoots 1))⁻¹‖ * ‖-(cexRoots 0 + cexRoots 2)‖ :=
      Complex.norm_mul _ _
    rw [Fin.sum_univ_three, hc0, hc1, hc2, Complex.norm_mul, hc1n, hneg, norm_inv,
      hnorm_prod, hnorm_sum]
    ring
  have hrow1_le : ∑ k : Fin 3, ‖(colVandermonde cexRoots)⁻¹ 1 k‖ ≤
      matrixInfNorm (colVandermonde cexRoots)⁻¹ :=
    row_sum_le_matrixInfNorm (colVandermonde cexRoots)⁻¹ 1
  have hr₁_lo : (33 / 100 : ℝ) < r₁ := by
    rw [show (33 / 100 : ℝ) = Real.sqrt ((33 / 100) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hr₁_hi : r₁ < 34 / 100 := by
    rw [show (34 / 100 : ℝ) = Real.sqrt ((34 / 100) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hP1_pos : 0 < ‖P.derivative.eval (cexRoots 1)‖ := by
    rw [hP1]
    exact Real.sqrt_pos.mpr (by norm_num)
  have hP1_hi : ‖P.derivative.eval (cexRoots 1)‖ < 8 / 10 := by
    rw [hP1, show (8 / 10 : ℝ) = Real.sqrt ((8 / 10) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt1 : (1 + r₁) ^ (3 - 2) * ((1 + r₁) / ‖P.derivative.eval (cexRoots 1)‖) <
      (11 / 10 * r₁ + 11 / 10 + 1) / ‖P.derivative.eval (cexRoots 1)‖ := by
    rw [show (3 - 2 : ℕ) = 1 by rfl, pow_one, mul_div_assoc']
    refine div_lt_div_of_pos_right ?_ hP1_pos
    nlinarith
  have hlt2 : (1 + r₁) ^ (3 - 2) * ((2 + d) / ‖P.derivative.eval (cexRoots 0)‖) <
      (11 / 10 * r₁ + 11 / 10 + 1) / ‖P.derivative.eval (cexRoots 1)‖ := by
    rw [show (3 - 2 : ℕ) = 1 by rfl, pow_one, hP0]
    have hlhs_lt : (1 + r₁) * ((2 + d) / (143 / 100)) < 21 / 10 := by
      dsimp only [d]
      nlinarith
    have hrhs_gt : (21 / 10 : ℝ) <
        (11 / 10 * r₁ + 11 / 10 + 1) / ‖P.derivative.eval (cexRoots 1)‖ := by
      rw [lt_div_iff₀ hP1_pos]
      nlinarith
    exact hlhs_lt.trans hrhs_gt
  have hmax_lt :
      (1 + r₁) ^ (3 - 2) *
        max ((1 + r₁) / ‖P.derivative.eval (cexRoots 1)‖)
          ((2 + d) / ‖P.derivative.eval (cexRoots 0)‖) <
        (11 / 10 * r₁ + 11 / 10 + 1) / ‖P.derivative.eval (cexRoots 1)‖ := by
    rw [mul_max_of_nonneg _ _ (by positivity)]
    exact max_lt hlt1 hlt2
  exact hmax_lt.trans_le (hrow1_sum ▸ hrow1_le)

end Papers.arxiv_2512_10085
