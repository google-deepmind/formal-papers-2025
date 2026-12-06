module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miriam Manoel, Leandro Nery, "On affine
   homogeneous polynomial centrosymmetric matrices", arXiv:2503.20141v1,
   https://arxiv.org/abs/2503.20141. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2503_20141.CombinatoricsCentrosymmetry

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Determinant Parity Characterization, Null Space Basis, and Table 1 Examples

This module formalizes Subsections 4.2 and 4.3 of Manoel and Nery (`arXiv:2503.20141v1`),
establishing the exact eigenvalue product formula for `det (dnaMatrix n α β)`, the parity
characterization of singularity under `α ^ 2 - β ^ 2 = 1` with `β ≠ 0`, the explicit
one-dimensional null space generator `dnaNullVec n` for even `n`, the Table 1 numerical
specializations at `θ = Real.log 2`, and the counterexamples at `(α, β) = (1, 0)` showing the
necessity of `β ≠ 0`.

## Main declarations

* `Papers.arxiv_2503_20141.dnaMatrix_det_eq_prod`: exact factorization
  `(dnaMatrix n α β).det = ∏ k : Fin (n + 1), ((α + β) ^ (n - k) * (α - β) ^ k - 1)` over any
  characteristic-zero field `K`.
* `Papers.arxiv_2503_20141.dnaMatrix_det_ne_zero_of_odd`,
  `Papers.arxiv_2503_20141.dnaMatrix_det_eq_zero_of_even`,
  `Papers.arxiv_2503_20141.dnaMatrix_det_ne_zero_of_odd_hyperbolic`,
  `Papers.arxiv_2503_20141.dnaMatrix_det_eq_zero_of_even_hyperbolic`: Proposition 4.2,
  characterizing nonsingularity for odd `n` (`β ≠ 0`) and singularity for even `n` when
  `α ^ 2 - β ^ 2 = 1` (and for real Lorentz rotations `R_θ` with `θ ≠ 0`).
* `Papers.arxiv_2503_20141.dnaNullVec`, `Papers.arxiv_2503_20141.homogPolyOfVec_dnaNullVec`,
  `Papers.arxiv_2503_20141.dnaMatrix_mulVec_dnaNullVec`,
  `Papers.arxiv_2503_20141.ker_dnaMatrix_eq_span_dnaNullVec`,
  `Papers.arxiv_2503_20141.finrank_ker_dnaMatrix_eq_one`: Theorem 4.3, showing that for even `n`
  and `α ^ 2 - β ^ 2 = 1` with `β ≠ 0`, the null space of `dnaMatrix n α β` is one-dimensional and
  spanned by the coefficient vector of `(x ^ 2 - y ^ 2) ^ (n / 2)` (with Lorentz specializations
  `ker_dnaMatrix_eq_span_dnaNullVec_hyperbolic`, `finrank_ker_dnaMatrix_eq_one_hyperbolic`).
* `Papers.arxiv_2503_20141.cosh_log_two`, `Papers.arxiv_2503_20141.sinh_log_two`, and Table 1
  determinant and null-vector evaluations for `n = 1..10` at `θ = Real.log 2`.
* `Papers.arxiv_2503_20141.counterexample_detpar_odd_one_zero`,
  `Papers.arxiv_2503_20141.counterexample_nullspace_even_one_zero`: counterexamples at
  `(α, β) = (1, 0)` demonstrating why `β ≠ 0` is required in Proposition 4.2 and Theorem 4.3.

## Source correspondence

Corresponds to `centrosymetric_matrices.tex` (`arXiv:2503.20141v1`):
* Subsection 4.2, Proposition 4.2:
  `dnaMatrix_det_eq_prod`, `dnaMatrix_det_ne_zero_of_odd`, `dnaMatrix_det_eq_zero_of_even`,
  `dnaMatrix_det_ne_zero_of_odd_hyperbolic`, `dnaMatrix_det_eq_zero_of_even_hyperbolic`.
* Subsection 4.2, Theorem 4.3: `dnaNullVec`,
  `homogPolyOfVec_dnaNullVec`, `dnaMatrix_mulVec_dnaNullVec`, `dnaNullVec_ne_zero`,
  `ker_dnaMatrix_eq_span_dnaNullVec`, `finrank_ker_dnaMatrix_eq_one`,
  `ker_dnaMatrix_eq_span_dnaNullVec_hyperbolic`, `finrank_ker_dnaMatrix_eq_one_hyperbolic`.
* Subsection 4.3, Table 1: `cosh_log_two`,
  `sinh_log_two`, `dnaMatrix_one_det_log_two` through `dnaMatrix_ten_det_log_two`, and
  `dnaNullVec_two` through `dnaNullVec_ten`.
-/

public section

namespace Papers.arxiv_2503_20141

open MvPolynomial
open scoped Matrix

/-! ### 1. Eigenbasis diagonalization and exact determinant formula -/

section DeterminantFormula

private noncomputable def nullBasisPoly {R : Type*} [CommRing R] (n : ℕ) (k : Fin (n + 1)) :
    MvPolynomial (Fin 2) R :=
  (X 0 + X 1) ^ (n - k.1) * (X 0 - X 1) ^ k.1

private lemma nullBasisPoly_isHomogeneous {R : Type*} [CommRing R] (n : ℕ) (k : Fin (n + 1)) :
    (nullBasisPoly (R := R) n k).IsHomogeneous n := by
  have hx0 : (X (0 : Fin 2) : MvPolynomial (Fin 2) R).IsHomogeneous 1 := isHomogeneous_X R 0
  have hx1 : (X (1 : Fin 2) : MvPolynomial (Fin 2) R).IsHomogeneous 1 := isHomogeneous_X R 1
  have h1 := (hx0.add hx1).pow (n - k.1)
  have h2 := (hx0.sub hx1).pow k.1
  have hdeg : 1 * (n - k.1) + 1 * k.1 = n := by omega
  simpa only [nullBasisPoly, hdeg] using h1.mul h2

private lemma homogPolyOfVec_coeff_eq_self {R : Type*} [CommRing R] {n : ℕ}
    {p : MvPolynomial (Fin 2) R} (hp : p.IsHomogeneous n) :
    homogPolyOfVec n (fun i : Fin (n + 1) ↦ p.coeff (bivarDeg (n - i.1) i.1)) = p := by
  ext d
  by_cases hd : d 0 + d 1 = n
  · let i : Fin (n + 1) := ⟨d 1, by omega⟩
    have hb : bivarDeg (n - i.1) i.1 = d := by
      ext v; fin_cases v <;> simp [bivarDeg_def, i]; omega
    rw [← hb, homogPolyOfVec_coeff]
  · have hdeg : d.degree ≠ n := by rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]; exact hd
    rw [(homogPolyOfVec_isHomogeneous n _).coeff_eq_zero hdeg, hp.coeff_eq_zero hdeg]

private noncomputable def nullBasisMat {R : Type*} [CommRing R] (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i k ↦ (nullBasisPoly (R := R) n k).coeff (bivarDeg (n - i.1) i.1)

private lemma homogPolyOfVec_nullBasisMat_col {R : Type*} [CommRing R] (n : ℕ) (k : Fin (n + 1)) :
    homogPolyOfVec n ((nullBasisMat (R := R) n).col k) = nullBasisPoly n k :=
  homogPolyOfVec_coeff_eq_self (nullBasisPoly_isHomogeneous n k)

private noncomputable def hadamardEndo (R : Type*) [CommRing R] :
    MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
  aeval ![X 0 + X 1, X 0 - X 1]

private lemma hadamardEndo_C {R : Type*} [CommRing R] (r : R) : hadamardEndo R (C r) = C r := by
  simp [hadamardEndo]

private lemma linAction2x2_C {R : Type*} [CommRing R] (α β r : R) :
    linAction2x2 α β (C r) = C r := by
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]

private lemma hadamardEndo_monomial {R : Type*} [CommRing R] (n : ℕ) (k : Fin (n + 1)) :
    hadamardEndo R (X 0 ^ (n - k.1) * X 1 ^ k.1) = nullBasisPoly n k := by
  simp [hadamardEndo, nullBasisPoly]

private lemma hadamardEndo_homogPolyOfVec {R : Type*} [CommRing R] (n : ℕ)
    (c : Fin (n + 1) → R) :
    hadamardEndo R (homogPolyOfVec n c) = homogPolyOfVec n (nullBasisMat n *ᵥ c) := by
  rw [homogPolyOfVec_def, map_sum]
  have h1 :
      (∑ j : Fin (n + 1), hadamardEndo R (C (c j) * X 0 ^ (n - j.1) * X 1 ^ j.1)) =
        ∑ j : Fin (n + 1), C (c j) * homogPolyOfVec n ((nullBasisMat n).col j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc (C (c j)), map_mul, hadamardEndo_C, hadamardEndo_monomial,
      homogPolyOfVec_nullBasisMat_col]
  rw [h1]
  simp_rw [homogPolyOfVec_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.col_apply, map_sum, Finset.sum_mul, map_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma hadamardEndo_hadamardEndo_monomial {R : Type*} [CommRing R] (n : ℕ)
    (k : Fin (n + 1)) :
    hadamardEndo R (hadamardEndo R (X 0 ^ (n - k.1) * X 1 ^ k.1)) =
      C ((2 : R) ^ n) * (X 0 ^ (n - k.1) * X 1 ^ k.1) := by
  have hx0 : hadamardEndo R (X 0 + X 1) = C 2 * X 0 := by
    simp only [hadamardEndo, map_add, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, map_ofNat]; ring
  have hx1 : hadamardEndo R (X 0 - X 1) = C 2 * X 1 := by
    simp only [hadamardEndo, map_sub, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, map_ofNat]; ring
  rw [hadamardEndo_monomial, nullBasisPoly, map_mul, map_pow, map_pow, hx0, hx1, mul_pow, mul_pow]
  have hexp : (n - k.1) + k.1 = n := by omega
  calc
    (C 2 ^ (n - k.1) * X (0 : Fin 2) ^ (n - k.1)) * (C 2 ^ k.1 * X 1 ^ k.1)
      = (C 2 ^ (n - k.1) * C 2 ^ k.1) * (X 0 ^ (n - k.1) * X 1 ^ k.1) := by ring
    _ = C ((2 : R) ^ n) * (X 0 ^ (n - k.1) * X 1 ^ k.1) := by rw [← pow_add, hexp, C_pow]

private lemma hadamardEndo_hadamardEndo_homogPolyOfVec {R : Type*} [CommRing R] (n : ℕ)
    (c : Fin (n + 1) → R) :
    hadamardEndo R (hadamardEndo R (homogPolyOfVec n c)) =
      C ((2 : R) ^ n) * homogPolyOfVec n c := by
  rw [homogPolyOfVec_def, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_assoc (C (c k)), map_mul, map_mul, hadamardEndo_C, hadamardEndo_C,
    hadamardEndo_hadamardEndo_monomial]
  ring

private lemma mul_col_eq_mulVec {R : Type*} [CommRing R] {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin p) R) (j : Fin p) :
    (A * B).col j = A *ᵥ B.col j := by
  ext r; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

private lemma nullBasisMat_mul_self {R : Type*} [CommRing R] (n : ℕ) :
    nullBasisMat (R := R) n * nullBasisMat n =
      ((2 : R) ^ n) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) := by
  ext i j
  have hcol :
      homogPolyOfVec n ((nullBasisMat (R := R) n * nullBasisMat n).col j) =
        homogPolyOfVec n ((((2 : R) ^ n) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R)).col j) := by
    rw [mul_col_eq_mulVec, ← hadamardEndo_homogPolyOfVec, homogPolyOfVec_nullBasisMat_col,
      ← hadamardEndo_monomial, hadamardEndo_hadamardEndo_monomial]
    have h2 :
        (((2 : R) ^ n) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R)).col j =
          ((2 : R) ^ n) • Pi.single j 1 := by
      ext r; simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [h2, homogPolyOfVec_smul]
    congr 1
    rw [homogPolyOfVec_def, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  exact congrFun (homogPolyOfVec_injective n hcol) i

private lemma linAction2x2_nullBasisPoly {R : Type*} [CommRing R] (n : ℕ) (α β : R)
    (k : Fin (n + 1)) :
    linAction2x2 α β (nullBasisPoly n k) - nullBasisPoly n k =
      C ((α + β) ^ (n - k.1) * (α - β) ^ k.1 - 1) * nullBasisPoly n k := by
  have hx0 : linAction2x2 α β (X 0 + X 1) = C (α + β) * (X 0 + X 1) := by
    simp only [map_add, linAction2x2_X_zero, linAction2x2_X_one]; ring
  have hx1 : linAction2x2 α β (X 0 - X 1) = C (α - β) * (X 0 - X 1) := by
    simp only [map_sub, linAction2x2_X_zero, linAction2x2_X_one]; ring
  rw [nullBasisPoly, map_mul, map_pow, map_pow, hx0, hx1]
  simp only [mul_pow, ← C_pow]
  rw [map_sub, map_mul, map_one]
  ring

private lemma dnaMatrix_mul_nullBasisMat {R : Type*} [CommRing R] (n : ℕ) (α β : R) :
    dnaMatrix n α β * nullBasisMat n =
      nullBasisMat n *
        Matrix.diagonal (fun k : Fin (n + 1) ↦ (α + β) ^ (n - k.1) * (α - β) ^ k.1 - 1) := by
  ext i k
  let d : Fin (n + 1) → R := fun k ↦ (α + β) ^ (n - k.1) * (α - β) ^ k.1 - 1
  have hcol :
      homogPolyOfVec n ((dnaMatrix n α β * nullBasisMat n).col k) =
        homogPolyOfVec n ((nullBasisMat n * Matrix.diagonal d).col k) := by
    have hR : (nullBasisMat n * Matrix.diagonal d).col k = d k • (nullBasisMat n).col k := by
      ext r; simp [Matrix.mul_apply, Matrix.diagonal_apply, mul_comm]
    rw [mul_col_eq_mulVec, hR, ← linAction2x2_sub_self_homogPolyOfVec, homogPolyOfVec_smul,
      homogPolyOfVec_nullBasisMat_col]
    exact linAction2x2_nullBasisPoly n α β k
  exact congrFun (homogPolyOfVec_injective n hcol) i

/-- Exact determinant formula for the `(n + 1) × (n + 1)` DNA matrix over any field `K` of
characteristic zero (Subsection 4.2, Proposition 4.2 of Manoel–Nery):
`\det A_n(\alpha, \beta) = \prod_{k=0}^{n} ((\alpha + \beta)^{n-k} (\alpha - \beta)^k - 1)`. -/
theorem dnaMatrix_det_eq_prod {K : Type*} [Field K] [CharZero K] (n : ℕ) (α β : K) :
    (dnaMatrix n α β).det =
      ∏ k : Fin (n + 1), ((α + β) ^ (n - k.1) * (α - β) ^ k.1 - 1) := by
  have hmul := congrArg Matrix.det (dnaMatrix_mul_nullBasisMat (R := K) n α β)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
    mul_comm (nullBasisMat (R := K) n).det] at hmul
  have hP2 := congrArg Matrix.det (nullBasisMat_mul_self (R := K) n)
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hP2
  have hP_ne : (nullBasisMat (R := K) n).det ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hP2
    exact pow_ne_zero _ (pow_ne_zero _ two_ne_zero) hP2.symm
  exact mul_right_cancel₀ hP_ne hmul

private lemma hyperbolic_factor_ne_zero {n : ℕ} {α β : ℝ} (h1 : α ^ 2 - β ^ 2 = 1)
    (hβ : β ≠ 0) {k : Fin (n + 1)} (hk : n - k.1 ≠ k.1) :
    (α + β) ^ (n - k.1) * (α - β) ^ k.1 - 1 ≠ 0 := by
  intro heq
  have hprod1 : (α + β) * (α - β) = 1 := by linear_combination h1
  have hu_ne : α + β ≠ 0 := left_ne_zero_of_mul_eq_one hprod1
  have hv_inv : α - β = (α + β)⁻¹ := eq_inv_of_mul_eq_one_right hprod1
  have hu_ne_one : α + β ≠ 1 := by
    intro hu1; have hv1 : α - β = 1 := by rw [hv_inv, hu1, inv_one]
    have : 2 * β = 0 := by linear_combination hu1 - hv1
    exact hβ (by linarith)
  have hu_ne_neg_one : α + β ≠ -1 := by
    intro hu1; have hv1 : α - β = -1 := by rw [hv_inv, hu1, inv_neg, inv_one]
    have : 2 * β = 0 := by linear_combination hu1 - hv1
    exact hβ (by linarith)
  have hpow : (α + β) ^ (n - k.1) = (α + β) ^ k.1 := by
    have h0 : (α + β) ^ (n - k.1) * (α - β) ^ k.1 = 1 := sub_eq_zero.mp heq
    calc
      (α + β) ^ (n - k.1)
        = (α + β) ^ (n - k.1) * ((α - β) * (α + β)) ^ k.1 := by
          rw [mul_comm (α - β), hprod1, one_pow, mul_one]
      _ = ((α + β) ^ (n - k.1) * (α - β) ^ k.1) * (α + β) ^ k.1 := by rw [mul_pow]; ring
      _ = (α + β) ^ k.1 := by rw [h0, one_mul]
  have habs_ne_one : |α + β| ≠ 1 := by
    intro habs; rcases (abs_eq (zero_le_one' ℝ)).mp habs with hpos | hneg
    · exact hu_ne_one hpos
    · exact hu_ne_neg_one hneg
  have habs_pow : |α + β| ^ (n - k.1) = |α + β| ^ k.1 := by rw [← abs_pow, ← abs_pow, hpow]
  rcases lt_or_gt_of_ne habs_ne_one with hlt | hgt
  · exact hk ((pow_right_strictAnti₀ (abs_pos.mpr hu_ne) hlt).injective habs_pow)
  · exact hk ((pow_right_strictMono₀ hgt).injective habs_pow)

/-- Proposition 4.2 (odd case): for odd `n` and `α ^ 2 - β ^ 2 = 1` with
`β ≠ 0`, `dnaMatrix n α β` is nonsingular (`det ≠ 0`). -/
theorem dnaMatrix_det_ne_zero_of_odd {n : ℕ} (hn : Odd n) {α β : ℝ} (h1 : α ^ 2 - β ^ 2 = 1)
    (hβ : β ≠ 0) :
    (dnaMatrix n α β).det ≠ 0 := by
  rw [dnaMatrix_det_eq_prod, Finset.prod_ne_zero_iff]
  intro k _
  refine hyperbolic_factor_ne_zero h1 hβ ?_
  obtain ⟨m, rfl⟩ := hn; omega

/-- Proposition 4.2 (even case): for even `n` and `α ^ 2 - β ^ 2 = 1`,
`dnaMatrix n α β` is singular (`det = 0`). -/
theorem dnaMatrix_det_eq_zero_of_even {n : ℕ} (hn : Even n) {α β : ℝ} (h1 : α ^ 2 - β ^ 2 = 1) :
    (dnaMatrix n α β).det = 0 := by
  rw [dnaMatrix_det_eq_prod]
  obtain ⟨m, rfl⟩ := hn
  let k : Fin (m + m + 1) := ⟨m, by omega⟩
  refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
  have hsub : m + m - k.1 = m := by dsimp [k]; omega
  rw [hsub, show k.1 = m from rfl, ← mul_pow,
    show (α + β) * (α - β) = 1 by linear_combination h1, one_pow, sub_self]

/-- Corollary of Proposition 4.2 for real Lorentz rotations `R_θ` (`θ ≠ 0`): `dnaMatrix n
(Real.cosh θ) (Real.sinh θ)` is nonsingular whenever `n` is odd. -/
theorem dnaMatrix_det_ne_zero_of_odd_hyperbolic {n : ℕ} (hn : Odd n) {θ : ℝ} (hθ : θ ≠ 0) :
    (dnaMatrix n (Real.cosh θ) (Real.sinh θ)).det ≠ 0 :=
  dnaMatrix_det_ne_zero_of_odd hn (Real.cosh_sq_sub_sinh_sq θ) (Real.sinh_eq_zero.not.mpr hθ)

/-- Corollary of Proposition 4.2 for real Lorentz rotations `R_θ`: `dnaMatrix n (Real.cosh θ)
(Real.sinh θ)` is singular whenever `n` is even. -/
theorem dnaMatrix_det_eq_zero_of_even_hyperbolic {n : ℕ} (hn : Even n) (θ : ℝ) :
    (dnaMatrix n (Real.cosh θ) (Real.sinh θ)).det = 0 :=
  dnaMatrix_det_eq_zero_of_even hn (Real.cosh_sq_sub_sinh_sq θ)

end DeterminantFormula

/-! ### 2. Explicit null space generator for even `n` (Theorem 4.3) -/

section NullSpace

/-- The explicit null vector of `dnaMatrix n α β` for even `n` (Theorem 4.3
of Manoel–Nery), whose 0-indexed `j`-th component equals
`(-1) ^ (j / 2) * Nat.choose (n / 2) (j / 2)` for even `j` and `0` for odd `j`. -/
@[nolint defsWithUnderscore]
def dnaNullVec {R : Type*} [Ring R] (n : ℕ) (j : Fin (n + 1)) : R :=
  if Even j.1 then (-1 : R) ^ (j.1 / 2) * ((n / 2).choose (j.1 / 2) : R) else 0

/-- Definitional expansion of `dnaNullVec`. -/
theorem dnaNullVec_def {R : Type*} [Ring R] (n : ℕ) (j : Fin (n + 1)) :
    dnaNullVec (R := R) n j =
      if Even j.1 then (-1 : R) ^ (j.1 / 2) * ((n / 2).choose (j.1 / 2) : R) else 0 := by
  unfold dnaNullVec; rfl

/-- Evaluation of `dnaNullVec n` at an even index `j`. -/
@[simp]
theorem dnaNullVec_apply_even {R : Type*} [Ring R] (n : ℕ) {j : Fin (n + 1)} (hj : Even j.1) :
    dnaNullVec (R := R) n j = (-1 : R) ^ (j.1 / 2) * ((n / 2).choose (j.1 / 2) : R) := by
  simp [dnaNullVec_def, hj]

/-- Evaluation of `dnaNullVec n` at an odd index `j`. -/
@[simp]
theorem dnaNullVec_apply_odd {R : Type*} [Ring R] (n : ℕ) {j : Fin (n + 1)} (hj : Odd j.1) :
    dnaNullVec (R := R) n j = 0 := by
  simp [dnaNullVec_def, Nat.not_even_iff_odd.mpr hj]

/-- For even `n`, the homogeneous polynomial associated to `dnaNullVec n` is
`(X 0 ^ 2 - X 1 ^ 2) ^ (n / 2)`. -/
theorem homogPolyOfVec_dnaNullVec {R : Type*} [CommRing R] {n : ℕ} (hn : Even n) :
    homogPolyOfVec (R := R) n (dnaNullVec n) = (X 0 ^ 2 - X 1 ^ 2) ^ (n / 2) := by
  obtain ⟨m, rfl⟩ := hn
  have hm : (m + m) / 2 = m := by omega
  rw [hm, sub_eq_add_neg, add_pow,
    ← Finset.sum_range_reflect (fun k ↦
      (X (0 : Fin 2) ^ 2) ^ k * (-X 1 ^ 2) ^ (m - k) * (m.choose k : MvPolynomial (Fin 2) R))
      (m + 1),
    homogPolyOfVec_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (m + m + 1) ↦ Even j.1)]
  have hodd :
      ∑ j ∈ Finset.univ.filter (fun j : Fin (m + m + 1) ↦ ¬Even j.1),
        C (dnaNullVec (R := R) (m + m) j) * X (0 : Fin 2) ^ (m + m - j.1) * X 1 ^ j.1 = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [dnaNullVec_apply_odd _ (Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hj).2),
      map_zero, zero_mul, zero_mul]
  rw [hodd, add_zero]
  symm
  refine Finset.sum_nbij
    (fun k : ℕ ↦ if hk : k ≤ m then (⟨2 * k, by omega⟩ : Fin (m + m + 1)) else 0) ?_ ?_ ?_ ?_
  · intro k hk
    have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [hk', ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨k, by omega⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    have hk₁' : k₁ ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁)
    have hk₂' : k₂ ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₂)
    simp only [hk₁', hk₂', ↓reduceDIte] at heq
    have hval : 2 * k₁ = 2 * k₂ := congrArg Fin.val heq; omega
  · intro j hj
    obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hj).2
    have hj_lt := j.2
    have hk_le : k ≤ m := by omega
    refine ⟨k, Finset.mem_range.mpr (by omega), ?_⟩
    simp only [hk_le, ↓reduceDIte]; ext; dsimp only; omega
  · intro k hk
    have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [hk', ↓reduceDIte]
    have hval : (⟨2 * k, by omega⟩ : Fin (m + m + 1)).1 = 2 * k := rfl
    have hev : Even ((⟨2 * k, by omega⟩ : Fin (m + m + 1)).1) := ⟨k, by omega⟩
    rw [dnaNullVec_apply_even _ hev, hm, hval,
      show (2 * k) / 2 = k by omega, show m + 1 - 1 - k = m - k by omega,
      show m - (m - k) = k by omega, show m + m - 2 * k = 2 * (m - k) by omega,
      Nat.choose_symm hk']
    have hneg : (-X (1 : Fin 2) ^ 2) ^ k = C ((-1 : R) ^ k) * X 1 ^ (2 * k) := by
      rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul, ← map_one C, ← map_neg C, ← map_pow C]
    rw [hneg, ← pow_mul, map_mul, map_natCast]; ring

/-- For even `n` and `α ^ 2 - β ^ 2 = 1`, `dnaNullVec n` lies in the null space of
`dnaMatrix n α β`. -/
theorem dnaMatrix_mulVec_dnaNullVec {R : Type*} [CommRing R] {n : ℕ} (hn : Even n)
    {α β : R} (h1 : α ^ 2 - β ^ 2 = 1) :
    dnaMatrix n α β *ᵥ dnaNullVec n = 0 := by
  refine homogPolyOfVec_injective n ?_
  rw [← linAction2x2_sub_self_homogPolyOfVec, homogPolyOfVec_dnaNullVec hn, homogPolyOfVec_zero,
    map_pow, map_sub, map_pow, map_pow, linAction2x2_X_zero, linAction2x2_X_one]
  have hinv :
      (C α * X (0 : Fin 2) + C β * X 1) ^ 2 - (C β * X 0 + C α * X 1) ^ 2 =
        X 0 ^ 2 - X 1 ^ 2 := by
    calc
      (C α * X (0 : Fin 2) + C β * X 1) ^ 2 - (C β * X 0 + C α * X 1) ^ 2
        = C (α ^ 2 - β ^ 2) * (X 0 ^ 2 - X 1 ^ 2) := by simp only [map_sub, map_pow]; ring
      _ = X 0 ^ 2 - X 1 ^ 2 := by rw [h1, map_one, one_mul]
  rw [hinv, sub_self]

/-- Over any nontrivial ring `R`, `dnaNullVec n` is nonzero (its 0-th coordinate is `1`). -/
theorem dnaNullVec_ne_zero {R : Type*} [Ring R] [Nontrivial R] (n : ℕ) :
    (dnaNullVec n : Fin (n + 1) → R) ≠ 0 := by
  intro h0
  have hval := congrFun h0 0
  simp [dnaNullVec_def] at hval

/-- Theorem 4.3: for even `n` and `α ^ 2 - β ^ 2 = 1` with
`β ≠ 0`, the null space of `dnaMatrix n α β` equals `ℝ ∙ dnaNullVec n`. -/
theorem ker_dnaMatrix_eq_span_dnaNullVec {n : ℕ} (hn : Even n) {α β : ℝ}
    (h1 : α ^ 2 - β ^ 2 = 1) (hβ : β ≠ 0) :
    LinearMap.ker (Matrix.mulVecLin (dnaMatrix n α β)) = Submodule.span ℝ {dnaNullVec n} := by
  refine le_antisymm ?_ ?_
  · intro c hc
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hc
    have hinv : linAction2x2 α β (homogPolyOfVec n c) = homogPolyOfVec n c := by
      have hsub := linAction2x2_sub_self_homogPolyOfVec n α β c
      rw [hc, homogPolyOfVec_zero, sub_eq_zero] at hsub
      exact hsub
    let b : Fin (n + 1) → ℝ := nullBasisMat (R := ℝ) n *ᵥ c
    have h2n :
        C ((2 : ℝ) ^ n) * homogPolyOfVec n c =
          ∑ k : Fin (n + 1), C (b k) * nullBasisPoly n k := by
      rw [← hadamardEndo_hadamardEndo_homogPolyOfVec, hadamardEndo_homogPolyOfVec,
        homogPolyOfVec_def, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_assoc (C (b k)), map_mul, hadamardEndo_C, hadamardEndo_monomial]
    have hdiff :
        ∑ k : Fin (n + 1),
          C (b k * ((α + β) ^ (n - k.1) * (α - β) ^ k.1 - 1)) * nullBasisPoly n k = 0 := by
      have hact := congrArg (linAction2x2 α β) h2n
      rw [map_mul, linAction2x2_C, hinv, h2n, map_sum] at hact
      have hsub := sub_eq_zero.mpr hact.symm
      rw [← Finset.sum_sub_distrib] at hsub
      refine Eq.trans ?_ hsub
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul (linAction2x2 α β), linAction2x2_C, ← sub_eq_zero]
      have hlin := sub_eq_iff_eq_add.mp (linAction2x2_nullBasisPoly n α β k)
      rw [hlin]
      simp only [map_mul]
      ring
    have hcoeff_zero :
        ∀ k : Fin (n + 1), b k * ((α + β) ^ (n - k.1) * (α - β) ^ k.1 - 1) = 0 := by
      have hhad := congrArg (hadamardEndo ℝ) hdiff
      rw [map_sum, map_zero] at hhad
      have hvec :
          homogPolyOfVec n
              (fun k : Fin (n + 1) ↦
                (2 : ℝ) ^ n * (b k * ((α + β) ^ (n - k.1) * (α - β) ^ k.1 - 1))) =
            homogPolyOfVec n 0 := by
        rw [homogPolyOfVec_def, homogPolyOfVec_zero, ← hhad]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_mul (hadamardEndo ℝ), hadamardEndo_C, ← hadamardEndo_monomial,
          hadamardEndo_hadamardEndo_monomial, map_mul]
        ring
      intro k
      have hk0 := congrFun (homogPolyOfVec_injective n hvec) k
      exact (mul_eq_zero.mp hk0).resolve_left (pow_ne_zero n two_ne_zero)
    obtain ⟨m, rfl⟩ := hn
    let k0 : Fin (m + m + 1) := ⟨m, by omega⟩
    have hb_other : ∀ k : Fin (m + m + 1), k ≠ k0 → b k = 0 := by
      intro k hk
      have hne : m + m - k.1 ≠ k.1 := by intro heq; apply hk; ext; dsimp [k0]; omega
      exact (mul_eq_zero.mp (hcoeff_zero k)).resolve_right (hyperbolic_factor_ne_zero h1 hβ hne)
    rw [Finset.sum_eq_single k0 (fun k _ hk ↦ by simp [hb_other k hk])
      (fun hk ↦ False.elim (hk (Finset.mem_univ k0)))] at h2n
    have hnull_poly : nullBasisPoly (R := ℝ) (m + m) k0 = (X 0 ^ 2 - X 1 ^ 2) ^ m := by
      have hsub : m + m - k0.1 = m := by dsimp [k0]; omega
      rw [nullBasisPoly, hsub, show k0.1 = m from rfl, ← mul_pow]; congr 1; ring
    let a : ℝ := ((2 : ℝ) ^ (m + m))⁻¹ * b k0
    have hpoly :
        homogPolyOfVec (m + m) c = homogPolyOfVec (m + m) (a • dnaNullVec (m + m)) := by
      rw [homogPolyOfVec_smul, homogPolyOfVec_dnaNullVec ⟨m, rfl⟩, show (m + m) / 2 = m by omega]
      calc
        homogPolyOfVec (m + m) c
          = C (((2 : ℝ) ^ (m + m))⁻¹) * (C ((2 : ℝ) ^ (m + m)) * homogPolyOfVec (m + m) c) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (pow_ne_zero (m + m) two_ne_zero),
              map_one, one_mul]
        _ = C a * (X 0 ^ 2 - X 1 ^ 2) ^ m := by rw [h2n, hnull_poly, ← mul_assoc, ← map_mul]
    rw [Submodule.mem_span_singleton]
    exact ⟨a, (homogPolyOfVec_injective (m + m) hpoly).symm⟩
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact dnaMatrix_mulVec_dnaNullVec hn h1

/-- Corollary of Theorem 4.3: for even `n` and `α ^ 2 - β ^ 2 = 1` with `β ≠ 0`, the null space
of `dnaMatrix n α β` has dimension `1`. -/
theorem finrank_ker_dnaMatrix_eq_one {n : ℕ} (hn : Even n) {α β : ℝ}
    (h1 : α ^ 2 - β ^ 2 = 1) (hβ : β ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (dnaMatrix n α β))) = 1 := by
  rw [ker_dnaMatrix_eq_span_dnaNullVec hn h1 hβ, finrank_span_singleton (dnaNullVec_ne_zero n)]

/-- Corollary of Theorem 4.3 for real Lorentz rotations `R_θ` (`θ ≠ 0`): for even `n`, the null
space of `dnaMatrix n (Real.cosh θ) (Real.sinh θ)` equals `ℝ ∙ dnaNullVec n`. -/
theorem ker_dnaMatrix_eq_span_dnaNullVec_hyperbolic {n : ℕ} (hn : Even n) {θ : ℝ} (hθ : θ ≠ 0) :
    LinearMap.ker (Matrix.mulVecLin (dnaMatrix n (Real.cosh θ) (Real.sinh θ))) =
      Submodule.span ℝ {dnaNullVec n} :=
  ker_dnaMatrix_eq_span_dnaNullVec hn (Real.cosh_sq_sub_sinh_sq θ) (Real.sinh_eq_zero.not.mpr hθ)

/-- Corollary of Theorem 4.3 for real Lorentz rotations `R_θ` (`θ ≠ 0`): for even `n`, the null
space of `dnaMatrix n (Real.cosh θ) (Real.sinh θ)` has dimension `1`. -/
theorem finrank_ker_dnaMatrix_eq_one_hyperbolic {n : ℕ} (hn : Even n) {θ : ℝ} (hθ : θ ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (dnaMatrix n (Real.cosh θ) (Real.sinh θ)))) =
      1 :=
  finrank_ker_dnaMatrix_eq_one hn (Real.cosh_sq_sub_sinh_sq θ) (Real.sinh_eq_zero.not.mpr hθ)

end NullSpace

/-! ### 3. Specialization at `θ = ln 2` and Table 1 values (Subsection 4.3) -/

section TableOneExamples

/-- At rapidity `θ = Real.log 2`, `Real.cosh (Real.log 2) = 5 / 4` (Subsection 4.3). -/
theorem cosh_log_two : Real.cosh (Real.log 2) = 5 / 4 := by
  rw [Real.cosh_eq, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num

/-- At rapidity `θ = Real.log 2`, `Real.sinh (Real.log 2) = 3 / 4` (Subsection 4.3). -/
theorem sinh_log_two : Real.sinh (Real.log 2) = 3 / 4 := by
  rw [Real.sinh_eq, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num

/-- Table 1, row `n = 1`: `\det A_1(\cosh(\ln 2), \sinh(\ln 2)) = -1/2`. -/
theorem dnaMatrix_one_det_log_two :
    (dnaMatrix 1 (Real.cosh (Real.log 2)) (Real.sinh (Real.log 2))).det = -1 / 2 := by
  rw [cosh_log_two, sinh_log_two, dnaMatrix_det_eq_prod, Fin.prod_univ_two]; norm_num

/-- Table 1, row `n = 2`: `\det A_2(\cosh(\ln 2), \sinh(\ln 2)) = 0`. -/
theorem dnaMatrix_two_det_log_two :
    (dnaMatrix 2 (Real.cosh (Real.log 2)) (Real.sinh (Real.log 2))).det = 0 :=
  dnaMatrix_det_eq_zero_of_even_hyperbolic ⟨1, rfl⟩ (Real.log 2)

/-- Table 1, row `n = 3`: `\det A_3(\cosh(\ln 2), \sinh(\ln 2)) = 49/16`. -/
theorem dnaMatrix_three_det_log_two :
    (dnaMatrix 3 (Real.cosh (Real.log 2)) (Real.sinh (Real.log 2))).det = 49 / 16 := by
  rw [cosh_log_two, sinh_log_two, dnaMatrix_det_eq_prod, Fin.prod_univ_four]; norm_num

/-- Table 1, row `n = 4`: `\det A_4(\cosh(\ln 2), \sinh(\ln 2)) = 0`. -/
theorem dnaMatrix_four_det_log_two :
    (dnaMatrix 4 (Real.cosh (Real.log 2)) (Real.sinh (Real.log 2))).det = 0 :=
  dnaMatrix_det_eq_zero_of_even_hyperbolic ⟨2, rfl⟩ (Real.log 2)

/-- Table 1, row `n = 5`: `\det A_5(\cosh(\ln 2), \sinh(\ln 2)) = -47089/512`. -/
theorem dnaMatrix_five_det_log_two :
    (dnaMatrix 5 (Real.cosh (Real.log 2)) (Real.sinh (Real.log 2))).det = -47089 / 512 := by
  rw [cosh_log_two, sinh_log_two, dnaMatrix_det_eq_prod, Fin.prod_univ_six]; norm_num

/-- Table 1, row `n = 6`: `\det A_6(\cosh(\ln 2), \sinh(\ln 2)) = 0`. -/
theorem dnaMatrix_six_det_log_two :
    (dnaMatrix 6 (Real.cosh (Real.log 2)) (Real.sinh (Real.log 2))).det = 0 :=
  dnaMatrix_det_eq_zero_of_even_hyperbolic ⟨3, rfl⟩ (Real.log 2)

/-- Table 1, row `n = 7`: `\det A_7(\cosh(\ln 2), \sinh(\ln 2)) = 759498481/65536`. -/
theorem dnaMatrix_seven_det_log_two :
    (dnaMatrix 7 (Real.cosh (Real.log 2)) (Real.sinh (Real.log 2))).det = 759498481 / 65536 := by
  rw [cosh_log_two, sinh_log_two, dnaMatrix_det_eq_prod, Fin.prod_univ_eight]; norm_num

/-- Table 1, row `n = 8`: `\det A_8(\cosh(\ln 2), \sinh(\ln 2)) = 0`. -/
theorem dnaMatrix_eight_det_log_two :
    (dnaMatrix 8 (Real.cosh (Real.log 2)) (Real.sinh (Real.log 2))).det = 0 :=
  dnaMatrix_det_eq_zero_of_even_hyperbolic ⟨4, rfl⟩ (Real.log 2)

/-- Table 1, row `n = 9`: `\det A_9(\cosh(\ln 2), \sinh(\ln 2)) = -198321002857201/33554432`
(correcting the omitted minus sign in Table 1). -/
theorem dnaMatrix_nine_det_log_two :
    (dnaMatrix 9 (Real.cosh (Real.log 2)) (Real.sinh (Real.log 2))).det =
      -198321002857201 / 33554432 := by
  rw [cosh_log_two, sinh_log_two, dnaMatrix_det_eq_prod, Fin.prod_univ_succ, Fin.prod_univ_succ,
    Fin.prod_univ_eight]
  simp; norm_num

/-- Table 1, row `n = 10`: `\det A_{10}(\cosh(\ln 2), \sinh(\ln 2)) = 0`. -/
theorem dnaMatrix_ten_det_log_two :
    (dnaMatrix 10 (Real.cosh (Real.log 2)) (Real.sinh (Real.log 2))).det = 0 :=
  dnaMatrix_det_eq_zero_of_even_hyperbolic ⟨5, rfl⟩ (Real.log 2)

/-- Table 1, row `n = 2`: null vector generator `(1, 0, -1)` of `A_2`. -/
theorem dnaNullVec_two : (dnaNullVec 2 : Fin 3 → ℝ) = ![1, 0, -1] := by
  ext i; fin_cases i <;> norm_num [dnaNullVec_def, Nat.even_iff]

/-- Table 1, row `n = 4`: null vector generator `(1, 0, -2, 0, 1)` of `A_4`. -/
theorem dnaNullVec_four : (dnaNullVec 4 : Fin 5 → ℝ) = ![1, 0, -2, 0, 1] := by
  ext i; fin_cases i <;> norm_num [dnaNullVec_def, Nat.even_iff]

/-- Table 1, row `n = 6`: null vector generator `(1, 0, -3, 0, 3, 0, -1)` of `A_6`. -/
theorem dnaNullVec_six : (dnaNullVec 6 : Fin 7 → ℝ) = ![1, 0, -3, 0, 3, 0, -1] := by
  ext i; fin_cases i <;> norm_num [dnaNullVec_def, Nat.even_iff]

/-- Table 1, row `n = 8`: complete 9-component null vector generator
`(1, 0, -4, 0, 6, 0, -4, 0, 1)` of `A_8` (correcting the two omitted zeros in Table 1). -/
theorem dnaNullVec_eight :
    (dnaNullVec 8 : Fin 9 → ℝ) = ![1, 0, -4, 0, 6, 0, -4, 0, 1] := by
  ext i; fin_cases i <;> norm_num [dnaNullVec_def, Nat.even_iff]; norm_cast

/-- Table 1, row `n = 10`: complete 11-component null vector generator
`(1, 0, -5, 0, 10, 0, -10, 0, 5, 0, -1)` of `A_{10}` (correcting the two omitted zeros in
Table 1). -/
theorem dnaNullVec_ten :
    (dnaNullVec 10 : Fin 11 → ℝ) = ![1, 0, -5, 0, 10, 0, -10, 0, 5, 0, -1] := by
  ext i; fin_cases i <;> norm_num [dnaNullVec_def, Nat.even_iff] <;> norm_cast

end TableOneExamples

/-! ### 4. Boundary counterexamples at `(α, β) = (1, 0)` -/

section Counterexamples

/-- Boundary counterexample for Proposition 4.2 without `β ≠ 0`: at
`(α, β) = (1, 0)`, `α ^ 2 - β ^ 2 = 1` holds, yet `n = 1` is odd and `(dnaMatrix 1 1 0).det = 0`. -/
theorem counterexample_detpar_odd_one_zero :
    (1 : ℝ) ^ 2 - 0 ^ 2 = 1 ∧ (dnaMatrix 1 (1 : ℝ) 0).det = 0 := by
  refine ⟨by norm_num, ?_⟩
  rw [dnaMatrix_det_eq_prod, Fin.prod_univ_two]; norm_num

/-- Boundary counterexample for Theorem 4.3 without `β ≠ 0`:
at `(α, β) = (1, 0)`, `α ^ 2 - β ^ 2 = 1` holds and `n = 2` is even, yet `dnaMatrix 2 1 0 = 0`, so
its null space is all of `Fin 3 → ℝ` rather than the 1-dimensional span of `dnaNullVec 2`. -/
theorem counterexample_nullspace_even_one_zero :
    (1 : ℝ) ^ 2 - 0 ^ 2 = 1 ∧
      LinearMap.ker (Matrix.mulVecLin (dnaMatrix 2 (1 : ℝ) 0)) ≠
        Submodule.span ℝ {dnaNullVec 2} := by
  refine ⟨by norm_num, ?_⟩
  intro heq
  have hv_zero : dnaMatrix 2 (1 : ℝ) 0 *ᵥ (![0, 1, 0] : Fin 3 → ℝ) = 0 := by
    refine homogPolyOfVec_injective 2 ?_
    rw [← linAction2x2_sub_self_homogPolyOfVec, homogPolyOfVec_zero, sub_eq_zero]
    have hid : linAction2x2 (1 : ℝ) 0 = AlgHom.id ℝ (MvPolynomial (Fin 2) ℝ) := by
      refine MvPolynomial.algHom_ext fun i ↦ ?_
      fin_cases i <;> simp [linAction2x2_X_zero, linAction2x2_X_one]
    rw [hid, AlgHom.id_apply]
  have hv_mem : (![0, 1, 0] : Fin 3 → ℝ) ∈ Submodule.span ℝ {dnaNullVec 2} := by
    rw [← heq, LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hv_zero
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hv_mem
  have h1 := congrFun ha 1
  simp at h1

end Counterexamples

end Papers.arxiv_2503_20141
