module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Dufresne-Piché, Siva Nadarajah,
   "Linearly Stable Generalizations of ESFR Schemes", arXiv:2510.15043,
   https://arxiv.org/abs/2510.15043. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.LegendreProjection
public import Papers.arxiv_2510_15043.ReferenceElement

/-!
# Canonical Legendre Polynomial Basis and Discretization Operators

Formalizes the canonical Legendre basis $\bm{\psi} = \{\psi_0, \dots, \psi_p\}$ and its exact
discretization operators (Sections 2.2–3.2 of Dufresne-Piché and Nadarajah, `arXiv:2510.15043v1`):

* Diagonal elemental mass matrix $\mathbf{M}_{ij} = \delta_{ij} \frac{2}{2i+1}$ and its explicit
  inverse $\mathbf{M}^{-1}_{ij} = \delta_{ij} \frac{2i+1}{2}$.
* Strictly upper-triangular differentiation matrix $\mathbf{D}_{ij} = 2i+1$ for $i < j$ with
  $j - i$ odd, and nilpotency $\mathbf{D}^{p+1} = 0$.
* Boundary evaluation vectors $\mathbf{r}_i = 1$, $\mathbf{l}_i = (-1)^i$, and parity
  reflection matrix $\mathbf{J}_{ij} = \delta_{ij}(-1)^i$ satisfying $\mathbf{J}^2 = \mathbf{I}$
  and $\mathbf{l} = \mathbf{J}\mathbf{r}$.
* Leading Legendre derivative constant $k_p = (2p)! / (2^p p!)$ and exact diagonal identities
  for $(\mathbf{D}^p)^T \mathbf{M} \mathbf{D}^p$ and $(\mathbf{D}^{p-1})^T \mathbf{M}
  \mathbf{D}^{p-1}$.

## Main declarations

* `legendrePolyBasis`, `legendreMassMatrix`, `legendreDiffMatrix`, `legendreRightVec`,
  `legendreLeftVec`, `legendreParityMat`.
* `legendreMassMatrix_eq_diagonal`, `legendreMassMatrix_posDef`, `legendreMassMatrix_inv`,
  `legendreDiffMatrix_pow_succ_eq_zero`.
* `legendreLeadDerivConst`, `iterate_derivative_legendre_self`,
  `iterate_derivative_legendre_pred`, `transpose_diffPow_p_mul_mass_mul_diffPow_p`,
  `transpose_diffPow_pred_mul_mass_mul_diffPow_pred`, `eq_zero_of_symm_skew_mulVec_eq_zero`.

## Source correspondence

* `paper.tex` (`sec:preliminaries`, `sec:gen`, Eqs. (21)–(36)).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators Matrix Nat Polynomial

namespace Papers.arxiv_2510_15043

private lemma continuous_poly_eval (P : ℝ[X]) : Continuous fun ξ => P.eval ξ := by
  rw [show (fun ξ => P.eval ξ) =
      fun ξ => ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * ξ ^ i from
    funext fun ξ => P.eval_eq_sum_range ξ]
  fun_prop

/-! ## Canonical Legendre Polynomial Basis and Operators -/

/-- Exact coefficients of $\frac{d}{d\xi} P_n(\xi)$ in the Legendre basis:
$P_n' = \sum_{i < n,\, n - i \text{ odd}} (2i + 1) P_i$. -/
theorem derivative_legendre_eq_sum (n : ℕ) :
    Polynomial.derivative (Polynomial.legendre n) =
      ∑ i ∈ Finset.range n,
        (if Odd (n - i) then (2 * (i : ℝ) + 1) else 0) • Polynomial.legendre i := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp
    · simp [Polynomial.legendre_one, Polynomial.legendre_zero]
    · have hrec := Polynomial.derivative_legendre_succ_two_sub m
      have hderiv : Polynomial.derivative (Polynomial.legendre (m + 2)) =
          Polynomial.derivative (Polynomial.legendre m) +
            Polynomial.C (2 * (m : ℝ) + 3) * Polynomial.legendre (m + 1) := by
        linear_combination hrec
      rw [hderiv, ih m (by omega), Finset.sum_range_succ, Finset.sum_range_succ]
      have hodd1 : Odd (m + 2 - (m + 1)) := by
        rw [show m + 2 - (m + 1) = 1 by omega]; exact odd_one
      have hnotodd0 : ¬ Odd (m + 2 - m) := by
        rw [show m + 2 - m = 2 by omega]; decide
      simp only [hodd1, hnotodd0, ↓reduceIte, zero_smul, add_zero, Polynomial.smul_eq_C_mul]
      have hcast : (2 * ((m + 1 : ℕ) : ℝ) + 1) = 2 * (m : ℝ) + 3 := by push_cast; ring
      rw [hcast]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have him : i < m := Finset.mem_range.mp hi
      have hpar : Odd (m + 2 - i) ↔ Odd (m - i) := by
        rw [show m + 2 - i = (m - i) + 2 by omega, Nat.odd_add]
        simp
      by_cases ho : Odd (m - i)
      · have ho2 : Odd (m + 2 - i) := hpar.mpr ho
        simp [ho, ho2]
      · have ho2 : ¬ Odd (m + 2 - i) := fun h => ho (hpar.mp h)
        simp [ho, ho2]

/-- Entrywise formula for the Legendre differentiation matrix $\mathbf{D}$:
$\mathbf{D}_{ij} = 2i + 1$ if $i < j$ and $j - i$ is odd, else $0$. -/
@[expose, nolint defsWithUnderscore]
def legendreDiffEntry (i j : ℕ) : ℝ :=
  if i < j ∧ Odd (j - i) then 2 * (i : ℝ) + 1 else 0

/-- Canonical Legendre basis $\{\psi_0, \dots, \psi_p\}$ on $[-1, 1]$. -/
@[expose, nolint defsWithUnderscore]
def legendrePolyBasis (p : ℕ) : PolyBasis p where
  poly i := Polynomial.legendre i.1
  degree_le i := by rw [Polynomial.natDegree_legendre]; exact Nat.le_of_lt_succ i.2
  linearIndependent := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hcoeff := congr_arg
      (fun q : ℝ[X] => ∫ ξ in (-1 : ℝ)..1, q.eval ξ * (Polynomial.legendre i.1).eval ξ) hc
    simp only [Polynomial.eval_zero, zero_mul, intervalIntegral.integral_zero,
      Polynomial.eval_finsetSum, Polynomial.smul_eq_C_mul, Polynomial.eval_mul,
      Polynomial.eval_C, Finset.sum_mul] at hcoeff
    rw [intervalIntegral.integral_finsetSum] at hcoeff
    · have hterm : ∀ k ∈ (Finset.univ : Finset (Fin (p + 1))),
          (∫ ξ in (-1 : ℝ)..1, c k * (Polynomial.legendre k.1).eval ξ *
            (Polynomial.legendre i.1).eval ξ) =
            if k = i then c i * (2 / (2 * (i.1 : ℝ) + 1)) else 0 := by
        intro k _
        have hassoc :
            (fun ξ => c k * (Polynomial.legendre k.1).eval ξ * (Polynomial.legendre i.1).eval ξ) =
              fun ξ => c k * ((Polynomial.legendre k.1).eval ξ *
                (Polynomial.legendre i.1).eval ξ) := by
          ext ξ; ring
        rw [hassoc, intervalIntegral.integral_const_mul, Polynomial.integral_legendre_mul_legendre]
        by_cases hki : k = i
        · subst hki; simp
        · have hne : k.1 ≠ i.1 := fun h => hki (Fin.ext h)
          simp [hki, hne]
      rw [Finset.sum_congr rfl hterm] at hcoeff
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcoeff
      have hpos : (2 / (2 * (i.1 : ℝ) + 1)) ≠ 0 := by positivity
      exact (mul_eq_zero.mp hcoeff).resolve_right hpos
    · intro k _
      exact ((continuous_const.mul (continuous_poly_eval (Polynomial.legendre k.1))).mul
        (continuous_poly_eval (Polynomial.legendre i.1))).intervalIntegrable _ _
  derivMatrix := Matrix.of fun i j => legendreDiffEntry i.1 j.1
  deriv_eq j := by
    rw [derivative_legendre_eq_sum j.1]
    dsimp only [Matrix.of_apply]
    have hsum :
        (∑ i : Fin (p + 1), legendreDiffEntry i.1 j.1 • Polynomial.legendre i.1) =
          ∑ i ∈ Finset.range (p + 1), legendreDiffEntry i j.1 • Polynomial.legendre i := by
      simpa using (Fin.sum_univ_eq_sum_range
        (fun i => legendreDiffEntry i j.1 • Polynomial.legendre i) (p + 1))
    have hlhs :
        (∑ i ∈ Finset.range j.1,
          (if Odd (j.1 - i) then (2 * (i : ℝ) + 1) else 0) • Polynomial.legendre i) =
          ∑ i ∈ Finset.range j.1, legendreDiffEntry i j.1 • Polynomial.legendre i :=
      Finset.sum_congr rfl fun i hi => by simp [legendreDiffEntry, Finset.mem_range.mp hi]
    rw [hlhs, hsum]
    exact Finset.sum_subset (Finset.range_mono j.2.le) fun i _ hi => by
      have hge : j.1 ≤ i := not_lt.mp (by simpa [Finset.mem_range] using hi)
      simp [legendreDiffEntry, hge]

/-- Legendre mass matrix $\mathbf{M} = \mathrm{diag}(2, \frac{2}{3}, \dots, \frac{2}{2p+1})$. -/
@[expose, nolint defsWithUnderscore]
def legendreMassMatrix (p : ℕ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  (legendrePolyBasis p).massMatrix

/-- Legendre differentiation matrix $\mathbf{D}$. -/
@[expose, nolint defsWithUnderscore]
def legendreDiffMatrix (p : ℕ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  (legendrePolyBasis p).derivMatrix

/-- Legendre right boundary vector $\mathbf{r} = (1, 1, \dots, 1)^T$. -/
@[expose, nolint defsWithUnderscore]
def legendreRightVec (p : ℕ) : Fin (p + 1) → ℝ :=
  (legendrePolyBasis p).rightVec

/-- Legendre left boundary vector $\mathbf{l}_i = (-1)^i$. -/
@[expose, nolint defsWithUnderscore]
def legendreLeftVec (p : ℕ) : Fin (p + 1) → ℝ :=
  (legendrePolyBasis p).leftVec

/-- Parity reflection matrix $\mathbf{J}_{ij} = \delta_{ij}(-1)^i$ (Eq. 27, 0-indexed). -/
@[expose, nolint defsWithUnderscore]
def legendreParityMat (p : ℕ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  Matrix.diagonal fun i : Fin (p + 1) => (-1 : ℝ) ^ i.1

theorem legendreMassMatrix_eq_diagonal (p : ℕ) :
    legendreMassMatrix p = Matrix.diagonal fun i : Fin (p + 1) => 2 / (2 * (i.1 : ℝ) + 1) := by
  ext i j
  simp only [legendreMassMatrix, PolyBasis.massMatrix_apply, legendrePolyBasis,
    Polynomial.integral_legendre_mul_legendre, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    simp [hij, hne]

@[simp]
theorem legendreMassMatrix_apply (p : ℕ) (i j : Fin (p + 1)) :
    legendreMassMatrix p i j = if i = j then 2 / (2 * (i.1 : ℝ) + 1) else 0 := by
  rw [legendreMassMatrix_eq_diagonal, Matrix.diagonal_apply]

theorem legendreMassMatrix_posDef (p : ℕ) : (legendreMassMatrix p).PosDef :=
  (legendrePolyBasis p).massMatrix_posDef

theorem legendreMassMatrix_isUnit_det (p : ℕ) : IsUnit (legendreMassMatrix p).det :=
  (legendreMassMatrix_posDef p).det_pos.ne'.isUnit

theorem legendreMassMatrix_inv (p : ℕ) :
    (legendreMassMatrix p)⁻¹ =
      Matrix.diagonal fun i : Fin (p + 1) => (2 * (i.1 : ℝ) + 1) / 2 := by
  have hmul :
      legendreMassMatrix p *
        Matrix.diagonal (fun i : Fin (p + 1) => (2 * (i.1 : ℝ) + 1) / 2) = 1 := by
    rw [legendreMassMatrix_eq_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · have hpos : (2 * (i.1 : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hpos]
    · rfl
  exact Matrix.inv_eq_right_inv hmul

@[simp]
theorem legendreDiffMatrix_apply (p : ℕ) (i j : Fin (p + 1)) :
    legendreDiffMatrix p i j =
      if i.1 < j.1 ∧ Odd (j.1 - i.1) then 2 * (i.1 : ℝ) + 1 else 0 := by
  dsimp only [legendreDiffMatrix, legendrePolyBasis, Matrix.of_apply]
  rfl

@[simp]
theorem legendreRightVec_apply (p : ℕ) (i : Fin (p + 1)) :
    legendreRightVec p i = 1 := by
  rw [legendreRightVec, PolyBasis.rightVec_apply]
  exact Polynomial.legendre_eval_one i.1

@[simp]
theorem legendreLeftVec_apply (p : ℕ) (i : Fin (p + 1)) :
    legendreLeftVec p i = (-1 : ℝ) ^ i.1 := by
  rw [legendreLeftVec, PolyBasis.leftVec_apply]
  exact Polynomial.legendre_eval_neg_one i.1

@[simp]
theorem legendreParityMat_apply (p : ℕ) (i j : Fin (p + 1)) :
    legendreParityMat p i j = if i = j then (-1 : ℝ) ^ i.1 else 0 :=
  Matrix.diagonal_apply _ i j

theorem legendreParityMat_sq (p : ℕ) : legendreParityMat p * legendreParityMat p = 1 := by
  rw [legendreParityMat, Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.one_apply, ← pow_add, ← two_mul, pow_mul]
  norm_num

theorem legendreParityMat_transpose (p : ℕ) : (legendreParityMat p)ᵀ = legendreParityMat p := by
  simp [legendreParityMat]

theorem legendreLeftVec_eq_parity_mulVec_right (p : ℕ) :
    legendreLeftVec p = (legendreParityMat p).mulVec (legendreRightVec p) := by
  ext i
  simp [legendreParityMat, Matrix.mulVec_diagonal]

theorem legendreRightVec_eq_parity_mulVec_left (p : ℕ) :
    legendreRightVec p = (legendreParityMat p).mulVec (legendreLeftVec p) := by
  rw [legendreLeftVec_eq_parity_mulVec_right, Matrix.mulVec_mulVec, legendreParityMat_sq,
    Matrix.one_mulVec]

/-! ## Iterated Derivatives of Legendre Polynomials and
$(\mathbf{D}^m)^T \mathbf{M} \mathbf{D}^m$ -/

/-- Leading derivative constant $k_p := \frac{(2p)!}{2^p p!}$ (Eq. 23). -/
@[expose, nolint defsWithUnderscore]
def legendreLeadDerivConst (p : ℕ) : ℝ :=
  ((2 * p).factorial : ℝ) / ((2 : ℝ) ^ p * (p.factorial : ℝ))

lemma legendreLeadDerivConst_pos (p : ℕ) : 0 < legendreLeadDerivConst p := by
  unfold legendreLeadDerivConst
  positivity

lemma legendreLeadDerivConst_ne_zero (p : ℕ) : legendreLeadDerivConst p ≠ 0 :=
  (legendreLeadDerivConst_pos p).ne'

@[simp]
lemma legendreLeadDerivConst_zero : legendreLeadDerivConst 0 = 1 := by
  simp [legendreLeadDerivConst]

lemma legendreLeadDerivConst_succ (p : ℕ) :
    legendreLeadDerivConst (p + 1) = (2 * (p : ℝ) + 1) * legendreLeadDerivConst p := by
  unfold legendreLeadDerivConst
  have h2p : (2 * (p + 1)).factorial = (2 * p + 2) * ((2 * p + 1) * (2 * p).factorial) := by
    rw [show 2 * (p + 1) = (2 * p + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  rw [h2p, Nat.factorial_succ, pow_succ]
  push_cast
  have hne : (2 : ℝ) ^ p * (p.factorial : ℝ) * (p + 1) ≠ 0 := by positivity
  field_simp [hne]

/-- Expansion of $P_j^{(m)}$ in the Legendre basis via $\mathbf{D}^m$. -/
theorem iterate_derivative_legendre_eq_sum (p m : ℕ) (j : Fin (p + 1)) :
    (Polynomial.derivative^[m]) (Polynomial.legendre j.1) =
      ∑ i : Fin (p + 1), ((legendreDiffMatrix p ^ m) i j) • Polynomial.legendre i.1 := by
  induction m with
  | zero =>
    simp [Matrix.one_apply]
  | succ m ih =>
    rw [Function.iterate_succ_apply' Polynomial.derivative m, ih, map_sum]
    calc ∑ k : Fin (p + 1),
          Polynomial.derivative (((legendreDiffMatrix p ^ m) k j) • Polynomial.legendre k.1)
        = ∑ k : Fin (p + 1), ((legendreDiffMatrix p ^ m) k j) •
            ∑ i : Fin (p + 1), legendreDiffMatrix p i k • Polynomial.legendre i.1 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Polynomial.derivative_smul]
            congr 1
            exact (legendrePolyBasis p).deriv_eq k
      _ = ∑ i : Fin (p + 1),
            (∑ k : Fin (p + 1), legendreDiffMatrix p i k * (legendreDiffMatrix p ^ m) k j) •
              Polynomial.legendre i.1 := by
            simp only [Finset.smul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_smul]
            exact Finset.sum_congr rfl fun k _ => by rw [smul_smul, mul_comm]
      _ = ∑ i : Fin (p + 1), ((legendreDiffMatrix p ^ (m + 1)) i j) • Polynomial.legendre i.1 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [pow_succ', Matrix.mul_apply]

/-- Nilpotency $\mathbf{D}^{p+1} = 0$. -/
theorem legendreDiffMatrix_pow_succ_eq_zero (p : ℕ) :
    legendreDiffMatrix p ^ (p + 1) = 0 := by
  ext i j
  have h0 : (Polynomial.derivative^[p + 1]) (Polynomial.legendre j.1) = 0 := by
    apply Polynomial.iterate_derivative_eq_zero
    rw [Polynomial.natDegree_legendre]
    exact j.2
  rw [iterate_derivative_legendre_eq_sum] at h0
  exact Fintype.linearIndependent_iff.mp (legendrePolyBasis p).linearIndependent _ h0 i

/-- Matrix-integral identity
$\left((\mathbf{D}^m)^T \mathbf{M} \mathbf{D}^m\right)_{ij} =
\int_{-1}^{1} P_i^{(m)}(\xi) P_j^{(m)}(\xi)\,d\xi$. -/
theorem transpose_diffPow_mul_mass_mul_diffPow_apply (p m : ℕ) (i j : Fin (p + 1)) :
    ((legendreDiffMatrix p ^ m)ᵀ * legendreMassMatrix p * legendreDiffMatrix p ^ m) i j =
      ∫ ξ in (-1 : ℝ)..1,
        ((Polynomial.derivative^[m]) (Polynomial.legendre i.1)).eval ξ *
          ((Polynomial.derivative^[m]) (Polynomial.legendre j.1)).eval ξ := by
  rw [iterate_derivative_legendre_eq_sum p m i, iterate_derivative_legendre_eq_sum p m j]
  have hint : ∀ a b : Fin (p + 1),
      IntervalIntegrable
        (fun ξ => ((legendreDiffMatrix p ^ m) a i * (Polynomial.legendre a.1).eval ξ) *
          ((legendreDiffMatrix p ^ m) b j * (Polynomial.legendre b.1).eval ξ))
        MeasureTheory.volume (-1) 1 := fun a b =>
    ((continuous_const.mul (continuous_poly_eval (Polynomial.legendre a.1))).mul
      (continuous_const.mul (continuous_poly_eval (Polynomial.legendre b.1)))).intervalIntegrable
      _ _
  have heq :
      (fun ξ => (∑ a : Fin (p + 1), (legendreDiffMatrix p ^ m) a i *
        (Polynomial.legendre a.1).eval ξ) *
        (∑ b : Fin (p + 1), (legendreDiffMatrix p ^ m) b j *
          (Polynomial.legendre b.1).eval ξ)) =
        fun ξ => ∑ a : Fin (p + 1), ∑ b : Fin (p + 1),
          ((legendreDiffMatrix p ^ m) a i * (Polynomial.legendre a.1).eval ξ) *
            ((legendreDiffMatrix p ^ m) b j * (Polynomial.legendre b.1).eval ξ) := by
    ext ξ
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  simp only [Polynomial.eval_finsetSum, Polynomial.smul_eq_C_mul, Polynomial.eval_mul,
    Polynomial.eval_C]
  rw [heq, intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_finsetSum
      (f := fun b ξ => ((legendreDiffMatrix p ^ m) _ i * (Polynomial.legendre _).eval ξ) *
        ((legendreDiffMatrix p ^ m) b j * (Polynomial.legendre b.1).eval ξ))
      (fun b _ => hint _ b)]
    rw [Finset.sum_comm]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, legendreMassMatrix,
      PolyBasis.massMatrix_apply, legendrePolyBasis, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    have hconst :
        (fun ξ => ((legendreDiffMatrix p ^ m) a i * (Polynomial.legendre a.1).eval ξ) *
          ((legendreDiffMatrix p ^ m) b j * (Polynomial.legendre b.1).eval ξ)) =
          fun ξ => ((legendreDiffMatrix p ^ m) a i * (legendreDiffMatrix p ^ m) b j) *
            ((Polynomial.legendre a.1).eval ξ * (Polynomial.legendre b.1).eval ξ) := by
      ext ξ; ring
    rw [hconst, intervalIntegral.integral_const_mul]; ring
  · intro a _
    exact (continuous_finsetSum Finset.univ fun b _ =>
      (continuous_const.mul (continuous_poly_eval (Polynomial.legendre a.1))).mul
        (continuous_const.mul (continuous_poly_eval (Polynomial.legendre b.1)))).intervalIntegrable
      _ _

private lemma iterate_derivative_add (k : ℕ) (P Q : ℝ[X]) :
    (Polynomial.derivative^[k]) (P + Q) =
      (Polynomial.derivative^[k]) P + (Polynomial.derivative^[k]) Q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply' Polynomial.derivative k, ih, Polynomial.derivative_add,
      ← Function.iterate_succ_apply' Polynomial.derivative k,
      ← Function.iterate_succ_apply' Polynomial.derivative k]

private lemma iterate_derivative_C_mul (k : ℕ) (c : ℝ) (P : ℝ[X]) :
    (Polynomial.derivative^[k]) (Polynomial.C c * P) =
      Polynomial.C c * (Polynomial.derivative^[k]) P := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply' Polynomial.derivative k, ih, Polynomial.derivative_C_mul,
      ← Function.iterate_succ_apply' Polynomial.derivative k]

/-- Top derivative of $P_n$ equals the constant polynomial $k_n$:
$P_n^{(n)} = k_n$. -/
theorem iterate_derivative_legendre_self (n : ℕ) :
    (Polynomial.derivative^[n]) (Polynomial.legendre n) =
      Polynomial.C (legendreLeadDerivConst n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : Polynomial.derivative^[n + 1] (Polynomial.legendre (n + 1)) =
        Polynomial.derivative^[n] (Polynomial.derivative (Polynomial.legendre (n + 1))) :=
      Function.iterate_succ_apply Polynomial.derivative n _
    rw [h1]
    rcases n with _ | m
    · simp [Polynomial.legendre_one, legendreLeadDerivConst_succ]
    · have hrec' := Polynomial.derivative_legendre_succ_two_sub m
      have hsplit : Polynomial.derivative (Polynomial.legendre (m + 2)) =
          Polynomial.derivative (Polynomial.legendre m) +
            Polynomial.C (2 * (m : ℝ) + 3) * Polynomial.legendre (m + 1) := by
        linear_combination hrec'
      rw [hsplit, iterate_derivative_add]
      have hzero :
          (Polynomial.derivative^[m + 1]) (Polynomial.derivative (Polynomial.legendre m)) = 0 := by
        rw [← Function.iterate_succ_apply Polynomial.derivative (m + 1)]
        apply Polynomial.iterate_derivative_eq_zero
        rw [Polynomial.natDegree_legendre]
        omega
      rw [hzero, zero_add, iterate_derivative_C_mul, ih, ← Polynomial.C_mul]
      congr 1
      rw [legendreLeadDerivConst_succ (m + 1)]
      push_cast; ring

/-- $(n-1)$-st derivative of $P_n$ equals $k_n X = k_n P_1$ for $n \ge 1$:
$P_n^{(n-1)} = k_n X$. -/
theorem iterate_derivative_legendre_pred {n : ℕ} (hn : 1 ≤ n) :
    (Polynomial.derivative^[n - 1]) (Polynomial.legendre n) =
      Polynomial.C (legendreLeadDerivConst n) * Polynomial.X := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  dsimp only [Nat.succ_sub_one]
  induction m with
  | zero => simp [Polynomial.legendre_one, legendreLeadDerivConst_succ]
  | succ m ih =>
    have hrec := Polynomial.derivative_legendre_succ_two_sub m
    have hsplit : Polynomial.derivative (Polynomial.legendre (m + 2)) =
        Polynomial.derivative (Polynomial.legendre m) +
          Polynomial.C (2 * (m : ℝ) + 3) * Polynomial.legendre (m + 1) := by
      linear_combination hrec
    have hstep : (Polynomial.derivative^[m + 1]) (Polynomial.legendre (m + 2)) =
        (Polynomial.derivative^[m]) (Polynomial.derivative (Polynomial.legendre (m + 2))) :=
      Function.iterate_succ_apply Polynomial.derivative m _
    rw [hstep, hsplit, iterate_derivative_add]
    have hzero :
        (Polynomial.derivative^[m]) (Polynomial.derivative (Polynomial.legendre m)) = 0 := by
      rw [← Function.iterate_succ_apply Polynomial.derivative m]
      apply Polynomial.iterate_derivative_eq_zero
      rw [Polynomial.natDegree_legendre]; omega
    rw [hzero, zero_add, iterate_derivative_C_mul, ih (by omega), ← mul_assoc, ← Polynomial.C_mul]
    congr 2
    rw [legendreLeadDerivConst_succ (m + 1)]
    push_cast; ring

/-- Exact diagonal form of $(\mathbf{D}^p)^T \mathbf{M} \mathbf{D}^p$ in the Legendre basis:
only entry $(p, p)$ is nonzero and equals $2 k_p^2$ (Eqs. 22–23). -/
theorem transpose_diffPow_p_mul_mass_mul_diffPow_p (p : ℕ) :
    (legendreDiffMatrix p ^ p)ᵀ * legendreMassMatrix p * legendreDiffMatrix p ^ p =
      Matrix.diagonal fun i : Fin (p + 1) =>
        if i.1 = p then 2 * (legendreLeadDerivConst p) ^ 2 else 0 := by
  ext i j
  rw [transpose_diffPow_mul_mass_mul_diffPow_apply, Matrix.diagonal_apply]
  by_cases hi : i.1 = p <;> by_cases hj : j.1 = p
  · have hij : i = j := Fin.ext (hi.trans hj.symm)
    rw [hi, hj, iterate_derivative_legendre_self]
    simp only [hij, ↓reduceIte, Polynomial.eval_C, intervalIntegral.integral_const, smul_eq_mul]
    norm_num; ring
  · have hij : i ≠ j := fun h => hj ((congr_arg Fin.val h).symm.trans hi)
    have h0 : (Polynomial.derivative^[p]) (Polynomial.legendre j.1) = 0 := by
      apply Polynomial.iterate_derivative_eq_zero
      rw [Polynomial.natDegree_legendre]; omega
    rw [h0]
    simp [hij]
  · have hij : i ≠ j := fun h => hi (congr_arg Fin.val h ▸ hj)
    have h0 : (Polynomial.derivative^[p]) (Polynomial.legendre i.1) = 0 := by
      apply Polynomial.iterate_derivative_eq_zero
      rw [Polynomial.natDegree_legendre]; omega
    rw [h0]
    simp [hij]
  · have h0 : (Polynomial.derivative^[p]) (Polynomial.legendre i.1) = 0 := by
      apply Polynomial.iterate_derivative_eq_zero
      rw [Polynomial.natDegree_legendre]; omega
    rw [h0]
    simp [hi]

/-- Exact diagonal form of $(\mathbf{D}^{p-1})^T \mathbf{M} \mathbf{D}^{p-1}$ in the Legendre basis
for $p \ge 1$: diagonal with $(p-1, p-1)$ entry $2 k_{p-1}^2$ and $(p, p)$ entry $\frac{2}{3} k_p^2$
(Eqs. 32–33). -/
theorem transpose_diffPow_pred_mul_mass_mul_diffPow_pred {p : ℕ} (hp : 1 ≤ p) :
    (legendreDiffMatrix p ^ (p - 1))ᵀ * legendreMassMatrix p * legendreDiffMatrix p ^ (p - 1) =
      Matrix.diagonal fun i : Fin (p + 1) =>
        if i.1 = p - 1 then 2 * (legendreLeadDerivConst (p - 1)) ^ 2
        else if i.1 = p then (2 / 3 : ℝ) * (legendreLeadDerivConst p) ^ 2
        else 0 := by
  have hint01 : ∫ ξ in (-1 : ℝ)..1,
      (Polynomial.legendre 0).eval ξ * (Polynomial.legendre 1).eval ξ = 0 := by
    rw [Polynomial.integral_legendre_mul_legendre]; simp
  have hint11 : ∫ ξ in (-1 : ℝ)..1,
      (Polynomial.legendre 1).eval ξ * (Polynomial.legendre 1).eval ξ = 2 / 3 := by
    rw [Polynomial.integral_legendre_mul_legendre]; norm_num
  ext i j
  rw [transpose_diffPow_mul_mass_mul_diffPow_apply, Matrix.diagonal_apply]
  by_cases hi1 : i.1 = p - 1
  · rw [hi1, iterate_derivative_legendre_self]
    by_cases hj1 : j.1 = p - 1
    · have hij : i = j := Fin.ext (hi1.trans hj1.symm)
      rw [hj1, iterate_derivative_legendre_self]
      simp only [hij, ↓reduceIte, Polynomial.eval_C, intervalIntegral.integral_const, smul_eq_mul]
      norm_num; ring
    · by_cases hj2 : j.1 = p
      · have hij : i ≠ j := fun h => by have := congr_arg Fin.val h; omega
        rw [hj2, iterate_derivative_legendre_pred hp]
        have heq :
            (fun ξ => (Polynomial.C (legendreLeadDerivConst (p - 1))).eval ξ *
              (Polynomial.C (legendreLeadDerivConst p) * Polynomial.X).eval ξ) =
              fun ξ => (legendreLeadDerivConst (p - 1) * legendreLeadDerivConst p) *
                ((Polynomial.legendre 0).eval ξ * (Polynomial.legendre 1).eval ξ) := by
          ext ξ; simp [Polynomial.legendre_zero, Polynomial.legendre_one]; ring
        rw [heq, intervalIntegral.integral_const_mul, hint01, mul_zero]
        simp [hij]
      · have hij : i ≠ j := fun h => hj1 (congr_arg Fin.val h ▸ hi1)
        have h0 : (Polynomial.derivative^[p - 1]) (Polynomial.legendre j.1) = 0 := by
          apply Polynomial.iterate_derivative_eq_zero; rw [Polynomial.natDegree_legendre]; omega
        rw [h0]
        simp [hij]
  · by_cases hi2 : i.1 = p
    · rw [hi2, iterate_derivative_legendre_pred hp]
      by_cases hj1 : j.1 = p - 1
      · have hij : i ≠ j := fun h => by have := congr_arg Fin.val h; omega
        rw [hj1, iterate_derivative_legendre_self]
        have heq :
            (fun ξ => (Polynomial.C (legendreLeadDerivConst p) * Polynomial.X).eval ξ *
              (Polynomial.C (legendreLeadDerivConst (p - 1))).eval ξ) =
              fun ξ => (legendreLeadDerivConst p * legendreLeadDerivConst (p - 1)) *
                ((Polynomial.legendre 0).eval ξ * (Polynomial.legendre 1).eval ξ) := by
          ext ξ; simp [Polynomial.legendre_zero, Polynomial.legendre_one]; ring
        rw [heq, intervalIntegral.integral_const_mul, hint01, mul_zero]
        simp [hij]
      · by_cases hj2 : j.1 = p
        · have hij : i = j := Fin.ext (hi2.trans hj2.symm)
          have hne : p ≠ p - 1 := by omega
          rw [hj2, iterate_derivative_legendre_pred hp]
          have heq :
              (fun ξ => (Polynomial.C (legendreLeadDerivConst p) * Polynomial.X).eval ξ *
                (Polynomial.C (legendreLeadDerivConst p) * Polynomial.X).eval ξ) =
                fun ξ => (legendreLeadDerivConst p) ^ 2 *
                  ((Polynomial.legendre 1).eval ξ * (Polynomial.legendre 1).eval ξ) := by
            ext ξ; simp [Polynomial.legendre_one]; ring
          rw [heq, intervalIntegral.integral_const_mul, hint11]
          simp only [hij, ↓reduceIte, hne]
          ring
        · have hij : i ≠ j := fun h => hj2 (congr_arg Fin.val h ▸ hi2)
          have h0 : (Polynomial.derivative^[p - 1]) (Polynomial.legendre j.1) = 0 := by
            apply Polynomial.iterate_derivative_eq_zero; rw [Polynomial.natDegree_legendre]; omega
          rw [h0]
          simp [hij]
    · have h0 : (Polynomial.derivative^[p - 1]) (Polynomial.legendre i.1) = 0 := by
        apply Polynomial.iterate_derivative_eq_zero; rw [Polynomial.natDegree_legendre]; omega
      rw [h0]
      simp [hi1, hi2]

private lemma exists_legendre_coord_of_natDegree_le (p : ℕ) :
    ∀ (n : ℕ) (P : ℝ[X]), P.natDegree ≤ p → P.natDegree ≤ n →
      ∃ u : Fin (p + 1) → ℝ, (∑ i : Fin (p + 1), u i • Polynomial.legendre i.1) = P := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P hPp hPn
    by_cases hP0 : P = 0
    · exact ⟨0, by simp [hP0]⟩
    · let k := P.natDegree
      have hkp : k ≤ p := hPp
      let Lk := Polynomial.legendre k
      have hLk_deg : Lk.natDegree = k := Polynomial.natDegree_legendre k
      have hLk0 : Lk ≠ 0 := by
        intro h0
        have hk0 : k = 0 := by rw [← hLk_deg, h0, Polynomial.natDegree_zero]
        have h1 : Polynomial.legendre 0 = 1 := Polynomial.legendre_zero
        dsimp [Lk] at h0
        rw [hk0, h1] at h0
        exact one_ne_zero h0
      let α : ℝ := P.leadingCoeff / Lk.leadingCoeff
      let R := P - α • Lk
      have hα_mul : α * Lk.leadingCoeff = P.leadingCoeff :=
        div_mul_cancel₀ _ (Polynomial.leadingCoeff_ne_zero.mpr hLk0)
      have hR_sub : ∃ uR : Fin (p + 1) → ℝ,
          (∑ i : Fin (p + 1), uR i • Polynomial.legendre i.1) = R := by
        by_cases hR0 : R = 0
        · exact ⟨0, by simp [hR0]⟩
        · have hα0 : α ≠ 0 := by
            intro ha
            rw [ha, zero_mul] at hα_mul
            exact Polynomial.leadingCoeff_ne_zero.mpr hP0 hα_mul.symm
          have hdeg_eq : P.degree = (α • Lk).degree := by
            rw [Polynomial.degree_eq_natDegree hP0, Polynomial.smul_eq_C_mul,
              Polynomial.degree_C_mul hα0, Polynomial.degree_eq_natDegree hLk0, hLk_deg]
          have hlead_eq : P.leadingCoeff = (α • Lk).leadingCoeff := by
            rw [Polynomial.smul_eq_C_mul, Polynomial.leadingCoeff_mul,
              Polynomial.leadingCoeff_C, hα_mul]
          have hR_lt : R.degree < P.degree := Polynomial.degree_sub_lt_left hdeg_eq hP0 hlead_eq
          have hR_nat : R.natDegree < k :=
            (Polynomial.natDegree_lt_iff_degree_lt hR0).mpr (by
              rwa [← Polynomial.degree_eq_natDegree hP0])
          exact ih R.natDegree (lt_of_lt_of_le hR_nat hPn) R (le_trans hR_nat.le hkp) le_rfl
      obtain ⟨uR, huR⟩ := hR_sub
      let ik : Fin (p + 1) := ⟨k, Nat.lt_succ_of_le hkp⟩
      refine ⟨fun i => uR i + if i = ik then α else 0, ?_⟩
      simp only [add_smul, Finset.sum_add_distrib, huR, ite_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      exact sub_add_cancel P (α • Lk)

/-- Any symmetric matrix $\Delta$ satisfying $\Delta \mathbf{D} + \mathbf{D}^T \Delta^T = 0$
and $\Delta \mathbf{w} = 0$ with $w_p \neq 0$ in the Legendre basis must vanish identically. -/
theorem eq_zero_of_symm_skew_mulVec_eq_zero (p : ℕ)
    {Δ : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ} {w : Fin (p + 1) → ℝ}
    (hSymm : Δ.IsSymm)
    (hSkew : Δ * legendreDiffMatrix p + (legendreDiffMatrix p)ᵀ * Δᵀ = 0)
    (hw : Δ.mulVec w = 0) (hwp : w ⟨p, Nat.lt_succ_self p⟩ ≠ 0) : Δ = 0 := by
  let D := legendreDiffMatrix p
  let Φ : (Fin (p + 1) → ℝ) → ℝ[X] := fun u => ∑ i : Fin (p + 1), u i • Polynomial.legendre i.1
  have hΦ_inj : Function.Injective Φ := fun u v huv => by
    have h0 : Φ (u - v) = 0 := by
      simp only [Φ, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]; exact sub_eq_zero.mpr huv
    have hli := Fintype.linearIndependent_iff.mp (legendrePolyBasis p).linearIndependent (u - v) h0
    ext i; exact sub_eq_zero.mp (hli i)
  have hΦ_deriv : ∀ u, Polynomial.derivative (Φ u) = Φ (D.mulVec u) := fun u => by
    calc Polynomial.derivative (Φ u)
        = ∑ i : Fin (p + 1), u i • Polynomial.derivative (Polynomial.legendre i.1) := by
            dsimp [Φ]; rw [map_sum]
            exact Finset.sum_congr rfl fun i _ => Polynomial.derivative_smul _ _
      _ = ∑ i : Fin (p + 1), u i • ∑ r : Fin (p + 1), (D r i) • Polynomial.legendre r.1 :=
            Finset.sum_congr rfl fun i _ => by
              change u i • Polynomial.derivative ((legendrePolyBasis p).poly i) = _
              rw [(legendrePolyBasis p).deriv_eq i]; rfl
      _ = Φ (D.mulVec u) := by
            dsimp [Φ]; simp only [Finset.smul_sum, Matrix.mulVec, dotProduct, Finset.sum_smul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => by
              rw [smul_smul, mul_comm]
  have hm_ex : ∀ k : ℕ, k ≤ p → ∃ u : Fin (p + 1) → ℝ, Φ u = Polynomial.X ^ k := fun k hk =>
    exists_legendre_coord_of_natDegree_le p k (Polynomial.X ^ k) (by simp [hk]) (by simp)
  choose m hm_spec using fun k : {k : ℕ // k ≤ p} => hm_ex k.1 k.2
  let mv : ℕ → Fin (p + 1) → ℝ := fun k => if h : k ≤ p then m ⟨k, h⟩ else 0
  have hmv : ∀ k ≤ p, Φ (mv k) = Polynomial.X ^ k := fun k hk => by
    change Φ (if h : k ≤ p then m ⟨k, h⟩ else 0) = _; split_ifs; exact hm_spec ⟨k, _⟩
  have hΦ_smul : ∀ (a : ℝ) (u : Fin (p + 1) → ℝ), Φ (a • u) = a • Φ u := fun a u => by
    dsimp [Φ]; rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← mul_smul]
  have hΦ_sum : ∀ f : Fin (p + 1) → Fin (p + 1) → ℝ,
      Φ (∑ i : Fin (p + 1), f i) = ∑ i : Fin (p + 1), Φ (f i) := fun f => by
    dsimp [Φ]; simp only [Finset.sum_apply, Finset.sum_smul]; rw [Finset.sum_comm]
  have hD_mv_zero : D.mulVec (mv 0) = 0 := by
    apply hΦ_inj
    rw [← hΦ_deriv, hmv 0 (Nat.zero_le p), pow_zero, Polynomial.derivative_one]; simp [Φ]
  have hD_mv_succ : ∀ k, k + 1 ≤ p → D.mulVec (mv (k + 1)) = ((k : ℝ) + 1) • mv k := by
    intro k hk; apply hΦ_inj
    rw [← hΦ_deriv, hmv (k + 1) hk, hΦ_smul, hmv k (by omega), Polynomial.derivative_X_pow]
    push_cast; simp [Polynomial.smul_eq_C_mul]
  let B : (Fin (p + 1) → ℝ) → (Fin (p + 1) → ℝ) → ℝ := fun u v => u ⬝ᵥ Δ.mulVec v
  have hB_symm : ∀ u v, B u v = B v u := fun u v => by
    simp only [B, dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← hSymm.apply i j]; ring
  have hB_smul_l : ∀ a u v, B (a • u) v = a * B u v := fun a u v => by simp [B, smul_dotProduct]
  have hB_smul_r : ∀ u a v, B u (a • v) = a * B u v := fun u a v => by
    simp [B, Matrix.mulVec_smul, dotProduct_smul]
  have hB_skew : ∀ u v, B u (D.mulVec v) + B (D.mulVec u) v = 0 := fun u v => by
    have h1 : (D.mulVec u) ⬝ᵥ Δ.mulVec v = u ⬝ᵥ (Dᵀ * Δᵀ).mulVec v := by
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.mul_sum, Finset.sum_mul]
      conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
      conv_lhs => rw [Finset.sum_comm]; arg 2; ext y; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
        Finset.sum_congr rfl fun b _ => ?_
      rw [hSymm.apply b c]; ring
    have h2 : u ⬝ᵥ Δ.mulVec (D.mulVec v) = u ⬝ᵥ (Δ * D).mulVec v := by rw [← Matrix.mulVec_mulVec]
    dsimp [B]
    rw [h2, h1, ← dotProduct_add, ← Matrix.add_mulVec, hSkew, Matrix.zero_mulVec, dotProduct_zero]
  have hB_w : ∀ u, B u w = 0 := fun u => by simp [B, hw]
  have hB_lin_sum : ∀ (u : Fin (p + 1) → ℝ) (f : Fin (p + 1) → ℝ)
      (g : Fin (p + 1) → Fin (p + 1) → ℝ),
      B u (∑ i : Fin (p + 1), f i • g i) = ∑ i : Fin (p + 1), f i * B u (g i) := fun u f g => by
    dsimp [B]; rw [Matrix.mulVec_sum, dotProduct_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  have hB_lt : ∀ b a : ℕ, a + b < p → B (mv a) (mv b) = 0 := by
    intro b; induction b with
    | zero =>
      intro a ha; have hs := hB_skew (mv (a + 1)) (mv 0)
      rw [hD_mv_zero, show B (mv (a + 1)) 0 = 0 by simp [B], zero_add,
        hD_mv_succ a ha, hB_smul_l] at hs
      exact (mul_eq_zero.mp hs).resolve_left (by positivity)
    | succ b ihb =>
      intro a ha; have hs := hB_skew (mv (a + 1)) (mv (b + 1))
      rw [hD_mv_succ a (by omega), hD_mv_succ b (by omega), hB_smul_l, hB_smul_r,
        ihb (a + 1) (by omega), mul_zero, zero_add] at hs
      exact (mul_eq_zero.mp hs).resolve_left (by positivity)
  have h_decomp : ∀ u : Fin (p + 1) → ℝ,
      u = ∑ j : Fin (p + 1), (Φ u).coeff j.1 • mv j.1 := fun u => by
    apply hΦ_inj
    have hdeg : (Φ u).natDegree ≤ p := by
      dsimp [Φ]; refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
      rw [Finset.fold_max_le]
      exact ⟨Nat.zero_le p, fun i _ =>
        le_trans (Polynomial.natDegree_smul_le _ _) (by rw [Polynomial.natDegree_legendre]; omega)⟩
    rw [hΦ_sum]
    have hR : (∑ j : Fin (p + 1), Φ ((Φ u).coeff j.1 • mv j.1)) =
        ∑ j : Fin (p + 1), (Φ u).coeff j.1 • Polynomial.X ^ j.1 :=
      Finset.sum_congr rfl fun j _ => by rw [hΦ_smul, hmv j.1 (Nat.lt_succ_iff.mp j.2)]
    rw [hR, Fin.sum_univ_eq_sum_range (fun j => (Φ u).coeff j • Polynomial.X ^ j) (p + 1)]
    simp only [Polynomial.smul_eq_C_mul, Polynomial.C_mul_X_pow_eq_monomial]
    exact Polynomial.as_sum_range' (Φ u) (p + 1) (Nat.lt_succ_of_le hdeg)
  have hcoeff_p : (Φ w).coeff p ≠ 0 := by
    have hsc : ∀ (f : Fin (p + 1) → ℝ[X]) (n : ℕ),
        (∑ i : Fin (p + 1), f i).coeff n = ∑ i : Fin (p + 1), (f i).coeff n := fun f n => by
      induction (Finset.univ : Finset (Fin (p + 1))) using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
    dsimp [Φ]; rw [hsc, Finset.sum_eq_single ⟨p, Nat.lt_succ_self p⟩]
    · have hLp : Polynomial.legendre p ≠ 0 := by
        intro h0
        rcases Nat.eq_zero_or_pos p with rfl | hp
        · rw [Polynomial.legendre_zero] at h0; exact one_ne_zero h0
        · have := congr_arg Polynomial.natDegree h0
          rw [Polynomial.natDegree_legendre, Polynomial.natDegree_zero] at this; omega
      have hcoeff_L : (Polynomial.legendre p).coeff p ≠ 0 := by
        simpa [Polynomial.leadingCoeff, Polynomial.natDegree_legendre p] using
          Polynomial.leadingCoeff_ne_zero.mpr hLp
      simp [Polynomial.smul_eq_C_mul, mul_ne_zero hwp hcoeff_L]
    · intro i _ hi
      have hilt : i.1 < p := by
        have hne : i.1 ≠ p := fun h => hi (Fin.ext h); have := i.2; omega
      simp [Polynomial.smul_eq_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt
        (by rw [Polynomial.natDegree_legendre]; exact hilt)]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hB_ge : ∀ k : ℕ, k ≤ p →
      ∀ d a b : ℕ, a ≤ p → b ≤ p → a + b = p + k → d = p - a → B (mv a) (mv b) = 0 := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ihk =>
      intro hk
      have hkp : B (mv k) (mv p) = 0 := by
        have hbw := hB_w (mv k)
        conv_lhs at hbw => rw [h_decomp w, hB_lin_sum]
        rw [Finset.sum_eq_single ⟨p, Nat.lt_succ_self p⟩] at hbw
        · exact (mul_eq_zero.mp hbw).resolve_left hcoeff_p
        · intro j _ hj
          have hjlt : j.1 < p := by
            have hne : j.1 ≠ p := fun h => hj (Fin.ext h); have := j.2; omega
          by_cases hsum : k + j.1 < p
          · rw [hB_lt j.1 k hsum, mul_zero]
          · rw [ihk (k + j.1 - p) (by omega) (by omega) (p - k) k j.1 hk hjlt.le
              (by omega) rfl, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      intro d; induction d with
      | zero =>
        intro a b _ _ hab hd
        have : a = p := by omega
        have : b = k := by omega
        subst_vars; rw [hB_symm]; exact hkp
      | succ d ihd =>
        intro a b ha hb hab hd
        have hs := hB_skew (mv (a + 1)) (mv b)
        obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
        rw [hD_mv_succ a (by omega), hD_mv_succ b' hb, hB_smul_l, hB_smul_r,
          ihd (a + 1) b' (by omega) (by omega) (by omega) (by omega), mul_zero, zero_add] at hs
        exact (mul_eq_zero.mp hs).resolve_left (by positivity)
  have hB_all : ∀ a b : ℕ, a ≤ p → b ≤ p → B (mv a) (mv b) = 0 := fun a b ha hb => by
    by_cases hsum : a + b < p
    · exact hB_lt b a hsum
    · exact hB_ge (a + b - p) (by omega) (p - a) a b ha hb (by omega) rfl
  ext i j
  have hBij : B (fun x => if x = i then 1 else 0) (fun x => if x = j then 1 else 0) = 0 := by
    rw [h_decomp (fun x => if x = i then 1 else 0), h_decomp (fun x => if x = j then 1 else 0),
      hB_symm, hB_lin_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [hB_symm, hB_lin_sum]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun b _ => ?_)
    rw [hB_all a.1 b.1 (Nat.lt_succ_iff.mp a.2) (Nat.lt_succ_iff.mp b.2), mul_zero]
  simpa [B, Matrix.mulVec, dotProduct] using hBij

end Papers.arxiv_2510_15043
