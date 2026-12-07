module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yves Le Jan, "Loop clusters on complete
   graphs", arXiv:2504.16976 (v2), https://arxiv.org/abs/2504.16976. Original copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gamma
public import PaperLib.Probability.CentralLimitTheorem.JointCumulant
public import TauCeti.Probability.Distributions.Poisson.Mixed.Basic

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Exponential
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Cdf
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Beta.Cdf
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Rank-One Matrix Algebra and Gamma–Exponential Transforms

Linear-algebraic and probabilistic infrastructure under standard Lean axioms for Markov loop
clusters on complete graphs:

1. **Rank-one all-ones shift matrices** (`onesMatrix`): algebraic product, explicit inverse, and
   exact determinant identities (`det_smul_one_add_smul_onesMatrix`,
   `det_smul_one_add_smul_onesMatrix_zpow`) for matrices of the form `a • 1 + b • J`, governing
   the full and restricted Green matrices on the complete graph `K_n` with constant killing `κ`.
2. **Exponential-Gamma transforms, moments, and cumulants** (`expGammaY`, `expGammaMoment`,
   `expGammaCumulant`): raw moments `m_j^(α) = (1 - j / (n + κ))^(-α)` of
   `Y^(α) = exp(Z^(α) / (n + κ))` under `Z^(α) ~ Gamma(α, 1)`, shift invariance under
   `(n, κ) ↦ (d, n - d + κ)`, the `α = 1` Pareto density `(n + κ) y^(-(n + κ + 1))` on `[1, ∞)`,
   and the partition-lattice moment–cumulant expansion of `c_d^(α)`.
3. **Limiting small-cluster laws** (`isolatedLimitVar`, `isolatedLimitLaw`,
   `smallClusterRateVar`, `smallClusterRateLaw`, `scaledSmallClusterMixingLaw`,
   `smallClusterLimitLaw`): moments, `[0, 1]` support concentration, `α = 1` power densities,
   factorial moments and point masses of the scaled mixed-Poisson limit law for clusters of size
   `d`, moment-tail vanishing for the method of moments, and the explicit discrepancy at
   `(α, d, κ, k) = (1, 2, 2, 0)` when the scaling factor `α / d` is omitted.

## Main declarations

* `Papers.«arxiv-2504.16976».onesMatrix`,
  `Papers.«arxiv-2504.16976».onesMatrix_mul_onesMatrix`,
  `Papers.«arxiv-2504.16976».smul_one_add_smul_onesMatrix_mul_adj`,
  `Papers.«arxiv-2504.16976».inv_smul_one_add_smul_onesMatrix`,
  `Papers.«arxiv-2504.16976».det_smul_one_add_smul_onesMatrix`,
  `Papers.«arxiv-2504.16976».det_smul_one_add_smul_onesMatrix_zpow`.
* `Papers.«arxiv-2504.16976».expGammaY`, `Papers.«arxiv-2504.16976».expGammaMoment`,
  `Papers.«arxiv-2504.16976».expGammaMoment_eq`, `Papers.«arxiv-2504.16976».expGammaMoment_self`,
  `Papers.«arxiv-2504.16976».expGammaMoment_sub_div_self`,
  `Papers.«arxiv-2504.16976».map_expGammaY_gammaMeasure_one`,
  `Papers.«arxiv-2504.16976».expGammaCumulant`,
  `Papers.«arxiv-2504.16976».expGammaCumulant_shift`,
  `Papers.«arxiv-2504.16976».expGammaCumulant_eq_sum_finpartition`,
  `Papers.«arxiv-2504.16976».expGammaCumulant_one`.
* `Papers.«arxiv-2504.16976».isolatedLimitVar`, `Papers.«arxiv-2504.16976».isolatedLimitLaw`,
  `Papers.«arxiv-2504.16976».integral_pow_isolatedLimitLaw`,
  `Papers.«arxiv-2504.16976».isolatedLimitLaw_one_eq_withDensity`,
  `Papers.«arxiv-2504.16976».smallClusterRateVar`, `Papers.«arxiv-2504.16976».smallClusterRateLaw`,
  `Papers.«arxiv-2504.16976».integral_pow_smallClusterRateLaw`,
  `Papers.«arxiv-2504.16976».smallClusterRateLaw_one_eq_withDensity`,
  `Papers.«arxiv-2504.16976».scaledSmallClusterMixingLaw`,
  `Papers.«arxiv-2504.16976».smallClusterLimitLaw`,
  `Papers.«arxiv-2504.16976».integral_descFactorial_smallClusterLimitLaw`,
  `Papers.«arxiv-2504.16976».smallClusterLimitLaw_real_singleton`,
  `Papers.«arxiv-2504.16976».smallClusterLimitLaw_one_real_singleton`,
  `Papers.«arxiv-2504.16976».smallClusterLimitLaw_one_two_two_zero_ne_unscaled`.

## Source correspondence

Corresponds to `completeloops3-1.tex` (`arXiv:2504.16976v2`):
* Section 2, lines 128–177 (`\label{lemdet}`, `\label{anss}`, `\label{anis}`, `\label{fksh}`):
  rank-one Green-matrix algebra and determinants (`a I + b J`), exponential-Gamma moments
  `m_j^(α)`, Pareto density for `α = 1`, shift invariance `(d, n - d + κ)`, and cumulants `c_d^(α)`.
* Section 3, lines 191–240 (`\label{rnafu}`): limiting random variables `R_α` and `H_α`, their
  moments and `α = 1` densities on `[0, 1]`, and the mixed-Poisson limit law for small clusters.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Topology Matrix

namespace Papers.arxiv_2504_16976

/-! ### 1. Rank-One All-Ones Shift Matrices (`a • 1 + b • J`) -/

section OnesMatrix

/-- The square matrix indexed by `ι` whose entries are all equal to `1`. -/
def onesMatrix (ι : Type*) : Matrix ι ι ℝ :=
  Matrix.of fun _ _ ↦ 1

/-- Unfolding equation for `onesMatrix`. -/
theorem onesMatrix_def (ι : Type*) :
    onesMatrix ι = Matrix.of fun _ _ ↦ 1 := by
  rfl

/-- Every entry of `onesMatrix ι` equals `1`. -/
@[simp, grind =]
theorem onesMatrix_apply {ι : Type*} (i j : ι) :
    onesMatrix ι i j = 1 := by
  rfl

/-- `onesMatrix ι` is symmetric. -/
@[simp]
theorem transpose_onesMatrix (ι : Type*) :
    (onesMatrix ι)ᵀ = onesMatrix ι := by
  ext i j
  simp

/-- Restricting `onesMatrix ι` along any index map yields `onesMatrix κ`. -/
@[simp]
theorem submatrix_onesMatrix {ι κ : Type*} (e : κ → ι) :
    (onesMatrix ι).submatrix e e = onesMatrix κ := by
  ext i j
  simp

/-- Squaring `onesMatrix ι` on a `Fintype` scales it by `Fintype.card ι`. -/
@[simp]
theorem onesMatrix_mul_onesMatrix {ι : Type*} [Fintype ι] :
    onesMatrix ι * onesMatrix ι = (Fintype.card ι : ℝ) • onesMatrix ι := by
  ext i j
  simp [Matrix.mul_apply]

/-- Product of two linear combinations of the identity matrix and `onesMatrix ι`. -/
theorem smul_one_add_smul_onesMatrix_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a₁ b₁ a₂ b₂ : ℝ) :
    (a₁ • (1 : Matrix ι ι ℝ) + b₁ • onesMatrix ι) *
        (a₂ • (1 : Matrix ι ι ℝ) + b₂ • onesMatrix ι) =
      (a₁ * a₂) • (1 : Matrix ι ι ℝ) +
        (a₁ * b₂ + b₁ * a₂ + (Fintype.card ι : ℝ) * (b₁ * b₂)) • onesMatrix ι := by
  rw [add_mul, mul_add, mul_add]
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, onesMatrix_mul_onesMatrix, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, onesMatrix_apply, smul_eq_mul]
  ring

/-- Right rank-one resolvent identity: multiplying `a • 1 + b • J` by `(a + |ι| b) • 1 - b • J`
yields `(a (a + |ι| b)) • 1`. -/
theorem smul_one_add_smul_onesMatrix_mul_adj {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ℝ) :
    (a • (1 : Matrix ι ι ℝ) + b • onesMatrix ι) *
        ((a + (Fintype.card ι : ℝ) * b) • (1 : Matrix ι ι ℝ) - b • onesMatrix ι) =
      (a * (a + (Fintype.card ι : ℝ) * b)) • (1 : Matrix ι ι ℝ) := by
  rw [sub_eq_add_neg, ← neg_smul, smul_one_add_smul_onesMatrix_mul]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, onesMatrix_apply, smul_eq_mul]
  ring

/-- Left rank-one resolvent identity: multiplying `(a + |ι| b) • 1 - b • J` by `a • 1 + b • J`
yields `(a (a + |ι| b)) • 1`. -/
theorem adj_mul_smul_one_add_smul_onesMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ℝ) :
    ((a + (Fintype.card ι : ℝ) * b) • (1 : Matrix ι ι ℝ) - b • onesMatrix ι) *
        (a • (1 : Matrix ι ι ℝ) + b • onesMatrix ι) =
      (a * (a + (Fintype.card ι : ℝ) * b)) • (1 : Matrix ι ι ℝ) := by
  rw [sub_eq_add_neg, ← neg_smul, smul_one_add_smul_onesMatrix_mul]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, onesMatrix_apply, smul_eq_mul]
  ring

/-- Explicit nonsingular inverse of `a • 1 + b • onesMatrix ι` whenever `a ≠ 0` and
`a + |ι| b ≠ 0`. -/
theorem inv_smul_one_add_smul_onesMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] {a b : ℝ}
    (ha : a ≠ 0) (hab : a + (Fintype.card ι : ℝ) * b ≠ 0) :
    (a • (1 : Matrix ι ι ℝ) + b • onesMatrix ι)⁻¹ =
      (1 / (a * (a + (Fintype.card ι : ℝ) * b))) •
        ((a + (Fintype.card ι : ℝ) * b) • (1 : Matrix ι ι ℝ) - b • onesMatrix ι) := by
  set A : Matrix ι ι ℝ := a • 1 + b • onesMatrix ι
  set B : Matrix ι ι ℝ :=
    (1 / (a * (a + (Fintype.card ι : ℝ) * b))) •
      ((a + (Fintype.card ι : ℝ) * b) • 1 - b • onesMatrix ι)
  have hne : a * (a + (Fintype.card ι : ℝ) * b) ≠ 0 := mul_ne_zero ha hab
  have hAB : A * B = 1 := by
    dsimp only [A, B]
    rw [mul_smul_comm, smul_one_add_smul_onesMatrix_mul_adj, smul_smul, one_div_mul_cancel hne,
      one_smul]
  have hBA : B * A = 1 := by
    dsimp only [A, B]
    rw [smul_mul_assoc, adj_mul_smul_one_add_smul_onesMatrix, smul_smul, one_div_mul_cancel hne,
      one_smul]
  let _ : Invertible A := ⟨B, hBA, hAB⟩
  rw [← Matrix.invOf_eq_nonsing_inv]
  rfl

/-- Determinant of `a • 1 + b • onesMatrix ι` in `zpow` form for any finite index type `ι`
(including an empty index type) whenever `a ≠ 0`. -/
theorem det_smul_one_add_smul_onesMatrix_zpow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    (a • (1 : Matrix ι ι ℝ) + b • onesMatrix ι).det =
      a ^ ((Fintype.card ι : ℤ) - 1) * (a + (Fintype.card ι : ℝ) * b) := by
  have hdecomp : a • (1 : Matrix ι ι ℝ) + b • onesMatrix ι =
      a • ((1 : Matrix ι ι ℝ) +
        Matrix.replicateCol Unit (fun _ : ι ↦ b / a) *
          Matrix.replicateRow Unit (fun _ : ι ↦ (1 : ℝ))) := by
    ext i j
    simp [Matrix.mul_apply, mul_add, mul_div_cancel₀ _ ha]
  rw [hdecomp, Matrix.det_smul, Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp only [dotProduct, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_mul]
  rw [zpow_sub₀ ha, zpow_natCast, zpow_one, div_eq_mul_inv]
  field_simp [ha]

/-- Determinant of `a • 1 + b • onesMatrix ι` on a nonempty finite index type `ι`:
`det(a I + b J) = a^(|ι| - 1) (a + |ι| b)`. -/
theorem det_smul_one_add_smul_onesMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (a b : ℝ) :
    (a • (1 : Matrix ι ι ℝ) + b • onesMatrix ι).det =
      a ^ (Fintype.card ι - 1) * (a + (Fintype.card ι : ℝ) * b) := by
  have hcard : 1 ≤ Fintype.card ι := Fintype.card_pos
  by_cases ha : a = 0
  · subst ha
    rw [zero_smul, zero_add]
    rcases eq_or_lt_of_le hcard with h1 | hgt
    · have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp h1.symm.le
      let _ : Unique ι := uniqueOfSubsingleton (Classical.arbitrary ι)
      rw [Matrix.det_unique, ← h1]
      simp
    · obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.mp hgt
      have hdet : (b • onesMatrix ι).det = 0 :=
        Matrix.det_zero_of_row_eq hij (by ext k; simp)
      rw [hdet, zero_pow (by omega), zero_mul]
  · rw [det_smul_one_add_smul_onesMatrix_zpow ha b,
      show ((Fintype.card ι : ℤ) - 1) = ((Fintype.card ι - 1 : ℕ) : ℤ) by omega, zpow_natCast]

/-- Determinant of the inverse `(a • 1 + b • onesMatrix ι)⁻¹` on a nonempty finite index type. -/
theorem det_inv_smul_one_add_smul_onesMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (a b : ℝ) :
    (a • (1 : Matrix ι ι ℝ) + b • onesMatrix ι)⁻¹.det =
      (a ^ (Fintype.card ι - 1) * (a + (Fintype.card ι : ℝ) * b))⁻¹ := by
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', det_smul_one_add_smul_onesMatrix]

end OnesMatrix

/-! ### 2. Exponential-Gamma Variable `Y^(α)`, Moments `m_j^(α)`, and Cumulants `c_d^(α)` -/

section ExpGamma

/-- Exponential transform `z ↦ exp(z / (n + κ))` mapping a `Gamma(α, 1)` variable `Z^(α)` to the
auxiliary variable `Y^(α) = exp(Z^(α) / (n + κ))`. -/
noncomputable def expGammaY (n : ℕ) (κ : ℝ) (z : ℝ) : ℝ :=
  Real.exp (z / ((n : ℝ) + κ))

/-- Unfolding equation for `expGammaY`. -/
theorem expGammaY_def (n : ℕ) (κ z : ℝ) :
    expGammaY n κ z = Real.exp (z / ((n : ℝ) + κ)) := by
  rfl

/-- Pointwise evaluation of `expGammaY`. -/
@[simp, grind =]
theorem expGammaY_apply (n : ℕ) (κ z : ℝ) :
    expGammaY n κ z = Real.exp (z / ((n : ℝ) + κ)) := by
  rfl

/-- `expGammaY n κ` is measurable. -/
@[fun_prop]
theorem measurable_expGammaY (n : ℕ) (κ : ℝ) :
    Measurable (expGammaY n κ) := by
  unfold expGammaY
  fun_prop

/-- `expGammaY n κ` is continuous. -/
@[fun_prop]
theorem continuous_expGammaY (n : ℕ) (κ : ℝ) :
    Continuous (expGammaY n κ) := by
  unfold expGammaY
  fun_prop

/-- `expGammaY n κ` is strictly positive everywhere. -/
theorem expGammaY_pos (n : ℕ) (κ z : ℝ) :
    0 < expGammaY n κ z :=
  Real.exp_pos _

/-- Natural powers of `expGammaY n κ z` rewrite as linear-rate exponentials. -/
theorem expGammaY_pow (n : ℕ) (κ z : ℝ) (j : ℕ) :
    (expGammaY n κ z) ^ j = Real.exp (((j : ℝ) / ((n : ℝ) + κ)) * z) := by
  rw [expGammaY_def, ← Real.exp_nat_mul]
  congr 1
  ring

/-- Invariance of `expGammaY` under the complete-graph restriction parameter shift
`(n, κ) ↦ (d, n - d + κ)`. -/
theorem expGammaY_shift (d n : ℕ) (κ : ℝ) :
    expGammaY d ((n : ℝ) - (d : ℝ) + κ) = expGammaY n κ := by
  ext z
  simp only [expGammaY_def]
  congr 2
  ring

/-- Raw `j`-th moment `m_j^(α) = E[(Y^(α))^j]` of `expGammaY n κ` under `gammaMeasure α 1`. -/
noncomputable def expGammaMoment (α : ℝ) (n : ℕ) (κ : ℝ) (j : ℕ) : ℝ :=
  ∫ z, (expGammaY n κ z) ^ j ∂(ProbabilityTheory.gammaMeasure α 1)

/-- Unfolding equation for `expGammaMoment`. -/
theorem expGammaMoment_def (α : ℝ) (n : ℕ) (κ : ℝ) (j : ℕ) :
    expGammaMoment α n κ j = ∫ z, (expGammaY n κ z) ^ j ∂(ProbabilityTheory.gammaMeasure α 1) := by
  rfl

/-- Zeroth moment `m_0^(α) = 1` for `0 < α`. -/
@[simp]
theorem expGammaMoment_zero {α : ℝ} (hα : 0 < α) (n : ℕ) (κ : ℝ) :
    expGammaMoment α n κ 0 = 1 := by
  have _ : IsProbabilityMeasure (gammaMeasure α 1) := isProbabilityMeasure_gammaMeasure hα one_pos
  simp [expGammaMoment_def]

/-- Invariance of `expGammaMoment` under the parameter shift `(n, κ) ↦ (d, n - d + κ)`. -/
theorem expGammaMoment_shift (α : ℝ) (d n : ℕ) (κ : ℝ) :
    expGammaMoment α d ((n : ℝ) - (d : ℝ) + κ) = expGammaMoment α n κ := by
  ext j
  simp only [expGammaMoment_def, expGammaY_shift]

/-- Integrability of `(expGammaY n κ)^j` under `gammaMeasure α 1` for `0 < α` and
`j < n + κ`. -/
theorem integrable_pow_expGammaY {α : ℝ} (hα : 0 < α) {n : ℕ} {κ : ℝ} (hnκ : 0 < (n : ℝ) + κ)
    {j : ℕ} (hj : (j : ℝ) < (n : ℝ) + κ) :
    Integrable (fun z ↦ (expGammaY n κ z) ^ j) (ProbabilityTheory.gammaMeasure α 1) := by
  simp_rw [expGammaY_pow]
  exact TauCeti.Probability.integrable_exp_mul_id_gammaMeasure hα one_pos ((div_lt_one hnκ).mpr hj)

/-- Closed-form moment identity `m_j^(α) = (1 - j / (n + κ))^(-α)` for `0 < α` and `j < n + κ`. -/
theorem expGammaMoment_eq {α : ℝ} (hα : 0 < α) {n : ℕ} {κ : ℝ} (hnκ : 0 < (n : ℝ) + κ)
    {j : ℕ} (hj : (j : ℝ) < (n : ℝ) + κ) :
    expGammaMoment α n κ j = (1 - (j : ℝ) / ((n : ℝ) + κ)) ^ (-α) := by
  have ht : (j : ℝ) / ((n : ℝ) + κ) < 1 := (div_lt_one hnκ).mpr hj
  have hmgf := TauCeti.Probability.mgf_id_gammaMeasure hα one_pos ht
  rw [ProbabilityTheory.mgf] at hmgf
  simpa only [expGammaMoment_def, expGammaY_pow, id_eq, div_one] using hmgf

/-- Strict positivity of `expGammaMoment α n κ j` on its integrability domain `j < n + κ`. -/
theorem expGammaMoment_pos {α : ℝ} (hα : 0 < α) {n : ℕ} {κ : ℝ} (hnκ : 0 < (n : ℝ) + κ)
    {j : ℕ} (hj : (j : ℝ) < (n : ℝ) + κ) :
    0 < expGammaMoment α n κ j := by
  rw [expGammaMoment_eq hα hnκ hj]
  exact Real.rpow_pos_of_pos (sub_pos.mpr ((div_lt_one hnκ).mpr hj)) (-α)

/-- Evaluation of the top moment `m_n^(α) = (κ / (n + κ))^(-α)` for `0 < α` and `0 < κ`. -/
theorem expGammaMoment_self {α : ℝ} (hα : 0 < α) {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    expGammaMoment α n κ n = (κ / ((n : ℝ) + κ)) ^ (-α) := by
  have hnκ : 0 < (n : ℝ) + κ := add_pos_of_nonneg_of_pos (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hκ
  rw [expGammaMoment_eq hα hnκ (by linarith)]
  congr 1
  field_simp
  ring

/-- Evaluation of the complementary moment `m_{n - m}^(α) = ((m + κ) / (n + κ))^(-α)` for `m ≤ n`.
-/
theorem expGammaMoment_sub_eq {α : ℝ} (hα : 0 < α) {κ : ℝ} (hκ : 0 < κ) {n m : ℕ} (hm : m ≤ n) :
    expGammaMoment α n κ (n - m) = (((m : ℝ) + κ) / ((n : ℝ) + κ)) ^ (-α) := by
  have hnκ : 0 < (n : ℝ) + κ := add_pos_of_nonneg_of_pos (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hκ
  have hj : ((n - m : ℕ) : ℝ) < (n : ℝ) + κ := by
    rw [Nat.cast_sub hm]
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  rw [expGammaMoment_eq hα hnκ hj, Nat.cast_sub hm]
  congr 1
  field_simp
  ring

/-- Exact moment-ratio identity `m_{n - m}^(α) / m_n^(α) = (κ / (m + κ))^α` for `m ≤ n`. -/
theorem expGammaMoment_sub_div_self {α : ℝ} (hα : 0 < α) {κ : ℝ} (hκ : 0 < κ) {n m : ℕ}
    (hm : m ≤ n) :
    expGammaMoment α n κ (n - m) / expGammaMoment α n κ n = (κ / ((m : ℝ) + κ)) ^ α := by
  have hnκ : 0 < (n : ℝ) + κ := add_pos_of_nonneg_of_pos (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hκ
  have hmκ : 0 < (m : ℝ) + κ := add_pos_of_nonneg_of_pos (Nat.cast_nonneg m : (0 : ℝ) ≤ m) hκ
  have h1 : 0 < ((m : ℝ) + κ) / ((n : ℝ) + κ) := div_pos hmκ hnκ
  have h2 : 0 < κ / ((n : ℝ) + κ) := div_pos hκ hnκ
  rw [expGammaMoment_sub_eq hα hκ hm, expGammaMoment_self hα hκ n, Real.rpow_neg h1.le,
    Real.rpow_neg h2.le, inv_div_inv, ← Real.div_rpow h2.le h1.le]
  congr 1
  field_simp

/-- For fixed `α > 0`, `κ : ℝ`, and `j : ℕ`, `expGammaMoment α n κ j → 1` as `n → ∞`. -/
theorem tendsto_expGammaMoment_atTop {α : ℝ} (hα : 0 < α) (κ : ℝ) (j : ℕ) :
    Tendsto (fun n : ℕ ↦ expGammaMoment α n κ j) atTop (𝓝 1) := by
  have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (j : ℝ) / ((n : ℝ) + κ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := κ))))
  have hrpow : Tendsto ((fun x : ℝ ↦ x ^ (-α)) ∘ fun n : ℕ ↦ 1 - (j : ℝ) / ((n : ℝ) + κ))
      atTop (𝓝 (1 ^ (-α))) :=
    (Real.continuousAt_rpow_const 1 (-α) (Or.inl one_ne_zero)).tendsto.comp hdiv
  rw [Real.one_rpow] at hrpow
  refine hrpow.congr' ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (max (j : ℝ) ((j : ℝ) - κ))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hlt : max (j : ℝ) ((j : ℝ) - κ) < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr hn)
  have hj : (j : ℝ) < (n : ℝ) + κ := by linarith [le_max_right (j : ℝ) ((j : ℝ) - κ)]
  have hnκ : 0 < (n : ℝ) + κ := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  exact (expGammaMoment_eq hα hnκ hj).symm

/-- For `α = 1` and `0 < n + κ`, the law of `Y^(1) = exp(Z^(1) / (n + κ))` under `gammaMeasure 1 1`
has Pareto density `(n + κ) y^(-(n + κ + 1))` on `[1, ∞)`. -/
theorem map_expGammaY_gammaMeasure_one {n : ℕ} {κ : ℝ} (hnκ : 0 < (n : ℝ) + κ) :
    (ProbabilityTheory.gammaMeasure 1 1).map (expGammaY n κ) =
      MeasureTheory.volume.withDensity (fun y ↦
        ENNReal.ofReal (if 1 ≤ y then ((n : ℝ) + κ) * y ^ (-((n : ℝ) + κ + 1)) else 0)) := by
  set r : ℝ := (n : ℝ) + κ
  have hpareto : ProbabilityTheory.paretoMeasure 1 r =
      MeasureTheory.volume.withDensity (fun y ↦
        ENNReal.ofReal (if 1 ≤ y then r * y ^ (-(r + 1)) else 0)) := by
    rw [TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal]
    congr 1
    ext y
    simp [ProbabilityTheory.paretoPDFReal]
  rw [← hpareto]
  have _ : IsProbabilityMeasure (gammaMeasure 1 1) :=
    isProbabilityMeasure_gammaMeasure one_pos one_pos
  have _ : IsProbabilityMeasure ((gammaMeasure 1 1).map (expGammaY n κ)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_expGammaY n κ).aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (paretoMeasure 1 r) :=
    isProbabilityMeasure_paretoMeasure one_pos hnκ
  refine Measure.eq_of_cdf _ _ ?_
  ext x
  rw [Measure.cdf_map _ _ (measurable_expGammaY n κ).aemeasurable,
    TauCeti.Probability.cdf_paretoMeasure_eq one_pos hnκ]
  by_cases hx : x < 1
  · rw [ite_eq_left hx, measureReal_eq_zero_iff]
    refine measure_mono_null (fun z hz ↦ ?_)
      (ae_iff.mp (TauCeti.Probability.ae_pos_gammaMeasure 1 1))
    simp only [mem_preimage, mem_Iic, expGammaY_def, not_lt] at hz ⊢
    by_contra hzpos
    have hgt : 1 < Real.exp (z / r) := Real.one_lt_exp_iff.mpr (div_pos (lt_of_not_ge hzpos) hnκ)
    linarith
  · rw [ite_eq_right hx]
    have hx1 : 1 ≤ x := not_lt.mp hx
    have hx0 : 0 < x := zero_lt_one.trans_le hx1
    have hpre : expGammaY n κ ⁻¹' Iic x = Iic (r * Real.log x) := by
      ext z
      simp only [mem_preimage, mem_Iic, expGammaY_def]
      rw [← Real.log_le_log_iff (Real.exp_pos _) hx0, Real.log_exp, div_le_iff₀ hnκ, mul_comm]
    have hnn : 0 ≤ r * Real.log x := mul_nonneg hnκ.le (Real.log_nonneg hx1)
    have hexp : (gammaMeasure 1 1).real (Iic (r * Real.log x)) =
        1 - Real.exp (-(r * Real.log x)) := by
      have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
        ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
      have hcdf := ProbabilityTheory.cdf_expMeasure_eq (r := 1) one_pos (r * Real.log x)
      rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.expMeasure, ite_eq_left hnn,
        one_mul] at hcdf
      exact hcdf
    rw [hpre, hexp]
    congr 1
    rw [one_div, Real.rpow_def_of_pos (inv_pos.mpr hx0), Real.log_inv]
    ring_nf

/-- Order-`d` cumulant `c_d^(α)` of `Y^(α) = expGammaY n κ` under `gammaMeasure α 1`. -/
noncomputable def expGammaCumulant (α : ℝ) (n : ℕ) (κ : ℝ) (d : ℕ) : ℝ :=
  ProbabilityTheory.diagCumulant d (expGammaY n κ) (ProbabilityTheory.gammaMeasure α 1)

/-- Unfolding equation for `expGammaCumulant`. -/
theorem expGammaCumulant_def (α : ℝ) (n : ℕ) (κ : ℝ) (d : ℕ) :
    expGammaCumulant α n κ d =
      ProbabilityTheory.diagCumulant d (expGammaY n κ) (ProbabilityTheory.gammaMeasure α 1) := by
  rfl

/-- Invariance of `expGammaCumulant` under the parameter shift `(n, κ) ↦ (d, n - d + κ)`. -/
theorem expGammaCumulant_shift (α : ℝ) (d n : ℕ) (κ : ℝ) :
    expGammaCumulant α d ((n : ℝ) - (d : ℝ) + κ) = expGammaCumulant α n κ := by
  ext k
  simp only [expGammaCumulant_def, expGammaY_shift]

/-- Partition-lattice expansion of `expGammaCumulant α n κ d` over `Finpartition S` for any finite
set `S` of cardinality `d`. -/
theorem expGammaCumulant_eq_sum_finpartition {ι : Type*} [DecidableEq ι] (α : ℝ) (n : ℕ) (κ : ℝ)
    (S : Finset ι) {d : ℕ} (hd : S.card = d) :
    expGammaCumulant α n κ d =
      ∑ P : Finpartition S,
        (-1 : ℝ) ^ (P.parts.card - 1) * ((P.parts.card - 1).factorial : ℝ) *
          ∏ B ∈ P.parts, expGammaMoment α n κ B.card := by
  subst hd
  rw [expGammaCumulant_def,
    ← ProbabilityTheory.jointCumulant_const_eq_diagCumulant S (expGammaY n κ)
      (ProbabilityTheory.gammaMeasure α 1),
    ProbabilityTheory.jointCumulant_eq_sum_finpartition]
  refine Finset.sum_congr rfl fun P _ ↦ congrArg _ (Finset.prod_congr rfl fun B _ ↦ ?_)
  simp [expGammaMoment_def]

/-- Partition-lattice expansion of `expGammaCumulant α n κ d` indexed by `Fin d`. -/
theorem expGammaCumulant_eq_sum_finpartition_fin (α : ℝ) (n : ℕ) (κ : ℝ) (d : ℕ) :
    expGammaCumulant α n κ d =
      ∑ P : Finpartition (Finset.univ : Finset (Fin d)),
        (-1 : ℝ) ^ (P.parts.card - 1) * ((P.parts.card - 1).factorial : ℝ) *
          ∏ B ∈ P.parts, expGammaMoment α n κ B.card :=
  expGammaCumulant_eq_sum_finpartition α n κ Finset.univ (Finset.card_fin d)

/-- Moment–cumulant expansion of `expGammaMoment α n κ d` for `1 ≤ d`. -/
theorem expGammaMoment_eq_sum_finpartition_expGammaCumulant {d : ℕ} (hd : 1 ≤ d) (α : ℝ) (n : ℕ)
    (κ : ℝ) :
    expGammaMoment α n κ d =
      ∑ P : Finpartition (Finset.univ : Finset (Fin d)),
        ∏ B ∈ P.parts, expGammaCumulant α n κ B.card := by
  simpa only [expGammaMoment_def, expGammaCumulant_def] using
    ProbabilityTheory.integral_pow_eq_sum_finpartition_diagCumulant hd (expGammaY n κ)
      (ProbabilityTheory.gammaMeasure α 1)

/-- The first cumulant `c_1^(α)` equals the first raw moment `m_1^(α)`. -/
@[simp]
theorem expGammaCumulant_one (α : ℝ) (n : ℕ) (κ : ℝ) :
    expGammaCumulant α n κ 1 = expGammaMoment α n κ 1 := by
  simp [expGammaCumulant_def, expGammaMoment_def]

/-- Closed-form evaluation of `c_1^(α) = (1 - 1 / (n + κ))^(-α)` for `0 < α` and `1 < n + κ`. -/
theorem expGammaCumulant_one_eq {α : ℝ} (hα : 0 < α) {n : ℕ} {κ : ℝ} (hnκ : 1 < (n : ℝ) + κ) :
    expGammaCumulant α n κ 1 = (1 - 1 / ((n : ℝ) + κ)) ^ (-α) := by
  rw [expGammaCumulant_one, expGammaMoment_eq hα (by linarith) (by norm_num; linarith)]
  norm_num

/-- Closed-form evaluation of `c_1^(α)` when `0 < α`, `0 < κ`, and `1 ≤ n`. -/
theorem expGammaCumulant_one_of_pos {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) {κ : ℝ}
    (hκ : 0 < κ) :
    expGammaCumulant α n κ 1 = (1 - 1 / ((n : ℝ) + κ)) ^ (-α) :=
  expGammaCumulant_one_eq hα (by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith)

/-- The second cumulant `c_2^(α)` equals `m_2^(α) - (m_1^(α))^2`. -/
theorem expGammaCumulant_two (α : ℝ) (n : ℕ) (κ : ℝ) :
    expGammaCumulant α n κ 2 = expGammaMoment α n κ 2 - (expGammaMoment α n κ 1) ^ 2 := by
  simp [expGammaCumulant_def, ProbabilityTheory.diagCumulant_two, expGammaMoment_def]

end ExpGamma

/-! ### 3. Limiting Random Variables `R_α` and `H_α` and Mixed-Poisson Small-Cluster Law -/

section SmallClusterLimits

/-- Transform `z ↦ exp(-z / κ)` defining the limiting isolated-vertex proportion variable `R_α`
under `Z_α ~ Gamma(α, 1)`. -/
noncomputable def isolatedLimitVar (κ : ℝ) (z : ℝ) : ℝ :=
  Real.exp (-z / κ)

/-- Unfolding equation for `isolatedLimitVar`. -/
theorem isolatedLimitVar_def (κ z : ℝ) :
    isolatedLimitVar κ z = Real.exp (-z / κ) := by
  rfl

/-- Pointwise evaluation of `isolatedLimitVar`. -/
@[simp, grind =]
theorem isolatedLimitVar_apply (κ z : ℝ) :
    isolatedLimitVar κ z = Real.exp (-z / κ) := by
  rfl

/-- `isolatedLimitVar κ` is measurable. -/
@[fun_prop]
theorem measurable_isolatedLimitVar (κ : ℝ) :
    Measurable (isolatedLimitVar κ) := by
  unfold isolatedLimitVar
  fun_prop

/-- `isolatedLimitVar κ` is continuous. -/
@[fun_prop]
theorem continuous_isolatedLimitVar (κ : ℝ) :
    Continuous (isolatedLimitVar κ) := by
  unfold isolatedLimitVar
  fun_prop

/-- `isolatedLimitVar κ` is strictly positive everywhere. -/
theorem isolatedLimitVar_pos (κ z : ℝ) :
    0 < isolatedLimitVar κ z :=
  Real.exp_pos _

/-- For `0 < κ` and `0 ≤ z`, `isolatedLimitVar κ z ≤ 1`. -/
theorem isolatedLimitVar_le_one {κ : ℝ} (hκ : 0 < κ) {z : ℝ} (hz : 0 ≤ z) :
    isolatedLimitVar κ z ≤ 1 := by
  rw [isolatedLimitVar_def, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) hκ.le

/-- Law of `R_α = exp(-Z_α / κ)` under `Z_α ~ Gamma(α, 1)`. -/
noncomputable def isolatedLimitLaw (α κ : ℝ) : Measure ℝ :=
  (ProbabilityTheory.gammaMeasure α 1).map (isolatedLimitVar κ)

/-- Unfolding equation for `isolatedLimitLaw`. -/
theorem isolatedLimitLaw_def (α κ : ℝ) :
    isolatedLimitLaw α κ = (ProbabilityTheory.gammaMeasure α 1).map (isolatedLimitVar κ) := by
  rfl

/-- `isolatedLimitLaw α κ` is a probability measure whenever `0 < α`. -/
theorem isProbabilityMeasure_isolatedLimitLaw {α : ℝ} (hα : 0 < α) (κ : ℝ) :
    IsProbabilityMeasure (isolatedLimitLaw α κ) := by
  have _ : IsProbabilityMeasure (gammaMeasure α 1) := isProbabilityMeasure_gammaMeasure hα one_pos
  exact (Measure.isProbabilityMeasure_map_iff (measurable_isolatedLimitVar κ).aemeasurable).mpr
    inferInstance

/-- `isolatedLimitLaw α κ` assigns full probability `1` to `[0, 1]` when `0 < α` and `0 < κ`. -/
theorem isolatedLimitLaw_Icc_eq_one {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) :
    isolatedLimitLaw α κ (Set.Icc 0 1) = 1 := by
  have _ : IsProbabilityMeasure (isolatedLimitLaw α κ) := isProbabilityMeasure_isolatedLimitLaw hα κ
  rw [← prob_compl_eq_zero_iff measurableSet_Icc, isolatedLimitLaw_def,
    Measure.map_apply (measurable_isolatedLimitVar κ) measurableSet_Icc.compl]
  refine measure_mono_null (fun z hz ↦ ?_) (ae_iff.mp (TauCeti.Probability.ae_pos_gammaMeasure α 1))
  simp only [mem_preimage, mem_compl_iff, mem_Icc, not_and_or, not_le] at hz ⊢
  intro hzpos
  rcases hz with hlt | hgt
  · exact absurd hlt (not_lt_of_ge (isolatedLimitVar_pos κ z).le)
  · exact absurd hgt (not_lt_of_ge (isolatedLimitVar_le_one hκ hzpos.le))

/-- `isolatedLimitLaw α κ` is concentrated on `[0, 1]` when `0 < α` and `0 < κ`. -/
theorem isolatedLimitLaw_compl_Icc_eq_zero {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) :
    isolatedLimitLaw α κ (Set.Icc 0 1)ᶜ = 0 := by
  have _ : IsProbabilityMeasure (isolatedLimitLaw α κ) := isProbabilityMeasure_isolatedLimitLaw hα κ
  exact (prob_compl_eq_zero_iff measurableSet_Icc).mpr (isolatedLimitLaw_Icc_eq_one hα hκ)

/-- Almost every sample from `isolatedLimitLaw α κ` lies in `[0, 1]`. -/
theorem ae_mem_Icc_isolatedLimitLaw {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) :
    ∀ᵐ x ∂isolatedLimitLaw α κ, x ∈ Set.Icc (0 : ℝ) 1 :=
  ae_iff.mpr (isolatedLimitLaw_compl_Icc_eq_zero hα hκ)

/-- Almost every sample from `isolatedLimitLaw α κ` satisfies `|x| ≤ 1`. -/
theorem ae_abs_le_one_isolatedLimitLaw {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) :
    ∀ᵐ x ∂isolatedLimitLaw α κ, |x| ≤ 1 := by
  filter_upwards [ae_mem_Icc_isolatedLimitLaw hα hκ] with x hx
  exact abs_le.mpr ⟨by linarith [hx.1], hx.2⟩

/-- Every natural power `x ↦ x^k` is integrable under `isolatedLimitLaw α κ` for `0 < α` and
`0 < κ`. -/
theorem integrable_pow_isolatedLimitLaw {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) (k : ℕ) :
    Integrable (fun x ↦ x ^ k) (isolatedLimitLaw α κ) := by
  rw [isolatedLimitLaw_def,
    integrable_map_measure (by fun_prop : Measurable fun x : ℝ ↦ x ^ k).aestronglyMeasurable
      (measurable_isolatedLimitVar κ).aemeasurable]
  have hpow : (fun x : ℝ ↦ x ^ k) ∘ isolatedLimitVar κ =
      fun z ↦ Real.exp ((-(k : ℝ) / κ) * z) := by
    ext z
    simp only [Function.comp_apply, isolatedLimitVar_def, ← Real.exp_nat_mul]
    congr 1
    ring
  rw [hpow]
  have ht : -(k : ℝ) / κ < 1 :=
    (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (Nat.cast_nonneg k : (0 : ℝ) ≤ k)) hκ.le).trans_lt one_pos
  exact TauCeti.Probability.integrable_exp_mul_id_gammaMeasure hα one_pos ht

/-- Raw `k`-th moment `E[R_α^k] = (κ / (k + κ))^α` under `isolatedLimitLaw α κ`. -/
theorem integral_pow_isolatedLimitLaw {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ) (k : ℕ) :
    ∫ x, x ^ k ∂(isolatedLimitLaw α κ) = (κ / ((k : ℝ) + κ)) ^ α := by
  rw [isolatedLimitLaw_def,
    integral_map (f := fun x : ℝ ↦ x ^ k) (measurable_isolatedLimitVar κ).aemeasurable
      (by fun_prop)]
  have hpow : (fun z ↦ (isolatedLimitVar κ z) ^ k) = fun z ↦ Real.exp ((-(k : ℝ) / κ) * z) := by
    ext z
    rw [isolatedLimitVar_def, ← Real.exp_nat_mul]
    congr 1
    ring
  have ht : -(k : ℝ) / κ < 1 :=
    (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (Nat.cast_nonneg k : (0 : ℝ) ≤ k)) hκ.le).trans_lt one_pos
  have hmgf := TauCeti.Probability.mgf_id_gammaMeasure hα one_pos ht
  rw [ProbabilityTheory.mgf] at hmgf
  simp only [id_eq, div_one] at hmgf
  rw [hpow, hmgf]
  have hpos : 0 < ((k : ℝ) + κ) / κ :=
    div_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hκ) hκ
  rw [show 1 - -(k : ℝ) / κ = ((k : ℝ) + κ) / κ by field_simp; ring,
    Real.rpow_neg hpos.le, ← Real.inv_rpow hpos.le, inv_div]

/-- Vanishing of the even-moment Taylor tail `(t^(2m) / (2m)!) ∫ x^(2m) d(isolatedLimitLaw α κ)`. -/
theorem tendsto_even_moment_div_factorial_isolatedLimitLaw {α κ : ℝ} (hα : 0 < α) (hκ : 0 < κ)
    (t : ℝ) :
    Tendsto (fun m : ℕ ↦
        t ^ (2 * m) / ((2 * m).factorial : ℝ) * ∫ x : ℝ, x ^ (2 * m) ∂(isolatedLimitLaw α κ))
      atTop (𝓝 0) := by
  have _ : IsProbabilityMeasure (isolatedLimitLaw α κ) := isProbabilityMeasure_isolatedLimitLaw hα κ
  refine squeeze_zero_norm (a := fun m : ℕ ↦ |t| ^ (2 * m) / ((2 * m).factorial : ℝ)) (fun m ↦ ?_)
    ((Real.summable_pow_div_factorial |t|).tendsto_atTop_zero.comp
      (tendsto_id.const_mul_atTop' (by decide : 0 < 2)))
  have hnn : 0 ≤ ∫ x : ℝ, x ^ (2 * m) ∂(isolatedLimitLaw α κ) :=
    integral_nonneg fun x ↦ by rw [pow_mul]; positivity
  have hint_le : |∫ x : ℝ, x ^ (2 * m) ∂(isolatedLimitLaw α κ)| ≤ 1 := by
    rw [abs_of_nonneg hnn]
    calc ∫ x : ℝ, x ^ (2 * m) ∂(isolatedLimitLaw α κ)
        ≤ ∫ _ : ℝ, (1 : ℝ) ∂(isolatedLimitLaw α κ) :=
          integral_mono_ae (integrable_pow_isolatedLimitLaw hα hκ (2 * m)) (integrable_const 1)
            (by
              filter_upwards [ae_abs_le_one_isolatedLimitLaw hα hκ] with x hx
              have h1 := pow_le_one₀ (abs_nonneg x) hx (n := 2 * m)
              rwa [pow_mul, sq_abs, ← pow_mul] at h1)
      _ = 1 := by simp
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
  exact mul_le_of_le_one_right (by positivity) hint_le

/-- For `α = 1` and `0 < κ`, `isolatedLimitLaw 1 κ` has density `κ x^(κ - 1)` on `[0, 1]`. -/
theorem isolatedLimitLaw_one_eq_withDensity {κ : ℝ} (hκ : 0 < κ) :
    isolatedLimitLaw 1 κ =
      MeasureTheory.volume.withDensity (fun x ↦
        ENNReal.ofReal (if x ∈ Set.Icc (0 : ℝ) 1 then κ * x ^ (κ - 1) else 0)) := by
  have hbeta : isolatedLimitLaw 1 κ = ProbabilityTheory.betaMeasure κ 1 := by
    have _ : IsProbabilityMeasure (gammaMeasure 1 1) :=
      isProbabilityMeasure_gammaMeasure one_pos one_pos
    have _ : IsProbabilityMeasure (isolatedLimitLaw 1 κ) :=
      isProbabilityMeasure_isolatedLimitLaw one_pos κ
    have _ : IsProbabilityMeasure (ProbabilityTheory.betaMeasure κ 1) :=
      ProbabilityTheory.isProbabilityMeasureBeta hκ one_pos
    refine Measure.eq_of_cdf _ _ ?_
    ext x
    rcases le_or_gt x 0 with hx0 | hx0
    · rw [isolatedLimitLaw_def, Measure.cdf_map _ _ (measurable_isolatedLimitVar κ).aemeasurable,
        TauCeti.Probability.cdf_betaMeasure_eq hκ one_pos,
        TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos hκ.ne' 1 hx0,
        show isolatedLimitVar κ ⁻¹' Iic x = ∅ by
          ext z
          simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
          exact hx0.trans_lt (isolatedLimitVar_pos κ z),
        measureReal_empty]
    rcases le_or_gt 1 x with hx1 | hx1
    · rw [ProbabilityTheory.cdf_eq_real, TauCeti.Probability.cdf_betaMeasure_eq hκ one_pos,
        TauCeti.regularizedIncompleteBeta_eq_one_of_one_le hκ.le one_pos hx1,
        measureReal_def,
        show isolatedLimitLaw 1 κ (Iic x) = 1 by
          rw [← prob_compl_eq_zero_iff measurableSet_Iic]
          refine measure_mono_null (s := (Iic x)ᶜ) (t := (Icc 0 1)ᶜ)
            (fun y hy hmem ↦ hy (hmem.2.trans hx1))
            (isolatedLimitLaw_compl_Icc_eq_zero one_pos hκ),
        ENNReal.toReal_one]
    · rw [isolatedLimitLaw_def, Measure.cdf_map _ _ (measurable_isolatedLimitVar κ).aemeasurable,
        TauCeti.Probability.cdf_betaMeasure_one_right hκ ⟨hx0.le, hx1.le⟩]
      set u : ℝ := -(κ * Real.log x)
      have hu : 0 < u := neg_pos.mpr (mul_neg_of_pos_of_neg hκ (Real.log_neg hx0 hx1))
      have hpre : isolatedLimitVar κ ⁻¹' Iic x = Ici u := by
        ext z
        simp only [mem_preimage, mem_Iic, mem_Ici, isolatedLimitVar_def, u]
        rw [← Real.log_le_log_iff (Real.exp_pos _) hx0, Real.log_exp, div_le_iff₀ hκ]
        constructor <;> intro h <;> linarith
      have _ : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
        ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
      have hcdf := ProbabilityTheory.cdf_expMeasure_eq (r := 1) one_pos u
      rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.expMeasure, ite_eq_left hu.le, one_mul]
        at hcdf
      rw [hpre, measureReal_congr Ioi_ae_eq_Ici.symm, ← compl_Iic,
        measureReal_compl measurableSet_Iic, probReal_univ, hcdf, Real.rpow_def_of_pos hx0]
      simp only [u, neg_neg, mul_comm κ]
      ring
  rw [hbeta, ProbabilityTheory.betaMeasure]
  refine withDensity_congr_ae ?_
  filter_upwards [(volume : Measure ℝ).ae_ne 0, (volume : Measure ℝ).ae_ne 1] with x hx0 hx1
  by_cases hx : 0 < x ∧ x < 1
  · have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
    rw [ite_eq_left hxIcc, ProbabilityTheory.betaPDF_of_pos_lt_one hx.1 hx.2,
      ProbabilityTheory.beta_one_right hκ, one_div_one_div, sub_self, Real.rpow_zero, mul_one]
  · have hxIcc : x ∉ Set.Icc (0 : ℝ) 1 := fun hmem ↦
      hx ⟨lt_of_le_of_ne hmem.1 (Ne.symm hx0), lt_of_le_of_ne hmem.2 hx1⟩
    rw [ite_eq_right hxIcc, ENNReal.ofReal_zero]
    rcases le_or_gt x 0 with hle | hgt
    · exact ProbabilityTheory.betaPDF_eq_zero_of_nonpos hle
    · exact ProbabilityTheory.betaPDF_eq_zero_of_one_le (not_lt.mp fun hlt ↦ hx ⟨hgt, hlt⟩)

/-- Transform `z ↦ exp(-z / (κ / d))` defining the random rate variable `H_α` for clusters of
size `d` under `Z_α ~ Gamma(α, 1)`. -/
noncomputable def smallClusterRateVar (κ : ℝ) (d : ℕ) (z : ℝ) : ℝ :=
  Real.exp (-z / (κ / (d : ℝ)))

/-- Unfolding equation for `smallClusterRateVar`. -/
theorem smallClusterRateVar_def (κ : ℝ) (d : ℕ) (z : ℝ) :
    smallClusterRateVar κ d z = Real.exp (-z / (κ / (d : ℝ))) := by
  rfl

/-- Pointwise evaluation of `smallClusterRateVar`. -/
@[simp, grind =]
theorem smallClusterRateVar_apply (κ : ℝ) (d : ℕ) (z : ℝ) :
    smallClusterRateVar κ d z = Real.exp (-z / (κ / (d : ℝ))) := by
  rfl

/-- `smallClusterRateVar κ d` coincides with `isolatedLimitVar (κ / d)`. -/
theorem smallClusterRateVar_eq_isolatedLimitVar (κ : ℝ) (d : ℕ) :
    smallClusterRateVar κ d = isolatedLimitVar (κ / (d : ℝ)) := by
  rfl

/-- `smallClusterRateVar κ d` is measurable. -/
@[fun_prop]
theorem measurable_smallClusterRateVar (κ : ℝ) (d : ℕ) :
    Measurable (smallClusterRateVar κ d) :=
  measurable_isolatedLimitVar (κ / (d : ℝ))

/-- `smallClusterRateVar κ d` is strictly positive everywhere. -/
theorem smallClusterRateVar_pos (κ : ℝ) (d : ℕ) (z : ℝ) :
    0 < smallClusterRateVar κ d z :=
  Real.exp_pos _

/-- Law of `H_α = exp(-Z_α / (κ / d))` under `Z_α ~ Gamma(α, 1)`. -/
noncomputable def smallClusterRateLaw (α κ : ℝ) (d : ℕ) : Measure ℝ :=
  (ProbabilityTheory.gammaMeasure α 1).map (smallClusterRateVar κ d)

/-- Unfolding equation for `smallClusterRateLaw`. -/
theorem smallClusterRateLaw_def (α κ : ℝ) (d : ℕ) :
    smallClusterRateLaw α κ d =
      (ProbabilityTheory.gammaMeasure α 1).map (smallClusterRateVar κ d) := by
  rfl

/-- `smallClusterRateLaw α κ d` coincides with `isolatedLimitLaw α (κ / d)`. -/
theorem smallClusterRateLaw_eq_isolatedLimitLaw (α κ : ℝ) (d : ℕ) :
    smallClusterRateLaw α κ d = isolatedLimitLaw α (κ / (d : ℝ)) := by
  rfl

/-- `smallClusterRateLaw α κ d` is a probability measure whenever `0 < α`. -/
theorem isProbabilityMeasure_smallClusterRateLaw {α : ℝ} (hα : 0 < α) (κ : ℝ) (d : ℕ) :
    IsProbabilityMeasure (smallClusterRateLaw α κ d) :=
  isProbabilityMeasure_isolatedLimitLaw hα (κ / (d : ℝ))

/-- `smallClusterRateLaw α κ d` is concentrated on `[0, 1]` when `0 < α`, `0 < κ`, and `1 ≤ d`. -/
theorem smallClusterRateLaw_compl_Icc_eq_zero {α κ : ℝ} {d : ℕ} (hα : 0 < α) (hκ : 0 < κ)
    (hd : 1 ≤ d) :
    smallClusterRateLaw α κ d (Set.Icc 0 1)ᶜ = 0 :=
  isolatedLimitLaw_compl_Icc_eq_zero hα (div_pos hκ (Nat.cast_pos.mpr (by omega)))

/-- Every natural power `x ↦ x^k` is integrable under `smallClusterRateLaw α κ d`. -/
theorem integrable_pow_smallClusterRateLaw {α κ : ℝ} {d : ℕ} (hα : 0 < α) (hκ : 0 < κ)
    (hd : 1 ≤ d) (k : ℕ) :
    Integrable (fun x ↦ x ^ k) (smallClusterRateLaw α κ d) :=
  integrable_pow_isolatedLimitLaw hα (div_pos hκ (Nat.cast_pos.mpr (by omega))) k

/-- Raw `k`-th moment `E[H_α^k] = (κ / (k d + κ))^α` under `smallClusterRateLaw α κ d`. -/
theorem integral_pow_smallClusterRateLaw {α κ : ℝ} {d : ℕ} (hα : 0 < α) (hκ : 0 < κ)
    (hd : 1 ≤ d) (k : ℕ) :
    ∫ x, x ^ k ∂(smallClusterRateLaw α κ d) = (κ / (((k * d : ℕ) : ℝ) + κ)) ^ α := by
  have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [smallClusterRateLaw_eq_isolatedLimitLaw, integral_pow_isolatedLimitLaw hα (div_pos hκ hd0) k]
  congr 1
  push_cast
  field_simp

/-- For `α = 1`, `0 < κ`, and `1 ≤ d`, `smallClusterRateLaw 1 κ d` has density
`(κ / d) x^(κ / d - 1)` on `[0, 1]`. -/
theorem smallClusterRateLaw_one_eq_withDensity {κ : ℝ} {d : ℕ} (hκ : 0 < κ) (hd : 1 ≤ d) :
    smallClusterRateLaw 1 κ d =
      MeasureTheory.volume.withDensity (fun x ↦
        ENNReal.ofReal
          (if x ∈ Set.Icc (0 : ℝ) 1 then (κ / (d : ℝ)) * x ^ (κ / (d : ℝ) - 1) else 0)) :=
  isolatedLimitLaw_one_eq_withDensity (div_pos hκ (Nat.cast_pos.mpr (by omega)))

/-- Integral transfer for `smallClusterRateLaw 1 κ d` onto `[0, 1]`. -/
private theorem integral_smallClusterRateLaw_one {κ : ℝ} {d : ℕ} (hκ : 0 < κ) (hd : 1 ≤ d)
    (g : ℝ → ℝ) :
    ∫ x, g x ∂(smallClusterRateLaw 1 κ d) =
      ∫ x in (0 : ℝ)..1, g x * (κ / (d : ℝ)) * x ^ (κ / (d : ℝ) - 1) := by
  have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  let ρ : ℝ → ℝ := fun x ↦
    if x ∈ Set.Icc (0 : ℝ) 1 then (κ / (d : ℝ)) * x ^ (κ / (d : ℝ) - 1) else 0
  have hρ_meas : Measurable ρ := Measurable.ite measurableSet_Icc (by fun_prop) measurable_const
  have hρ_nn : ∀ x, 0 ≤ ρ x := fun x ↦ by
    dsimp only [ρ]
    split_ifs with hx
    · exact mul_nonneg (div_pos hκ hd0).le (Real.rpow_nonneg hx.1 _)
    · exact le_rfl
  rw [smallClusterRateLaw_one_eq_withDensity hκ hd,
    show (fun x ↦ ENNReal.ofReal
      (if x ∈ Set.Icc (0 : ℝ) 1 then (κ / (d : ℝ)) * x ^ (κ / (d : ℝ) - 1) else 0)) =
      fun x ↦ ENNReal.ofReal (ρ x) from rfl,
    TauCeti.Probability.integral_withDensity_ofReal hρ_meas.aemeasurable (ae_of_all _ hρ_nn) g]
  have hind : (fun x ↦ ρ x • g x) =
      (Set.Icc (0 : ℝ) 1).indicator (fun x ↦ g x * (κ / (d : ℝ)) * x ^ (κ / (d : ℝ) - 1)) := by
    ext x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [indicator_of_mem hx]
      simp only [ρ, ite_eq_left hx, smul_eq_mul]
      ring
    · rw [indicator_of_notMem hx]
      simp only [ρ, ite_eq_right hx, zero_smul]
  rw [hind, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]

/-- Mixing measure on `ℝ≥0` given by the law of `(α / d) H_α` under `Z_α ~ Gamma(α, 1)`. -/
noncomputable def scaledSmallClusterMixingLaw (α κ : ℝ) (d : ℕ) : Measure ℝ≥0 :=
  (ProbabilityTheory.gammaMeasure α 1).map
    (fun z ↦ Real.toNNReal ((α / (d : ℝ)) * smallClusterRateVar κ d z))

/-- Unfolding equation for `scaledSmallClusterMixingLaw`. -/
theorem scaledSmallClusterMixingLaw_def (α κ : ℝ) (d : ℕ) :
    scaledSmallClusterMixingLaw α κ d =
      (ProbabilityTheory.gammaMeasure α 1).map
        (fun z ↦ Real.toNNReal ((α / (d : ℝ)) * smallClusterRateVar κ d z)) := by
  rfl

/-- `scaledSmallClusterMixingLaw α κ d` is a probability measure whenever `0 < α`. -/
theorem isProbabilityMeasure_scaledSmallClusterMixingLaw {α : ℝ} (hα : 0 < α) (κ : ℝ) (d : ℕ) :
    IsProbabilityMeasure (scaledSmallClusterMixingLaw α κ d) := by
  have _ : IsProbabilityMeasure (gammaMeasure α 1) := isProbabilityMeasure_gammaMeasure hα one_pos
  exact (Measure.isProbabilityMeasure_map_iff
    ((measurable_smallClusterRateVar κ d).const_mul (α / (d : ℝ))).real_toNNReal.aemeasurable).mpr
    inferInstance

/-- Mixed-Poisson limit law on `ℕ` for the count `|I_d|` of loop clusters of size `d`, with mixing
rate `(α / d) H_α`. -/
noncomputable def smallClusterLimitLaw (α κ : ℝ) (d : ℕ) : Measure ℕ :=
  TauCeti.Probability.mixedPoissonMeasure (scaledSmallClusterMixingLaw α κ d)

/-- Unfolding equation for `smallClusterLimitLaw`. -/
theorem smallClusterLimitLaw_def (α κ : ℝ) (d : ℕ) :
    smallClusterLimitLaw α κ d =
      TauCeti.Probability.mixedPoissonMeasure (scaledSmallClusterMixingLaw α κ d) := by
  rfl

/-- `smallClusterLimitLaw α κ d` is a probability measure whenever `0 < α`. -/
theorem isProbabilityMeasure_smallClusterLimitLaw {α : ℝ} (hα : 0 < α) (κ : ℝ) (d : ℕ) :
    IsProbabilityMeasure (smallClusterLimitLaw α κ d) := by
  have _ : IsProbabilityMeasure (scaledSmallClusterMixingLaw α κ d) :=
    isProbabilityMeasure_scaledSmallClusterMixingLaw hα κ d
  rw [smallClusterLimitLaw_def]
  infer_instance

/-- Integrability of every `k`-th falling factorial moment under `smallClusterLimitLaw α κ d`. -/
theorem integrable_descFactorial_smallClusterLimitLaw {α κ : ℝ} {d : ℕ} (hα : 0 < α)
    (hκ : 0 < κ) (hd : 1 ≤ d) (k : ℕ) :
    Integrable (fun m : ℕ ↦ (m.descFactorial k : ℝ)) (smallClusterLimitLaw α κ d) := by
  rw [smallClusterLimitLaw_def,
    TauCeti.Probability.integrable_descFactorial_mixedPoissonMeasure_iff,
    scaledSmallClusterMixingLaw_def,
    integrable_map_measure
      (by fun_prop : Measurable fun x : ℝ≥0 ↦ (x : ℝ) ^ k).aestronglyMeasurable
      ((measurable_smallClusterRateVar κ d).const_mul _).real_toNNReal.aemeasurable]
  have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcongr : ((fun x : ℝ≥0 ↦ (x : ℝ) ^ k) ∘
        fun z ↦ Real.toNNReal ((α / (d : ℝ)) * smallClusterRateVar κ d z)) =
      fun z ↦ (α / (d : ℝ)) ^ k * (smallClusterRateVar κ d z) ^ k := by
    ext z
    simp only [Function.comp_apply,
      Real.coe_toNNReal _ (mul_pos (div_pos hα hd0) (smallClusterRateVar_pos κ d z)).le, mul_pow]
  rw [hcongr]
  have hp := integrable_pow_smallClusterRateLaw hα hκ hd k
  rw [smallClusterRateLaw_def,
    integrable_map_measure (by fun_prop : Measurable fun x : ℝ ↦ x ^ k).aestronglyMeasurable
      (measurable_smallClusterRateVar κ d).aemeasurable] at hp
  exact hp.const_mul _

/-- Exact `k`-th falling factorial moment of `smallClusterLimitLaw α κ d`:
`E[(N)_k] = α^k d^(-k) (κ / (k d + κ))^α`. -/
theorem integral_descFactorial_smallClusterLimitLaw {α κ : ℝ} {d : ℕ} (hα : 0 < α) (hκ : 0 < κ)
    (hd : 1 ≤ d) (k : ℕ) :
    ∫ m : ℕ, (m.descFactorial k : ℝ) ∂(smallClusterLimitLaw α κ d) =
      α ^ k * ((d : ℝ) ^ k)⁻¹ * (κ / (((k * d : ℕ) : ℝ) + κ)) ^ α := by
  have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [smallClusterLimitLaw_def, TauCeti.Probability.integral_descFactorial_mixedPoissonMeasure,
    scaledSmallClusterMixingLaw_def,
    integral_map (f := fun x : ℝ≥0 ↦ (x : ℝ) ^ k)
      ((measurable_smallClusterRateVar κ d).const_mul _).real_toNNReal.aemeasurable
      (by fun_prop)]
  have hcongr : (fun z ↦ (Real.toNNReal ((α / (d : ℝ)) * smallClusterRateVar κ d z) : ℝ) ^ k) =
      fun z ↦ (α / (d : ℝ)) ^ k * (smallClusterRateVar κ d z) ^ k := by
    ext z
    rw [Real.coe_toNNReal _ (mul_pos (div_pos hα hd0) (smallClusterRateVar_pos κ d z)).le, mul_pow]
  have hint := integral_pow_smallClusterRateLaw hα hκ hd k
  rw [smallClusterRateLaw_def,
    integral_map (f := fun x : ℝ ↦ x ^ k) (measurable_smallClusterRateVar κ d).aemeasurable
      (by fun_prop)] at hint
  rw [hcongr, integral_const_mul, hint, div_pow, div_eq_mul_inv, mul_assoc]

/-- Point-mass formula for `smallClusterLimitLaw α κ d` as an expectation against
`gammaMeasure α 1`. -/
theorem smallClusterLimitLaw_real_singleton {α : ℝ} (hα : 0 < α) (κ : ℝ) {d : ℕ} (hd : 1 ≤ d)
    (k : ℕ) :
    (smallClusterLimitLaw α κ d).real {k} =
      ∫ z, (((α / (d : ℝ)) * smallClusterRateVar κ d z) ^ k / (k.factorial : ℝ) *
        Real.exp (-((α / (d : ℝ)) * smallClusterRateVar κ d z)))
        ∂(ProbabilityTheory.gammaMeasure α 1) := by
  have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [smallClusterLimitLaw_def, TauCeti.Probability.mixedPoissonMeasure_real_singleton,
    scaledSmallClusterMixingLaw_def,
    integral_map (f := fun x : ℝ≥0 ↦ Real.exp (-(x : ℝ)) * (x : ℝ) ^ k / (k.factorial : ℝ))
      ((measurable_smallClusterRateVar κ d).const_mul _).real_toNNReal.aemeasurable
      (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [Real.coe_toNNReal _ (mul_pos (div_pos hα hd0) (smallClusterRateVar_pos κ d z)).le]
  ring

/-- For `α = 1`, `0 < κ`, and `1 ≤ d`, the point mass `(smallClusterLimitLaw 1 κ d).real {k}`
equals the `[0, 1]` density integral with scaled Poisson rate `x / d`. -/
theorem smallClusterLimitLaw_one_real_singleton {κ : ℝ} {d : ℕ} (hκ : 0 < κ) (hd : 1 ≤ d)
    (k : ℕ) :
    (smallClusterLimitLaw 1 κ d).real {k} =
      ∫ x in (0 : ℝ)..1,
        ((x / (d : ℝ)) ^ k / (k.factorial : ℝ) * Real.exp (-(x / (d : ℝ))) *
          (κ / (d : ℝ)) * x ^ (κ / (d : ℝ) - 1)) := by
  let g : ℝ → ℝ := fun x ↦ (x / (d : ℝ)) ^ k / (k.factorial : ℝ) * Real.exp (-(x / (d : ℝ)))
  have hmap : ∫ z, (((1 / (d : ℝ)) * smallClusterRateVar κ d z) ^ k / (k.factorial : ℝ) *
        Real.exp (-((1 / (d : ℝ)) * smallClusterRateVar κ d z))) ∂(gammaMeasure 1 1) =
      ∫ x, g x ∂(smallClusterRateLaw 1 κ d) := by
    rw [smallClusterRateLaw_def,
      integral_map (f := g) (measurable_smallClusterRateVar κ d).aemeasurable (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp only [g, one_div_mul_eq_div]
  rw [smallClusterLimitLaw_real_singleton one_pos κ hd k, hmap,
    integral_smallClusterRateLaw_one hκ hd g]

/-- Exponential moments of all real orders exist under `smallClusterLimitLaw α κ d` when `0 < α`,
`0 < κ`, and `1 ≤ d`. -/
theorem integrable_exp_mul_natCast_smallClusterLimitLaw {α κ : ℝ} {d : ℕ} (hα : 0 < α)
    (hκ : 0 < κ) (hd : 1 ≤ d) (t : ℝ) :
    Integrable (fun m : ℕ ↦ Real.exp (t * (m : ℝ))) (smallClusterLimitLaw α κ d) := by
  have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have _ : IsProbabilityMeasure (scaledSmallClusterMixingLaw α κ d) :=
    isProbabilityMeasure_scaledSmallClusterMixingLaw hα κ d
  have hmem : t ∈ ProbabilityTheory.integrableExpSet (fun m : ℕ ↦ (m : ℝ))
      (smallClusterLimitLaw α κ d) := by
    rw [smallClusterLimitLaw_def, TauCeti.Probability.integrableExpSet_natCast_mixedPoissonMeasure]
    simp only [ProbabilityTheory.integrableExpSet, Set.mem_ofPred_eq]
    have hae : ∀ᵐ (x : ℝ≥0) ∂scaledSmallClusterMixingLaw α κ d, (x : ℝ) ≤ α / (d : ℝ) := by
      have hmeas : Measurable (fun z : ℝ ↦
          Real.toNNReal ((α / (d : ℝ)) * smallClusterRateVar κ d z)) :=
        ((measurable_smallClusterRateVar κ d).const_mul (α / (d : ℝ))).real_toNNReal
      have hset : MeasurableSet {x : ℝ≥0 | ¬ (x : ℝ) ≤ α / (d : ℝ)} :=
        (measurableSet_le NNReal.continuous_coe.measurable measurable_const).compl
      rw [ae_iff, scaledSmallClusterMixingLaw_def, Measure.map_apply hmeas hset]
      refine measure_mono_null (fun z hz ↦ ?_)
        (ae_iff.mp (TauCeti.Probability.ae_pos_gammaMeasure α 1))
      simp only [mem_preimage, Set.mem_ofPred_eq, not_le, not_lt] at hz ⊢
      by_contra hzpos
      have hz0 : 0 ≤ z := (lt_of_not_ge hzpos).le
      rw [Real.coe_toNNReal _ (mul_pos (div_pos hα hd0) (smallClusterRateVar_pos κ d z)).le] at hz
      exact not_le_of_gt hz (mul_le_of_le_one_right (div_pos hα hd0).le
        (isolatedLimitVar_le_one (div_pos hκ hd0) hz0))
    refine Integrable.of_bound (by fun_prop) (Real.exp (|Real.exp t - 1| * (α / (d : ℝ)))) ?_
    filter_upwards [hae] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by
      rw [abs_mul, abs_of_nonneg x.coe_nonneg]
      exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)))
  simpa only [ProbabilityTheory.integrableExpSet, Set.mem_ofPred_eq] using hmem

/-- Every raw moment `(m : ℝ)^k` is integrable under `smallClusterLimitLaw α κ d`. -/
theorem integrable_pow_natCast_smallClusterLimitLaw {α κ : ℝ} {d : ℕ} (hα : 0 < α) (hκ : 0 < κ)
    (hd : 1 ≤ d) (k : ℕ) :
    Integrable (fun m : ℕ ↦ (m : ℝ) ^ k) (smallClusterLimitLaw α κ d) :=
  ProbabilityTheory.integrable_pow_of_integrable_exp_mul one_ne_zero
    (integrable_exp_mul_natCast_smallClusterLimitLaw hα hκ hd 1)
    (integrable_exp_mul_natCast_smallClusterLimitLaw hα hκ hd (-1)) k

/-- Vanishing of the even-moment Taylor tail for `(smallClusterLimitLaw α κ d).map Nat.cast`. -/
theorem tendsto_even_moment_div_factorial_smallClusterLimitLaw {α κ : ℝ} {d : ℕ} (hα : 0 < α)
    (hκ : 0 < κ) (hd : 1 ≤ d) (t : ℝ) :
    Tendsto (fun r : ℕ ↦
        t ^ (2 * r) / ((2 * r).factorial : ℝ) *
          ∫ m : ℕ, (m : ℝ) ^ (2 * r) ∂(smallClusterLimitLaw α κ d))
      atTop (𝓝 0) := by
  set u : ℝ := |t| + 1
  have hu : 0 < u := by positivity
  have hint_exp := integrable_exp_mul_natCast_smallClusterLimitLaw hα hκ hd u
  set C : ℝ := ∫ m : ℕ, Real.exp (u * (m : ℝ)) ∂(smallClusterLimitLaw α κ d)
  have hbound (r : ℕ) :
      u ^ (2 * r) / ((2 * r).factorial : ℝ) *
          ∫ m : ℕ, (m : ℝ) ^ (2 * r) ∂(smallClusterLimitLaw α κ d) ≤ C := by
    rw [← integral_const_mul]
    refine integral_mono
      ((integrable_pow_natCast_smallClusterLimitLaw hα hκ hd (2 * r)).const_mul _) hint_exp
      fun m ↦ ?_
    calc u ^ (2 * r) / ((2 * r).factorial : ℝ) * (m : ℝ) ^ (2 * r)
        = (u * (m : ℝ)) ^ (2 * r) / ((2 * r).factorial : ℝ) := by rw [mul_pow]; ring
      _ ≤ Real.exp (u * (m : ℝ)) := Real.pow_div_factorial_le_exp _ (by positivity) (2 * r)
  have hratio : |t| / u < 1 := (div_lt_one hu).mpr (by dsimp [u]; linarith)
  have hsq : (|t| / u) ^ 2 < 1 := pow_lt_one₀ (by positivity) hratio two_ne_zero
  have htend : Tendsto (fun r : ℕ ↦ C * ((|t| / u) ^ 2) ^ r) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hsq).const_mul C
  refine squeeze_zero_norm (a := fun r : ℕ ↦ C * ((|t| / u) ^ 2) ^ r) (fun r ↦ ?_) htend
  have hnonneg : 0 ≤ ∫ m : ℕ, (m : ℝ) ^ (2 * r) ∂(smallClusterLimitLaw α κ d) :=
    integral_nonneg fun m ↦ by positivity
  have htnorm : ‖t ^ (2 * r) / ((2 * r).factorial : ℝ) *
        ∫ m : ℕ, (m : ℝ) ^ (2 * r) ∂(smallClusterLimitLaw α κ d)‖ =
      (|t| / u) ^ (2 * r) * (u ^ (2 * r) / ((2 * r).factorial : ℝ) *
        ∫ m : ℕ, (m : ℝ) ^ (2 * r) ∂(smallClusterLimitLaw α κ d)) := by
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast, abs_of_nonneg hnonneg, div_pow]
    have hunz : u ^ (2 * r) ≠ 0 := pow_ne_zero _ hu.ne'
    field_simp [hunz]
  rw [htnorm, pow_mul, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hbound r) (by positivity)

/-- Explicit empty-count probability at `(α, κ, d, k) = (1, 2, 2, 0)`:
`(smallClusterLimitLaw 1 2 2).real {0} = 2 * (1 - exp (-1 / 2))`. -/
theorem smallClusterLimitLaw_one_two_two_zero_eq :
    (smallClusterLimitLaw 1 2 2).real {0} = 2 * (1 - Real.exp (-1 / 2)) := by
  rw [smallClusterLimitLaw_one_real_singleton (by norm_num : (0 : ℝ) < 2) (by decide : 1 ≤ 2) 0]
  have hcongr : (∫ x in (0 : ℝ)..1,
        ((x / ((2 : ℕ) : ℝ)) ^ 0 / (Nat.factorial 0 : ℝ) * Real.exp (-(x / ((2 : ℕ) : ℝ))) *
          ((2 : ℝ) / ((2 : ℕ) : ℝ)) * x ^ ((2 : ℝ) / ((2 : ℕ) : ℝ) - 1))) =
      ∫ x in (0 : ℝ)..1, Real.exp (-(x / 2)) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    norm_num
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ ↦ -2 * Real.exp (-(y / 2))) (Real.exp (-(x / 2))) x := fun x _ ↦ by
    convert (((hasDerivAt_id x).div_const (2 : ℝ)).neg.exp.const_mul (-2)) using 1
    · ext y; simp
    · simp; ring
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-(x / 2))).intervalIntegrable 0 1)]
  norm_num
  ring

/-- Explicit unscaled expectation at `(α, κ, d) = (1, 2, 2)`:
`∫ z, exp(-smallClusterRateVar 2 2 z) d(gammaMeasure 1 1) = 1 - exp (-1)`. -/
theorem integral_exp_neg_smallClusterRateVar_two_two :
    ∫ z, Real.exp (-(smallClusterRateVar 2 2 z)) ∂(ProbabilityTheory.gammaMeasure 1 1) =
      1 - Real.exp (-1) := by
  have hmap : ∫ z, Real.exp (-(smallClusterRateVar 2 2 z)) ∂(gammaMeasure 1 1) =
      ∫ x, Real.exp (-x) ∂(smallClusterRateLaw 1 2 2) := by
    rw [smallClusterRateLaw_def,
      integral_map (f := fun x : ℝ ↦ Real.exp (-x))
        (measurable_smallClusterRateVar 2 2).aemeasurable (by fun_prop)]
  rw [hmap, integral_smallClusterRateLaw_one (by norm_num : (0 : ℝ) < 2) (by decide : 1 ≤ 2)]
  have hcongr : (∫ x in (0 : ℝ)..1,
        Real.exp (-x) * ((2 : ℝ) / ((2 : ℕ) : ℝ)) * x ^ ((2 : ℝ) / ((2 : ℕ) : ℝ) - 1)) =
      ∫ x in (0 : ℝ)..1, Real.exp (-x) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    norm_num
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun y : ℝ ↦ -Real.exp (-y)) (Real.exp (-x)) x := fun x _ ↦ by
    convert (hasDerivAt_id x).neg.exp.neg using 1
    · ext y; simp
    · simp
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-x)).intervalIntegrable 0 1)]
  norm_num
  ring

private lemma two_mul_one_sub_exp_neg_half_ne_one_sub_exp_neg_one :
    2 * (1 - Real.exp (-1 / 2)) ≠ 1 - Real.exp (-1) := by
  set u : ℝ := Real.exp (-1 / 2)
  have hu1 : u < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have husq : u ^ 2 = Real.exp (-1) := by
    dsimp only [u]
    rw [sq, ← Real.exp_add]
    norm_num
  have hpos : 0 < (1 - u) ^ 2 := sq_pos_of_pos (sub_pos.mpr hu1)
  intro heq
  linarith [show 2 * (1 - u) - (1 - Real.exp (-1)) = (1 - u) ^ 2 by rw [← husq]; ring]

/-- At `(α, κ, d, k) = (1, 2, 2, 0)`, the scaled mixed-Poisson probability differs strictly from
the unscaled expectation `E[exp(-H_1)]`. -/
theorem smallClusterLimitLaw_one_two_two_zero_ne_unscaled :
    (smallClusterLimitLaw 1 2 2).real {0} ≠
      ∫ z, Real.exp (-(smallClusterRateVar 2 2 z)) ∂(ProbabilityTheory.gammaMeasure 1 1) := by
  rw [smallClusterLimitLaw_one_two_two_zero_eq, integral_exp_neg_smallClusterRateVar_two_two]
  exact two_mul_one_sub_exp_neg_half_ne_one_sub_exp_neg_one

end SmallClusterLimits

end Papers.arxiv_2504_16976
