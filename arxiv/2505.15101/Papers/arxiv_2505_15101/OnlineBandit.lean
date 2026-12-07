module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eray Can Elumar, Cem Tekin, Osman Yagan,
   "Cost-aware LLM-based Online Dataset Annotation", arXiv:2505.15101 (v2),
   https://arxiv.org/abs/2505.15101v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_15101.MajorityVoting
public import Papers.arxiv_2505_15101.BetaEstimation
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Online Contextual Bandit Confidence Estimation and Subset Selection

This module formalizes the online contextual bandit confidence estimation, Laplace smoothing
regularization, cost-minimizing subset selection oracle, and online majority-voting transitions and
invariants of `arXiv:2505.15101v2`. All results in this module are proved under standard Lean
axioms.

## Main declarations

* `linUCBInitMatrix`, `linUCBUpdateMatrix`, `linUCBUpdateVec`, `linUCBMean`, `linUCBRadius`,
  `linUCBRawLCB`, `clipUnit`, and `linUCBClippedLCB`: LinUCB ridge confidence estimator, radius,
  clipped lower confidence bound, positive-definiteness invariants (`posDef_linUCBInitMatrix`,
  `posSemidef_vecMulVec_self`, `posDef_linUCBUpdateMatrix`, `posDef_inv_of_posDef`), and exact
  ridge normal equations (`linUCBMean_eq_inner_ridgeSolution`).
* `laplaceRegularizedLCB`: logarithmic Laplace smoothing toward the uniform Beta(1, 1) prior mean
  `1 / 2`, denominator positivity, strict `(0, 1)` interiority, and shrinkage identity.
* `subsetQueryCost`, `IsFeasibleSubset`, and `selectOptimalSubset`: token-weighted query cost,
  cardinality and subset-confidence feasibility, cost-minimizing subset selection with full-ensemble
  fallback, and probabilistic accuracy guarantee `selectOptimalSubset_prob_correct_ge_delta`.
* `BaselineTracker`, `baselineInit`, `baselineStep`, and `baselineRun`: online full-ensemble
  weighted majority voting and empirical accuracy invariants.
* `listSampleMean`, `listSampleVariance`, `flooredVariance`, and `betaMoMUpdateFromScores`:
  method-of-moments Beta shape parameter updates from historical confidence score logs with
  numerical variance floor `ε > 0`.
* `CaMVoTracker`, `camvoInit`, `camvoRoundWeights`, `camvoRoundLCB`, `camvoStep`, and `camvoRun`:
  online cost-aware subset selection and internal parameter-update transitions (storing
  class-conditioned historical confidence scores `posScores` and `negScores`), singleton
  update-skipping and self-agreement theorem, and multi-round positive-definiteness, Beta-parameter
  positivity, and `[0, 1]` invariants.
* `camvoConcreteNonVacuity`: concrete `K = 3, d = 2, M = 2` instantiation verifying initial
  invariants, positive voting weights, feasible subset selection, live MoM Beta parameter updates,
  and round invariant preservation.

## Source correspondence

* Problem statement and online baseline weighted majority voting:
  `arxiv.tex`, Section `prob_state`, Appendix `append:baseline`, and
  Algorithm `alg:baseline` (`arXiv:2505.15101v2`).
* LinUCB ridge confidence estimation, Bayesian correctness estimation, Laplace smoothing, subset
  selection oracle, and online parameter updates: `arxiv.tex`, Section `sec:alg`,
  Algorithm `alg: CaMVo`, and Appendix `append:beta_updates` (`arXiv:2505.15101v2`).

## Formalization Notes

* `CaMVoTracker` and `camvoStep` implement the computationally practical method-of-moments Beta
  parameter update from historical conditional confidence score logs (`posScores` for agreement
  `h = 1`, `negScores` for disagreement `h = 0`) with the numerical variance floor `ε > 0`
  (`arxiv.tex`, Appendix `append:beta_updates`); when a class score log is empty or the floored
  variance exceeds `m (1 - m)`, `betaMoMUpdateFromScores` retains the current positive shape
  parameters. The coupled MLE digamma score equations are formalized separately in
  `Papers.arxiv_2505_15101.BetaEstimation`.
-/

public section

namespace Papers.arxiv_2505_15101

open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators

/-! ### 1. LinUCB Ridge Confidence Estimation -/

/-- Initial ridge design matrix `λ_L • I_d` on `Fin d`. -/
def linUCBInitMatrix (d : ℕ) (lamL : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  lamL • (1 : Matrix (Fin d) (Fin d) ℝ)

/-- Unfolding equation for `linUCBInitMatrix`. -/
theorem linUCBInitMatrix_def (d : ℕ) (lamL : ℝ) :
    linUCBInitMatrix d lamL = lamL • (1 : Matrix (Fin d) (Fin d) ℝ) := by rfl

/-- Rank-one ridge design matrix update `A + e eᵀ` for context embedding `e : Fin d → ℝ`. -/
def linUCBUpdateMatrix {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (e : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ := A + Matrix.vecMulVec e e

/-- Unfolding equation for `linUCBUpdateMatrix`. -/
theorem linUCBUpdateMatrix_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (e : Fin d → ℝ) :
    linUCBUpdateMatrix A e = A + Matrix.vecMulVec e e := by rfl

/-- Linear response accumulator update `b + r • e` for observed agreement indicator `r : ℝ`. -/
def linUCBUpdateVec {d : ℕ} (b e : Fin d → ℝ) (r : ℝ) : Fin d → ℝ := b + r • e

/-- Unfolding equation for `linUCBUpdateVec`. -/
theorem linUCBUpdateVec_def {d : ℕ} (b e : Fin d → ℝ) (r : ℝ) :
    linUCBUpdateVec b e r = b + r • e := by rfl

/-- Estimated contextual confidence `q(e) = eᵀ A⁻¹ b`. -/
noncomputable def linUCBMean {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (b e : Fin d → ℝ) : ℝ :=
  dotProduct e (A⁻¹ *ᵥ b)

/-- Unfolding equation for `linUCBMean`. -/
theorem linUCBMean_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (b e : Fin d → ℝ) :
    linUCBMean A b e = dotProduct e (A⁻¹ *ᵥ b) := by rfl

/-- LinUCB exploration confidence radius `C(e) = α * √(eᵀ A⁻¹ e)`. -/
noncomputable def linUCBRadius {d : ℕ} (alpha : ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (e : Fin d → ℝ) : ℝ := alpha * Real.sqrt (dotProduct e (A⁻¹ *ᵥ e))

/-- Unfolding equation for `linUCBRadius`. -/
theorem linUCBRadius_def {d : ℕ} (alpha : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) (e : Fin d → ℝ) :
    linUCBRadius alpha A e = alpha * Real.sqrt (dotProduct e (A⁻¹ *ᵥ e)) := by rfl

/-- Unclipped LinUCB lower confidence bound `θ(e) = q(e) - C(e)`. -/
noncomputable def linUCBRawLCB {d : ℕ} (alpha : ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (b e : Fin d → ℝ) : ℝ := linUCBMean A b e - linUCBRadius alpha A e

/-- Unfolding equation for `linUCBRawLCB`. -/
theorem linUCBRawLCB_def {d : ℕ} (alpha : ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (b e : Fin d → ℝ) : linUCBRawLCB alpha A b e = linUCBMean A b e - linUCBRadius alpha A e := by
  rfl

/-- Projection of a real scalar onto the closed unit interval `[0, 1]`. -/
def clipUnit (x : ℝ) : ℝ := max 0 (min 1 x)

/-- Unfolding equation for `clipUnit`. -/
theorem clipUnit_def (x : ℝ) : clipUnit x = max 0 (min 1 x) := by rfl

/-- `clipUnit x` always lies in `[0, 1]`. -/
theorem clipUnit_mem_Icc (x : ℝ) : clipUnit x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [clipUnit_def, Set.mem_Icc]
  exact ⟨le_max_left 0 (min 1 x), max_le (by norm_num) (min_le_left 1 x)⟩

/-- `clipUnit` is the identity on `[0, 1]`. -/
@[simp]
theorem clipUnit_eq_self {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : clipUnit x = x := by
  rw [clipUnit_def, min_eq_right hx.2, max_eq_right hx.1]

/-- Clipped LinUCB lower confidence bound in `[0, 1]`. -/
noncomputable def linUCBClippedLCB {d : ℕ} (alpha : ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (b e : Fin d → ℝ) : ℝ := clipUnit (linUCBRawLCB alpha A b e)

/-- Unfolding equation for `linUCBClippedLCB`. -/
theorem linUCBClippedLCB_def {d : ℕ} (alpha : ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (b e : Fin d → ℝ) : linUCBClippedLCB alpha A b e = clipUnit (linUCBRawLCB alpha A b e) := by
  rfl

/-- `linUCBClippedLCB` always takes values in `[0, 1]`. -/
theorem linUCBClippedLCB_mem_Icc {d : ℕ} (alpha : ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (b e : Fin d → ℝ) : linUCBClippedLCB alpha A b e ∈ Set.Icc (0 : ℝ) 1 := by
  rw [linUCBClippedLCB_def]; exact clipUnit_mem_Icc _

/-- For `0 < lamL`, the initial ridge design matrix `λ_L • I_d` is positive definite. -/
theorem posDef_linUCBInitMatrix (d : ℕ) {lamL : ℝ} (hlam : 0 < lamL) :
    (linUCBInitMatrix d lamL).PosDef := by
  rw [linUCBInitMatrix_def]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr
    (Matrix.isSymm_one.smul lamL)) fun x hx ↦ ?_
  obtain ⟨i, hxi⟩ := Function.ne_iff.mp hx
  have hsum := Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hxi⟩
  simp only [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_pos hlam hsum

/-- The outer product `vecMulVec e e` of any real vector `e` with itself is positive
semidefinite. -/
theorem posSemidef_vecMulVec_self {d : ℕ} (e : Fin d → ℝ) :
    (Matrix.vecMulVec e e).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]; ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
  · have hquad : star x ⬝ᵥ (Matrix.vecMulVec e e *ᵥ x) = (dotProduct x e) * (dotProduct e x) := by
      simp only [star_trivial, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hquad, dotProduct_comm e x]; exact mul_self_nonneg _

/-- Updating a positive-definite design matrix `A` by `vecMulVec e e` preserves positive
definiteness. -/
theorem posDef_linUCBUpdateMatrix {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (e : Fin d → ℝ) : (linUCBUpdateMatrix A e).PosDef := by
  rw [linUCBUpdateMatrix_def]; exact hA.add_posSemidef (posSemidef_vecMulVec_self e)

/-- Updating a positive-definite design matrix `A` yields an invertible matrix unit. -/
theorem isUnit_linUCBUpdateMatrix {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (e : Fin d → ℝ) : IsUnit (linUCBUpdateMatrix A e) :=
  (posDef_linUCBUpdateMatrix hA e).isUnit

/-- If `A` is positive definite, then `A⁻¹` is positive definite, `eᵀ A⁻¹ e` is nonnegative for
every `e` (guarding `Real.sqrt`), and strictly positive when `e ≠ 0`. -/
theorem posDef_inv_of_posDef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (e : Fin d → ℝ) :
    A⁻¹.PosDef ∧ 0 ≤ dotProduct e (A⁻¹ *ᵥ e) ∧ (e ≠ 0 → 0 < dotProduct e (A⁻¹ *ᵥ e)) := by
  have hinv : A⁻¹.PosDef := hA.inv
  exact ⟨hinv, by simpa using hinv.posSemidef.dotProduct_mulVec_nonneg e,
    fun he ↦ by simpa using hinv.dotProduct_mulVec_pos he⟩

/-- For `0 ≤ alpha`, the LinUCB confidence radius is nonnegative. -/
theorem linUCBRadius_nonneg {d : ℕ} {alpha : ℝ} (halpha : 0 ≤ alpha)
    (A : Matrix (Fin d) (Fin d) ℝ) (e : Fin d → ℝ) : 0 ≤ linUCBRadius alpha A e := by
  rw [linUCBRadius_def]; exact mul_nonneg halpha (Real.sqrt_nonneg _)

/-- For `0 ≤ alpha`, the raw lower confidence bound is at most the mean estimate. -/
theorem linUCBRawLCB_le_linUCBMean {d : ℕ} {alpha : ℝ} (halpha : 0 ≤ alpha)
    (A : Matrix (Fin d) (Fin d) ℝ) (b e : Fin d → ℝ) :
    linUCBRawLCB alpha A b e ≤ linUCBMean A b e := by
  rw [linUCBRawLCB_def]; linarith [linUCBRadius_nonneg halpha A e]

/-- For `0 < alpha`, `A.PosDef`, and `e ≠ 0`, the exploration radius is strictly positive and the
raw lower confidence bound is strictly less than the mean estimate. -/
theorem linUCBRawLCB_lt_linUCBMean {d : ℕ} {alpha : ℝ} (halpha : 0 < alpha)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (b : Fin d → ℝ) {e : Fin d → ℝ}
    (he : e ≠ 0) : linUCBRawLCB alpha A b e < linUCBMean A b e := by
  have hpos : 0 < linUCBRadius alpha A e := by
    rw [linUCBRadius_def]
    exact mul_pos halpha (Real.sqrt_pos.mpr ((posDef_inv_of_posDef hA e).2.2 he))
  rw [linUCBRawLCB_def]; linarith

/-- Exact ridge normal equation: when `A.PosDef`, `thetaHat := A⁻¹ *ᵥ b` satisfies
`A *ᵥ thetaHat = b` and `linUCBMean A b e = dotProduct thetaHat e`. -/
theorem linUCBMean_eq_inner_ridgeSolution {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (b e : Fin d → ℝ) :
    let thetaHat : Fin d → ℝ := A⁻¹ *ᵥ b
    A *ᵥ thetaHat = b ∧ linUCBMean A b e = dotProduct thetaHat e := by
  dsimp only
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  exact ⟨by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec],
    by rw [linUCBMean_def, dotProduct_comm]⟩

/-! ### 2. Laplace Smoothing Regularization -/

/-- Logarithmic Laplace-smoothed lower confidence bound
`(barL * N + λ_R * log(t + 1) / 2) / (N + λ_R * log(t + 1))`. -/
noncomputable def laplaceRegularizedLCB (barL : ℝ) (N : ℕ) (lamR : ℝ) (t : ℕ) : ℝ :=
  (barL * (N : ℝ) + lamR * Real.log ((t : ℝ) + 1) / 2) /
    ((N : ℝ) + lamR * Real.log ((t : ℝ) + 1))

/-- Unfolding equation for `laplaceRegularizedLCB`. -/
theorem laplaceRegularizedLCB_def (barL : ℝ) (N : ℕ) (lamR : ℝ) (t : ℕ) :
    laplaceRegularizedLCB barL N lamR t =
      (barL * (N : ℝ) + lamR * Real.log ((t : ℝ) + 1) / 2) /
        ((N : ℝ) + lamR * Real.log ((t : ℝ) + 1)) := by rfl

/-- For `0 < lamR` and `1 ≤ t`, the denominator `N + λ_R * log(t + 1)` of
`laplaceRegularizedLCB` is strictly positive. -/
theorem laplaceRegularizedLCB_denom_pos (N : ℕ) {lamR : ℝ} (hlam : 0 < lamR) {t : ℕ}
    (ht : 1 ≤ t) : 0 < (N : ℝ) + lamR * Real.log ((t : ℝ) + 1) := by
  have ht1 : (1 : ℝ) < (t : ℝ) + 1 := by linarith [Nat.one_le_cast (α := ℝ).mpr ht]
  linarith [mul_pos hlam (Real.log_pos ht1), Nat.cast_nonneg (α := ℝ) N]

/-- For `barL ∈ [0, 1]`, `0 < lamR`, and `1 ≤ t`, `laplaceRegularizedLCB` lies strictly in
`(0, 1)`. -/
theorem laplaceRegularizedLCB_mem_Ioo {barL : ℝ} (hbar : barL ∈ Set.Icc (0 : ℝ) 1) (N : ℕ)
    {lamR : ℝ} (hlam : 0 < lamR) {t : ℕ} (ht : 1 ≤ t) :
    laplaceRegularizedLCB barL N lamR t ∈ Set.Ioo (0 : ℝ) 1 := by
  have ht1 : (1 : ℝ) < (t : ℝ) + 1 := by linarith [Nat.one_le_cast (α := ℝ).mpr ht]
  have hpen : 0 < lamR * Real.log ((t : ℝ) + 1) := mul_pos hlam (Real.log_pos ht1)
  have hden := laplaceRegularizedLCB_denom_pos N hlam ht
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  rw [laplaceRegularizedLCB_def, Set.mem_Ioo]
  refine ⟨div_pos (by linarith [mul_nonneg hbar.1 hN]) hden, (div_lt_one hden).mpr ?_⟩
  linarith [mul_le_mul_of_nonneg_right hbar.2 hN]

/-- For `barL ∈ [0, 1]`, `0 < lamR`, and `1 ≤ t`, `laplaceRegularizedLCB` lies in `[0, 1]`. -/
theorem laplaceRegularizedLCB_mem_Icc {barL : ℝ} (hbar : barL ∈ Set.Icc (0 : ℝ) 1) (N : ℕ)
    {lamR : ℝ} (hlam : 0 < lamR) {t : ℕ} (ht : 1 ≤ t) :
    laplaceRegularizedLCB barL N lamR t ∈ Set.Icc (0 : ℝ) 1 :=
  Set.Ioo_subset_Icc_self (laplaceRegularizedLCB_mem_Ioo hbar N hlam ht)

/-- When `N = 0`, `0 < lamR`, and `1 ≤ t`, `laplaceRegularizedLCB` evaluates to the uniform
Beta(1, 1) prior mean `1 / 2`. -/
theorem laplaceRegularizedLCB_zero_pulls (barL : ℝ) {lamR : ℝ} (hlam : 0 < lamR) {t : ℕ}
    (ht : 1 ≤ t) : laplaceRegularizedLCB barL 0 lamR t = 1 / 2 := by
  have ht1 : (1 : ℝ) < (t : ℝ) + 1 := by linarith [Nat.one_le_cast (α := ℝ).mpr ht]
  have hlog : Real.log ((t : ℝ) + 1) ≠ 0 := (Real.log_pos ht1).ne'
  have hlam' : lamR ≠ 0 := hlam.ne'
  rw [laplaceRegularizedLCB_def]; simp only [Nat.cast_zero, mul_zero, zero_add]; field_simp

/-- Exact shrinkage identity toward `1 / 2` for `laplaceRegularizedLCB`. -/
theorem abs_laplaceRegularizedLCB_sub_le (barL : ℝ) (N : ℕ) {lamR : ℝ} (hlam : 0 < lamR)
    {t : ℕ} (ht : 1 ≤ t) :
    |laplaceRegularizedLCB barL N lamR t - barL| =
      (lamR * Real.log ((t : ℝ) + 1) / ((N : ℝ) + lamR * Real.log ((t : ℝ) + 1))) *
        |1 / 2 - barL| := by
  have ht1 : (1 : ℝ) < (t : ℝ) + 1 := by linarith [Nat.one_le_cast (α := ℝ).mpr ht]
  have hpen : 0 < lamR * Real.log ((t : ℝ) + 1) := mul_pos hlam (Real.log_pos ht1)
  have hden := laplaceRegularizedLCB_denom_pos N hlam ht
  have hden_ne := hden.ne'
  have hid : laplaceRegularizedLCB barL N lamR t - barL =
      (lamR * Real.log ((t : ℝ) + 1) / ((N : ℝ) + lamR * Real.log ((t : ℝ) + 1))) *
        (1 / 2 - barL) := by
    rw [laplaceRegularizedLCB_def]; field_simp; ring
  rw [hid, abs_mul, abs_of_pos (div_pos hpen hden)]

/-! ### 3. Cost-Minimizing Subset Selection Oracle -/

/-- Total query cost `∑ i ∈ A, rho i * H i` of querying model subset `A`. -/
def subsetQueryCost {ι : Type*} (A : Finset ι) (rho H : ι → ℝ) : ℝ := ∑ i ∈ A, rho i * H i

/-- Unfolding equation for `subsetQueryCost`. -/
theorem subsetQueryCost_def {ι : Type*} (A : Finset ι) (rho H : ι → ℝ) :
    subsetQueryCost A rho H = ∑ i ∈ A, rho i * H i := by rfl

/-- Query cost on `A` is nonnegative when per-model query costs `rho i * H i` are nonnegative on
`A`. -/
theorem subsetQueryCost_nonneg {ι : Type*} {A : Finset ι} {rho H : ι → ℝ}
    (hcost : ∀ i ∈ A, 0 ≤ rho i * H i) : 0 ≤ subsetQueryCost A rho H := by
  rw [subsetQueryCost_def]; exact Finset.sum_nonneg hcost

/-- Query cost is monotone under subset inclusion when per-model query costs are nonnegative. -/
theorem subsetQueryCost_mono {ι : Type*} {A B : Finset ι} (hAB : A ⊆ B)
    {rho H : ι → ℝ} (hcost : ∀ i ∈ B, 0 ≤ rho i * H i) :
    subsetQueryCost A rho H ≤ subsetQueryCost B rho H := by
  classical
  rw [subsetQueryCost_def, subsetQueryCost_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg hAB fun i hi _ ↦ hcost i hi

/-- Feasibility of a model subset `A ⊆ Fin K`: cardinality at least `kMin` and subset confidence
`subsetConfidence A L w` at least `delta`. -/
def IsFeasibleSubset {K : ℕ} (L w : Fin K → ℝ) (delta : ℝ) (kMin : ℕ)
    (A : Finset (Fin K)) : Prop :=
  kMin ≤ A.card ∧ delta ≤ subsetConfidence A L w

/-- Characterization of `IsFeasibleSubset`. -/
@[simp]
theorem isFeasibleSubset_iff {K : ℕ} (L w : Fin K → ℝ) (delta : ℝ) (kMin : ℕ)
    (A : Finset (Fin K)) :
    IsFeasibleSubset L w delta kMin A ↔ kMin ≤ A.card ∧ delta ≤ subsetConfidence A L w :=
  Iff.rfl

private noncomputable def feasibleSubsets {K : ℕ} (L w : Fin K → ℝ) (delta : ℝ)
    (kMin : ℕ) : Finset (Finset (Fin K)) := by
  classical
  exact (Finset.univ : Finset (Fin K)).powerset.filter (IsFeasibleSubset L w delta kMin)

private lemma mem_feasibleSubsets_iff {K : ℕ} {L w : Fin K → ℝ} {delta : ℝ} {kMin : ℕ}
    {A : Finset (Fin K)} :
    A ∈ feasibleSubsets L w delta kMin ↔ IsFeasibleSubset L w delta kMin A := by
  classical
  simp [feasibleSubsets]

/-- Cost-minimizing subset selection oracle over `Fin K`: chooses a minimum-cost subset among
those satisfying `IsFeasibleSubset L w delta kMin`, defaulting to `Finset.univ` if no feasible
subset exists. -/
noncomputable def selectOptimalSubset {K : ℕ} (rho H L w : Fin K → ℝ) (delta : ℝ)
    (kMin : ℕ) : Finset (Fin K) := by
  classical
  exact if h : (feasibleSubsets L w delta kMin).Nonempty then
    (Finset.exists_min_image (feasibleSubsets L w delta kMin)
      (fun A ↦ subsetQueryCost A rho H) h).choose
  else Finset.univ

/-- If no subset satisfies `IsFeasibleSubset L w delta kMin`, `selectOptimalSubset` defaults to
querying `Finset.univ`. -/
theorem selectOptimalSubset_eq_univ_of_empty {K : ℕ} (rho H L w : Fin K → ℝ) (delta : ℝ)
    (kMin : ℕ) (hempty : ¬ ∃ A : Finset (Fin K), IsFeasibleSubset L w delta kMin A) :
    selectOptimalSubset rho H L w delta kMin = Finset.univ := by
  have hnot : ¬ (feasibleSubsets L w delta kMin).Nonempty :=
    fun ⟨A, hA⟩ ↦ hempty ⟨A, mem_feasibleSubsets_iff.mp hA⟩
  classical
  simp [selectOptimalSubset, hnot]

/-- Optimality specification of `selectOptimalSubset`: whenever at least one feasible subset
exists, the selected subset is feasible and achieves minimum `subsetQueryCost` among all feasible
subsets. -/
theorem selectOptimalSubset_spec {K : ℕ} (rho H L w : Fin K → ℝ) (delta : ℝ) (kMin : ℕ)
    (hex : ∃ A : Finset (Fin K), IsFeasibleSubset L w delta kMin A) :
    IsFeasibleSubset L w delta kMin (selectOptimalSubset rho H L w delta kMin) ∧
      ∀ B : Finset (Fin K), IsFeasibleSubset L w delta kMin B →
        subsetQueryCost (selectOptimalSubset rho H L w delta kMin) rho H ≤
          subsetQueryCost B rho H := by
  obtain ⟨A₀, hA₀⟩ := hex
  have hne : (feasibleSubsets L w delta kMin).Nonempty := ⟨A₀, mem_feasibleSubsets_iff.mpr hA₀⟩
  classical
  have hsel : selectOptimalSubset rho H L w delta kMin =
      (Finset.exists_min_image (feasibleSubsets L w delta kMin)
        (fun A ↦ subsetQueryCost A rho H) hne).choose := by simp [selectOptimalSubset, hne]
  have hspec := (Finset.exists_min_image (feasibleSubsets L w delta kMin)
    (fun A ↦ subsetQueryCost A rho H) hne).choose_spec
  rw [hsel]
  exact ⟨mem_feasibleSubsets_iff.mp hspec.1,
    fun B hB ↦ hspec.2 B (mem_feasibleSubsets_iff.mpr hB)⟩

/-- Unconditional query-cost upper bound: under nonnegative per-model token costs,
`selectOptimalSubset` never costs more than querying `Finset.univ`. -/
theorem selectOptimalSubset_cost_le_univ {K : ℕ} (rho H L w : Fin K → ℝ) (delta : ℝ)
    (kMin : ℕ) (hcost : ∀ i : Fin K, 0 ≤ rho i * H i) :
    subsetQueryCost (selectOptimalSubset rho H L w delta kMin) rho H ≤
      subsetQueryCost (Finset.univ : Finset (Fin K)) rho H :=
  subsetQueryCost_mono (Finset.subset_univ _) fun i _ ↦ hcost i

/-- Unconditional cardinality floor: whenever `kMin ≤ K`, `selectOptimalSubset` selects at least
`kMin` models regardless of whether a feasible subset exists or the full-ensemble fallback
triggers. -/
theorem selectOptimalSubset_card_ge_kMin {K : ℕ} (rho H L w : Fin K → ℝ) (delta : ℝ)
    {kMin : ℕ} (hk : kMin ≤ K) : kMin ≤ (selectOptimalSubset rho H L w delta kMin).card := by
  by_cases hex : ∃ A : Finset (Fin K), IsFeasibleSubset L w delta kMin A
  · exact ((selectOptimalSubset_spec rho H L w delta kMin hex).1).1
  · rw [selectOptimalSubset_eq_univ_of_empty rho H L w delta kMin hex, Finset.card_univ,
      Fintype.card_fin]
    exact hk

/-- End-to-end subset accuracy guarantee: when per-model outputs `Y i` are conditionally
independent, weights `w` are nonnegative, and `0 ≤ L i ≤ P.real {ω | Y i ω = yStar}` for every
`i : Fin K`, if at least one feasible subset exists, then weighted majority voting over
`selectOptimalSubset rho H L w delta kMin` recovers `yStar` with probability at least `delta`. -/
theorem selectOptimalSubset_prob_correct_ge_delta
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {K M : ℕ} [NeZero M] (rho H L w : Fin K → ℝ) (delta : ℝ) (kMin : ℕ)
    (Y : Fin K → Ω → Fin M) (yStar : Fin M)
    (hY_meas : ∀ i : Fin K, Measurable (Y i)) (hIndep : ProbabilityTheory.iIndepFun Y P)
    (hw : ∀ i : Fin K, 0 ≤ w i) (hL_nonneg : ∀ i : Fin K, 0 ≤ L i)
    (hL_le : ∀ i : Fin K, L i ≤ P.real {ω | Y i ω = yStar})
    (hex : ∃ B : Finset (Fin K), IsFeasibleSubset L w delta kMin B) :
    delta ≤ P.real {ω |
      weightedMajorityVote (selectOptimalSubset rho H L w delta kMin) w
        (fun i ↦ Y i ω) = yStar} := by
  set A_t := selectOptimalSubset rho H L w delta kMin
  exact ((selectOptimalSubset_spec rho H L w delta kMin hex).1).2.trans
    (subsetConfidence_le_prob_weightedMajorityVote A_t w L Y yStar
      (fun i _ ↦ hY_meas i) hIndep (fun i _ ↦ hw i) (fun i _ ↦ hL_nonneg i)
      (fun i _ ↦ hL_le i))

/-! ### 4. Baseline Online Majority Voting & CaMVo Online Transitions and Invariants -/

/-- Online tracker for full-ensemble weighted majority voting across `Fin K` models, recording
cumulative query counts, consensus match counts, and empirical voting weights. -/
structure BaselineTracker (K : ℕ) where
  /-- Number of rounds in which model `i` has been queried. -/
  pullCount : Fin K → ℕ
  /-- Number of rounds in which model `i` agreed with the ensemble prediction. -/
  matchCount : Fin K → ℕ
  /-- Current empirical accuracy voting weight of model `i`. -/
  weight : Fin K → ℝ

/-- Initial full-ensemble tracker with zero counts and uniform unit weights. -/
def baselineInit (K : ℕ) : BaselineTracker K := ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1⟩

/-- Unfolding equation for `baselineInit`. -/
theorem baselineInit_def (K : ℕ) :
    baselineInit K = ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1⟩ := by rfl

/-- Single-round full-ensemble weighted majority vote prediction on `y : Fin K → Fin M`. -/
noncomputable def baselinePredict {K M : ℕ} [NeZero M] (tr : BaselineTracker K)
    (y : Fin K → Fin M) : Fin M := weightedMajorityVote Finset.univ tr.weight y

/-- Unfolding equation for `baselinePredict`. -/
theorem baselinePredict_def {K M : ℕ} [NeZero M] (tr : BaselineTracker K)
    (y : Fin K → Fin M) :
    baselinePredict tr y = weightedMajorityVote Finset.univ tr.weight y := by rfl

/-- Single-round online transition of the full-ensemble baseline voter on model outputs `y`. -/
noncomputable def baselineStep {K M : ℕ} [NeZero M] (tr : BaselineTracker K)
    (y : Fin K → Fin M) : BaselineTracker K :=
  let yHat := baselinePredict tr y
  let newPull : Fin K → ℕ := fun i ↦ tr.pullCount i + 1
  let newMatch : Fin K → ℕ := fun i ↦ tr.matchCount i + if y i = yHat then 1 else 0
  ⟨newPull, newMatch, fun i ↦ (newMatch i : ℝ) / (newPull i : ℝ)⟩

/-- Unfolding equation for `baselineStep`. -/
theorem baselineStep_def {K M : ℕ} [NeZero M] (tr : BaselineTracker K)
    (y : Fin K → Fin M) :
    baselineStep tr y =
      let yHat := baselinePredict tr y
      let newPull : Fin K → ℕ := fun i ↦ tr.pullCount i + 1
      let newMatch : Fin K → ℕ := fun i ↦ tr.matchCount i + if y i = yHat then 1 else 0
      ⟨newPull, newMatch, fun i ↦ (newMatch i : ℝ) / (newPull i : ℝ)⟩ := by rfl

/-- Multi-round execution of `baselineStep` across a list of round observation profiles. -/
noncomputable def baselineRun {K M : ℕ} [NeZero M] (tr : BaselineTracker K)
    (ys : List (Fin K → Fin M)) : BaselineTracker K := ys.foldl baselineStep tr

/-- Unfolding equation for `baselineRun`. -/
theorem baselineRun_def {K M : ℕ} [NeZero M] (tr : BaselineTracker K)
    (ys : List (Fin K → Fin M)) :
    baselineRun tr ys = ys.foldl baselineStep tr := by rfl

/-- `baselineInit` satisfies `matchCount i ≤ pullCount i` and `weight i ∈ [0, 1]` for all `i`. -/
theorem baselineInit_empAccuracy_mem_Icc (K : ℕ) (i : Fin K) :
    (baselineInit K).matchCount i ≤ (baselineInit K).pullCount i ∧
      (baselineInit K).weight i ∈ Set.Icc (0 : ℝ) 1 := by simp [baselineInit]

/-- `baselineStep` preserves `matchCount i ≤ pullCount i` and `weight i ∈ [0, 1]`. -/
theorem baselineStep_empAccuracy_mem_Icc {K M : ℕ} [NeZero M] (tr : BaselineTracker K)
    (y : Fin K → Fin M) (hcnt : ∀ i : Fin K, tr.matchCount i ≤ tr.pullCount i) (i : Fin K) :
    (baselineStep tr y).matchCount i ≤ (baselineStep tr y).pullCount i ∧
      (baselineStep tr y).weight i ∈ Set.Icc (0 : ℝ) 1 := by
  have hle : (baselineStep tr y).matchCount i ≤ (baselineStep tr y).pullCount i := by
    have hci := hcnt i; dsimp [baselineStep]; split_ifs <;> omega
  have hpos : 0 < ((baselineStep tr y).pullCount i : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  refine ⟨hle, ?_⟩
  have hmem : ((baselineStep tr y).matchCount i : ℝ) / ((baselineStep tr y).pullCount i : ℝ) ∈
      Set.Icc 0 1 := ⟨div_nonneg (Nat.cast_nonneg _) hpos.le,
        (div_le_one hpos).mpr (Nat.cast_le.mpr hle)⟩
  exact hmem

/-- Across arbitrary multi-round runs `baselineRun`, `matchCount i ≤ pullCount i` and
`weight i ∈ [0, 1]` hold at every round. -/
theorem baselineRun_empAccuracy_mem_Icc {K M : ℕ} [NeZero M] (tr : BaselineTracker K)
    (ys : List (Fin K → Fin M)) (hcnt : ∀ i : Fin K, tr.matchCount i ≤ tr.pullCount i)
    (hw : ∀ i : Fin K, tr.weight i ∈ Set.Icc (0 : ℝ) 1) :
    ∀ i : Fin K, (baselineRun tr ys).matchCount i ≤ (baselineRun tr ys).pullCount i ∧
      (baselineRun tr ys).weight i ∈ Set.Icc (0 : ℝ) 1 := by
  induction ys generalizing tr with
  | nil => exact fun i ↦ ⟨hcnt i, hw i⟩
  | cons y ys ih =>
    have hstep := baselineStep_empAccuracy_mem_Icc tr y hcnt
    exact ih (baselineStep tr y) (fun i ↦ (hstep i).1) (fun i ↦ (hstep i).2)

/-! ### 4a. Historical-Score Method-of-Moments Beta Update with Variance Floor -/

/-- Empirical mean `(1 / n) * ∑ q_k` of a list of historical confidence scores (`0` if empty). -/
noncomputable def listSampleMean (qs : List ℝ) : ℝ :=
  if qs.isEmpty then 0 else qs.sum / (qs.length : ℝ)

/-- Unfolding equation for `listSampleMean`. -/
theorem listSampleMean_def (qs : List ℝ) :
    listSampleMean qs = if qs.isEmpty then 0 else qs.sum / (qs.length : ℝ) := by rfl

/-- Uncorrected empirical variance `(1 / n) * ∑ (q_k - mean)^2` of a list of historical
confidence scores (`0` if empty). -/
noncomputable def listSampleVariance (qs : List ℝ) : ℝ :=
  if qs.isEmpty then 0
  else (qs.map (fun q ↦ (q - listSampleMean qs) ^ 2)).sum / (qs.length : ℝ)

/-- Unfolding equation for `listSampleVariance`. -/
theorem listSampleVariance_def (qs : List ℝ) :
    listSampleVariance qs =
      if qs.isEmpty then 0
      else (qs.map (fun q ↦ (q - listSampleMean qs) ^ 2)).sum / (qs.length : ℝ) := by rfl

/-- For nonempty `qs`, `listSampleMean qs` agrees with `ProbabilityTheory.finsetSampleMean` over
`Fin qs.length`. -/
theorem listSampleMean_eq_finsetSampleMean {qs : List ℝ} (hqs : qs ≠ []) :
    listSampleMean qs =
      ProbabilityTheory.finsetSampleMean (Finset.univ : Finset (Fin qs.length))
        (fun k ↦ qs[k]) := by
  have hemp : qs.isEmpty = false := List.isEmpty_eq_false_iff.mpr hqs
  rw [listSampleMean_def, hemp]
  simp [ProbabilityTheory.finsetSampleMean_apply, Fin.sum_univ_getElem]

private theorem list_map_sum_eq_fin_sum (qs : List ℝ) (f : ℝ → ℝ) :
    (qs.map f).sum = ∑ k : Fin qs.length, f qs[k] := by
  induction qs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Fin.sum_univ_succ]
    simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_succ,
      List.getElem_cons_zero, List.getElem_cons_succ]
    rw [ih]; simp only [Fin.getElem_fin]

/-- For nonempty `qs`, `listSampleVariance qs` agrees with `sampleVariance` over
`Fin qs.length`. -/
theorem listSampleVariance_eq_sampleVariance {qs : List ℝ} (hqs : qs ≠ []) :
    listSampleVariance qs =
      sampleVariance (Finset.univ : Finset (Fin qs.length)) (fun k ↦ qs[k]) := by
  have hemp : qs.isEmpty = false := List.isEmpty_eq_false_iff.mpr hqs
  rw [listSampleVariance_def, hemp, sampleVariance_def]
  simp only [Bool.false_eq_true, ↓reduceIte, Finset.card_univ, Fintype.card_fin,
    ← listSampleMean_eq_finsetSampleMean hqs, list_map_sum_eq_fin_sum]

/-- `listSampleVariance qs` is always nonnegative. -/
theorem listSampleVariance_nonneg (qs : List ℝ) : 0 ≤ listSampleVariance qs := by
  rw [listSampleVariance_def]
  split_ifs
  · exact le_rfl
  · refine div_nonneg (List.sum_nonneg fun y hy ↦ ?_) (Nat.cast_nonneg _)
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hy
    exact sq_nonneg _

/-- Variance floor `max ε v` clipping small empirical variances below `ε > 0` for numerical
stability. -/
def flooredVariance (eps v : ℝ) : ℝ := max eps v

/-- Unfolding equation for `flooredVariance`. -/
theorem flooredVariance_def (eps v : ℝ) : flooredVariance eps v = max eps v := by rfl

/-- When `0 < eps`, `flooredVariance eps v` is strictly positive. -/
theorem flooredVariance_pos {eps : ℝ} (heps : 0 < eps) (v : ℝ) :
    0 < flooredVariance eps v := by
  rw [flooredVariance_def]; exact lt_max_of_lt_left heps

/-- `flooredVariance eps v` bounds `v` from above. -/
theorem le_flooredVariance (eps v : ℝ) : v ≤ flooredVariance eps v := by
  rw [flooredVariance_def]; exact le_max_right eps v

/-- `flooredVariance eps v` bounds `eps` from above. -/
theorem eps_le_flooredVariance (eps v : ℝ) : eps ≤ flooredVariance eps v := by
  rw [flooredVariance_def]; exact le_max_left eps v

/-- Method-of-moments Beta shape parameter update computed internally from historical score log
`qs` with numerical variance floor `eps > 0`, retaining `(curAlpha, curBeta)` when `qs` is empty
or when the resulting concentration `ν ≤ 0` fails positivity. -/
noncomputable def betaMoMUpdateFromScores (eps : ℝ) (qs : List ℝ)
    (curAlpha curBeta : ℝ) : ℝ × ℝ :=
  if qs.isEmpty then (curAlpha, curBeta)
  else
    let m := listSampleMean qs
    let v := flooredVariance eps (listSampleVariance qs)
    let a := momAlpha m v
    let b := momBeta m v
    if 0 < a ∧ 0 < b then (a, b) else (curAlpha, curBeta)

/-- Unfolding equation for `betaMoMUpdateFromScores`. -/
theorem betaMoMUpdateFromScores_def (eps : ℝ) (qs : List ℝ) (curAlpha curBeta : ℝ) :
    betaMoMUpdateFromScores eps qs curAlpha curBeta =
      if qs.isEmpty then (curAlpha, curBeta)
      else
        let m := listSampleMean qs
        let v := flooredVariance eps (listSampleVariance qs)
        let a := momAlpha m v
        let b := momBeta m v
        if 0 < a ∧ 0 < b then (a, b) else (curAlpha, curBeta) := by rfl

/-- `betaMoMUpdateFromScores` preserves strict positivity of both Beta shape parameters
unconditionally. -/
theorem betaMoMUpdateFromScores_pos (eps : ℝ) (qs : List ℝ) {curAlpha curBeta : ℝ}
    (ha : 0 < curAlpha) (hb : 0 < curBeta) :
    0 < (betaMoMUpdateFromScores eps qs curAlpha curBeta).1 ∧
      0 < (betaMoMUpdateFromScores eps qs curAlpha curBeta).2 := by
  rw [betaMoMUpdateFromScores_def]
  cases hemp : qs.isEmpty
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs with h2
    · exact h2
    · exact ⟨ha, hb⟩
  · simp [ha, hb]

/-- When `qs ≠ []`, `0 < eps`, `listSampleMean qs ∈ (0, 1)`, and the floored variance satisfies
`flooredVariance eps (listSampleVariance qs) < m * (1 - m)`, `betaMoMUpdateFromScores` evaluates
directly to `(momAlpha m v, momBeta m v)`. -/
theorem betaMoMUpdateFromScores_eq_mom {eps : ℝ} (heps : 0 < eps) {qs : List ℝ} (hqs : qs ≠ [])
    (curAlpha curBeta : ℝ) (hm : listSampleMean qs ∈ Set.Ioo (0 : ℝ) 1)
    (hvm : flooredVariance eps (listSampleVariance qs) <
      listSampleMean qs * (1 - listSampleMean qs)) :
    betaMoMUpdateFromScores eps qs curAlpha curBeta =
      (momAlpha (listSampleMean qs) (flooredVariance eps (listSampleVariance qs)),
        momBeta (listSampleMean qs) (flooredVariance eps (listSampleVariance qs))) := by
  have hemp : qs.isEmpty = false := List.isEmpty_eq_false_iff.mpr hqs
  have hv0 : 0 < flooredVariance eps (listSampleVariance qs) :=
    flooredVariance_pos heps _
  have ha : 0 < momAlpha (listSampleMean qs) (flooredVariance eps (listSampleVariance qs)) :=
    momAlpha_pos hm.1 hv0 hvm
  have hb : 0 < momBeta (listSampleMean qs) (flooredVariance eps (listSampleVariance qs)) :=
    momBeta_pos hm.2 hv0 hvm
  rw [betaMoMUpdateFromScores_def, hemp]
  simp [ha, hb]

/-- For any score log `qs` in `(0, 1)` taking at least two distinct values, if `0 < eps` and
`eps < listSampleMean qs * (1 - listSampleMean qs)`, then `betaMoMUpdateFromScores` evaluates to
the variance-floored method-of-moments estimates `(momAlpha m v, momBeta m v)`. -/
theorem betaMoMUpdateFromScores_eq_mom_of_samples {eps : ℝ} (heps : 0 < eps) {qs : List ℝ}
    (hq : ∀ q ∈ qs, q ∈ Set.Ioo (0 : ℝ) 1) (hneq : ∃ q₁ ∈ qs, ∃ q₂ ∈ qs, q₁ ≠ q₂)
    (heps_lt : eps < listSampleMean qs * (1 - listSampleMean qs)) (curAlpha curBeta : ℝ) :
    betaMoMUpdateFromScores eps qs curAlpha curBeta =
      (momAlpha (listSampleMean qs) (flooredVariance eps (listSampleVariance qs)),
        momBeta (listSampleMean qs) (flooredVariance eps (listSampleVariance qs))) := by
  obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ := hneq
  have hne_nil : qs ≠ [] := List.ne_nil_of_mem hq₁
  obtain ⟨i₁, hi₁⟩ := List.mem_iff_getElem.mp hq₁
  obtain ⟨i₂, hi₂⟩ := List.mem_iff_getElem.mp hq₂
  let f : Fin qs.length → ℝ := fun k ↦ qs[k]
  have hf_mem : ∀ k ∈ (Finset.univ : Finset (Fin qs.length)), f k ∈ Set.Ioo (0 : ℝ) 1 :=
    fun k _ ↦ hq _ (List.getElem_mem k.2)
  have hf_neq : ∃ a ∈ (Finset.univ : Finset (Fin qs.length)),
      ∃ b ∈ (Finset.univ : Finset (Fin qs.length)), f a ≠ f b :=
    ⟨⟨i₁, hi₁.1⟩, Finset.mem_univ _, ⟨i₂, hi₂.1⟩, Finset.mem_univ _, by
      simpa [f, hi₁.2, hi₂.2] using hne⟩
  have hm : listSampleMean qs ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [listSampleMean_eq_finsetSampleMean hne_nil]
    exact finsetSampleMean_mem_Ioo ⟨⟨i₁, hi₁.1⟩, Finset.mem_univ _⟩ hf_mem
  have hv_lt : listSampleVariance qs < listSampleMean qs * (1 - listSampleMean qs) := by
    rw [listSampleMean_eq_finsetSampleMean hne_nil, listSampleVariance_eq_sampleVariance hne_nil]
    exact (sampleVariance_pos_and_lt hf_mem hf_neq).2
  exact betaMoMUpdateFromScores_eq_mom heps hne_nil curAlpha curBeta hm
    (max_lt heps_lt hv_lt)

/-- Concrete variance-floor verification on a singleton score log `[1 / 2]` whose raw empirical
variance is `0`: `flooredVariance (1 / 100)` prevents division by zero and yields `(12, 12)`. -/
theorem betaMoMUpdateFromScores_zero_var_example :
    listSampleVariance [1 / 2] = 0 ∧
      flooredVariance (1 / 100) (listSampleVariance [1 / 2]) = 1 / 100 ∧
      betaMoMUpdateFromScores (1 / 100) [1 / 2] 1 1 = (12, 12) := by
  have hm : listSampleMean [1 / 2] = 1 / 2 := by
    simp [listSampleMean_def]
  have hv : listSampleVariance [1 / 2] = 0 := by
    rw [listSampleVariance_def]; dsimp; rw [hm]; norm_num
  have hf : flooredVariance (1 / 100) (listSampleVariance [1 / 2]) = 1 / 100 := by
    rw [hv, flooredVariance_def]; norm_num
  refine ⟨hv, hf, ?_⟩
  rw [betaMoMUpdateFromScores_def, List.isEmpty_cons]
  simp only [Bool.false_eq_true, ↓reduceIte, hm, hv]
  rw [show flooredVariance (1 / 100) 0 = 1 / 100 by rw [flooredVariance_def]; norm_num]
  norm_num [momAlpha_def, momBeta_def, momPrecision_def]

/-! ### 4b. CaMVo Online State, Transitions, and Invariants -/

/-- Online tracker for Cost-aware Majority Voting across `K` models and `d`-dimensional context
embeddings, storing per-arm LinUCB matrices and vectors, query and agreement counts, empirical
accuracies, historical class-conditioned confidence score logs (`posScores` and `negScores`), and
two-component Beta shape parameters. -/
structure CaMVoTracker (K d : ℕ) where
  /-- Per-arm ridge design matrix `A_{i, t-1}`. -/
  designMatrix : Fin K → Matrix (Fin d) (Fin d) ℝ
  /-- Per-arm linear response vector `b_{i, t-1}`. -/
  responseVec : Fin K → Fin d → ℝ
  /-- Per-arm count `N_{i, t-1}` of rounds with informative (`|A_s| > 1`) updates. -/
  pullCount : Fin K → ℕ
  /-- Per-arm count of agreements with the ensemble label across informative updates. -/
  matchCount : Fin K → ℕ
  /-- Per-arm empirical relative accuracy `μ_{i, t-1}`. -/
  empAccuracy : Fin K → ℝ
  /-- Historical confidence scores `q_{i, s}(e_s)` from rounds with agreement (`h_{i, s} = 1`). -/
  posScores : Fin K → List ℝ
  /-- Historical confidence scores `q_{i, s}(e_s)` from rounds with disagreement
  (`h_{i, s} = 0`). -/
  negScores : Fin K → List ℝ
  /-- First Beta shape parameter `α_{i, 1}` for conditional confidence given agreement. -/
  alpha1 : Fin K → ℝ
  /-- Second Beta shape parameter `β_{i, 1}` for conditional confidence given agreement. -/
  beta1 : Fin K → ℝ
  /-- First Beta shape parameter `α_{i, 0}` for conditional confidence given disagreement. -/
  alpha0 : Fin K → ℝ
  /-- Second Beta shape parameter `β_{i, 0}` for conditional confidence given disagreement. -/
  beta0 : Fin K → ℝ

/-- Initial CaMVo tracker with `A_{i, 0} = λ_L I_d`, `b_{i, 0} = 0`, zero query/match counts,
empty historical score logs, prior accuracy `initAcc`, and initial Beta shape parameters. -/
def camvoInit (K d : ℕ) (lamL : ℝ) (initAcc a1 b1 a0 b0 : Fin K → ℝ) : CaMVoTracker K d :=
  ⟨fun _ ↦ linUCBInitMatrix d lamL, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, initAcc,
    fun _ ↦ [], fun _ ↦ [], a1, b1, a0, b0⟩

/-- Unfolding equation for `camvoInit`. -/
theorem camvoInit_def (K d : ℕ) (lamL : ℝ) (initAcc a1 b1 a0 b0 : Fin K → ℝ) :
    camvoInit K d lamL initAcc a1 b1 a0 b0 =
      ⟨fun _ ↦ linUCBInitMatrix d lamL, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, initAcc,
        fun _ ↦ [], fun _ ↦ [], a1, b1, a0, b0⟩ := by rfl

/-- Per-round voting weights `ω_{i, t} = μ_{i, t-1} * q_{i, t}(e_t)`. -/
noncomputable def camvoRoundWeights {K d : ℕ} (tr : CaMVoTracker K d) (e : Fin d → ℝ) :
    Fin K → ℝ := fun i ↦ tr.empAccuracy i * linUCBMean (tr.designMatrix i) (tr.responseVec i) e

/-- Unfolding equation for `camvoRoundWeights`. -/
theorem camvoRoundWeights_def {K d : ℕ} (tr : CaMVoTracker K d) (e : Fin d → ℝ) :
    camvoRoundWeights tr e =
      fun i ↦ tr.empAccuracy i * linUCBMean (tr.designMatrix i) (tr.responseVec i) e := by rfl

/-- Per-round Laplace-smoothed Bayesian lower confidence bounds `L_{i, t}` computed from clipped
LinUCB lower bounds and `betaMixturePosterior`. -/
noncomputable def camvoRoundLCB {K d : ℕ} (tr : CaMVoTracker K d) (alpha lamR : ℝ) (t : ℕ)
    (e : Fin d → ℝ) : Fin K → ℝ := fun i ↦
  laplaceRegularizedLCB
    (betaMixturePosterior (tr.empAccuracy i) (tr.alpha1 i) (tr.beta1 i) (tr.alpha0 i) (tr.beta0 i)
      (linUCBClippedLCB alpha (tr.designMatrix i) (tr.responseVec i) e))
    (tr.pullCount i) lamR t

/-- Unfolding equation for `camvoRoundLCB`. -/
theorem camvoRoundLCB_def {K d : ℕ} (tr : CaMVoTracker K d) (alpha lamR : ℝ) (t : ℕ)
    (e : Fin d → ℝ) :
    camvoRoundLCB tr alpha lamR t e = fun i ↦
      laplaceRegularizedLCB
        (betaMixturePosterior (tr.empAccuracy i)
          (tr.alpha1 i) (tr.beta1 i) (tr.alpha0 i) (tr.beta0 i)
          (linUCBClippedLCB alpha (tr.designMatrix i) (tr.responseVec i) e))
        (tr.pullCount i) lamR t := by rfl

/-- Subset of models selected by CaMVo in round `t` for context `e` and token counts `H`. -/
noncomputable def camvoSelectedSubset {K d : ℕ} (tr : CaMVoTracker K d) (rho H : Fin K → ℝ)
    (alpha lamR delta : ℝ) (kMin t : ℕ) (e : Fin d → ℝ) : Finset (Fin K) :=
  selectOptimalSubset rho H (camvoRoundLCB tr alpha lamR t e) (camvoRoundWeights tr e) delta kMin

/-- Unfolding equation for `camvoSelectedSubset`. -/
theorem camvoSelectedSubset_def {K d : ℕ} (tr : CaMVoTracker K d) (rho H : Fin K → ℝ)
    (alpha lamR delta : ℝ) (kMin t : ℕ) (e : Fin d → ℝ) :
    camvoSelectedSubset tr rho H alpha lamR delta kMin t e =
      selectOptimalSubset rho H (camvoRoundLCB tr alpha lamR t e) (camvoRoundWeights tr e)
        delta kMin := by rfl

/-- Round-level guarantees for `camvoSelectedSubset`: query cost never exceeds `Finset.univ` under
nonnegative token costs, cardinality is at least `kMin` whenever `kMin ≤ K`, and whenever a
feasible subset exists under conditionally independent model predictions `Y` with valid lower
bounds, weighted majority voting over `camvoSelectedSubset` recovers `yStar` with probability at
least `delta`. -/
theorem camvoSelectedSubset_guarantees
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {K d M : ℕ} [NeZero M] (tr : CaMVoTracker K d) (rho H : Fin K → ℝ)
    (alpha lamR delta : ℝ) {kMin : ℕ} (hk : kMin ≤ K) (t : ℕ) (e : Fin d → ℝ)
    (hcost : ∀ i : Fin K, 0 ≤ rho i * H i) :
    let A_t := camvoSelectedSubset tr rho H alpha lamR delta kMin t e
    subsetQueryCost A_t rho H ≤ subsetQueryCost (Finset.univ : Finset (Fin K)) rho H ∧
      kMin ≤ A_t.card ∧
      ∀ (Y : Fin K → Ω → Fin M) (yStar : Fin M),
        (∀ i : Fin K, Measurable (Y i)) → ProbabilityTheory.iIndepFun Y P →
        (∀ i : Fin K, 0 ≤ camvoRoundWeights tr e i) →
        (∀ i : Fin K, 0 ≤ camvoRoundLCB tr alpha lamR t e i) →
        (∀ i : Fin K, camvoRoundLCB tr alpha lamR t e i ≤ P.real {ω | Y i ω = yStar}) →
        (∃ B : Finset (Fin K),
          IsFeasibleSubset (camvoRoundLCB tr alpha lamR t e) (camvoRoundWeights tr e)
            delta kMin B) →
        IsFeasibleSubset (camvoRoundLCB tr alpha lamR t e) (camvoRoundWeights tr e)
          delta kMin A_t ∧
        delta ≤ P.real {ω |
          weightedMajorityVote A_t (camvoRoundWeights tr e) (fun i ↦ Y i ω) = yStar} := by
  dsimp only
  rw [camvoSelectedSubset_def]
  refine ⟨selectOptimalSubset_cost_le_univ _ _ _ _ _ _ hcost,
    selectOptimalSubset_card_ge_kMin _ _ _ _ _ hk,
    fun Y yStar hYm hInd hw hL0 hLle hex ↦ ⟨(selectOptimalSubset_spec _ _ _ _ _ _ hex).1,
      selectOptimalSubset_prob_correct_ge_delta _ _ _ _ _ _ Y yStar hYm hInd hw hL0 hLle hex⟩⟩

/-- Single-round CaMVo parameter update given variance floor `eps`, selected subset `A_t`,
context `e`, and model outputs `y`. When `1 < A_t.card`, updates `pullCount`, `matchCount`,
`empAccuracy`, `designMatrix`, `responseVec`, appends `q_{i, t}(e)` to `posScores` or
`negScores`, and updates Beta parameters `(alpha1, beta1)` or `(alpha0, beta0)` internally via
`betaMoMUpdateFromScores eps`. When `A_t.card ≤ 1`, all parameters remain unchanged. -/
noncomputable def camvoStep {K d M : ℕ} [NeZero M] (tr : CaMVoTracker K d) (eps : ℝ)
    (A_t : Finset (Fin K)) (e : Fin d → ℝ) (y : Fin K → Fin M) : CaMVoTracker K d :=
  if 1 < A_t.card then
    let yHat := weightedMajorityVote A_t (camvoRoundWeights tr e) y
    let newPull : Fin K → ℕ := fun i ↦ if i ∈ A_t then tr.pullCount i + 1 else tr.pullCount i
    let newMatch : Fin K → ℕ := fun i ↦
      if i ∈ A_t then tr.matchCount i + (if y i = yHat then 1 else 0) else tr.matchCount i
    let qScore : Fin K → ℝ := fun i ↦ linUCBMean (tr.designMatrix i) (tr.responseVec i) e
    let newPos : Fin K → List ℝ := fun i ↦
      if i ∈ A_t ∧ y i = yHat then tr.posScores i ++ [qScore i] else tr.posScores i
    let newNeg : Fin K → List ℝ := fun i ↦
      if i ∈ A_t ∧ y i ≠ yHat then tr.negScores i ++ [qScore i] else tr.negScores i
    let upd1 : Fin K → ℝ × ℝ := fun i ↦
      if i ∈ A_t ∧ y i = yHat then
        betaMoMUpdateFromScores eps (newPos i) (tr.alpha1 i) (tr.beta1 i)
      else (tr.alpha1 i, tr.beta1 i)
    let upd0 : Fin K → ℝ × ℝ := fun i ↦
      if i ∈ A_t ∧ y i ≠ yHat then
        betaMoMUpdateFromScores eps (newNeg i) (tr.alpha0 i) (tr.beta0 i)
      else (tr.alpha0 i, tr.beta0 i)
    { designMatrix := fun i ↦
        if i ∈ A_t then linUCBUpdateMatrix (tr.designMatrix i) e else tr.designMatrix i
      responseVec := fun i ↦
        if i ∈ A_t then linUCBUpdateVec (tr.responseVec i) e (if y i = yHat then 1 else 0)
        else tr.responseVec i
      pullCount := newPull
      matchCount := newMatch
      empAccuracy := fun i ↦
        if i ∈ A_t then (newMatch i : ℝ) / (newPull i : ℝ) else tr.empAccuracy i
      posScores := newPos
      negScores := newNeg
      alpha1 := fun i ↦ (upd1 i).1
      beta1 := fun i ↦ (upd1 i).2
      alpha0 := fun i ↦ (upd0 i).1
      beta0 := fun i ↦ (upd0 i).2 }
  else tr

/-- Unfolding equation for `camvoStep`. -/
theorem camvoStep_def {K d M : ℕ} [NeZero M] (tr : CaMVoTracker K d) (eps : ℝ)
    (A_t : Finset (Fin K)) (e : Fin d → ℝ) (y : Fin K → Fin M) :
    camvoStep tr eps A_t e y =
      if 1 < A_t.card then
        let yHat := weightedMajorityVote A_t (camvoRoundWeights tr e) y
        let newPull : Fin K → ℕ := fun i ↦ if i ∈ A_t then tr.pullCount i + 1 else tr.pullCount i
        let newMatch : Fin K → ℕ := fun i ↦
          if i ∈ A_t then tr.matchCount i + (if y i = yHat then 1 else 0) else tr.matchCount i
        let qScore : Fin K → ℝ := fun i ↦ linUCBMean (tr.designMatrix i) (tr.responseVec i) e
        let newPos : Fin K → List ℝ := fun i ↦
          if i ∈ A_t ∧ y i = yHat then tr.posScores i ++ [qScore i] else tr.posScores i
        let newNeg : Fin K → List ℝ := fun i ↦
          if i ∈ A_t ∧ y i ≠ yHat then tr.negScores i ++ [qScore i] else tr.negScores i
        let upd1 : Fin K → ℝ × ℝ := fun i ↦
          if i ∈ A_t ∧ y i = yHat then
            betaMoMUpdateFromScores eps (newPos i) (tr.alpha1 i) (tr.beta1 i)
          else (tr.alpha1 i, tr.beta1 i)
        let upd0 : Fin K → ℝ × ℝ := fun i ↦
          if i ∈ A_t ∧ y i ≠ yHat then
            betaMoMUpdateFromScores eps (newNeg i) (tr.alpha0 i) (tr.beta0 i)
          else (tr.alpha0 i, tr.beta0 i)
        { designMatrix := fun i ↦
            if i ∈ A_t then linUCBUpdateMatrix (tr.designMatrix i) e else tr.designMatrix i
          responseVec := fun i ↦
            if i ∈ A_t then linUCBUpdateVec (tr.responseVec i) e (if y i = yHat then 1 else 0)
            else tr.responseVec i
          pullCount := newPull
          matchCount := newMatch
          empAccuracy := fun i ↦
            if i ∈ A_t then (newMatch i : ℝ) / (newPull i : ℝ) else tr.empAccuracy i
          posScores := newPos
          negScores := newNeg
          alpha1 := fun i ↦ (upd1 i).1
          beta1 := fun i ↦ (upd1 i).2
          alpha0 := fun i ↦ (upd0 i).1
          beta0 := fun i ↦ (upd0 i).2 }
      else tr := by rfl

/-- Full autonomous single-round CaMVo transition selecting `camvoSelectedSubset` and updating
all parameters (including internal MoM Beta parameters with variance floor `eps`) via
`camvoStep`. -/
noncomputable def camvoOnlineRound {K d M : ℕ} [NeZero M] (tr : CaMVoTracker K d)
    (rho H : Fin K → ℝ) (alpha lamR delta eps : ℝ) (kMin t : ℕ) (e : Fin d → ℝ)
    (y : Fin K → Fin M) : CaMVoTracker K d :=
  camvoStep tr eps (camvoSelectedSubset tr rho H alpha lamR delta kMin t e) e y

/-- Unfolding equation for `camvoOnlineRound`. -/
theorem camvoOnlineRound_def {K d M : ℕ} [NeZero M] (tr : CaMVoTracker K d)
    (rho H : Fin K → ℝ) (alpha lamR delta eps : ℝ) (kMin t : ℕ) (e : Fin d → ℝ)
    (y : Fin K → Fin M) :
    camvoOnlineRound tr rho H alpha lamR delta eps kMin t e y =
      camvoStep tr eps (camvoSelectedSubset tr rho H alpha lamR delta kMin t e) e y := by rfl

/-- Per-round observation input for multi-round CaMVo execution. -/
structure CaMVoRoundInput (K d M : ℕ) where
  /-- Queried subset `A_t`. -/
  selected : Finset (Fin K)
  /-- Context embedding `e_t` for the round. -/
  embedding : Fin d → ℝ
  /-- Observed model labels `y_{i, t}`. -/
  labels : Fin K → Fin M

/-- Multi-round execution of `camvoStep` with variance floor `eps` over a sequence of round
inputs. -/
noncomputable def camvoRun {K d M : ℕ} [NeZero M] (tr : CaMVoTracker K d) (eps : ℝ)
    (rounds : List (CaMVoRoundInput K d M)) : CaMVoTracker K d :=
  rounds.foldl (fun acc r ↦ camvoStep acc eps r.selected r.embedding r.labels) tr

/-- Unfolding equation for `camvoRun`. -/
theorem camvoRun_def {K d M : ℕ} [NeZero M] (tr : CaMVoTracker K d) (eps : ℝ)
    (rounds : List (CaMVoRoundInput K d M)) :
    camvoRun tr eps rounds =
      rounds.foldl (fun acc r ↦ camvoStep acc eps r.selected r.embedding r.labels) tr := by rfl

/-- Informative (`1 < A_t.card`) update characterization of `camvoStep` for a queried model
`i ∈ A_t` whose prediction agrees with the ensemble weighted majority vote: updates
`designMatrix`, `responseVec` (with reward `1`), `pullCount`, `matchCount`, `empAccuracy`, appends
`linUCBMean` to `posScores`, and updates `(alpha1 i, beta1 i)` via `betaMoMUpdateFromScores eps`
while leaving `negScores`, `alpha0`, and `beta0` unchanged. -/
theorem camvoStep_of_mem_agree {K d M : ℕ} [NeZero M] (tr : CaMVoTracker K d) (eps : ℝ)
    (A_t : Finset (Fin K)) (e : Fin d → ℝ) (y : Fin K → Fin M) (hcard : 1 < A_t.card)
    {i : Fin K} (hi : i ∈ A_t)
    (hy : y i = weightedMajorityVote A_t (camvoRoundWeights tr e) y) :
    let tr' := camvoStep tr eps A_t e y
    let q := linUCBMean (tr.designMatrix i) (tr.responseVec i) e
    let newPos := tr.posScores i ++ [q]
    tr'.designMatrix i = linUCBUpdateMatrix (tr.designMatrix i) e ∧
      tr'.responseVec i = linUCBUpdateVec (tr.responseVec i) e 1 ∧
      tr'.pullCount i = tr.pullCount i + 1 ∧
      tr'.matchCount i = tr.matchCount i + 1 ∧
      tr'.empAccuracy i = ((tr.matchCount i + 1 : ℕ) : ℝ) / ((tr.pullCount i + 1 : ℕ) : ℝ) ∧
      tr'.posScores i = newPos ∧
      tr'.negScores i = tr.negScores i ∧
      (tr'.alpha1 i, tr'.beta1 i) =
        betaMoMUpdateFromScores eps newPos (tr.alpha1 i) (tr.beta1 i) ∧
      tr'.alpha0 i = tr.alpha0 i ∧
      tr'.beta0 i = tr.beta0 i := by
  simp [camvoStep_def, hcard, hi, hy]

/-- Informative (`1 < A_t.card`) update characterization of `camvoStep` for a queried model
`i ∈ A_t` whose prediction disagrees with the ensemble weighted majority vote: updates
`designMatrix`, `responseVec` (with reward `0`), `pullCount`, `matchCount`, `empAccuracy`, appends
`linUCBMean` to `negScores`, and updates `(alpha0 i, beta0 i)` via `betaMoMUpdateFromScores eps`
while leaving `posScores`, `alpha1`, and `beta1` unchanged. -/
theorem camvoStep_of_mem_disagree {K d M : ℕ} [NeZero M] (tr : CaMVoTracker K d) (eps : ℝ)
    (A_t : Finset (Fin K)) (e : Fin d → ℝ) (y : Fin K → Fin M) (hcard : 1 < A_t.card)
    {i : Fin K} (hi : i ∈ A_t)
    (hy : y i ≠ weightedMajorityVote A_t (camvoRoundWeights tr e) y) :
    let tr' := camvoStep tr eps A_t e y
    let q := linUCBMean (tr.designMatrix i) (tr.responseVec i) e
    let newNeg := tr.negScores i ++ [q]
    tr'.designMatrix i = linUCBUpdateMatrix (tr.designMatrix i) e ∧
      tr'.responseVec i = linUCBUpdateVec (tr.responseVec i) e 0 ∧
      tr'.pullCount i = tr.pullCount i + 1 ∧
      tr'.matchCount i = tr.matchCount i ∧
      tr'.empAccuracy i = (tr.matchCount i : ℝ) / ((tr.pullCount i + 1 : ℕ) : ℝ) ∧
      tr'.posScores i = tr.posScores i ∧
      tr'.negScores i = newNeg ∧
      tr'.alpha1 i = tr.alpha1 i ∧
      tr'.beta1 i = tr.beta1 i ∧
      (tr'.alpha0 i, tr'.beta0 i) =
        betaMoMUpdateFromScores eps newNeg (tr.alpha0 i) (tr.beta0 i) := by
  simp [camvoStep_def, hcard, hi, hy]

/-- Informative (`1 < A_t.card`) update characterization of `camvoStep` for an unqueried model
`i ∉ A_t`: all per-arm state fields at coordinate `i` remain unchanged. -/
theorem camvoStep_of_not_mem {K d M : ℕ} [NeZero M] (tr : CaMVoTracker K d) (eps : ℝ)
    (A_t : Finset (Fin K)) (e : Fin d → ℝ) (y : Fin K → Fin M) {i : Fin K} (hi : i ∉ A_t) :
    let tr' := camvoStep tr eps A_t e y
    tr'.designMatrix i = tr.designMatrix i ∧
      tr'.responseVec i = tr.responseVec i ∧
      tr'.pullCount i = tr.pullCount i ∧
      tr'.matchCount i = tr.matchCount i ∧
      tr'.empAccuracy i = tr.empAccuracy i ∧
      tr'.posScores i = tr.posScores i ∧
      tr'.negScores i = tr.negScores i ∧
      tr'.alpha1 i = tr.alpha1 i ∧
      tr'.beta1 i = tr.beta1 i ∧
      tr'.alpha0 i = tr.alpha0 i ∧
      tr'.beta0 i = tr.beta0 i := by
  by_cases hcard : 1 < A_t.card <;> simp [camvoStep_def, hcard, hi]

/-- When `A_t.card ≤ 1`, `camvoStep` leaves the entire tracker unchanged; moreover, for any
singleton `A_t = {i}` with positive voting weight `0 < w i`, the weighted majority vote equals
`y i` so the self-agreement indicator `if y i = weightedMajorityVote {i} w y then 1 else 0` is
identically `1` regardless of `y i`. -/
theorem camvoStep_singleton_unchanged {K d M : ℕ} [NeZero M] (tr : CaMVoTracker K d) (eps : ℝ)
    (A_t : Finset (Fin K)) (e : Fin d → ℝ) (y : Fin K → Fin M) (hcard : A_t.card ≤ 1) :
    camvoStep tr eps A_t e y = tr ∧
      ∀ (i : Fin K) (w : Fin K → ℝ), 0 < w i →
        weightedMajorityVote ({i} : Finset (Fin K)) w y = y i ∧
          (if y i = weightedMajorityVote ({i} : Finset (Fin K)) w y then (1 : ℝ) else 0) = 1 := by
  refine ⟨by simp [camvoStep, not_lt_of_ge hcard], fun i w hwi ↦ ?_⟩
  have hvote := weightedMajorityVote_singleton i hwi y
  exact ⟨hvote, by simp [hvote]⟩

/-- `camvoStep` preserves positive definiteness of every arm's design matrix across both
`A_t.card ≤ 1` and `1 < A_t.card`. -/
theorem camvoStep_preserves_posDef {K d M : ℕ} [NeZero M] (tr : CaMVoTracker K d) (eps : ℝ)
    (A_t : Finset (Fin K)) (e : Fin d → ℝ) (y : Fin K → Fin M)
    (hpd : ∀ i : Fin K, (tr.designMatrix i).PosDef) :
    ∀ i : Fin K, ((camvoStep tr eps A_t e y).designMatrix i).PosDef := fun i ↦ by
  have hi_pd : (tr.designMatrix i).PosDef := hpd i
  by_cases hcard : 1 < A_t.card
  · by_cases hi : i ∈ A_t
    · simp only [camvoStep, hcard, ↓reduceIte, hi]
      exact posDef_linUCBUpdateMatrix hi_pd e
    · simp [camvoStep, hcard, hi, hi_pd]
  · simp [camvoStep, hcard, hi_pd]

/-- Starting from `camvoInit` with `0 < lamL`, every arm's design matrix remains positive definite
after any finite sequence of rounds `camvoRun`. -/
theorem camvoRun_designMatrix_posDef {K d M : ℕ} [NeZero M] {lamL : ℝ} (hlam : 0 < lamL)
    (eps : ℝ) (initAcc a1 b1 a0 b0 : Fin K → ℝ) (rounds : List (CaMVoRoundInput K d M)) :
    ∀ i : Fin K,
      ((camvoRun (camvoInit K d lamL initAcc a1 b1 a0 b0) eps rounds).designMatrix i).PosDef := by
  suffices hgen : ∀ (tr : CaMVoTracker K d), (∀ i : Fin K, (tr.designMatrix i).PosDef) →
      ∀ i : Fin K, ((camvoRun tr eps rounds).designMatrix i).PosDef from
    hgen _ (fun _ ↦ posDef_linUCBInitMatrix d hlam)
  induction rounds with
  | nil => exact fun _ hpd i ↦ hpd i
  | cons r rs ih =>
    exact fun tr hpd ↦
      ih _ (camvoStep_preserves_posDef tr eps r.selected r.embedding r.labels hpd)

/-- `camvoStep` preserves `matchCount i ≤ pullCount i` and `empAccuracy i ∈ [0, 1]`. -/
theorem camvoStep_empAccuracy_mem_Icc {K d M : ℕ} [NeZero M] (tr : CaMVoTracker K d) (eps : ℝ)
    (A_t : Finset (Fin K)) (e : Fin d → ℝ) (y : Fin K → Fin M)
    (hcnt : ∀ i : Fin K, tr.matchCount i ≤ tr.pullCount i)
    (hacc : ∀ i : Fin K, tr.empAccuracy i ∈ Set.Icc (0 : ℝ) 1) :
    ∀ i : Fin K,
      (camvoStep tr eps A_t e y).matchCount i ≤ (camvoStep tr eps A_t e y).pullCount i ∧
      (camvoStep tr eps A_t e y).empAccuracy i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
  by_cases hcard : 1 < A_t.card
  · by_cases hi : i ∈ A_t
    · have hle : tr.matchCount i +
          (if y i = weightedMajorityVote A_t (camvoRoundWeights tr e) y then 1 else 0) ≤
          tr.pullCount i + 1 := by have hci := hcnt i; split_ifs <;> omega
      have hpos : 0 < ((tr.pullCount i + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
      simp only [camvoStep, hcard, ↓reduceIte, hi]
      exact ⟨hle, div_nonneg (Nat.cast_nonneg _) hpos.le,
        (div_le_one hpos).mpr (Nat.cast_le.mpr hle)⟩
    · simp [camvoStep, hcard, hi, hcnt i, hacc i]
  · simp [camvoStep, hcard, hcnt i, hacc i]

/-- Across arbitrary multi-round runs `camvoRun`, `matchCount i ≤ pullCount i` and
`empAccuracy i ∈ [0, 1]` are preserved at every round. -/
theorem camvoRun_empAccuracy_mem_Icc {K d M : ℕ} [NeZero M] (tr : CaMVoTracker K d) (eps : ℝ)
    (rounds : List (CaMVoRoundInput K d M))
    (hcnt : ∀ i : Fin K, tr.matchCount i ≤ tr.pullCount i)
    (hacc : ∀ i : Fin K, tr.empAccuracy i ∈ Set.Icc (0 : ℝ) 1) :
    ∀ i : Fin K,
      (camvoRun tr eps rounds).matchCount i ≤ (camvoRun tr eps rounds).pullCount i ∧
        (camvoRun tr eps rounds).empAccuracy i ∈ Set.Icc (0 : ℝ) 1 := by
  induction rounds generalizing tr with
  | nil => exact fun i ↦ ⟨hcnt i, hacc i⟩
  | cons r rs ih =>
    have hstep := camvoStep_empAccuracy_mem_Icc tr eps r.selected r.embedding r.labels hcnt hacc
    exact ih _ (fun i ↦ (hstep i).1) (fun i ↦ (hstep i).2)

/-- `camvoStep` preserves strict positivity of all four Beta shape parameters
`(alpha1, beta1, alpha0, beta0)` for every model. -/
theorem camvoStep_betaParams_pos {K d M : ℕ} [NeZero M] (tr : CaMVoTracker K d) (eps : ℝ)
    (A_t : Finset (Fin K)) (e : Fin d → ℝ) (y : Fin K → Fin M)
    (hpos : ∀ i : Fin K, 0 < tr.alpha1 i ∧ 0 < tr.beta1 i ∧ 0 < tr.alpha0 i ∧ 0 < tr.beta0 i) :
    ∀ i : Fin K,
      0 < (camvoStep tr eps A_t e y).alpha1 i ∧ 0 < (camvoStep tr eps A_t e y).beta1 i ∧
      0 < (camvoStep tr eps A_t e y).alpha0 i ∧ 0 < (camvoStep tr eps A_t e y).beta0 i :=
  fun i ↦ by
    obtain ⟨ha1, hb1, ha0, hb0⟩ := hpos i
    by_cases hcard : 1 < A_t.card
    · simp only [camvoStep, hcard, ↓reduceIte]
      by_cases hi : i ∈ A_t
      · by_cases hy : y i = weightedMajorityVote A_t (camvoRoundWeights tr e) y
        · simp only [hi, hy, and_self, ↓reduceIte, ne_eq, not_true_eq_false, and_false]
          have hmom := betaMoMUpdateFromScores_pos eps
            (tr.posScores i ++ [linUCBMean (tr.designMatrix i) (tr.responseVec i) e]) ha1 hb1
          exact ⟨hmom.1, hmom.2, ha0, hb0⟩
        · simp only [hi, hy, and_false, ↓reduceIte, ne_eq, not_false_eq_true, and_self]
          have hmom := betaMoMUpdateFromScores_pos eps
            (tr.negScores i ++ [linUCBMean (tr.designMatrix i) (tr.responseVec i) e]) ha0 hb0
          exact ⟨ha1, hb1, hmom.1, hmom.2⟩
      · simp [hi, ha1, hb1, ha0, hb0]
    · simp [camvoStep, hcard, ha1, hb1, ha0, hb0]

/-- Across arbitrary multi-round runs `camvoRun`, strict positivity of all four Beta shape
parameters is preserved at every round. -/
theorem camvoRun_betaParams_pos {K d M : ℕ} [NeZero M] (tr : CaMVoTracker K d) (eps : ℝ)
    (rounds : List (CaMVoRoundInput K d M))
    (hpos : ∀ i : Fin K, 0 < tr.alpha1 i ∧ 0 < tr.beta1 i ∧ 0 < tr.alpha0 i ∧ 0 < tr.beta0 i) :
    ∀ i : Fin K,
      0 < (camvoRun tr eps rounds).alpha1 i ∧ 0 < (camvoRun tr eps rounds).beta1 i ∧
      0 < (camvoRun tr eps rounds).alpha0 i ∧ 0 < (camvoRun tr eps rounds).beta0 i := by
  induction rounds generalizing tr with
  | nil => exact hpos
  | cons r rs ih =>
    exact ih _ (camvoStep_betaParams_pos tr eps r.selected r.embedding r.labels hpos)

/-! ### 5. Concrete Non-Vacuity Instantiation -/

/-- Concrete `K = 3, d = 2, M = 2` non-vacuity verification (`lamL = 1`, `lamR = 1`,
`alpha = 1 / 4`, `kMin = 2`, variance floor `eps = 1 / 100`): starting from `camvoInit` followed by
an informative round-1 update and evaluating round 2 via `camvoSelectedSubset` and
`camvoOnlineRound`, all design matrices are positive definite, empirical accuracies lie in `[0, 1]`,
Beta shape parameters remain strictly positive, round voting weights are strictly positive,
`camvoSelectedSubset` selects a feasible subset of cardinality at least `2`, and round 2 updates
`alpha1` and `beta1` internally from the accumulated positive score logs. -/
theorem camvoConcreteNonVacuity :
    let initTr := camvoInit 3 2 1 (fun _ ↦ (3 / 4 : ℝ)) (fun _ ↦ 2) (fun _ ↦ 1)
      (fun _ ↦ 1) (fun _ ↦ 2)
    let e : Fin 2 → ℝ := ![1, 0]
    let y : Fin 3 → Fin 2 := fun _ ↦ 0
    let eps : ℝ := 1 / 100
    let tr1 := camvoStep initTr eps Finset.univ e y
    let w1 := camvoRoundWeights tr1 e
    let L1 := camvoRoundLCB tr1 (1 / 4) 1 2 e
    let A2 := camvoSelectedSubset tr1 ![1, 2, 3] (fun _ ↦ 1) (1 / 4) 1 (1 / 4) 2 2 e
    let tr2 := camvoOnlineRound tr1 ![1, 2, 3] (fun _ ↦ 1) (1 / 4) 1 (1 / 4) eps 2 2 e y
    (∀ i : Fin 3, (initTr.designMatrix i).PosDef) ∧
      (∀ i : Fin 3, initTr.empAccuracy i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i : Fin 3, 0 < w1 i) ∧ IsFeasibleSubset L1 w1 (1 / 4) 2 A2 ∧
      (∀ i : Fin 3, (tr2.designMatrix i).PosDef) ∧
      (∀ i : Fin 3, tr2.matchCount i ≤ tr2.pullCount i ∧
        tr2.empAccuracy i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i : Fin 3, 0 < tr2.alpha1 i ∧ 0 < tr2.beta1 i ∧
        0 < tr2.alpha0 i ∧ 0 < tr2.beta0 i) ∧
      (∀ i ∈ A2, tr2.posScores i = [0, 1 / 2] ∧ tr2.alpha1 i = 1 / 2 ∧
        tr2.beta1 i = 3 / 2) := by
  dsimp only
  set a1 : Fin 3 → ℝ := fun _ ↦ 2; set b1 : Fin 3 → ℝ := fun _ ↦ 1
  set a0 : Fin 3 → ℝ := fun _ ↦ 1; set b0 : Fin 3 → ℝ := fun _ ↦ 2
  set initTr := camvoInit 3 2 1 (fun _ ↦ (3 / 4 : ℝ)) a1 b1 a0 b0
  set e : Fin 2 → ℝ := ![1, 0]; set y : Fin 3 → Fin 2 := fun _ ↦ 0
  set eps : ℝ := 1 / 100
  set tr1 := camvoStep initTr eps Finset.univ e y
  set w1 := camvoRoundWeights tr1 e; set L1 := camvoRoundLCB tr1 (1 / 4) 1 2 e
  set A2 := camvoSelectedSubset tr1 ![1, 2, 3] (fun _ ↦ 1) (1 / 4) 1 (1 / 4) 2 2 e
  set tr2 := camvoOnlineRound tr1 ![1, 2, 3] (fun _ ↦ 1) (1 / 4) 1 (1 / 4) eps 2 2 e y
  have hinit_pd : ∀ i : Fin 3, (initTr.designMatrix i).PosDef :=
    fun _ ↦ posDef_linUCBInitMatrix 2 zero_lt_one
  have hinit_acc : ∀ i : Fin 3, initTr.empAccuracy i ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦ by
    simp only [initTr, camvoInit, Set.mem_Icc]; norm_num
  have hinit_beta : ∀ i : Fin 3,
      0 < initTr.alpha1 i ∧ 0 < initTr.beta1 i ∧ 0 < initTr.alpha0 i ∧ 0 < initTr.beta0 i :=
    fun _ ↦ by simp only [initTr, camvoInit, a1, b1, a0, b0]; norm_num
  have htr1_pd := camvoStep_preserves_posDef initTr eps Finset.univ e y hinit_pd
  have htr1_inv := camvoStep_empAccuracy_mem_Icc initTr eps Finset.univ e y
    (fun _ ↦ le_rfl) hinit_acc
  have htr1_beta := camvoStep_betaParams_pos initTr eps Finset.univ e y hinit_beta
  have hcard_univ : 1 < (Finset.univ : Finset (Fin 3)).card := by decide
  have hyhat : weightedMajorityVote (Finset.univ : Finset (Fin 3))
      (camvoRoundWeights initTr e) y = 0 := by
    have hw0 : camvoRoundWeights initTr e = fun _ ↦ 0 := by
      ext i; simp [camvoRoundWeights_def, linUCBMean_def, initTr, camvoInit]
    have hwin : IsWeightedMajorityWinner (Finset.univ : Finset (Fin 3))
        (camvoRoundWeights initTr e) y 0 := by
      rw [isWeightedMajorityWinner_iff]; intro m'; simp [hw0, voteWeight_def]
    exact le_antisymm (weightedMajorityVote_le_of_isWinner hwin) (Fin.zero_le _)
  have hq0 : ∀ i : Fin 3, linUCBMean (initTr.designMatrix i) (initTr.responseVec i) e = 0 :=
    fun i ↦ by simp [linUCBMean_def, initTr, camvoInit]
  have hmom0 : ∀ i : Fin 3,
      betaMoMUpdateFromScores eps [0] (a1 i) (b1 i) = (a1 i, b1 i) := fun i ↦ by
    have hm0 : listSampleMean [0] = 0 := by simp [listSampleMean_def]
    have hv0 : listSampleVariance [0] = 0 := by simp [listSampleVariance_def, hm0]
    rw [betaMoMUpdateFromScores_def, List.isEmpty_cons]
    simp only [Bool.false_eq_true, ↓reduceIte, hm0, hv0, momAlpha_def, zero_mul, lt_self_iff_false,
      false_and]
  have htr1_fields : ∀ i : Fin 3,
      tr1.designMatrix i = Matrix.of ![![2, 0], ![0, 1]] ∧ tr1.responseVec i = e ∧
      tr1.pullCount i = 1 ∧ tr1.empAccuracy i = 1 ∧ tr1.posScores i = [0] ∧
      tr1.alpha1 i = 2 ∧ tr1.beta1 i = 1 := by
    intro i
    have hyi : y i = weightedMajorityVote (Finset.univ : Finset (Fin 3))
        (camvoRoundWeights initTr e) y := hyhat.symm
    refine ⟨?_, ?_, by simp [tr1, camvoStep, initTr, camvoInit], ?_, ?_, ?_, ?_⟩
    · simp only [tr1, camvoStep, hcard_univ, ↓reduceIte, Finset.mem_univ,
        initTr, camvoInit, linUCBUpdateMatrix_def, linUCBInitMatrix_def, one_smul]
      ext r c; fin_cases r <;> fin_cases c <;> simp [e]; norm_num
    · simp only [tr1, camvoStep, hcard_univ, ↓reduceIte, Finset.mem_univ,
        hyi, linUCBUpdateVec_def, initTr, camvoInit, zero_add, one_smul]
    · simp only [tr1, camvoStep, hcard_univ, ↓reduceIte, Finset.mem_univ,
        hyi, initTr, camvoInit]; norm_num
    · have hq0' : linUCBMean (initTr.designMatrix i) (initTr.responseVec i) e = 0 := hq0 i
      dsimp only [initTr, camvoInit] at hq0'
      simp [tr1, camvoStep, hyi, initTr, camvoInit, hq0']
    · have hq0' : linUCBMean (initTr.designMatrix i) (initTr.responseVec i) e = 0 := hq0 i
      dsimp only [initTr, camvoInit] at hq0'
      simp only [tr1, camvoStep, hcard_univ, ↓reduceIte, Finset.mem_univ, hyi, and_self,
        initTr, camvoInit, hq0']
      exact congrArg Prod.fst (hmom0 i)
    · have hq0' : linUCBMean (initTr.designMatrix i) (initTr.responseVec i) e = 0 := hq0 i
      dsimp only [initTr, camvoInit] at hq0'
      simp only [tr1, camvoStep, hcard_univ, ↓reduceIte, Finset.mem_univ, hyi, and_self,
        initTr, camvoInit, hq0']
      exact congrArg Prod.snd (hmom0 i)
  have hmean1 : ∀ i : Fin 3, linUCBMean (tr1.designMatrix i) (tr1.responseVec i) e = 1 / 2 := by
    intro i
    have hsol := linUCBMean_eq_inner_ridgeSolution (htr1_pd i) (tr1.responseVec i) e
    have hmul : tr1.designMatrix i *ᵥ ![(1 / 2 : ℝ), 0] = tr1.responseVec i := by
      rw [(htr1_fields i).1, (htr1_fields i).2.1]
      ext r; fin_cases r <;> simp [Matrix.mulVec, dotProduct, e]
    rw [hsol.2, (htr1_pd i).mulVec_injective (hsol.1.trans hmul.symm)]; simp [dotProduct, e]
  have hw1_eq : ∀ i : Fin 3, w1 i = 1 / 2 := fun i ↦ by
    change tr1.empAccuracy i * linUCBMean (tr1.designMatrix i) (tr1.responseVec i) e = 1 / 2
    rw [(htr1_fields i).2.2.2.1, hmean1 i]; ring
  have hw1_pos : ∀ i : Fin 3, 0 < w1 i := fun i ↦ by rw [hw1_eq i]; norm_num
  have hL1_bounds : ∀ i : Fin 3, (1 / 2 : ℝ) ≤ L1 i ∧ L1 i ≤ 1 := fun i ↦ by
    obtain ⟨_, hrv, hpull1, hacc1, _, ha1, hb1⟩ := htr1_fields i
    have hquad : dotProduct e ((tr1.designMatrix i)⁻¹ *ᵥ e) = 1 / 2 := by
      have hm := hmean1 i; rwa [linUCBMean_def, hrv] at hm
    have hraw_Ioo : linUCBRawLCB (1 / 4) (tr1.designMatrix i) (tr1.responseVec i) e ∈
        Set.Ioo (0 : ℝ) 1 := by
      rw [linUCBRawLCB_def, hmean1 i, linUCBRadius_def, hquad, Set.mem_Ioo]
      have hsq_lt : Real.sqrt (1 / 2) < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by norm_num)
      constructor <;> linarith [Real.sqrt_nonneg (1 / 2 : ℝ)]
    have hclip_Ioo : linUCBClippedLCB (1 / 4) (tr1.designMatrix i) (tr1.responseVec i) e ∈
        Set.Ioo (0 : ℝ) 1 := by
      rwa [linUCBClippedLCB_def, clipUnit_eq_self (Set.Ioo_subset_Icc_self hraw_Ioo)]
    have hbar1 : betaMixturePosterior (tr1.empAccuracy i)
        (tr1.alpha1 i) (tr1.beta1 i) (tr1.alpha0 i) (tr1.beta0 i)
        (linUCBClippedLCB (1 / 4) (tr1.designMatrix i) (tr1.responseVec i) e) = 1 := by
      rw [hacc1, ha1, hb1]; exact betaMixturePosterior_one (by norm_num) (by norm_num) hclip_Ioo
    change (1 / 2 : ℝ) ≤ laplaceRegularizedLCB _ (tr1.pullCount i) 1 2 ∧
      laplaceRegularizedLCB _ (tr1.pullCount i) 1 2 ≤ 1
    rw [hbar1, hpull1]
    have hden := laplaceRegularizedLCB_denom_pos 1 zero_lt_one (by decide : 1 ≤ 2)
    refine ⟨?_, (laplaceRegularizedLCB_mem_Icc ⟨by norm_num, le_rfl⟩ 1 zero_lt_one
      (by decide : 1 ≤ 2)).2⟩
    rw [laplaceRegularizedLCB_def, le_div_iff₀ hden]; linarith
  have hpair_feas : IsFeasibleSubset L1 w1 (1 / 4) 2 ({0, 1} : Finset (Fin 3)) := by
    refine ⟨by decide, ?_⟩
    have hmono := subsetConfidence_mono (A := ({0, 1} : Finset (Fin 3)))
      (fun j _ ↦ (hw1_pos j).le) (fun _ _ ↦ by norm_num : ∀ j ∈ ({0, 1} : Finset (Fin 3)),
        0 ≤ (1 / 2 : ℝ)) (fun j _ ↦ (hL1_bounds j).1) (fun j _ ↦ (hL1_bounds j).2)
    have hp : ({0, 1} : Finset (Fin 3)).powerset = {∅, {0}, {1}, {0, 1}} := by decide
    have hwt_01 : totalWeight ({0, 1} : Finset (Fin 3)) w1 = 1 := by
      rw [totalWeight_def, Finset.sum_pair (by decide), hw1_eq 0, hw1_eq 1]; norm_num
    have hc : ({0, 1} : Finset (Fin 3)).card = 2 ∧
        (({0, 1} : Finset (Fin 3)) \ {0, 1}).card = 0 := by decide
    have hconf_pair : subsetConfidence ({0, 1} : Finset (Fin 3)) (fun _ ↦ (1 / 2 : ℝ)) w1 =
        1 / 4 := by
      rw [subsetConfidence_def, hp]
      repeat rw [Finset.filter_insert]
      rw [Finset.filter_singleton]
      simp only [hwt_01, totalWeight_empty, totalWeight_singleton, hw1_eq 0, hw1_eq 1]
      norm_num [subsetJointProb_def, hc.1, hc.2]
    linarith
  have hA2_eq : A2 = selectOptimalSubset ![1, 2, 3] (fun _ ↦ 1) L1 w1 (1 / 4) 2 :=
    camvoSelectedSubset_def _ _ _ _ _ _ _ _ _
  have hA2_feas : IsFeasibleSubset L1 w1 (1 / 4) 2 A2 := by
    rw [hA2_eq]
    exact (selectOptimalSubset_spec ![1, 2, 3] (fun _ ↦ 1) L1 w1 (1 / 4) 2
      ⟨{0, 1}, hpair_feas⟩).1
  have htr2_eq : tr2 = camvoStep tr1 eps A2 e y :=
    camvoOnlineRound_def _ _ _ _ _ _ _ _ _ _ _
  have hA2_card : 1 < A2.card := lt_of_lt_of_le (by decide) hA2_feas.1
  have hyhat2 : weightedMajorityVote A2 (camvoRoundWeights tr1 e) y = 0 := by
    have hwin : IsWeightedMajorityWinner A2 (camvoRoundWeights tr1 e) y 0 := by
      rw [isWeightedMajorityWinner_iff]; intro m'
      by_cases hm' : m' = 0
      · subst hm'; exact le_rfl
      · have h0 : voteWeight A2 (camvoRoundWeights tr1 e) y m' = 0 := by
          rw [voteWeight_def]; exact Finset.sum_eq_zero fun i _ ↦ by simp [y, Ne.symm hm']
        rw [h0]; exact voteWeight_nonneg (fun i _ ↦ (hw1_pos i).le) y 0
    exact le_antisymm (weightedMajorityVote_le_of_isWinner hwin) (Fin.zero_le _)
  have hmom2 : betaMoMUpdateFromScores eps [0, 1 / 2] 2 1 = (1 / 2, 3 / 2) := by
    have hm2 : listSampleMean [0, 1 / 2] = 1 / 4 := by
      simp [listSampleMean_def]; norm_num
    have hv2 : listSampleVariance [0, 1 / 2] = 1 / 16 := by
      rw [listSampleVariance_def]; dsimp; rw [hm2]; norm_num
    rw [betaMoMUpdateFromScores_def, List.isEmpty_cons]
    simp only [Bool.false_eq_true, ↓reduceIte, hm2, hv2]
    rw [show flooredVariance eps (1 / 16) = 1 / 16 by rw [flooredVariance_def]; norm_num [eps]]
    norm_num [momAlpha_def, momBeta_def, momPrecision_def]
  have htr2_mom : ∀ i ∈ A2,
      tr2.posScores i = [0, 1 / 2] ∧ tr2.alpha1 i = 1 / 2 ∧ tr2.beta1 i = 3 / 2 := by
    intro i hiA2
    have hyi2 : y i = weightedMajorityVote A2 (camvoRoundWeights tr1 e) y := hyhat2.symm
    have hpos_i : tr1.posScores i ++ [linUCBMean (tr1.designMatrix i) (tr1.responseVec i) e] =
        [0, 1 / 2] := by
      rw [(htr1_fields i).2.2.2.2.1, hmean1 i]; simp
    refine ⟨?_, ?_, ?_⟩
    · simp [htr2_eq, camvoStep, hA2_card, hiA2, hyi2, hpos_i]
    · simp only [htr2_eq, camvoStep, hA2_card, ↓reduceIte, hiA2, hyi2, and_self, hpos_i,
        (htr1_fields i).2.2.2.2.2.1, (htr1_fields i).2.2.2.2.2.2]
      exact congrArg Prod.fst hmom2
    · simp only [htr2_eq, camvoStep, hA2_card, ↓reduceIte, hiA2, hyi2, and_self, hpos_i,
        (htr1_fields i).2.2.2.2.2.1, (htr1_fields i).2.2.2.2.2.2]
      exact congrArg Prod.snd hmom2
  exact ⟨hinit_pd, hinit_acc, hw1_pos, hA2_feas,
    htr2_eq ▸ camvoStep_preserves_posDef tr1 eps A2 e y htr1_pd,
    htr2_eq ▸ camvoStep_empAccuracy_mem_Icc tr1 eps A2 e y
      (fun i ↦ (htr1_inv i).1) (fun i ↦ (htr1_inv i).2),
    htr2_eq ▸ camvoStep_betaParams_pos tr1 eps A2 e y htr1_beta,
    htr2_mom⟩

end Papers.arxiv_2505_15101
