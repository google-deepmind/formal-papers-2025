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
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Gaussian.Quantile
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Chebyshev

/-!
# Extension to Correlated Model Outputs and Gaussian Copula Sampling

This module formalizes the correlated-output extension of weighted majority voting via Welford's
online mean, variance, and pairwise correlation estimator, spectral positive-semidefinite
eigenvalue clamping and unit-diagonal correlation projection, Gaussian copula binary thresholding
with exact marginal preservation, Monte Carlo subset confidence estimation, the full Algorithm 5
synthetic context-dependent correlated reward model (copula calibration, shared/unique arm-weight
mixtures, and multi-arm correlated Gaussian noise), canonical equicorrelated matrices
`Matrix.equicorr`, and the concrete seven-model empirical correlation matrix from Eq. (24). All
results are proved under standard Lean axioms.

## Main declarations

* Univariate Welford and multivariate online correlation estimator: `clipSymmUnit`,
  `WelfordAccumulator`, `welfordStep`, `welfordRun`, `welfordRun_mean_eq`, `welfordRun_m2_eq`,
  `welfordRun_stdDev_sq`, `OnlineCorrelationEstimator`, `onlineCorrInit`, `onlineCorrUpdate`,
  `onlineCorrUpdate_isSymm`, `onlineCorrUpdate_diag_one`, `onlineCorrUpdate_entries_mem_Icc`.
* Spectral PSD clamping & correlation projection: `symmetrizeMatrix`, `spectralPSDProjection`,
  `posSemidef_spectralPSDProjection`, `spectralPSDProjection_eq_self_of_posSemidef`,
  `diag_ge_one_spectralPSDProjection`, `exists_unitDiag_spectralPSDProjection_diag_ne_one`,
  `corrPSDProjection`, `posSemidef_corrPSDProjection`, `corrPSDProjection_diag_one`,
  `corrPSDProjection_eq_self_of_posSemidef`.
* Gaussian copula & Monte Carlo confidence: `stdNormalCDF`, `copulaBinaryOutcome`,
  `prob_stdNormalCDF_lt_eq`, `multivariate_copula_marginal_prob`, `hasLaw_copulaBinaryOutcome`,
  `multivariate_copula_marginal_prob_corrPSDProjection`,
  `hasLaw_copulaBinaryOutcome_corrPSDProjection`, `monteCarloSubsetConfidence`,
  `integral_monteCarloSampleIndicator_eq_subsetConfidence`.
* Algorithm 5 synthetic model (`CalibrateCopula`, weight mixture, multi-arm noise/scores):
  `syntheticLatentScore`, `syntheticBinaryReward`, `prob_quantile_lt_stdNormal_eq`,
  `hasLaw_and_moments_syntheticLatentScore`, `copulaBinaryCorr`, `IsCalibratedLatentMatrix`,
  `copulaBinaryCorr_zero`, `copulaBinaryCorr_one`, `syntheticArmWeight`, `syntheticMultiArmWeights`,
  `hasLaw_inner_syntheticArmWeight`, `cov_inner_syntheticMultiArmWeights`,
  `syntheticMultiArmLatentScore`, `syntheticMultiArmBinaryReward`,
  `hasLaw_and_cov_syntheticMultiArmLatentScore`.
* Equicorrelated & Eq. (24) correlation matrices: `dotProduct_equicorr_mulVec`,
  `posSemidef_equicorr_iff`, `posSemidef_equicorr_of_mem_Icc`, `posDef_equicorr_fin`,
  `empiricalCorrMatrixExample`, `empiricalCorrMatrixExample_posDef`,
  `concrete_onlineCorr_and_equicorr_check`.

## Source correspondence

* Online correlation estimator and Gaussian copula sampling: `arxiv.tex`, Appendix
  `append:exp_correlation`, Algorithms `alg:append_corr_estimator` and
  `alg:append_sample_correlated` (`arXiv:2505.15101v2`).
* Synthetic correlated data (`CalibrateCopula`, shared/unique weights, `ε_t ~ N(0, R)`),
  equicorrelated setup (`Matrix.equicorr`), and Eq. (24) `7 × 7` matrix: Appendix
  `append:exp_sensitivity`, Algorithm `alg:synthetic_generation`, line 2200, and Equation
  `eq:corr_matrix_example` (lines 2206–2218).

## Formalization Notes

* **Unit-diagonal preservation in `MakePSD` (Algorithm `alg:append_sample_correlated`)**: Plain
  spectral clamping (`spectralPSDProjection`) increases diagonal entries whenever negative
  eigenvalues exist (`exists_unitDiag_spectralPSDProjection_diag_ne_one`). `corrPSDProjection`
  applies diagonal normalization after clamping, giving an unconditional PSD unit-diagonal matrix
  (`posSemidef_corrPSDProjection`, `corrPSDProjection_diag_one`) composing with
  `multivariate_copula_marginal_prob_corrPSDProjection` and
  `hasLaw_copulaBinaryOutcome_corrPSDProjection`.
* **Copula calibration (`CalibrateCopula`, Algorithm `alg:synthetic_generation`)**: Formalized
  declaratively via `copulaBinaryCorr` and `IsCalibratedLatentMatrix` (verified at `ρ = 0`, `ρ = 1`,
  and identity witness `isCalibratedLatentMatrix_zero`); numerical root-finding and imperative
  sampling loops lie outside deductive scope.
-/

public section

namespace Papers.arxiv_2505_15101

open MeasureTheory ProbabilityTheory
open scoped BigOperators unitInterval RealInnerProductSpace Matrix

/-! ### Symmetric clipping and univariate Welford online statistics -/

/-- Clamping of a real scalar to the symmetric unit interval `[-1, 1]`. -/
def clipSymmUnit (x : ℝ) : ℝ := max (-1) (min 1 x)

/-- Unfolding equation for `clipSymmUnit`. -/
theorem clipSymmUnit_def (x : ℝ) : clipSymmUnit x = max (-1) (min 1 x) := by rfl

/-- `clipSymmUnit x` always lies in `[-1, 1]`. -/
theorem clipSymmUnit_mem_Icc (x : ℝ) : clipSymmUnit x ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- `clipSymmUnit` commutes with negation. -/
@[simp] theorem clipSymmUnit_neg (x : ℝ) : clipSymmUnit (-x) = -clipSymmUnit x := by
  rw [clipSymmUnit_def, clipSymmUnit_def]
  rcases le_total x (-1) with hx1 | hx1
  · rw [min_eq_left (by linarith), min_eq_right (by linarith), max_eq_right (by norm_num),
      max_eq_left hx1]; norm_num
  · rcases le_total x 1 with hx2 | hx2
    · rw [min_eq_right (by linarith), min_eq_right hx2,
        max_eq_right (by linarith), max_eq_right hx1]
    · rw [min_eq_right (by linarith), min_eq_left hx2, max_eq_left (by linarith),
        max_eq_right (by norm_num)]

/-- `clipSymmUnit` acts as the identity on `[-1, 1]`. -/
theorem clipSymmUnit_self_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    clipSymmUnit x = x := by rw [clipSymmUnit_def, min_eq_right hx.2, max_eq_right hx.1]

/-- Univariate Welford accumulator storing observation count, running sample mean, centered sum of
squares, and unbiased sample standard deviation (`0` when `count ≤ 1`). -/
structure WelfordAccumulator where
  /-- Number of observations incorporated so far. -/
  count : ℕ
  /-- Running empirical mean of incorporated observations. -/
  mean : ℝ
  /-- Running sum of squared deviations from the current mean. -/
  m2 : ℝ
  /-- Running unbiased sample standard deviation (`0` when `count ≤ 1`). -/
  stdDev : ℝ

/-- Initial empty Welford accumulator. -/
def welfordInit : WelfordAccumulator := ⟨0, 0, 0, 0⟩

/-- Unfolding equation for `welfordInit`. -/
theorem welfordInit_def : welfordInit = ⟨0, 0, 0, 0⟩ := by rfl

/-- Single-observation Welford update incorporating scalar observation `r`. -/
noncomputable def welfordStep (acc : WelfordAccumulator) (r : ℝ) : WelfordAccumulator :=
  let n' := acc.count + 1; let delta := r - acc.mean
  let mu' := acc.mean + delta / (n' : ℝ); let m2' := acc.m2 + (r - mu') * (r - acc.mean)
  ⟨n', mu', m2', if 1 < n' then Real.sqrt (m2' / ((n' : ℝ) - 1)) else 0⟩

/-- Unfolding equation for `welfordStep`. -/
theorem welfordStep_def (acc : WelfordAccumulator) (r : ℝ) :
    welfordStep acc r =
      let n' := acc.count + 1; let delta := r - acc.mean
      let mu' := acc.mean + delta / (n' : ℝ); let m2' := acc.m2 + (r - mu') * (r - acc.mean)
      ⟨n', mu', m2', if 1 < n' then Real.sqrt (m2' / ((n' : ℝ) - 1)) else 0⟩ := by rfl

private theorem welfordStep_count (acc : WelfordAccumulator) (r : ℝ) :
    (welfordStep acc r).count = acc.count + 1 := rfl

private theorem welfordStep_mul_mean (acc : WelfordAccumulator) (r : ℝ) :
    ((acc.count + 1 : ℕ) : ℝ) * (welfordStep acc r).mean = (acc.count : ℝ) * acc.mean + r := by
  have hn : ((acc.count + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  dsimp [welfordStep]; field_simp [hn]; push_cast; ring

/-- `welfordStep` preserves nonnegativity of the centered sum-of-squares accumulator `m2`. -/
theorem welfordStep_m2_nonneg {acc : WelfordAccumulator} (h : 0 ≤ acc.m2) (r : ℝ) :
    0 ≤ (welfordStep acc r).m2 := by
  have hn : (0 : ℝ) < ((acc.count + 1 : ℕ) : ℝ) := by positivity
  have hprod : (r - (acc.mean + (r - acc.mean) / ((acc.count + 1 : ℕ) : ℝ))) * (r - acc.mean) =
      ((acc.count : ℝ) / ((acc.count + 1 : ℕ) : ℝ)) * (r - acc.mean) ^ 2 := by
    field_simp [hn.ne']; push_cast; ring
  dsimp [welfordStep]; rw [hprod]
  exact add_nonneg h (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hn.le) (sq_nonneg _))

/-- Batch Welford execution folding `welfordStep` from `welfordInit` across `rs`. -/
noncomputable def welfordRun (rs : List ℝ) : WelfordAccumulator := rs.foldl welfordStep welfordInit

/-- Unfolding equation for `welfordRun`. -/
theorem welfordRun_def (rs : List ℝ) : welfordRun rs = rs.foldl welfordStep welfordInit := by rfl

private theorem welfordRun_concat (rs : List ℝ) (r : ℝ) :
    welfordRun (rs ++ [r]) = welfordStep (welfordRun rs) r := by simp [welfordRun_def]

/-- The observation count of `welfordRun rs` equals `rs.length`. -/
@[simp] theorem welfordRun_count (rs : List ℝ) : (welfordRun rs).count = rs.length := by
  induction rs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    rw [welfordRun_concat, welfordStep_count, ih, List.length_append]; rfl

private theorem welfordRun_length_mul_mean : ∀ rs : List ℝ,
    (rs.length : ℝ) * (welfordRun rs).mean = rs.sum := by
  intro rs; induction rs using List.reverseRecOn with
  | nil => simp [welfordRun_def, welfordInit_def]
  | append_singleton xs x ih =>
    rw [welfordRun_concat, List.length_append, List.length_singleton, List.sum_append,
      List.sum_singleton, ← welfordRun_count xs, welfordStep_mul_mean, welfordRun_count, ih]

/-- For `rs ≠ []`, `(welfordRun rs).mean` equals the exact arithmetic mean `rs.sum / rs.length`. -/
theorem welfordRun_mean_eq {rs : List ℝ} (hrs : rs ≠ []) :
    (welfordRun rs).mean = rs.sum / (rs.length : ℝ) := by
  have hlen : (rs.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (List.length_pos_iff_ne_nil.mpr hrs).ne'
  rw [eq_div_iff hlen, mul_comm, welfordRun_length_mul_mean]

private theorem sum_map_sq_sub_const (ys : List ℝ) (c : ℝ) :
    (ys.map (fun x ↦ (x - c) ^ 2)).sum =
      (ys.map (fun x ↦ x ^ 2)).sum - 2 * c * ys.sum + (ys.length : ℝ) * c ^ 2 := by
  induction ys with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [ih]; ring

private theorem sum_map_sq_sub_mean_append (xs : List ℝ) (r : ℝ) :
    ((xs ++ [r]).map (fun x ↦ (x - (welfordStep (welfordRun xs) r).mean) ^ 2)).sum =
      (xs.map (fun x ↦ (x - (welfordRun xs).mean) ^ 2)).sum +
        (r - (welfordStep (welfordRun xs) r).mean) * (r - (welfordRun xs).mean) := by
  let μ := (welfordRun xs).mean; let μ' := (welfordStep (welfordRun xs) r).mean
  have hxs_sum : xs.sum = (xs.length : ℝ) * μ := (welfordRun_length_mul_mean xs).symm
  have hstep : ((xs.length + 1 : ℕ) : ℝ) * μ' = (xs.length : ℝ) * μ + r := by
    simpa [μ, μ', welfordRun_count] using welfordStep_mul_mean (welfordRun xs) r
  rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  change (xs.map (fun x ↦ (x - μ') ^ 2)).sum + (r - μ') ^ 2 =
    (xs.map (fun x ↦ (x - μ) ^ 2)).sum + (r - μ') * (r - μ)
  rw [sum_map_sq_sub_const xs μ', sum_map_sq_sub_const xs μ, hxs_sum,
    show r = ((xs.length + 1 : ℕ) : ℝ) * μ' - (xs.length : ℝ) * μ by linarith]; push_cast; ring

/-- Exact Welford centered sum-of-squares identity: `(welfordRun rs).m2` equals
`∑_{x ∈ rs} (x - (welfordRun rs).mean)^2`. -/
theorem welfordRun_m2_eq (rs : List ℝ) :
    (welfordRun rs).m2 = (rs.map (fun x ↦ (x - (welfordRun rs).mean) ^ 2)).sum := by
  induction rs using List.reverseRecOn with
  | nil => simp [welfordRun_def, welfordInit_def]
  | append_singleton xs r ih => rw [welfordRun_concat, sum_map_sq_sub_mean_append, ← ih]; rfl

private theorem welfordRun_m2_nonneg (rs : List ℝ) : 0 ≤ (welfordRun rs).m2 := by
  rw [welfordRun_m2_eq]
  exact List.sum_nonneg fun y hy ↦ by obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy; exact sq_nonneg _

/-- For `1 < rs.length`, `((welfordRun rs).stdDev) ^ 2` equals the exact unbiased sample variance
`∑_{x ∈ rs} (x - mean)^2 / (rs.length - 1)`. -/
theorem welfordRun_stdDev_sq {rs : List ℝ} (hlen : 1 < rs.length) :
    ((welfordRun rs).stdDev) ^ 2 =
      (rs.map (fun x ↦ (x - (welfordRun rs).mean) ^ 2)).sum / ((rs.length : ℝ) - 1) := by
  induction rs using List.reverseRecOn with
  | nil => simp at hlen
  | append_singleton xs r _ =>
    have hlen' : 1 < xs.length + 1 := by simpa using hlen
    have hdenom : 0 ≤ ((xs.length + 1 : ℕ) : ℝ) - 1 := by
      linarith [show (1 : ℝ) ≤ ((xs.length + 1 : ℕ) : ℝ) by exact_mod_cast hlen'.le]
    have hstd : (welfordRun (xs ++ [r])).stdDev =
        Real.sqrt ((welfordRun (xs ++ [r])).m2 / (((xs.length + 1 : ℕ) : ℝ) - 1)) := by
      rw [welfordRun_concat]; simp [welfordStep, hlen']
    rw [hstd, List.length_append, List.length_singleton,
      Real.sq_sqrt (div_nonneg (welfordRun_m2_nonneg _) hdenom), welfordRun_m2_eq]

/-! ### Multivariate online correlation estimator -/

/-- State of the incremental pairwise correlation estimator across `K` models. -/
structure OnlineCorrelationEstimator (K : ℕ) where
  /-- Per-model univariate Welford statistics. -/
  uni : Fin K → WelfordAccumulator
  /-- Pairwise co-occurrence count matrix `N_{i, j}`. -/
  coCount : Matrix (Fin K) (Fin K) ℕ
  /-- Pairwise accumulated deviation matrix `M_{i, j}`. -/
  coDev : Matrix (Fin K) (Fin K) ℝ
  /-- Estimated correlation matrix `C_{i, j}`. -/
  corrMatrix : Matrix (Fin K) (Fin K) ℝ

/-- Initial `OnlineCorrelationEstimator` with identity correlation matrix `1`. -/
def onlineCorrInit (K : ℕ) : OnlineCorrelationEstimator K := ⟨fun _ ↦ welfordInit, 0, 0, 1⟩

/-- Unfolding equation for `onlineCorrInit`. -/
theorem onlineCorrInit_def (K : ℕ) : onlineCorrInit K = ⟨fun _ ↦ welfordInit, 0, 0, 1⟩ := by rfl

/-- Single-round update of `OnlineCorrelationEstimator` given reward vector `r` on subset `A`. -/
noncomputable def onlineCorrUpdate {K : ℕ} (est : OnlineCorrelationEstimator K)
    (r : Fin K → ℝ) (A : Finset (Fin K)) : OnlineCorrelationEstimator K :=
  let u := fun i ↦ if i ∈ A then welfordStep (est.uni i) (r i) else est.uni i
  let n := Matrix.of fun i j ↦
    if i ≠ j ∧ i ∈ A ∧ j ∈ A then est.coCount i j + 1 else est.coCount i j
  let m := Matrix.of fun i j ↦
    if i ≠ j ∧ i ∈ A ∧ j ∈ A then est.coDev i j + (r i - (u i).mean) * (r j - (u j).mean)
    else est.coDev i j
  ⟨u, n, m, Matrix.of fun i j ↦ if i ≠ j ∧ i ∈ A ∧ j ∈ A ∧ 1 < n i j then
    clipSymmUnit ((m i j / (((n i j : ℕ) : ℝ) - 1)) / ((u i).stdDev * (u j).stdDev))
    else est.corrMatrix i j⟩

/-- Unfolding equation for `onlineCorrUpdate`. -/
theorem onlineCorrUpdate_def {K : ℕ} (est : OnlineCorrelationEstimator K)
    (r : Fin K → ℝ) (A : Finset (Fin K)) :
    onlineCorrUpdate est r A =
      let u := fun i ↦ if i ∈ A then welfordStep (est.uni i) (r i) else est.uni i
      let n := Matrix.of fun i j ↦
        if i ≠ j ∧ i ∈ A ∧ j ∈ A then est.coCount i j + 1 else est.coCount i j
      let m := Matrix.of fun i j ↦
        if i ≠ j ∧ i ∈ A ∧ j ∈ A then est.coDev i j + (r i - (u i).mean) * (r j - (u j).mean)
        else est.coDev i j
      ⟨u, n, m, Matrix.of fun i j ↦ if i ≠ j ∧ i ∈ A ∧ j ∈ A ∧ 1 < n i j then
        clipSymmUnit ((m i j / (((n i j : ℕ) : ℝ) - 1)) / ((u i).stdDev * (u j).stdDev))
        else est.corrMatrix i j⟩ := by rfl

/-- `onlineCorrUpdate` preserves symmetry of `coCount`. -/
theorem onlineCorrUpdate_coCount_isSymm {K : ℕ} {est : OnlineCorrelationEstimator K}
    (hCount : est.coCount.IsSymm) (r : Fin K → ℝ) (A : Finset (Fin K)) :
    (onlineCorrUpdate est r A).coCount.IsSymm := by
  ext i j; rw [onlineCorrUpdate_def]; simp only [Matrix.transpose_apply, Matrix.of_apply]
  by_cases hij : i = j <;> by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;>
    simp [hij, Ne.symm, hi, hj, hCount.apply i j]

/-- `onlineCorrUpdate` preserves symmetry of `coDev`. -/
theorem onlineCorrUpdate_coDev_isSymm {K : ℕ} {est : OnlineCorrelationEstimator K}
    (hDev : est.coDev.IsSymm) (r : Fin K → ℝ) (A : Finset (Fin K)) :
    (onlineCorrUpdate est r A).coDev.IsSymm := by
  ext i j; rw [onlineCorrUpdate_def]; simp only [Matrix.transpose_apply, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;>
      simp [hij, Ne.symm hij, hi, hj, hDev.apply i j, mul_comm]

/-- `onlineCorrUpdate` preserves symmetry of `corrMatrix` whenever `coCount`, `coDev`, and
`corrMatrix` are symmetric. -/
theorem onlineCorrUpdate_isSymm {K : ℕ} {est : OnlineCorrelationEstimator K}
    (hCount : est.coCount.IsSymm) (hDev : est.coDev.IsSymm) (hCorr : est.corrMatrix.IsSymm)
    (r : Fin K → ℝ) (A : Finset (Fin K)) :
    (onlineCorrUpdate est r A).corrMatrix.IsSymm := by
  ext i j; rw [onlineCorrUpdate_def]; simp only [Matrix.transpose_apply, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
    · simp only [ne_eq, hij, Ne.symm hij, hi, hj, not_false_eq_true, true_and, and_self, ↓reduceIte]
      rw [hCount.apply i j, hDev.apply i j, hCorr.apply i j, mul_comm (r j - _) (r i - _),
        mul_comm (welfordStep (est.uni j) (r j)).stdDev (welfordStep (est.uni i) (r i)).stdDev]
    all_goals simp [hi, hj, hCorr.apply i j]

/-- `onlineCorrUpdate` preserves unit diagonal entries of `corrMatrix`. -/
theorem onlineCorrUpdate_diag_one {K : ℕ} {est : OnlineCorrelationEstimator K}
    (hDiag : ∀ i, est.corrMatrix i i = 1) (r : Fin K → ℝ) (A : Finset (Fin K)) (i : Fin K) :
    (onlineCorrUpdate est r A).corrMatrix i i = 1 := by rw [onlineCorrUpdate_def]; simp [hDiag i]

/-- `onlineCorrUpdate` preserves membership of all `corrMatrix` entries in `[-1, 1]`. -/
theorem onlineCorrUpdate_entries_mem_Icc {K : ℕ} {est : OnlineCorrelationEstimator K}
    (hMem : ∀ i j, est.corrMatrix i j ∈ Set.Icc (-1 : ℝ) 1)
    (r : Fin K → ℝ) (A : Finset (Fin K)) (i j : Fin K) :
    (onlineCorrUpdate est r A).corrMatrix i j ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [onlineCorrUpdate_def]; dsimp only [Matrix.of_apply]
  split_ifs <;> first | exact clipSymmUnit_mem_Icc _ | exact hMem i j

/-! ### Spectral positive-semidefinite projection -/

/-- Symmetrization `(1 / 2) • (C + Cᵀ)` of a real `K × K` matrix. -/
noncomputable def symmetrizeMatrix {K : ℕ} (C : Matrix (Fin K) (Fin K) ℝ) :
    Matrix (Fin K) (Fin K) ℝ := (1 / 2 : ℝ) • (C + Cᵀ)

/-- Unfolding equation for `symmetrizeMatrix`. -/
theorem symmetrizeMatrix_def {K : ℕ} (C : Matrix (Fin K) (Fin K) ℝ) :
    symmetrizeMatrix C = (1 / 2 : ℝ) • (C + Cᵀ) := by rfl

/-- `symmetrizeMatrix C` is Hermitian (symmetric) for every real matrix `C`. -/
theorem isHermitian_symmetrizeMatrix {K : ℕ} (C : Matrix (Fin K) (Fin K) ℝ) :
    (symmetrizeMatrix C).IsHermitian := by
  ext i j; rw [symmetrizeMatrix_def]; simp only [Matrix.conjTranspose_apply, star_trivial,
    Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]; ring

private theorem symmetrizeMatrix_eq_self {K : ℕ} {C : Matrix (Fin K) (Fin K) ℝ} (hC : C.IsSymm) :
    symmetrizeMatrix C = C := by
  ext i j; rw [symmetrizeMatrix_def]; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  have ht : Cᵀ i j = C i j := hC.apply i j; linarith

/-- Spectral projection of a real `K × K` matrix onto the positive-semidefinite cone via
symmetrization and clamping negative eigenvalues to `0`. -/
noncomputable def spectralPSDProjection {K : ℕ} (C : Matrix (Fin K) (Fin K) ℝ) :
    Matrix (Fin K) (Fin K) ℝ :=
  let hS := isHermitian_symmetrizeMatrix C
  let U : Matrix (Fin K) (Fin K) ℝ := (hS.eigenvectorUnitary : Matrix (Fin K) (Fin K) ℝ)
  U * Matrix.diagonal (fun i ↦ max 0 (hS.eigenvalues i)) * Uᴴ

/-- Unfolding equation for `spectralPSDProjection`. -/
theorem spectralPSDProjection_def {K : ℕ} (C : Matrix (Fin K) (Fin K) ℝ) :
    spectralPSDProjection C =
      let hS := isHermitian_symmetrizeMatrix C
      let U : Matrix (Fin K) (Fin K) ℝ := (hS.eigenvectorUnitary : Matrix (Fin K) (Fin K) ℝ)
      U * Matrix.diagonal (fun i ↦ max 0 (hS.eigenvalues i)) * Uᴴ := by rfl

/-- For every real `K × K` matrix `C`, `spectralPSDProjection C` is positive semidefinite. -/
theorem posSemidef_spectralPSDProjection {K : ℕ} (C : Matrix (Fin K) (Fin K) ℝ) :
    (spectralPSDProjection C).PosSemidef := by
  rw [spectralPSDProjection_def]
  exact (Matrix.PosSemidef.diagonal (fun i ↦ le_max_left 0 _)).mul_mul_conjTranspose_same _

/-- `spectralPSDProjection` fixes every positive-semidefinite matrix `C`. -/
theorem spectralPSDProjection_eq_self_of_posSemidef {K : ℕ} {C : Matrix (Fin K) (Fin K) ℝ}
    (hC : C.PosSemidef) : spectralPSDProjection C = C := by
  have hSymm : symmetrizeMatrix C = C := symmetrizeMatrix_eq_self hC.isHermitian
  have hPSD_symm : (symmetrizeMatrix C).PosSemidef := hSymm.symm ▸ hC
  let hS := isHermitian_symmetrizeMatrix C
  have hmax : (fun i ↦ max 0 (hS.eigenvalues i)) = hS.eigenvalues :=
    funext fun i ↦ max_eq_right (hPSD_symm.eigenvalues_nonneg i)
  have hspec := hS.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at hspec
  rw [spectralPSDProjection_def]; dsimp only; rw [hmax]; exact hspec.symm.trans hSymm

private theorem posSemidef_spectralPSDProjection_sub {K : ℕ} (C : Matrix (Fin K) (Fin K) ℝ) :
    (spectralPSDProjection C - symmetrizeMatrix C).PosSemidef := by
  have hspec : symmetrizeMatrix C =
      ((isHermitian_symmetrizeMatrix C).eigenvectorUnitary : Matrix (Fin K) (Fin K) ℝ) *
        Matrix.diagonal (isHermitian_symmetrizeMatrix C).eigenvalues *
        ((isHermitian_symmetrizeMatrix C).eigenvectorUnitary : Matrix (Fin K) (Fin K) ℝ)ᴴ := by
    have h := (isHermitian_symmetrizeMatrix C).spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h; simpa [Matrix.star_eq_conjTranspose] using h
  have heq : spectralPSDProjection C - symmetrizeMatrix C =
      ((isHermitian_symmetrizeMatrix C).eigenvectorUnitary : Matrix (Fin K) (Fin K) ℝ) *
        Matrix.diagonal (fun i ↦ max 0 ((isHermitian_symmetrizeMatrix C).eigenvalues i) -
          (isHermitian_symmetrizeMatrix C).eigenvalues i) *
        ((isHermitian_symmetrizeMatrix C).eigenvectorUnitary : Matrix (Fin K) (Fin K) ℝ)ᴴ := by
    rw [spectralPSDProjection_def]; dsimp only; conv_lhs => rhs; rw [hspec]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]; congr 2; ext i j; by_cases h : i = j <;> simp [h]
  rw [heq]; exact (Matrix.PosSemidef.diagonal fun i ↦
    sub_nonneg.mpr (le_max_right 0 _)).mul_mul_conjTranspose_same _

/-- Plain spectral clamping never decreases diagonal entries of `symmetrizeMatrix C`; in
particular, whenever `C i i = 1`, `(spectralPSDProjection C) i i ≥ 1`. -/
theorem diag_ge_one_spectralPSDProjection {K : ℕ} (C : Matrix (Fin K) (Fin K) ℝ) (i : Fin K)
    (hii : C i i = 1) : 1 ≤ (spectralPSDProjection C) i i := by
  have hdiff : 0 ≤ (spectralPSDProjection C - symmetrizeMatrix C) i i :=
    (posSemidef_spectralPSDProjection_sub C).diag_nonneg
  have hsymm : (symmetrizeMatrix C) i i = 1 := by
    rw [symmetrizeMatrix_def]; simp [Matrix.smul_apply, Matrix.add_apply, hii]; norm_num
  have h0 : 0 ≤ (spectralPSDProjection C) i i - (symmetrizeMatrix C) i i := by
    simpa [Matrix.sub_apply] using hdiff
  linarith

private theorem eq_zero_of_posSemidef_diag_zero {K : ℕ} {M : Matrix (Fin K) (Fin K) ℝ}
    (hM : M.PosSemidef) (hdiag : ∀ i, M i i = 0) : M = 0 := by
  ext i j; change M i j = 0; by_contra hij
  let t : ℝ := -(M j j + 1) / (2 * M i j)
  let v : Fin K → ℝ := fun k ↦ (if k = i then t else 0) + (if k = j then 1 else 0)
  have hq : 0 ≤ star v ⬝ᵥ (M *ᵥ v) := hM.dotProduct_mulVec_nonneg v
  have hsplit : star v ⬝ᵥ (M *ᵥ v) = t * t * M i i + t * M i j + t * M j i + M j j := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, v, add_mul, mul_add, ite_mul, zero_mul,
      mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hji : M j i = M i j := by simpa using hM.isHermitian.apply i j
  rw [hsplit, hdiag i, hji] at hq
  have hne : (2 * M i j) ≠ 0 := mul_ne_zero two_ne_zero hij
  have hval : 0 + t * M i j + t * M i j + M j j = -1 := by dsimp [t]; field_simp; ring
  linarith

/-- Concrete `3 × 3` symmetric unit-diagonal correlation-like matrix with entries in `[-1, 1]`
whose `spectralPSDProjection` fails to preserve unit diagonal. -/
theorem exists_unitDiag_spectralPSDProjection_diag_ne_one :
    let C : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 1, 1], ![1, 1, -1], ![1, -1, 1]]
    C.IsSymm ∧ (∀ i, C i i = 1) ∧ (∀ i j, C i j ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∃ i : Fin 3, (spectralPSDProjection C) i i ≠ 1 := by
  let C : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 1, 1], ![1, 1, -1], ![1, -1, 1]]
  have hsymm : C.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hdiag : ∀ i, C i i = 1 := fun i ↦ by fin_cases i <;> simp [C]
  refine ⟨hsymm, hdiag, fun i j ↦ by fin_cases i <;> fin_cases j <;> simp, ?_⟩
  by_contra hall; push Not at hall
  have hMeq0 : spectralPSDProjection C - C = 0 := eq_zero_of_posSemidef_diag_zero
    (by simpa [symmetrizeMatrix_eq_self hsymm] using posSemidef_spectralPSDProjection_sub C)
    fun i ↦ by rw [Matrix.sub_apply, hdiag i, sub_eq_zero]; exact hall i
  have hCpsd : C.PosSemidef := sub_eq_zero.mp hMeq0 ▸ posSemidef_spectralPSDProjection C
  have hq : 0 ≤ star (![1, -1, -1] : Fin 3 → ℝ) ⬝ᵥ (C *ᵥ ![1, -1, -1]) :=
    hCpsd.dotProduct_mulVec_nonneg ![1, -1, -1]
  have hneg : star (![1, -1, -1] : Fin 3 → ℝ) ⬝ᵥ (C *ᵥ ![1, -1, -1]) = -3 := by
    simp [C, dotProduct, Matrix.mulVec, Fin.sum_univ_three]; norm_num
  linarith

/-- Unit-diagonal positive-semidefinite correlation projection: applies `spectralPSDProjection`
followed by diagonal rescaling `D⁻¹ P D⁻¹` (setting zero-variance coordinates to `1` on the
diagonal) so that the result is unconditionally positive semidefinite with unit diagonal. -/
noncomputable def corrPSDProjection {K : ℕ} (C : Matrix (Fin K) (Fin K) ℝ) :
    Matrix (Fin K) (Fin K) ℝ :=
  let P := spectralPSDProjection C
  let d : Fin K → ℝ := fun i ↦ if 0 < P i i then (Real.sqrt (P i i))⁻¹ else 0
  let E : Matrix (Fin K) (Fin K) ℝ := Matrix.diagonal fun i ↦ if 0 < P i i then (0 : ℝ) else 1
  Matrix.diagonal d * P * Matrix.diagonal d + E

/-- Unfolding equation for `corrPSDProjection`. -/
theorem corrPSDProjection_def {K : ℕ} (C : Matrix (Fin K) (Fin K) ℝ) :
    corrPSDProjection C =
      let P := spectralPSDProjection C
      let d : Fin K → ℝ := fun i ↦ if 0 < P i i then (Real.sqrt (P i i))⁻¹ else 0
      let E : Matrix (Fin K) (Fin K) ℝ := Matrix.diagonal fun i ↦ if 0 < P i i then (0 : ℝ) else 1
      Matrix.diagonal d * P * Matrix.diagonal d + E := by rfl

/-- For every real `K × K` matrix `C`, `corrPSDProjection C` is positive semidefinite. -/
theorem posSemidef_corrPSDProjection {K : ℕ} (C : Matrix (Fin K) (Fin K) ℝ) :
    (corrPSDProjection C).PosSemidef := by
  rw [corrPSDProjection_def]; let P := spectralPSDProjection C
  let d : Fin K → ℝ := fun i ↦ if 0 < P i i then (Real.sqrt (P i i))⁻¹ else 0
  have hD : (Matrix.diagonal d).IsHermitian := by
    ext i j; by_cases h : i = j <;> simp [Matrix.conjTranspose_apply, h, Ne.symm]
  have h1 : (Matrix.diagonal d * P * Matrix.diagonal d).PosSemidef := by
    simpa [P, hD.eq] using
      (posSemidef_spectralPSDProjection C).mul_mul_conjTranspose_same (Matrix.diagonal d)
  exact h1.add (Matrix.PosSemidef.diagonal fun i ↦ by split_ifs <;> norm_num)

/-- For every real `K × K` matrix `C` and coordinate `i`, `(corrPSDProjection C) i i = 1`. -/
theorem corrPSDProjection_diag_one {K : ℕ} (C : Matrix (Fin K) (Fin K) ℝ) (i : Fin K) :
    (corrPSDProjection C) i i = 1 := by
  rw [corrPSDProjection_def]; dsimp only
  simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_apply,
    ↓reduceIte]
  by_cases h : 0 < (spectralPSDProjection C) i i
  · simp only [h, ↓reduceIte, add_zero]
    rw [show (Real.sqrt ((spectralPSDProjection C) i i))⁻¹ * (spectralPSDProjection C) i i *
          (Real.sqrt ((spectralPSDProjection C) i i))⁻¹ =
        (spectralPSDProjection C) i i / (Real.sqrt ((spectralPSDProjection C) i i) *
          Real.sqrt ((spectralPSDProjection C) i i)) by ring,
      Real.mul_self_sqrt h.le, div_self h.ne']
  · simp [h]

/-- When `C` has unit diagonal (`∀ i, C i i = 1`), `corrPSDProjection C` coincides purely with
diagonal rescaling of `spectralPSDProjection C`. -/
theorem corrPSDProjection_eq_diagonal_rescaled_of_diag_one {K : ℕ}
    {C : Matrix (Fin K) (Fin K) ℝ} (hDiag : ∀ i, C i i = 1) (i j : Fin K) :
    (corrPSDProjection C) i j = (spectralPSDProjection C) i j /
      (Real.sqrt ((spectralPSDProjection C) i i) * Real.sqrt ((spectralPSDProjection C) j j)) := by
  have hi := lt_of_lt_of_le zero_lt_one (diag_ge_one_spectralPSDProjection C i (hDiag i))
  have hj := lt_of_lt_of_le zero_lt_one (diag_ge_one_spectralPSDProjection C j (hDiag j))
  rw [corrPSDProjection_def]; dsimp only
  simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_apply,
    hi, hj, ↓reduceIte]
  by_cases hij : i = j <;> simp [hij] <;> ring

/-- `corrPSDProjection` fixes every positive-semidefinite matrix `C` with unit diagonal. -/
theorem corrPSDProjection_eq_self_of_posSemidef {K : ℕ} {C : Matrix (Fin K) (Fin K) ℝ}
    (hC : C.PosSemidef) (hDiag : ∀ i, C i i = 1) : corrPSDProjection C = C := by
  ext i j
  rw [corrPSDProjection_eq_diagonal_rescaled_of_diag_one hDiag i j,
    spectralPSDProjection_eq_self_of_posSemidef hC, hDiag i, hDiag j]; simp

/-! ### Gaussian copula binary thresholding and Monte Carlo subset confidence -/

/-- Standard normal cumulative distribution function `Φ(z) = cdf (gaussianReal 0 1) z`. -/
noncomputable def stdNormalCDF (z : ℝ) : ℝ := cdf (gaussianReal 0 1) z

/-- Unfolding equation for `stdNormalCDF`. -/
theorem stdNormalCDF_def (z : ℝ) : stdNormalCDF z = cdf (gaussianReal 0 1) z := by rfl

private theorem strictMono_stdNormalCDF : StrictMono stdNormalCDF := fun _ _ hab ↦ by
  rw [stdNormalCDF_def, stdNormalCDF_def]
  exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hab

private theorem continuous_stdNormalCDF : Continuous stdNormalCDF := by
  rw [show stdNormalCDF = cdf (gaussianReal 0 1) from funext stdNormalCDF_def]
  exact continuous_iff_continuousAt.mpr fun x ↦
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt

private theorem stdNormalCDF_quantile_eq {m : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1) :
    stdNormalCDF ((gaussianReal 0 1).quantile m) = m := by
  have hcont : Continuous (cdf (gaussianReal 0 1)) := by
    simpa [funext stdNormalCDF_def] using continuous_stdNormalCDF
  rw [stdNormalCDF_def]
  exact Measure.cdf_quantile (gaussianReal 0 1) hcont hm.1 hm.2

/-- Exact probability integral transform identity for standard normal thresholding: for
`Z ~ N(0, 1)` and `m ∈ [0, 1]`, `P.real {ω | stdNormalCDF (Z ω) < m} = m`. -/
theorem prob_stdNormalCDF_lt_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    P.real {ω | stdNormalCDF (Z ω) < m} = m := by
  rw [hZ.measureReal_eq (p := fun z ↦ stdNormalCDF z < m)
    (measurableSet_lt continuous_stdNormalCDF.measurable measurable_const)]
  rcases eq_or_lt_of_le hm.1 with rfl | hm0
  · rw [show {z : ℝ | stdNormalCDF z < 0} = ∅ from Set.eq_empty_of_forall_notMem fun z hz ↦
        not_le_of_gt hz (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z).le,
      measureReal_empty]
  · rcases eq_or_lt_of_le hm.2 with rfl | hm1
    · rw [show {z : ℝ | stdNormalCDF z < 1} = Set.univ from Set.eq_univ_of_forall fun z ↦
        TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero z]; simp
    · let q := (gaussianReal 0 1).quantile m
      have hcq : stdNormalCDF q = m := stdNormalCDF_quantile_eq ⟨hm0, hm1⟩
      have hset : {z : ℝ | stdNormalCDF z < m} = Set.Iio q := by
        ext z; simp only [Set.mem_ofPred_eq, Set.mem_Iio, ← hcq, strictMono_stdNormalCDF.lt_iff_lt]
      have hsing : (gaussianReal 0 1).real {q} = 0 := by
        simpa using TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero
          (le_refl q) (by simp) (Set.singleton_subset_iff.mpr ⟨le_refl q, le_refl q⟩)
      have hprob : (gaussianReal 0 1).real (Set.Iic q) = (gaussianReal 0 1).real (Set.Iio q) := by
        rw [← Set.Iio_union_right, measureReal_def,
          measure_union' (Set.disjoint_singleton_right.mpr (by simp)) measurableSet_Iio,
          (measureReal_eq_zero_iff (h := measure_ne_top _ _)).mp hsing, add_zero, ← measureReal_def]
      rw [hset, ← hprob, ← cdf_eq_real, ← stdNormalCDF_def, hcq]

/-- Binary correctness sample `1{Φ(z_j) < μ_j}` obtained by coordinatewise Gaussian copula
thresholding of latent vector `z` at target marginals `mu`. -/
noncomputable def copulaBinaryOutcome {K : ℕ} (mu : Fin K → ℝ)
    (z : EuclideanSpace ℝ (Fin K)) (j : Fin K) : ℝ := if stdNormalCDF (z j) < mu j then 1 else 0

/-- Unfolding equation for `copulaBinaryOutcome`. -/
theorem copulaBinaryOutcome_def {K : ℕ} (mu : Fin K → ℝ)
    (z : EuclideanSpace ℝ (Fin K)) (j : Fin K) :
    copulaBinaryOutcome mu z j = if stdNormalCDF (z j) < mu j then 1 else 0 := by rfl

/-- Each coordinate `Z ω j` of `Z ~ N(0, C_psd)` with positive-semidefinite unit-diagonal `C_psd`
has standard normal law `gaussianReal 0 1`. -/
theorem hasLaw_eval_multivariateGaussian_unit_diag {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {K : ℕ} {C_psd : Matrix (Fin K) (Fin K) ℝ} (hPSD : C_psd.PosSemidef)
    (hDiag : ∀ j, C_psd j j = 1) {Z : Ω → EuclideanSpace ℝ (Fin K)}
    (hZ : HasLaw Z (multivariateGaussian 0 C_psd) P) (j : Fin K) :
    HasLaw (fun ω ↦ Z ω j) (gaussianReal 0 1) P := by
  have hmp := measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ (Fin K))) hPSD (i := j)
  rw [show (0 : EuclideanSpace ℝ (Fin K)) j = 0 from rfl,
    show (C_psd j j).toNNReal = 1 by rw [hDiag j]; exact Real.toNNReal_one] at hmp
  exact hmp.fun_comp_hasLaw hZ

/-- Marginal correctness probability preservation for Gaussian copula sampling: for
`Z ~ N(0, C_psd)` with positive-semidefinite unit-diagonal `C_psd`,
`P.real {ω | Φ(Z ω j) < mu j} = mu j`. -/
theorem multivariate_copula_marginal_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {K : ℕ}
    {C_psd : Matrix (Fin K) (Fin K) ℝ} (hPSD : C_psd.PosSemidef) (hDiag : ∀ j, C_psd j j = 1)
    {Z : Ω → EuclideanSpace ℝ (Fin K)} (hZ : HasLaw Z (multivariateGaussian 0 C_psd) P)
    (mu : Fin K → unitInterval) (j : Fin K) :
    P.real {ω | stdNormalCDF (Z ω j) < (mu j : ℝ)} = (mu j : ℝ) :=
  prob_stdNormalCDF_lt_eq (hasLaw_eval_multivariateGaussian_unit_diag hPSD hDiag hZ j)
    ⟨(mu j).2.1, (mu j).2.2⟩

/-- Exact Bernoulli marginal law of `copulaBinaryOutcome`: each coordinate `j` has law
`bernoulliMeasure 1 0 (mu j)`. -/
theorem hasLaw_copulaBinaryOutcome {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {K : ℕ}
    {C_psd : Matrix (Fin K) (Fin K) ℝ} (hPSD : C_psd.PosSemidef) (hDiag : ∀ j, C_psd j j = 1)
    {Z : Ω → EuclideanSpace ℝ (Fin K)} (hZ : HasLaw Z (multivariateGaussian 0 C_psd) P)
    (mu : Fin K → unitInterval) (j : Fin K) :
    HasLaw (fun ω ↦ copulaBinaryOutcome (fun k ↦ (mu k : ℝ)) (Z ω) j)
      (bernoulliMeasure (1 : ℝ) 0 (mu j)) P := by
  let E : Set ℝ := {x : ℝ | stdNormalCDF x < (mu j : ℝ)}
  have hE_meas : MeasurableSet E :=
    measurableSet_lt continuous_stdNormalCDF.measurable measurable_const
  have hind := hasLaw_indicator_one_bernoulliMeasure (M := ℝ)
    (P := gaussianReal 0 1) hE_meas.nullMeasurableSet
  have hmu_eq : (⟨(gaussianReal 0 1).real E, ⟨measureReal_nonneg, measureReal_le_one⟩⟩ :
      unitInterval) = mu j :=
    Subtype.ext (prob_stdNormalCDF_lt_eq HasLaw.id ⟨(mu j).2.1, (mu j).2.2⟩)
  rw [hmu_eq] at hind
  refine (hind.fun_comp (hasLaw_eval_multivariateGaussian_unit_diag hPSD hDiag hZ j)).congr
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only; rw [copulaBinaryOutcome_def]
  by_cases h : stdNormalCDF (Z ω j) < (mu j : ℝ) <;> simp [E, Set.indicator, h]

/-- Unconditional marginal correctness probability preservation for Gaussian copula sampling
composed with `corrPSDProjection`: for any estimated correlation matrix `C` and
`Z ~ N(0, corrPSDProjection C)`, `P.real {ω | Φ(Z ω j) < mu j} = mu j`. -/
theorem multivariate_copula_marginal_prob_corrPSDProjection {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {K : ℕ} (C : Matrix (Fin K) (Fin K) ℝ)
    {Z : Ω → EuclideanSpace ℝ (Fin K)}
    (hZ : HasLaw Z (multivariateGaussian 0 (corrPSDProjection C)) P)
    (mu : Fin K → unitInterval) (j : Fin K) :
    P.real {ω | stdNormalCDF (Z ω j) < (mu j : ℝ)} = (mu j : ℝ) :=
  multivariate_copula_marginal_prob (posSemidef_corrPSDProjection C)
    (corrPSDProjection_diag_one C) hZ mu j

/-- Unconditional Bernoulli marginal law of `copulaBinaryOutcome` composed with
`corrPSDProjection`: for any estimated correlation matrix `C` and `Z ~ N(0, corrPSDProjection C)`,
each coordinate `j` has law `bernoulliMeasure 1 0 (mu j)`. -/
theorem hasLaw_copulaBinaryOutcome_corrPSDProjection {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {K : ℕ} (C : Matrix (Fin K) (Fin K) ℝ)
    {Z : Ω → EuclideanSpace ℝ (Fin K)}
    (hZ : HasLaw Z (multivariateGaussian 0 (corrPSDProjection C)) P)
    (mu : Fin K → unitInterval) (j : Fin K) :
    HasLaw (fun ω ↦ copulaBinaryOutcome (fun k ↦ (mu k : ℝ)) (Z ω) j)
      (bernoulliMeasure (1 : ℝ) 0 (mu j)) P :=
  hasLaw_copulaBinaryOutcome (posSemidef_corrPSDProjection C) (corrPSDProjection_diag_one C) hZ mu j

/-- Indicator `1{W_A / 2 < ∑_{i ∈ A} w_i x_i}` of strict weighted-half correctness. -/
noncomputable def monteCarloSampleIndicator {K : ℕ} (A : Finset (Fin K)) (w x : Fin K → ℝ) : ℝ :=
  if totalWeight A w / 2 < ∑ i ∈ A, w i * x i then 1 else 0

/-- Unfolding equation for `monteCarloSampleIndicator`. -/
theorem monteCarloSampleIndicator_def {K : ℕ} (A : Finset (Fin K)) (w x : Fin K → ℝ) :
    monteCarloSampleIndicator A w x =
      if totalWeight A w / 2 < ∑ i ∈ A, w i * x i then 1 else 0 := by rfl

/-- Monte Carlo subset confidence estimator averaging `monteCarloSampleIndicator A w` across
`samples` (`0` when `samples = []`). -/
noncomputable def monteCarloSubsetConfidence {K : ℕ} (samples : List (Fin K → ℝ))
    (A : Finset (Fin K)) (w : Fin K → ℝ) : ℝ :=
  if samples.isEmpty then 0
  else (samples.map (monteCarloSampleIndicator A w)).sum / (samples.length : ℝ)

/-- Unfolding equation for `monteCarloSubsetConfidence`. -/
theorem monteCarloSubsetConfidence_def {K : ℕ} (samples : List (Fin K → ℝ))
    (A : Finset (Fin K)) (w : Fin K → ℝ) :
    monteCarloSubsetConfidence samples A w =
      if samples.isEmpty then 0
      else (samples.map (monteCarloSampleIndicator A w)).sum / (samples.length : ℝ) := by rfl

/-- `monteCarloSubsetConfidence` always takes values in `[0, 1]`. -/
theorem monteCarloSubsetConfidence_mem_Icc {K : ℕ} (samples : List (Fin K → ℝ))
    (A : Finset (Fin K)) (w : Fin K → ℝ) :
    monteCarloSubsetConfidence samples A w ∈ Set.Icc (0 : ℝ) 1 := by
  rw [monteCarloSubsetConfidence_def]; cases samples with
  | nil => simp
  | cons x xs =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Set.mem_Icc]
    have hlen_pos : (0 : ℝ) < ((x :: xs).length : ℝ) := by simp only [List.length_cons]; positivity
    have hsum : ∀ ys : List (Fin K → ℝ), 0 ≤ (ys.map (monteCarloSampleIndicator A w)).sum ∧
        (ys.map (monteCarloSampleIndicator A w)).sum ≤ (ys.length : ℝ) := fun ys ↦ by
      induction ys with
      | nil => simp
      | cons y ys ih =>
        have hy : 0 ≤ monteCarloSampleIndicator A w y ∧ monteCarloSampleIndicator A w y ≤ 1 := by
          rw [monteCarloSampleIndicator_def]; split_ifs <;> constructor <;> norm_num
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        exact ⟨by linarith, by linarith⟩
    exact ⟨div_nonneg (hsum _).1 hlen_pos.le, (div_le_one hlen_pos).mpr (hsum _).2⟩

/-- Under conditional independence `X_i ~ Bernoulli(L_i)` on `A`, the expected value of
`monteCarloSampleIndicator A w (fun i ↦ X i ω)` equals `subsetConfidence A L w`. -/
theorem integral_monteCarloSampleIndicator_eq_subsetConfidence {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {K : ℕ} (A : Finset (Fin K)) (w : Fin K → ℝ) (L : Fin K → unitInterval)
    (X : Fin K → Ω → ℝ) (hIndep : iIndepFun (fun i : A ↦ X i.1) P)
    (hLaw : ∀ i ∈ A, HasLaw (X i) (bernoulliMeasure (1 : ℝ) 0 (L i)) P) :
    (∫ ω, monteCarloSampleIndicator A w (fun i ↦ X i ω) ∂P) =
      subsetConfidence A (fun i ↦ (L i : ℝ)) w := by
  let μ : A → Measure ℝ := fun i ↦ bernoulliMeasure (1 : ℝ) 0 (L i.1)
  have hPi : HasLaw (fun ω (i : A) ↦ X i.1 ω) (Measure.pi μ) P :=
    hIndep.hasLaw_pi fun i ↦ hLaw i.1 i.2
  let G : Set (A → ℝ) := {z | totalWeight A w / 2 < ∑ i : A, w i.1 * z i}
  have hG_meas : MeasurableSet G := measurableSet_lt measurable_const
    (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul (measurable_pi_apply i))
  have hfn_eq : (fun ω ↦ monteCarloSampleIndicator A w (fun i ↦ X i ω)) =
      (G.indicator (1 : (A → ℝ) → ℝ)) ∘ (fun ω (i : A) ↦ X i.1 ω) := by
    ext ω; simp only [Function.comp_apply, G, monteCarloSampleIndicator_def, ← Finset.sum_attach A]
    by_cases h : totalWeight A w / 2 < ∑ x ∈ A.attach, w x.1 * X x.1 ω <;> simp [Set.indicator, h]
  rw [hfn_eq, hPi.integral_comp (measurable_const.indicator hG_meas).aestronglyMeasurable
    (f := G.indicator (1 : (A → ℝ) → ℝ))]
  change (∫ z, G.indicator 1 z ∂Measure.pi μ) = _
  have hEvent : {ω | (fun i : A ↦ X i.1 ω) ∈ G} =
      {ω | totalWeight A w / 2 < ∑ i ∈ A, w i * X i ω} := by
    ext ω; dsimp [G]; rw [← Finset.sum_attach A]
  have hPiG := hPi.measureReal_eq (p := (· ∈ G)) hG_meas
  simp only [Set.ofPred_mem_eq] at hPiG
  rw [integral_indicator_one hG_meas, ← hPiG, hEvent,
    prob_weightedCorrectSum_gt_half_eq_subsetConfidence A w L X hIndep hLaw]

/-! ### Synthetic context-dependent correlated model and equicorrelated matrices -/

/-- Context-dependent latent Gaussian score `z = ⟨θ, x⟩ + σ ε`. -/
noncomputable def syntheticLatentScore {d : ℕ} (theta x : EuclideanSpace ℝ (Fin d))
    (sigma eps : ℝ) : ℝ := inner ℝ theta x + sigma * eps

/-- Unfolding equation for `syntheticLatentScore`. -/
theorem syntheticLatentScore_def {d : ℕ} (theta x : EuclideanSpace ℝ (Fin d)) (sigma eps : ℝ) :
    syntheticLatentScore theta x sigma eps = inner ℝ theta x + sigma * eps := by rfl

/-- Thresholded binary reward `1{Φ⁻¹(1 - μ) < ⟨θ, x⟩ + σ ε}` in the synthetic correlated model. -/
noncomputable def syntheticBinaryReward {d : ℕ} (mu : ℝ) (theta x : EuclideanSpace ℝ (Fin d))
    (sigma eps : ℝ) : ℝ :=
  if (gaussianReal 0 1).quantile (1 - mu) < syntheticLatentScore theta x sigma eps then 1 else 0

/-- Unfolding equation for `syntheticBinaryReward`. -/
theorem syntheticBinaryReward_def {d : ℕ} (mu : ℝ) (theta x : EuclideanSpace ℝ (Fin d))
    (sigma eps : ℝ) :
    syntheticBinaryReward mu theta x sigma eps =
      if (gaussianReal 0 1).quantile (1 - mu) < syntheticLatentScore theta x sigma eps
      then 1 else 0 := by rfl

/-- Pure Gaussian copula marginal calibration: for `mu ∈ (0, 1)` and `eps ~ N(0, 1)`,
`P.real {ω | Φ⁻¹(1 - μ) < eps ω} = μ`. -/
theorem prob_quantile_lt_stdNormal_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {eps : Ω → ℝ} (heps : HasLaw eps (gaussianReal 0 1) P) {mu : ℝ} (hmu : mu ∈ Set.Ioo (0 : ℝ) 1) :
    P.real {ω | (gaussianReal 0 1).quantile (1 - mu) < eps ω} = mu := by
  let q := (gaussianReal 0 1).quantile (1 - mu)
  have h1mu : 1 - mu ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hmu.2], by linarith [hmu.1]⟩
  rw [heps.measureReal_eq (p := fun z ↦ q < z) measurableSet_Ioi]
  change (gaussianReal 0 1).real (Set.Ioi q) = mu
  rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero q]
  simp only [zero_sub, NNReal.coe_one, Real.sqrt_one, div_one,
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
  have hcq : cdf (gaussianReal 0 1) q = 1 - mu := by
    rw [← stdNormalCDF_def]; exact stdNormalCDF_quantile_eq h1mu
  linarith

/-- In the pure Gaussian copula regime (`theta = 0`, `sigma = 1`), `syntheticBinaryReward` equals
`1` with probability `mu` for any `mu ∈ (0, 1)` and `eps ~ N(0, 1)`. -/
theorem prob_syntheticBinaryReward_zero_theta_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} (x : Ω → EuclideanSpace ℝ (Fin d))
    {eps : Ω → ℝ} (heps : HasLaw eps (gaussianReal 0 1) P) {mu : ℝ} (hmu : mu ∈ Set.Ioo (0 : ℝ) 1) :
    P.real {ω | syntheticBinaryReward mu 0 (x ω) 1 (eps ω) = 1} = mu := by
  have hev : {ω | syntheticBinaryReward mu 0 (x ω) 1 (eps ω) = 1} =
      {ω | (gaussianReal 0 1).quantile (1 - mu) < eps ω} := by
    ext ω; simp [syntheticBinaryReward_def, syntheticLatentScore_def]
  rw [hev]; exact prob_quantile_lt_stdNormal_eq heps hmu

private theorem hasLaw_const_mul_gaussianReal_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {v : NNReal} (hY : HasLaw Y (gaussianReal 0 v) P) (c : ℝ) :
    HasLaw (fun ω ↦ c * Y ω) (gaussianReal 0 (c ^ 2 * v).toNNReal) P := by
  have hv : NNReal.mk (c ^ 2) (sq_nonneg c) * v = (c ^ 2 * v).toNNReal := by
    ext; simp [Real.coe_toNNReal _ (mul_nonneg (sq_nonneg c) (NNReal.coe_nonneg v))]
  simpa [hv] using gaussianReal_const_mul hY c

private theorem hasLaw_inner_stdMultivariateGaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {V : Ω → EuclideanSpace ℝ (Fin d)}
    (hV : HasLaw V (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) P)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasLaw (fun ω ↦ inner ℝ (V ω) x) (gaussianReal 0 (‖x‖ ^ 2).toNNReal) P := by
  have hmap := TauCeti.Probability.map_inner_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin d)) x (Matrix.PosSemidef.one (n := Fin d) (R := ℝ))
  have h1 : inner ℝ x ((Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ)) x) = ‖x‖ ^ 2 := by
    simp
  rw [inner_zero_right x, h1] at hmap
  simpa [real_inner_comm] using (⟨(continuous_const.inner continuous_id).measurable, hmap⟩ :
    MeasurePreserving _ _ _).fun_comp_hasLaw hV

/-- Exact Gaussian law, zero mean, and variance `‖theta‖ ^ 2 + sigma ^ 2` of
`syntheticLatentScore theta (X ω) sigma (eps ω)` when `X ~ N(0, I_d)` is independent of
`eps ~ N(0, 1)`. -/
theorem hasLaw_and_moments_syntheticLatentScore {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (theta : EuclideanSpace ℝ (Fin d)) (sigma : ℝ) {X : Ω → EuclideanSpace ℝ (Fin d)}
    {eps : Ω → ℝ} (hX : HasLaw X (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) P)
    (heps : HasLaw eps (gaussianReal 0 1) P) (hIndep : IndepFun X eps P) :
    HasLaw (fun ω ↦ syntheticLatentScore theta (X ω) sigma (eps ω))
      (gaussianReal 0 (‖theta‖ ^ 2 + sigma ^ 2).toNNReal) P ∧
    (∫ ω, syntheticLatentScore theta (X ω) sigma (eps ω) ∂P) = 0 ∧
    Var[fun ω ↦ syntheticLatentScore theta (X ω) sigma (eps ω); P] = ‖theta‖ ^ 2 + sigma ^ 2 := by
  have hInnerLaw : HasLaw (fun ω ↦ inner ℝ theta (X ω)) (gaussianReal 0 (‖theta‖ ^ 2).toNNReal) P :=
    by simpa [real_inner_comm] using hasLaw_inner_stdMultivariateGaussian hX theta
  have hNoiseLaw : HasLaw (fun ω ↦ sigma * eps ω) (gaussianReal 0 (sigma ^ 2).toNNReal) P := by
    simpa using hasLaw_const_mul_gaussianReal_zero heps sigma
  have hSumMap := gaussianReal_add_gaussianReal_of_indepFun (hIndep.comp
    (continuous_const.inner continuous_id).measurable (measurable_const.mul measurable_id))
    hInnerLaw hNoiseLaw
  change Measure.map (fun ω ↦ syntheticLatentScore theta (X ω) sigma (eps ω)) P = _ at hSumMap
  have hv_nn : 0 ≤ ‖theta‖ ^ 2 + sigma ^ 2 := by positivity
  have hv_eq : (‖theta‖ ^ 2).toNNReal + (sigma ^ 2).toNNReal = (‖theta‖ ^ 2 + sigma ^ 2).toNNReal :=
    by ext; simp [Real.coe_toNNReal _ (sq_nonneg _), Real.coe_toNNReal _ hv_nn]
  rw [zero_add, hv_eq] at hSumMap
  have hScoreLaw : HasLaw (fun ω ↦ syntheticLatentScore theta (X ω) sigma (eps ω))
      (gaussianReal 0 (‖theta‖ ^ 2 + sigma ^ 2).toNNReal) P :=
    ⟨hInnerLaw.aemeasurable.add hNoiseLaw.aemeasurable, hSumMap⟩
  exact ⟨hScoreLaw, by rw [hScoreLaw.integral_eq, integral_id_gaussianReal],
    by rw [hScoreLaw.variance_eq, variance_id_gaussianReal, Real.coe_toNNReal _ hv_nn]⟩

/-- Shared/unique arm-weight mixture `θ_a = α θ_shared + (1 - α) θ_{unique, a}` from Algorithm 5
(`alg:synthetic_generation`). -/
noncomputable def syntheticArmWeight {d : ℕ} (alpha : ℝ)
    (thetaShared thetaUnique : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  alpha • thetaShared + (1 - alpha) • thetaUnique

/-- Unfolding equation for `syntheticArmWeight`. -/
theorem syntheticArmWeight_def {d : ℕ} (alpha : ℝ)
    (thetaShared thetaUnique : EuclideanSpace ℝ (Fin d)) :
    syntheticArmWeight alpha thetaShared thetaUnique =
      alpha • thetaShared + (1 - alpha) • thetaUnique := by rfl

/-- Multi-arm weight family `a ↦ α θ_shared + (1 - α) θ_{unique, a}` across `K` models. -/
noncomputable def syntheticMultiArmWeights {K d : ℕ} (alpha : ℝ)
    (thetaShared : EuclideanSpace ℝ (Fin d))
    (thetaUnique : Fin K → EuclideanSpace ℝ (Fin d)) : Fin K → EuclideanSpace ℝ (Fin d) :=
  fun a ↦ syntheticArmWeight alpha thetaShared (thetaUnique a)

/-- Unfolding equation for `syntheticMultiArmWeights`. -/
theorem syntheticMultiArmWeights_def {K d : ℕ} (alpha : ℝ)
    (thetaShared : EuclideanSpace ℝ (Fin d))
    (thetaUnique : Fin K → EuclideanSpace ℝ (Fin d)) :
    syntheticMultiArmWeights alpha thetaShared thetaUnique =
      fun a ↦ syntheticArmWeight alpha thetaShared (thetaUnique a) := by rfl

/-- Exact Gaussian law, zero mean, and variance `(α^2 + (1 - α)^2) ‖x‖^2` of the context
projection `⟨θ_a, x⟩` under independent `θ_shared ~ N(0, I_d)` and `θ_{unique, a} ~ N(0, I_d)`. -/
theorem hasLaw_inner_syntheticArmWeight {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    (alpha : ℝ) {thetaShared thetaUnique : Ω → EuclideanSpace ℝ (Fin d)}
    (hS : HasLaw thetaShared (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) P)
    (hU : HasLaw thetaUnique (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) P)
    (hIndep : IndepFun thetaShared thetaUnique P) (x : EuclideanSpace ℝ (Fin d)) :
    HasLaw (fun ω ↦ inner ℝ (syntheticArmWeight alpha (thetaShared ω) (thetaUnique ω)) x)
      (gaussianReal 0 (((alpha ^ 2 + (1 - alpha) ^ 2) * ‖x‖ ^ 2).toNNReal)) P ∧
    (∫ ω, inner ℝ (syntheticArmWeight alpha (thetaShared ω) (thetaUnique ω)) x ∂P) = 0 ∧
    Var[fun ω ↦ inner ℝ (syntheticArmWeight alpha (thetaShared ω) (thetaUnique ω)) x; P] =
      (alpha ^ 2 + (1 - alpha) ^ 2) * ‖x‖ ^ 2 := by
  have hS_sc : HasLaw (fun ω ↦ alpha * inner ℝ (thetaShared ω) x)
      (gaussianReal 0 ((alpha ^ 2 * ‖x‖ ^ 2).toNNReal)) P := by
    simpa [Real.coe_toNNReal _ (sq_nonneg ‖x‖), mul_assoc] using
      hasLaw_const_mul_gaussianReal_zero (hasLaw_inner_stdMultivariateGaussian hS x) alpha
  have hU_sc : HasLaw (fun ω ↦ (1 - alpha) * inner ℝ (thetaUnique ω) x)
      (gaussianReal 0 (((1 - alpha) ^ 2 * ‖x‖ ^ 2).toNNReal)) P := by
    simpa [Real.coe_toNNReal _ (sq_nonneg ‖x‖), mul_assoc] using
      hasLaw_const_mul_gaussianReal_zero (hasLaw_inner_stdMultivariateGaussian hU x) (1 - alpha)
  have hm : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ inner ℝ v x) :=
    (continuous_id.inner continuous_const).measurable
  have hSumMap := gaussianReal_add_gaussianReal_of_indepFun
    (hIndep.comp (hm.const_mul alpha) (hm.const_mul (1 - alpha))) hS_sc hU_sc
  have hFunEq : ((fun ω ↦ alpha * inner ℝ (thetaShared ω) x) +
      (fun ω ↦ (1 - alpha) * inner ℝ (thetaUnique ω) x)) =
      fun ω ↦ inner ℝ (syntheticArmWeight alpha (thetaShared ω) (thetaUnique ω)) x := by
    ext ω; simp [syntheticArmWeight_def, inner_add_left, inner_smul_left]
  have hv_nn : 0 ≤ (alpha ^ 2 + (1 - alpha) ^ 2) * ‖x‖ ^ 2 := by positivity
  have hv_eq : (alpha ^ 2 * ‖x‖ ^ 2).toNNReal + ((1 - alpha) ^ 2 * ‖x‖ ^ 2).toNNReal =
      ((alpha ^ 2 + (1 - alpha) ^ 2) * ‖x‖ ^ 2).toNNReal := by
    ext; simp [Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
      Real.coe_toNNReal _ hv_nn]; ring
  rw [zero_add, hv_eq] at hSumMap
  have hLaw : HasLaw (fun ω ↦ inner ℝ (syntheticArmWeight alpha (thetaShared ω) (thetaUnique ω)) x)
      (gaussianReal 0 (((alpha ^ 2 + (1 - alpha) ^ 2) * ‖x‖ ^ 2).toNNReal)) P := by
    rw [← hFunEq]; exact ⟨hS_sc.aemeasurable.add hU_sc.aemeasurable, hSumMap⟩
  exact ⟨hLaw, by rw [hLaw.integral_eq, integral_id_gaussianReal],
    by rw [hLaw.variance_eq, variance_id_gaussianReal, Real.coe_toNNReal _ hv_nn]⟩

/-- Inter-arm weight covariance induced by the shared weight component: for distinct arms `a ≠ b`
with mutually independent `θ_shared`, `θ_{unique, a}`, `θ_{unique, b} ~ N(0, I_d)`,
`cov[⟨θ_a, x⟩, ⟨θ_b, x⟩] = α^2 ‖x‖^2`. -/
theorem cov_inner_syntheticMultiArmWeights {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K d : ℕ} (alpha : ℝ) {thetaShared : Ω → EuclideanSpace ℝ (Fin d)}
    {thetaUnique : Fin K → Ω → EuclideanSpace ℝ (Fin d)}
    (hS : HasLaw thetaShared (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) P)
    (hU : ∀ a : Fin K,
      HasLaw (thetaUnique a) (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) P)
    (hIndepSU : ∀ a : Fin K, IndepFun thetaShared (thetaUnique a) P)
    {a b : Fin K} (_ : a ≠ b) (hIndepUU : IndepFun (thetaUnique a) (thetaUnique b) P)
    (x : EuclideanSpace ℝ (Fin d)) :
    cov[fun ω ↦ inner ℝ (syntheticMultiArmWeights alpha (thetaShared ω)
          (fun k ↦ thetaUnique k ω) a) x,
        fun ω ↦ inner ℝ (syntheticMultiArmWeights alpha (thetaShared ω)
          (fun k ↦ thetaUnique k ω) b) x; P] = alpha ^ 2 * ‖x‖ ^ 2 := by
  have hm : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ inner ℝ v x) :=
    (continuous_id.inner continuous_const).measurable
  have hS_inn := hasLaw_inner_stdMultivariateGaussian hS x
  have := hS.isProbabilityMeasure
  have hS_mem := hS_inn.memLp (memLp_id_gaussianReal 2)
  have hUa_mem := (hasLaw_inner_stdMultivariateGaussian (hU a) x).memLp (memLp_id_gaussianReal 2)
  have hUb_mem := (hasLaw_inner_stdMultivariateGaussian (hU b) x).memLp (memLp_id_gaussianReal 2)
  have heq : ∀ c : Fin K, (fun ω ↦ inner ℝ (syntheticMultiArmWeights alpha (thetaShared ω)
      (fun k ↦ thetaUnique k ω) c) x) = (fun ω ↦ alpha * inner ℝ (thetaShared ω) x) +
        fun ω ↦ (1 - alpha) * inner ℝ (thetaUnique c ω) x := fun c ↦ by
    ext ω; simp [syntheticMultiArmWeights_def, syntheticArmWeight_def, inner_add_left,
      inner_smul_left]
  have hc1 : cov[fun ω ↦ alpha * inner ℝ (thetaShared ω) x,
      fun ω ↦ (1 - alpha) * inner ℝ (thetaUnique b ω) x; P] = 0 :=
    ((hIndepSU b).comp (hm.const_mul alpha) (hm.const_mul (1 - alpha))).covariance_eq_zero
      (hS_mem.const_mul _) (hUb_mem.const_mul _)
  have hc2 : cov[fun ω ↦ (1 - alpha) * inner ℝ (thetaUnique a ω) x,
      fun ω ↦ alpha * inner ℝ (thetaShared ω) x; P] = 0 :=
    ((hIndepSU a).symm.comp (hm.const_mul (1 - alpha)) (hm.const_mul alpha)).covariance_eq_zero
      (hUa_mem.const_mul _) (hS_mem.const_mul _)
  have hc3 : cov[fun ω ↦ (1 - alpha) * inner ℝ (thetaUnique a ω) x,
      fun ω ↦ (1 - alpha) * inner ℝ (thetaUnique b ω) x; P] = 0 :=
    (hIndepUU.comp (hm.const_mul (1 - alpha)) (hm.const_mul (1 - alpha))).covariance_eq_zero
      (hUa_mem.const_mul _) (hUb_mem.const_mul _)
  rw [heq a, heq b, covariance_add_left (hS_mem.const_mul _) (hUa_mem.const_mul _)
      ((hS_mem.const_mul _).add (hUb_mem.const_mul _)),
    covariance_add_right (hS_mem.const_mul _) (hS_mem.const_mul _) (hUb_mem.const_mul _),
    covariance_add_right (hUa_mem.const_mul _) (hS_mem.const_mul _) (hUb_mem.const_mul _),
    hc1, hc2, hc3, add_zero, zero_add, add_zero, covariance_const_mul_left,
    covariance_const_mul_right, covariance_self hS_mem.aemeasurable, hS_inn.variance_eq,
    variance_id_gaussianReal, Real.coe_toNNReal _ (sq_nonneg _)]
  ring

/-- Multi-arm context-dependent latent score `z_{t, a} = ⟨θ_a, x_t⟩ + σ ε_{t, a}` across `K`
models from Algorithm 5 (`alg:synthetic_generation`). -/
noncomputable def syntheticMultiArmLatentScore {K d : ℕ}
    (theta : Fin K → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (sigma : ℝ)
    (eps : EuclideanSpace ℝ (Fin K)) (a : Fin K) : ℝ :=
  syntheticLatentScore (theta a) x sigma (eps a)

/-- Unfolding equation for `syntheticMultiArmLatentScore`. -/
theorem syntheticMultiArmLatentScore_def {K d : ℕ} (theta : Fin K → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (sigma : ℝ) (eps : EuclideanSpace ℝ (Fin K)) (a : Fin K) :
    syntheticMultiArmLatentScore theta x sigma eps a =
      syntheticLatentScore (theta a) x sigma (eps a) := by rfl

/-- Multi-arm binary correctness reward `r_{t, a} = 1{Φ⁻¹(1 - μ_a) < z_{t, a}}` across `K` models
from Algorithm 5 (`alg:synthetic_generation`). -/
noncomputable def syntheticMultiArmBinaryReward {K d : ℕ} (mu : Fin K → ℝ)
    (theta : Fin K → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (sigma : ℝ)
    (eps : EuclideanSpace ℝ (Fin K)) (a : Fin K) : ℝ :=
  syntheticBinaryReward (mu a) (theta a) x sigma (eps a)

/-- Unfolding equation for `syntheticMultiArmBinaryReward`. -/
theorem syntheticMultiArmBinaryReward_def {K d : ℕ} (mu : Fin K → ℝ)
    (theta : Fin K → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) (sigma : ℝ)
    (eps : EuclideanSpace ℝ (Fin K)) (a : Fin K) :
    syntheticMultiArmBinaryReward mu theta x sigma eps a =
      syntheticBinaryReward (mu a) (theta a) x sigma (eps a) := by rfl

/-- Exact marginal Gaussian laws, zero means, and full pairwise inter-arm covariance structure
`cov[z_{t, a}, z_{t, b}] = ⟨θ_a, θ_b⟩ + σ^2 R_{a, b}` for multi-arm latent scores generated with
independent `X ~ N(0, I_d)` and `ε ~ N(0, R)` (`R.PosSemidef`). -/
theorem hasLaw_and_cov_syntheticMultiArmLatentScore {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {K d : ℕ} (theta : Fin K → EuclideanSpace ℝ (Fin d)) (sigma : ℝ)
    {R : Matrix (Fin K) (Fin K) ℝ} (hR : R.PosSemidef)
    {X : Ω → EuclideanSpace ℝ (Fin d)} {eps : Ω → EuclideanSpace ℝ (Fin K)}
    (hX : HasLaw X (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) P)
    (heps : HasLaw eps (multivariateGaussian 0 R) P) (hIndep : IndepFun X eps P) :
    (∀ a : Fin K,
      HasLaw (fun ω ↦ syntheticMultiArmLatentScore theta (X ω) sigma (eps ω) a)
        (gaussianReal 0 (‖theta a‖ ^ 2 + sigma ^ 2 * R a a).toNNReal) P ∧
      (∫ ω, syntheticMultiArmLatentScore theta (X ω) sigma (eps ω) a ∂P) = 0) ∧
    (∀ a b : Fin K,
      cov[fun ω ↦ syntheticMultiArmLatentScore theta (X ω) sigma (eps ω) a,
          fun ω ↦ syntheticMultiArmLatentScore theta (X ω) sigma (eps ω) b; P] =
        inner ℝ (theta a) (theta b) + sigma ^ 2 * R a b) := by
  have := hX.isProbabilityMeasure
  have hmX : ∀ a : Fin K, Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ inner ℝ (theta a) x) :=
    fun a ↦ (continuous_const.inner continuous_id).measurable
  have hmeps : ∀ a : Fin K, Measurable (fun z : EuclideanSpace ℝ (Fin K) ↦ z a) :=
    fun a ↦ (EuclideanSpace.proj a).continuous.measurable
  have hInnerLaw : ∀ a : Fin K,
      HasLaw (fun ω ↦ inner ℝ (theta a) (X ω)) (gaussianReal 0 (‖theta a‖ ^ 2).toNNReal) P :=
    fun a ↦ by simpa [real_inner_comm] using hasLaw_inner_stdMultivariateGaussian hX (theta a)
  have hEpsLaw : ∀ a : Fin K, HasLaw (fun ω ↦ eps ω a) (gaussianReal 0 (R a a).toNNReal) P :=
    fun a ↦ by simpa using (measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin K))) hR (i := a)).fun_comp_hasLaw heps
  have hMarg : ∀ a : Fin K,
      HasLaw (fun ω ↦ syntheticMultiArmLatentScore theta (X ω) sigma (eps ω) a)
        (gaussianReal 0 (‖theta a‖ ^ 2 + sigma ^ 2 * R a a).toNNReal) P ∧
      (∫ ω, syntheticMultiArmLatentScore theta (X ω) sigma (eps ω) a ∂P) = 0 := fun a ↦ by
    have hRa : 0 ≤ R a a := hR.diag_nonneg
    have hNoiseLaw : HasLaw (fun ω ↦ sigma * eps ω a)
        (gaussianReal 0 (sigma ^ 2 * R a a).toNNReal) P := by
      simpa [Real.coe_toNNReal _ hRa] using hasLaw_const_mul_gaussianReal_zero (hEpsLaw a) sigma
    have hSumMap := gaussianReal_add_gaussianReal_of_indepFun
      (hIndep.comp (hmX a) ((hmeps a).const_mul sigma)) (hInnerLaw a) hNoiseLaw
    change Measure.map (fun ω ↦ syntheticMultiArmLatentScore theta (X ω) sigma (eps ω) a) P = _
      at hSumMap
    have hv_nn : 0 ≤ ‖theta a‖ ^ 2 + sigma ^ 2 * R a a := by positivity
    have hv_eq : (‖theta a‖ ^ 2).toNNReal + (sigma ^ 2 * R a a).toNNReal =
        (‖theta a‖ ^ 2 + sigma ^ 2 * R a a).toNNReal := by
      ext; simp [Real.coe_toNNReal _ (sq_nonneg _), Real.coe_toNNReal _ hv_nn,
        Real.coe_toNNReal _ (mul_nonneg (sq_nonneg _) hRa)]
    rw [zero_add, hv_eq] at hSumMap
    have hScoreLaw : HasLaw (fun ω ↦ syntheticMultiArmLatentScore theta (X ω) sigma (eps ω) a)
        (gaussianReal 0 (‖theta a‖ ^ 2 + sigma ^ 2 * R a a).toNNReal) P :=
      ⟨(hInnerLaw a).aemeasurable.add hNoiseLaw.aemeasurable, hSumMap⟩
    exact ⟨hScoreLaw, by rw [hScoreLaw.integral_eq, integral_id_gaussianReal]⟩
  refine ⟨hMarg, fun a b ↦ ?_⟩
  have hX_mem : ∀ c : Fin K, MemLp (fun ω ↦ inner ℝ (theta c) (X ω)) 2 P :=
    fun c ↦ (hInnerLaw c).memLp (memLp_id_gaussianReal 2)
  have hE_mem : ∀ c : Fin K, MemLp (fun ω ↦ eps ω c) 2 P :=
    fun c ↦ (hEpsLaw c).memLp (memLp_id_gaussianReal 2)
  have hFun : ∀ c : Fin K, (fun ω ↦ syntheticMultiArmLatentScore theta (X ω) sigma (eps ω) c) =
      (fun ω ↦ inner ℝ (theta c) (X ω)) + (fun ω ↦ sigma * eps ω c) := fun _ ↦ rfl
  have hxe1 : cov[fun ω ↦ inner ℝ (theta a) (X ω), fun ω ↦ sigma * eps ω b; P] = 0 :=
    (hIndep.comp (hmX a) ((hmeps b).const_mul sigma)).covariance_eq_zero
      (hX_mem a) ((hE_mem b).const_mul _)
  have hxe2 : cov[fun ω ↦ sigma * eps ω a, fun ω ↦ inner ℝ (theta b) (X ω); P] = 0 :=
    (hIndep.symm.comp ((hmeps a).const_mul sigma) (hmX b)).covariance_eq_zero
      ((hE_mem a).const_mul _) (hX_mem b)
  rw [hFun a, hFun b, covariance_add_left (hX_mem a) ((hE_mem a).const_mul _)
      ((hX_mem b).add ((hE_mem b).const_mul _)),
    covariance_add_right (hX_mem a) (hX_mem b) ((hE_mem b).const_mul _),
    covariance_add_right ((hE_mem a).const_mul _) (hX_mem b) ((hE_mem b).const_mul _),
    hxe1, hxe2, add_zero, zero_add, covariance_const_mul_left,
    covariance_const_mul_right]
  have hcovX : cov[fun ω ↦ inner ℝ (theta a) (X ω), fun ω ↦ inner ℝ (theta b) (X ω); P] =
      inner ℝ (theta a) (theta b) := by
    rw [← covariance_map_fun (hmX a).aestronglyMeasurable (hmX b).aestronglyMeasurable
        hX.aemeasurable, hX.map_eq]
    simpa [Matrix.one_mul, Matrix.transpose_one, Matrix.one_mulVec, PiLp.inner_apply, dotProduct,
      mul_comm] using TauCeti.Probability.covariance_inner_matrix_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin d)) (Matrix.PosSemidef.one (n := Fin d) (R := ℝ))
      (1 : Matrix (Fin d) (Fin d) ℝ) (1 : Matrix (Fin d) (Fin d) ℝ) (theta a) (theta b)
  have hcovE : cov[fun ω ↦ eps ω a, fun ω ↦ eps ω b; P] = R a b := by
    rw [← covariance_map_fun (hmeps a).aestronglyMeasurable (hmeps b).aestronglyMeasurable
        heps.aemeasurable, heps.map_eq]
    simpa using congrArg (fun M : Matrix (Fin K) (Fin K) ℝ ↦ M a b)
      (TauCeti.Probability.covMatrix_multivariateGaussian (0 : EuclideanSpace ℝ (Fin K)) hR)
  rw [hcovX, hcovE]; ring

/-- In the pure multi-arm Gaussian copula regime (`theta = 0`, `sigma = 1`) with a unit-diagonal
PSD latent correlation matrix `R`, each arm's binary reward has exact marginal probability
`mu a`. -/
theorem prob_syntheticMultiArmBinaryReward_zero_theta_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {K d : ℕ} {R : Matrix (Fin K) (Fin K) ℝ} (hR : R.PosSemidef)
    (hDiag : ∀ a, R a a = 1) (X : Ω → EuclideanSpace ℝ (Fin d))
    {eps : Ω → EuclideanSpace ℝ (Fin K)} (heps : HasLaw eps (multivariateGaussian 0 R) P)
    {mu : Fin K → ℝ} (hmu : ∀ a, mu a ∈ Set.Ioo (0 : ℝ) 1) (a : Fin K) :
    P.real {ω | syntheticMultiArmBinaryReward mu 0 (X ω) 1 (eps ω) a = 1} = mu a :=
  prob_syntheticBinaryReward_zero_theta_eq X
    (hasLaw_eval_multivariateGaussian_unit_diag hR hDiag heps a) (hmu a)

/-- Quadratic form identity for the canonical equicorrelated matrix `Matrix.equicorr (Fin K) gamma`:
`x ⬝ᵥ (Matrix.equicorr (Fin K) gamma *ᵥ x) = (1 - gamma) * ∑ i, x_i^2 + gamma * (∑ i, x_i)^2`. -/
theorem dotProduct_equicorr_mulVec {K : ℕ} (gamma : ℝ) (x : Fin K → ℝ) :
    x ⬝ᵥ (Matrix.equicorr (Fin K) gamma *ᵥ x) =
      (1 - gamma) * (∑ i : Fin K, x i ^ 2) + gamma * (∑ i : Fin K, x i) ^ 2 := by
  rw [Matrix.equicorr_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  congr 1
  · congr 1; simp only [dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · congr 1; simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul, ← Finset.sum_mul, sq]

private theorem equicorr_quad_lower_of_neg {K : ℕ} (_ : 2 ≤ K) {gamma : ℝ}
    (hgamma : gamma < 0) (x : Fin K → ℝ) :
    (1 + ((K : ℝ) - 1) * gamma) * (∑ i : Fin K, x i ^ 2) ≤
      (1 - gamma) * (∑ i : Fin K, x i ^ 2) + gamma * (∑ i : Fin K, x i) ^ 2 := by
  have hcs : (∑ i : Fin K, x i) ^ 2 ≤ (K : ℝ) * ∑ i : Fin K, x i ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin K))) (f := x)
  have hstep := mul_le_mul_of_nonpos_left hcs hgamma.le
  linarith

/-- Exact division-free positive-semidefiniteness characterization of
`Matrix.equicorr (Fin K) gamma` for `0 < K`: positive semidefinite iff `K = 1` or both `gamma ≤ 1`
and `0 ≤ 1 + (K - 1) * gamma`. -/
theorem posSemidef_equicorr_iff {K : ℕ} (hK : 0 < K) (gamma : ℝ) :
    (Matrix.equicorr (Fin K) gamma).PosSemidef ↔
      K = 1 ∨ (gamma ≤ 1 ∧ 0 ≤ 1 + ((K : ℝ) - 1) * gamma) := by
  constructor
  · intro hpsd; rcases eq_or_lt_of_le (Nat.succ_le_of_lt hK) with hK1 | hK2
    · exact Or.inl hK1.symm
    · right; refine ⟨?_, ?_⟩
      · let e01 : Fin K → ℝ := fun i ↦ (if i = ⟨0, hK⟩ then 1 else 0) +
            (if i = ⟨1, hK2⟩ then -1 else 0)
        have hq := hpsd.dotProduct_mulVec_nonneg e01
        change 0 ≤ e01 ⬝ᵥ (Matrix.equicorr (Fin K) gamma *ᵥ e01) at hq
        rw [dotProduct_equicorr_mulVec] at hq
        have hne01 : (⟨0, hK⟩ : Fin K) ≠ ⟨1, hK2⟩ := by intro h; cases h
        have hsum0 : ∑ i : Fin K, e01 i = 0 := by simp [e01, Finset.sum_add_distrib]
        have hsq2 : ∑ i : Fin K, e01 i ^ 2 = 2 := by
          have hf : (fun i : Fin K ↦ e01 i ^ 2) = fun i ↦ (if i = ⟨0, hK⟩ then (1 : ℝ) else 0) +
              (if i = ⟨1, hK2⟩ then 1 else 0) := by
            ext i; by_cases h0 : i = ⟨0, hK⟩ <;> by_cases h1 : i = ⟨1, hK2⟩ <;>
              simp [e01, h0, h1, hne01]
          simp [hf, Finset.sum_add_distrib]; norm_num
        rw [hsum0, hsq2] at hq; linarith
      · have hq := hpsd.dotProduct_mulVec_nonneg (fun _ : Fin K ↦ (1 : ℝ))
        change 0 ≤ (fun _ : Fin K ↦ (1 : ℝ)) ⬝ᵥ
          (Matrix.equicorr (Fin K) gamma *ᵥ fun _ : Fin K ↦ (1 : ℝ)) at hq
        rw [dotProduct_equicorr_mulVec] at hq
        simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_one] at hq
        have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK; nlinarith
  · rintro (rfl | ⟨hhigh, hlow⟩)
    · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_equicorr _ _)
        fun x ↦ ?_
      change 0 ≤ x ⬝ᵥ (Matrix.equicorr (Fin 1) gamma *ᵥ x)
      rw [dotProduct_equicorr_mulVec]; simp only [Fin.sum_univ_one]; ring_nf; exact sq_nonneg (x 0)
    · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_equicorr _ _)
        fun x ↦ ?_
      change 0 ≤ x ⬝ᵥ (Matrix.equicorr (Fin K) gamma *ᵥ x); rw [dotProduct_equicorr_mulVec]
      rcases le_or_gt 0 gamma with hgamma | hgamma
      · exact add_nonneg (mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)))
          (mul_nonneg hgamma (sq_nonneg _))
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hK) with hK1 | hK2
        · subst hK1; simp only [Fin.sum_univ_one]; ring_nf; exact sq_nonneg (x 0)
        · exact (mul_nonneg hlow (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i))).trans
            (equicorr_quad_lower_of_neg hK2 hgamma x)

/-- Positive-semidefiniteness of `Matrix.equicorr (Fin K) gamma` for `2 ≤ K` and
`gamma ∈ [-1 / (K - 1), 1]`. -/
theorem posSemidef_equicorr_of_mem_Icc {K : ℕ} (hK : 2 ≤ K) {gamma : ℝ}
    (hgamma : gamma ∈ Set.Icc (-1 / ((K : ℝ) - 1)) 1) :
    (Matrix.equicorr (Fin K) gamma).PosSemidef := by
  have hKm1 : (0 : ℝ) < (K : ℝ) - 1 := by
    linarith [show (2 : ℝ) ≤ (K : ℝ) by exact_mod_cast hK]
  rw [posSemidef_equicorr_iff (by omega) gamma]
  exact Or.inr ⟨hgamma.2, by linarith [(div_le_iff₀ hKm1).mp hgamma.1]⟩

/-- Strict positive-definiteness of `Matrix.equicorr (Fin K) gamma` for `2 ≤ K` and
`gamma ∈ (-1 / (K - 1), 1)`. -/
theorem posDef_equicorr_fin {K : ℕ} (hK : 2 ≤ K) {gamma : ℝ}
    (hgamma : gamma ∈ Set.Ioo (-1 / ((K : ℝ) - 1)) 1) :
    (Matrix.equicorr (Fin K) gamma).PosDef :=
  Matrix.posDef_equicorr_of_mem_Ioo (by simpa using hK) (by simpa using hgamma)

/-! ### Copula Calibration (`CalibrateCopula` in Algorithm 5) -/

/-- Binary threshold indicator `1{Φ⁻¹(1 - μ) < z}` used in `CalibrateCopula` (Algorithm 5). -/
noncomputable def copulaThresholdIndicator (mu z : ℝ) : ℝ :=
  if (gaussianReal 0 1).quantile (1 - mu) < z then 1 else 0

/-- Unfolding equation for `copulaThresholdIndicator`. -/
theorem copulaThresholdIndicator_def (mu z : ℝ) :
    copulaThresholdIndicator mu z = if (gaussianReal 0 1).quantile (1 - mu) < z then 1 else 0 := by
  rfl

private theorem measurable_copulaThresholdIndicator (mu : ℝ) :
    Measurable (copulaThresholdIndicator mu) :=
  measurable_const.ite (measurableSet_Ioi (a := (gaussianReal 0 1).quantile (1 - mu)))
    measurable_const

private theorem hasLaw_eval_equicorr {i : Fin 2} {rho : ℝ} (hrho : rho ∈ Set.Icc (-1 : ℝ) 1) :
    HasLaw (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i) (gaussianReal 0 1)
      (multivariateGaussian 0 (Matrix.equicorr (Fin 2) rho)) := by
  have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin 2)))
    (posSemidef_equicorr_of_mem_Icc (by decide) ⟨by linarith [hrho.1], hrho.2⟩) (i := i)
  rw [show (0 : EuclideanSpace ℝ (Fin 2)) i = 0 from rfl,
    show (Matrix.equicorr (Fin 2) rho i i).toNNReal = 1 by simp [Matrix.equicorr_apply]] at hmp
  exact hmp.fun_comp_hasLaw HasLaw.id

private theorem variance_copulaThresholdIndicator_eval {i : Fin 2} (mu rho : ℝ)
    (hmu : mu ∈ Set.Ioo (0 : ℝ) 1) (hrho : rho ∈ Set.Icc (-1 : ℝ) 1) :
    let ν := multivariateGaussian 0 (Matrix.equicorr (Fin 2) rho)
    Var[fun z : EuclideanSpace ℝ (Fin 2) ↦ copulaThresholdIndicator mu (z i); ν] =
      mu * (1 - mu) := by
  intro ν; let q := (gaussianReal 0 1).quantile (1 - mu)
  let E : Set (EuclideanSpace ℝ (Fin 2)) := {z | q < z i}
  have hE_meas : MeasurableSet E :=
    measurableSet_lt measurable_const (EuclideanSpace.proj i).continuous.measurable
  have hX_eq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ copulaThresholdIndicator mu (z i)) =
      E.indicator 1 := by ext z; simp [copulaThresholdIndicator_def, E, q, Set.indicator]
  have hprob : ν.real E = mu := prob_quantile_lt_stdNormal_eq (hasLaw_eval_equicorr hrho) hmu
  have hmem : MemLp (E.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ)) 2 ν :=
    MemLp.of_bound (measurable_const.indicator hE_meas).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z ↦ by by_cases hz : z ∈ E <;> simp [Set.indicator, hz])
  have hsq_eq : ((E.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ)) ^ 2) = E.indicator 1 := by
    ext z; by_cases hz : z ∈ E <;> simp [Set.indicator, hz]
  rw [hX_eq, variance_eq_sub hmem, hsq_eq, integral_indicator_one hE_meas, hprob]; ring

/-- Pairwise Pearson correlation between thresholded indicators
`1{Z_0 > Φ⁻¹(1 - μ_i)}` and `1{Z_1 > Φ⁻¹(1 - μ_j)}` under `(Z_0, Z_1) ~ N(0, equicorr 2 ρ)`,
formalizing the calibration target in `CalibrateCopula` (Algorithm 5). -/
noncomputable def copulaBinaryCorr (mu_i mu_j rho : ℝ) : ℝ :=
  let ν := multivariateGaussian 0 (Matrix.equicorr (Fin 2) rho)
  let X0 : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ copulaThresholdIndicator mu_i (z 0)
  let X1 : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ copulaThresholdIndicator mu_j (z 1)
  cov[X0, X1; ν] / Real.sqrt (Var[X0; ν] * Var[X1; ν])

/-- Unfolding equation for `copulaBinaryCorr`. -/
theorem copulaBinaryCorr_def (mu_i mu_j rho : ℝ) :
    copulaBinaryCorr mu_i mu_j rho =
      let ν := multivariateGaussian 0 (Matrix.equicorr (Fin 2) rho)
      let X0 : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ copulaThresholdIndicator mu_i (z 0)
      let X1 : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ copulaThresholdIndicator mu_j (z 1)
      cov[X0, X1; ν] / Real.sqrt (Var[X0; ν] * Var[X1; ν]) := by rfl

/-- Declarative calibration specification for `CalibrateCopula(μ, C)` (Algorithm 5): `R_raw` is a
symmetric unit-diagonal matrix with entries in `[-1, 1]` matching `copulaBinaryCorr (μ i) (μ j)
(R_raw i j) = C i j` for all `i < j`, and `R = corrPSDProjection R_raw`. -/
def IsCalibratedLatentMatrix {K : ℕ} (mu : Fin K → ℝ)
    (C R_raw R : Matrix (Fin K) (Fin K) ℝ) : Prop :=
  R_raw.IsSymm ∧ (∀ i, R_raw i i = 1) ∧ (∀ i j, R_raw i j ∈ Set.Icc (-1 : ℝ) 1) ∧
    (∀ i j : Fin K, i < j → copulaBinaryCorr (mu i) (mu j) (R_raw i j) = C i j) ∧
    R = corrPSDProjection R_raw

/-- Characterization of `IsCalibratedLatentMatrix`. -/
theorem isCalibratedLatentMatrix_iff {K : ℕ} (mu : Fin K → ℝ)
    (C R_raw R : Matrix (Fin K) (Fin K) ℝ) :
    IsCalibratedLatentMatrix mu C R_raw R ↔
      R_raw.IsSymm ∧ (∀ i, R_raw i i = 1) ∧ (∀ i j, R_raw i j ∈ Set.Icc (-1 : ℝ) 1) ∧
        (∀ i j : Fin K, i < j → copulaBinaryCorr (mu i) (mu j) (R_raw i j) = C i j) ∧
        R = corrPSDProjection R_raw := by rfl

/-- Projection of the pairwise copula correlation matching condition. -/
theorem IsCalibratedLatentMatrix.copulaBinaryCorr_eq {K : ℕ} {mu : Fin K → ℝ}
    {C R_raw R : Matrix (Fin K) (Fin K) ℝ} (h : IsCalibratedLatentMatrix mu C R_raw R)
    {i j : Fin K} (hij : i < j) : copulaBinaryCorr (mu i) (mu j) (R_raw i j) = C i j :=
  h.2.2.2.1 i j hij

/-- Projection of `R = corrPSDProjection R_raw` from `IsCalibratedLatentMatrix`. -/
theorem IsCalibratedLatentMatrix.eq_corrPSDProjection {K : ℕ} {mu : Fin K → ℝ}
    {C R_raw R : Matrix (Fin K) (Fin K) ℝ} (h : IsCalibratedLatentMatrix mu C R_raw R) :
    R = corrPSDProjection R_raw := h.2.2.2.2

/-- Every calibrated latent matrix `R` is positive semidefinite. -/
theorem IsCalibratedLatentMatrix.posSemidef {K : ℕ} {mu : Fin K → ℝ}
    {C R_raw R : Matrix (Fin K) (Fin K) ℝ} (h : IsCalibratedLatentMatrix mu C R_raw R) :
    R.PosSemidef := by rw [h.eq_corrPSDProjection]; exact posSemidef_corrPSDProjection R_raw

/-- Every calibrated latent matrix `R` has unit diagonal (`∀ i, R i i = 1`). -/
theorem IsCalibratedLatentMatrix.diag_one {K : ℕ} {mu : Fin K → ℝ}
    {C R_raw R : Matrix (Fin K) (Fin K) ℝ} (h : IsCalibratedLatentMatrix mu C R_raw R)
    (i : Fin K) : R i i = 1 := by
  rw [h.eq_corrPSDProjection]; exact corrPSDProjection_diag_one R_raw i

/-- At `ρ = 0`, the calibrated copula binary correlation vanishes for all `μ_i, μ_j ∈ (0, 1)`. -/
theorem copulaBinaryCorr_zero (mu_i mu_j : ℝ) : copulaBinaryCorr mu_i mu_j 0 = 0 := by
  dsimp only [copulaBinaryCorr]
  have h1 : Matrix.equicorr (Fin 2) 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.equicorr_apply]
  have hIndepAll : IndepFun (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
      (fun z (k : {k : Fin 2 // k ≠ 0}) ↦ z k.1)
      (multivariateGaussian 0 (Matrix.equicorr (Fin 2) 0)) := by
    rw [h1, InformationTheory.indepFun_eval_rest_multivariateGaussian_iff
      (0 : EuclideanSpace ℝ (Fin 2)) Matrix.PosSemidef.one]
    intro k hk; simp [hk]
  have hIndepX : IndepFun (fun z : EuclideanSpace ℝ (Fin 2) ↦ copulaThresholdIndicator mu_i (z 0))
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ copulaThresholdIndicator mu_j (z 1))
      (multivariateGaussian 0 (Matrix.equicorr (Fin 2) 0)) := by
    simpa [Function.comp_def] using
      (hIndepAll.comp measurable_id (measurable_pi_apply ⟨1, by decide⟩)).comp
        (measurable_copulaThresholdIndicator mu_i) (measurable_copulaThresholdIndicator mu_j)
  have hMem : ∀ (m : ℝ) (i : Fin 2),
      MemLp (fun z : EuclideanSpace ℝ (Fin 2) ↦ copulaThresholdIndicator m (z i)) 2
        (multivariateGaussian 0 (Matrix.equicorr (Fin 2) 0)) := fun m i ↦
    MemLp.of_bound ((measurable_copulaThresholdIndicator m).comp
      (EuclideanSpace.proj i).continuous.measurable).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z ↦ by
        simp only [copulaThresholdIndicator_def, Real.norm_eq_abs]; split_ifs <;> norm_num)
  rw [hIndepX.covariance_eq_zero (hMem mu_i 0) (hMem mu_j 1), zero_div]

/-- At `ρ = 1` with equal marginal probability `μ ∈ (0, 1)`, the calibrated copula binary
correlation equals `1`. -/
theorem copulaBinaryCorr_one {mu : ℝ} (hmu : mu ∈ Set.Ioo (0 : ℝ) 1) :
    copulaBinaryCorr mu mu 1 = 1 := by
  dsimp only [copulaBinaryCorr]; let ν := multivariateGaussian 0 (Matrix.equicorr (Fin 2) 1)
  have hPSD : (Matrix.equicorr (Fin 2) 1).PosSemidef :=
    posSemidef_equicorr_of_mem_Icc (by decide) ⟨by norm_num, le_rfl⟩
  have hVar0 := variance_copulaThresholdIndicator_eval (i := 0) mu 1 hmu ⟨by norm_num, le_rfl⟩
  have hVar1 := variance_copulaThresholdIndicator_eval (i := 1) mu 1 hmu ⟨by norm_num, le_rfl⟩
  have hM0 : MemLp (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) 2 ν :=
    (hasLaw_eval_equicorr (i := 0) ⟨by norm_num, le_rfl⟩).memLp (memLp_id_gaussianReal 2)
  have hM1 : MemLp (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) 2 ν :=
    (hasLaw_eval_equicorr (i := 1) ⟨by norm_num, le_rfl⟩).memLp (memLp_id_gaussianReal 2)
  have hcov : ∀ a b : Fin 2, cov[fun z : EuclideanSpace ℝ (Fin 2) ↦ z a, fun z ↦ z b; ν] = 1 :=
    fun a b ↦ by
      have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M a b)
        (TauCeti.Probability.covMatrix_multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) hPSD)
      by_cases hab : a = b <;> simpa [Matrix.equicorr_apply, hab] using h
  have hfun : (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 - z 1) = (fun z ↦ z 0) - (fun z ↦ z 1) := rfl
  have hVarDiff : Var[fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 - z 1; ν] = 0 := by
    rw [hfun, ← covariance_self (hM0.sub hM1).aemeasurable,
      covariance_sub_left hM0 hM1 (hM0.sub hM1), covariance_sub_right hM0 hM0 hM1,
      covariance_sub_right hM1 hM0 hM1, hcov 0 0, hcov 0 1, hcov 1 0, hcov 1 1]; ring
  have hint_diff : ∫ z : EuclideanSpace ℝ (Fin 2), (z 0 - z 1) ∂ν = 0 := by
    rw [integral_sub (hM0.integrable one_le_two) (hM1.integrable one_le_two),
      TauCeti.Probability.integral_eval_multivariateGaussian,
      TauCeti.Probability.integral_eval_multivariateGaussian]; simp
  have hae_X : (fun z : EuclideanSpace ℝ (Fin 2) ↦ copulaThresholdIndicator mu (z 0)) =ᵐ[ν]
      (fun z ↦ copulaThresholdIndicator mu (z 1)) := by
    filter_upwards [ae_eq_integral_of_variance_eq_zero (hM0.sub hM1) hVarDiff] with z hz
    change z 0 - z 1 = ∫ x : EuclideanSpace ℝ (Fin 2), (x 0 - x 1) ∂ν at hz
    rw [hint_diff, sub_eq_zero] at hz; simp [hz]
  have hm0 :
      AEMeasurable (fun z : EuclideanSpace ℝ (Fin 2) ↦ copulaThresholdIndicator mu (z 0)) ν :=
    ((measurable_copulaThresholdIndicator mu).comp
      (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable).aemeasurable
  have hcov_eq : cov[fun z : EuclideanSpace ℝ (Fin 2) ↦ copulaThresholdIndicator mu (z 0),
      fun z : EuclideanSpace ℝ (Fin 2) ↦ copulaThresholdIndicator mu (z 1); ν] = mu * (1 - mu) := by
    rw [TauCeti.covariance_congr_ae Filter.EventuallyEq.rfl hae_X.symm, covariance_self hm0, hVar0]
  have hpos : 0 < mu * (1 - mu) := mul_pos hmu.1 (sub_pos.mpr hmu.2)
  rw [hcov_eq, hVar0, hVar1, Real.sqrt_mul_self hpos.le, div_self hpos.ne']

/-- Non-vacuity witness for `IsCalibratedLatentMatrix`: for the uncorrelated target `C = 1`,
`R_raw = 1` and `R = 1` satisfy `IsCalibratedLatentMatrix mu 1 1 1`. -/
theorem isCalibratedLatentMatrix_zero {K : ℕ} (mu : Fin K → ℝ) :
    IsCalibratedLatentMatrix mu 1 1 1 := by
  refine ⟨Matrix.isSymm_one, fun i ↦ by simp, fun i j ↦ ?_,
    fun i j hij ↦ by simp [hij.ne, copulaBinaryCorr_zero],
    (corrPSDProjection_eq_self_of_posSemidef Matrix.PosSemidef.one (fun i ↦ by simp)).symm⟩
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

/-! ### Heterogeneous `7 × 7` empirical correlation matrix (Eq. (24)) and concrete verification -/

/-- Heterogeneous `7 × 7` empirical correlation matrix from Eq. (24)
(`eq:corr_matrix_example`, `arxiv.tex:2206–2218`). -/
def empiricalCorrMatrixExample : Matrix (Fin 7) (Fin 7) ℝ := Matrix.of
  ![![1.000, 0.445, 0.147, 0.423, 0.211, 0.306, 0.320],
    ![0.445, 1.000, 0.373, 0.448, 0.242, 0.420, 0.317],
    ![0.147, 0.373, 1.000, 0.265, 0.172, 0.118, 0.142],
    ![0.423, 0.448, 0.265, 1.000, 0.301, 0.436, 0.325],
    ![0.211, 0.242, 0.172, 0.301, 1.000, 0.158, 0.180],
    ![0.306, 0.420, 0.118, 0.436, 0.158, 1.000, 0.388],
    ![0.320, 0.317, 0.142, 0.325, 0.180, 0.388, 1.000]]

/-- Unfolding equation for `empiricalCorrMatrixExample`. -/
theorem empiricalCorrMatrixExample_def :
    empiricalCorrMatrixExample = Matrix.of
      ![![1.000, 0.445, 0.147, 0.423, 0.211, 0.306, 0.320],
        ![0.445, 1.000, 0.373, 0.448, 0.242, 0.420, 0.317],
        ![0.147, 0.373, 1.000, 0.265, 0.172, 0.118, 0.142],
        ![0.423, 0.448, 0.265, 1.000, 0.301, 0.436, 0.325],
        ![0.211, 0.242, 0.172, 0.301, 1.000, 0.158, 0.180],
        ![0.306, 0.420, 0.118, 0.436, 0.158, 1.000, 0.388],
        ![0.320, 0.317, 0.142, 0.325, 0.180, 0.388, 1.000]] := by rfl

/-- `empiricalCorrMatrixExample` is symmetric. -/
theorem empiricalCorrMatrixExample_isSymm : empiricalCorrMatrixExample.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [empiricalCorrMatrixExample]

/-- `empiricalCorrMatrixExample` has unit diagonal. -/
theorem empiricalCorrMatrixExample_diag_one (i : Fin 7) : empiricalCorrMatrixExample i i = 1 := by
  fin_cases i <;> simp [empiricalCorrMatrixExample] <;> norm_num

/-- Every entry of `empiricalCorrMatrixExample` lies in `[-1, 1]`. -/
theorem empiricalCorrMatrixExample_entries_mem_Icc (i j : Fin 7) :
    empiricalCorrMatrixExample i j ∈ Set.Icc (-1 : ℝ) 1 := by
  fin_cases i <;> fin_cases j <;> simp [empiricalCorrMatrixExample] <;> norm_num

private theorem posDef_of_isSymm_diagDominant {K : ℕ} {E : Matrix (Fin K) (Fin K) ℝ}
    (hSymm : E.IsSymm) (hDom : ∀ i : Fin K, ∑ j ∈ Finset.univ.erase i, |E i j| < E i i) :
    E.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hSymm fun x hx ↦ ?_
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have herase : ∀ (i : Fin K) (f : Fin K → ℝ),
      ∑ j ∈ Finset.univ.erase i, f j = ∑ j : Fin K, if i = j then 0 else f j := fun i f ↦ by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ if i = j then 0 else f j) (Finset.mem_univ i)]
    simp only [↓reduceIte, zero_add]
    exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.ne_of_mem_erase hj).symm]
  have hmargin : ∀ i : Fin K, 0 < E i i - ∑ j ∈ Finset.univ.erase i, |E i j| :=
    fun i ↦ sub_pos.mpr (hDom i)
  have hquad : star x ⬝ᵥ (E *ᵥ x) = (∑ i : Fin K, E i i * x i ^ 2) +
      ∑ i : Fin K, ∑ j : Fin K, if i = j then 0 else E i j * x i * x j := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ x i * (E i j * x j)) (Finset.mem_univ i),
      herase i]; congr 1; exacts [by ring, Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring]
  have hpair : ∀ i j : Fin K, -(E i j * x i * x j) ≤ |E i j| * ((x i ^ 2 + x j ^ 2) / 2) :=
    fun i j ↦ by
      have hsq := two_mul_le_add_sq |x i| |x j|; rw [sq_abs, sq_abs] at hsq
      refine (neg_le_abs _).trans ?_; rw [abs_mul, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have hswap : (∑ i : Fin K, ∑ j : Fin K, if i = j then 0 else |E i j| * (x j ^ 2 / 2)) =
      ∑ i : Fin K, ∑ j : Fin K, if i = j then 0 else |E i j| * (x i ^ 2 / 2) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      by_cases hij : i = j <;> simp [hij, eq_comm, hSymm.apply j i]
  have hbound : (∑ i : Fin K, ∑ j : Fin K, if i = j then 0 else -(E i j * x i * x j)) ≤
      ∑ i : Fin K, (∑ j ∈ Finset.univ.erase i, |E i j|) * x i ^ 2 := calc
    _ ≤ ∑ i : Fin K, ∑ j : Fin K, if i = j then 0 else |E i j| * ((x i ^ 2 + x j ^ 2) / 2) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
        split_ifs; exacts [le_rfl, hpair i j]
    _ = (∑ i : Fin K, ∑ j : Fin K, if i = j then 0 else |E i j| * (x i ^ 2 / 2)) +
        (∑ i : Fin K, ∑ j : Fin K, if i = j then 0 else |E i j| * (x j ^ 2 / 2)) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    _ = ∑ i : Fin K, (∑ j ∈ Finset.univ.erase i, |E i j|) * x i ^ 2 := by
      rw [hswap, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [herase i, ← Finset.sum_add_distrib, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  have h1 : (∑ i : Fin K, (E i i - ∑ j ∈ Finset.univ.erase i, |E i j|) * x i ^ 2) =
      (∑ i : Fin K, E i i * x i ^ 2) -
        ∑ i : Fin K, (∑ j ∈ Finset.univ.erase i, |E i j|) * x i ^ 2 := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : (∑ i : Fin K, ∑ j : Fin K, if i = j then 0 else E i j * x i * x j) =
      -(∑ i : Fin K, ∑ j : Fin K, if i = j then 0 else -(E i j * x i * x j)) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  exact (Finset.sum_pos' (fun i _ ↦ mul_nonneg (hmargin i).le (sq_nonneg _))
    ⟨i₀, Finset.mem_univ i₀, mul_pos (hmargin i₀) (sq_pos_iff.mpr hi₀)⟩).trans_le
    (by rw [hquad]; linarith)

/-- Strict positive-definiteness of the heterogeneous `7 × 7` empirical correlation matrix
`empiricalCorrMatrixExample` from Eq. (24) (`eq:corr_matrix_example`). -/
theorem empiricalCorrMatrixExample_posDef : empiricalCorrMatrixExample.PosDef := by
  let Lr : Matrix (Fin 7) (Fin 7) ℝ := Matrix.of
    ![![9 / 10, 0, 0, 0, 0, 0, 0], ![5 / 10, 7 / 10, 0, 0, 0, 0, 0],
      ![2 / 10, 4 / 10, 8 / 10, 0, 0, 0, 0], ![5 / 10, 3 / 10, 1 / 10, 7 / 10, 0, 0, 0],
      ![2 / 10, 2 / 10, 1 / 10, 2 / 10, 8 / 10, 0, 0],
      ![3 / 10, 3 / 10, -1 / 10, 3 / 10, 0, 7 / 10, 0],
      ![4 / 10, 2 / 10, 0, 1 / 10, 0, 2 / 10, 7 / 10]]
  let E : Matrix (Fin 7) (Fin 7) ℝ := empiricalCorrMatrixExample - Lr * Lrᴴ
  have hLr : (Lr * Lrᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose Lr
  have hEdom : ∀ i : Fin 7, ∑ j ∈ Finset.univ.erase i, |E i j| < E i i := fun i ↦ by
    fin_cases i <;> simp only [E, Lr, empiricalCorrMatrixExample, Matrix.sub_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply,
      Fin.sum_univ_seven, Finset.sum_erase_eq_sub, Finset.mem_univ] <;> norm_num [Fin.cons]
  rw [show empiricalCorrMatrixExample = Lr * Lrᴴ + E by simp [E]]
  exact (posDef_of_isSymm_diagDominant (Matrix.IsSymm.sub empiricalCorrMatrixExample_isSymm
    (by simpa using hLr.isHermitian)) hEdom).posSemidef_add hLr

/-! ### Concrete multi-round correlation trace, equicorrelated check, and Eq. (24) check -/

/-- Concrete three-observation univariate Welford trace on `[1, 0, 1]`, three-round two-model
(`K = 2`) `OnlineCorrelationEstimator` trace on aligned rewards `(1, 1)`, `(0, 0)`, `(1, 1)`,
positive-definiteness and projection fixed-point checks on `Matrix.equicorr (Fin 7) (1 / 5)`
(Appendix `append:exp_sensitivity` line 2200) and `empiricalCorrMatrixExample` (Eq. (24),
`eq:corr_matrix_example`), and unit-diagonal projection check on `corrPSDProjection`. -/
theorem concrete_onlineCorr_and_equicorr_check :
    (welfordRun [1, 0, 1]).count = 3 ∧ (welfordRun [1, 0, 1]).mean = 2 / 3 ∧
    (welfordRun [1, 0, 1]).m2 = 2 / 3 ∧ ((welfordRun [1, 0, 1]).stdDev) ^ 2 = 1 / 3 ∧
    (let e1 := onlineCorrUpdate (onlineCorrInit 2) (fun _ ↦ 1) Finset.univ
     let e2 := onlineCorrUpdate e1 (fun _ ↦ 0) Finset.univ
     let e3 := onlineCorrUpdate e2 (fun _ ↦ 1) Finset.univ
     e3.coCount 0 1 = 3 ∧ e3.corrMatrix 0 0 = 1 ∧
       e3.corrMatrix.IsSymm ∧ e3.corrMatrix 0 1 ∈ Set.Icc (-1 : ℝ) 1 ∧
       0 < e3.corrMatrix 0 1) ∧
    (Matrix.equicorr (Fin 7) (1 / 5 : ℝ)).PosDef ∧
    (Matrix.equicorr (Fin 7) (1 / 5 : ℝ)).PosSemidef ∧
    spectralPSDProjection (Matrix.equicorr (Fin 7) (1 / 5 : ℝ)) =
      Matrix.equicorr (Fin 7) (1 / 5 : ℝ) ∧
    empiricalCorrMatrixExample.PosDef ∧
    corrPSDProjection empiricalCorrMatrixExample = empiricalCorrMatrixExample ∧
    (∀ i : Fin 3,
      corrPSDProjection (Matrix.of ![![1, 1, 1], ![1, 1, -1], ![1, -1, 1]]) i i = 1) := by
  have hpd7 : (Matrix.equicorr (Fin 7) (1 / 5 : ℝ)).PosDef :=
    posDef_equicorr_fin (by decide) ⟨by norm_num, by norm_num⟩
  have hpd_ex := empiricalCorrMatrixExample_posDef
  refine ⟨by simp, by rw [welfordRun_mean_eq (by simp)]; norm_num,
    by rw [welfordRun_m2_eq, welfordRun_mean_eq (by simp)]; norm_num,
    by rw [welfordRun_stdDev_sq (by decide), welfordRun_mean_eq (by simp)]; norm_num,
    ?_, hpd7, hpd7.posSemidef, spectralPSDProjection_eq_self_of_posSemidef hpd7.posSemidef,
    hpd_ex, corrPSDProjection_eq_self_of_posSemidef hpd_ex.posSemidef
      empiricalCorrMatrixExample_diag_one, fun i ↦ corrPSDProjection_diag_one _ i⟩
  dsimp only
  let Inv := fun (est : OnlineCorrelationEstimator 2) ↦
    est.coCount.IsSymm ∧ est.coDev.IsSymm ∧ est.corrMatrix.IsSymm ∧
      (∀ i, est.corrMatrix i i = 1) ∧ ∀ i j, est.corrMatrix i j ∈ Set.Icc (-1 : ℝ) 1
  have stepInv : ∀ {est : OnlineCorrelationEstimator 2}, Inv est →
      ∀ r : Fin 2 → ℝ, Inv (onlineCorrUpdate est r Finset.univ) := fun h r ↦
    ⟨onlineCorrUpdate_coCount_isSymm h.1 r Finset.univ,
      onlineCorrUpdate_coDev_isSymm h.2.1 r Finset.univ,
      onlineCorrUpdate_isSymm h.1 h.2.1 h.2.2.1 r Finset.univ,
      onlineCorrUpdate_diag_one h.2.2.2.1 r Finset.univ,
      onlineCorrUpdate_entries_mem_Icc h.2.2.2.2 r Finset.univ⟩
  have h0 : (onlineCorrInit 2).coCount.IsSymm ∧ (onlineCorrInit 2).coDev.IsSymm ∧
      (onlineCorrInit 2).corrMatrix.IsSymm ∧ (∀ i, (onlineCorrInit 2).corrMatrix i i = 1) ∧
      ∀ i j, (onlineCorrInit 2).corrMatrix i j ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [onlineCorrInit_def]
    exact ⟨Matrix.isSymm_zero, Matrix.isSymm_zero, Matrix.isSymm_one, fun i ↦ by simp,
      fun i j ↦ by dsimp; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]⟩
  have h3 := stepInv (stepInv (stepInv h0 (fun _ ↦ 1)) (fun _ ↦ 0)) (fun _ ↦ 1)
  refine ⟨by simp [onlineCorrUpdate_def, onlineCorrInit_def], h3.2.2.2.1 0, h3.2.2.1,
    h3.2.2.2.2 0 1, ?_⟩
  simp only [onlineCorrUpdate_def, onlineCorrInit_def, welfordStep_def, welfordInit_def,
    clipSymmUnit_def, Finset.mem_univ, Matrix.of_apply, ne_eq, zero_ne_one, not_false_eq_true,
    and_self, ↓reduceIte]; norm_num

end Papers.arxiv_2505_15101
