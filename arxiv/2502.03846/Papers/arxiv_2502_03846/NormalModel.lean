module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hien Duy Nguyen, Mayetri Gupta, Jacob
   Westerhout, TrungTin Nguyen, "On the large-sample limits of some Bayesian model evaluation
   statistics", arXiv:2502.03846, https://arxiv.org/abs/2502.03846. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_03846.CriteriaLimits
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# The Multivariate Normal Model, Power Posteriors, and Closed-Form WBIC (`arXiv:2502.03846`)

Formalizes Sections 3.2 and 3.4.2, Appendix B.2, and Lemma 2 of `arXiv:2502.03846` (*On the
large-sample limits of some Bayesian model evaluation statistics*) under standard Lean axioms:

- **Canonical multivariate normal carrier and unit-covariance prior**: parameter space
  `normalParamSet pDim = Set.univ`, canonical unit-covariance Gaussian likelihood `normalLik`
  built on `TauCeti.Probability.multivariateGaussianPDFReal`, unit-covariance Gaussian prior
  `normalPrior μ` built on `ProbabilityTheory.multivariateGaussian`, positive open-ball prior
  mass, and the quadratic representations of `dicStat`, `bpicStat`, and `wbicStat`.
- **Lemma 2 (`lem2_power_posterior_normal`) and closed-form WBIC**: exact Gaussian law
  `multivariateGaussian m_n (v_n • 1)` of the power posterior for `0 < n * β_n + 1`, posterior
  first and second moments, exact `pDim`-dimensional closed-form WBIC (both inner-product/norm
  and `Matrix.trace` forms), univariate `pDim = 1` specialization, and the `N(θ₀, 1)` population
  limit `log(2 * π) + 1`.
- **Verification of `AssumesA1`–`AssumesA7` and criterion limits**: complete verification of
  regularity conditions A1, A2a, A2b, A2, A3, A4 (`1 ≤ pDim`), A5, A6, and A7 for i.i.d.
  observations with finite second moment `E[‖X₀‖²] < ∞`, almost-sure convergence of `dicStat`,
  `bpicStat`, and `wbicStat` to `p * log(2 * π) + E[‖X₀‖²] - ‖E[X₀]‖²`, and a concrete product
  measure instantiation on `Measure.infinitePi` with Watanabe's `(Real.log n)⁻¹` schedule.

## Main declarations

- `Papers.arxiv_2502_03846.normalParamSet`, `Papers.arxiv_2502_03846.normalLik`,
  `Papers.arxiv_2502_03846.normalPrior`
- `Papers.arxiv_2502_03846.normalPostMean`, `Papers.arxiv_2502_03846.normalPostVar`,
  `Papers.arxiv_2502_03846.lem2_power_posterior_normal`
- `Papers.arxiv_2502_03846.wbicStat_normalPrior_quadratic`,
  `Papers.arxiv_2502_03846.bpicStat_normalPrior_quadratic`,
  `Papers.arxiv_2502_03846.dicStat_normalPrior_quadratic`
- `Papers.arxiv_2502_03846.wbicStat_normalPrior_eq`,
  `Papers.arxiv_2502_03846.wbicStat_normalPrior_eq_trace`,
  `Papers.arxiv_2502_03846.wbicStat_normalPrior_dim_one`
- `Papers.arxiv_2502_03846.popLogLik_normalLik_bias_variance`,
  `Papers.arxiv_2502_03846.neg_two_mul_popLogLik_normalLik_mean`,
  `Papers.arxiv_2502_03846.neg_two_mul_popLogLik_normalLik_dim_one_unitVar`
- `Papers.arxiv_2502_03846.assumesA1_normalLik`,
  `Papers.arxiv_2502_03846.assumesA2a_normalLik`,
  `Papers.arxiv_2502_03846.assumesA2b_normalLik`,
  `Papers.arxiv_2502_03846.assumesA2_normalLik`,
  `Papers.arxiv_2502_03846.assumesA3_normalLik`,
  `Papers.arxiv_2502_03846.assumesA4_normalLik`,
  `Papers.arxiv_2502_03846.assumesA5_normalPrior`,
  `Papers.arxiv_2502_03846.assumesA6_normalPrior`,
  `Papers.arxiv_2502_03846.assumesA7_normalPrior`
- `Papers.arxiv_2502_03846.tendsto_posteriorMean_normalPrior`,
  `Papers.arxiv_2502_03846.tendsto_dicStat_normalPrior`,
  `Papers.arxiv_2502_03846.tendsto_bpicStat_normalPrior`,
  `Papers.arxiv_2502_03846.tendsto_wbicStat_normalPrior`,
  `Papers.arxiv_2502_03846.normal_model_criteria_limits`,
  `Papers.arxiv_2502_03846.normal_model_limits_infinitePi_gaussian`

## Source correspondence

- `main.tex` (`arXiv:2502.03846`):
  - Section 3.2 (Eqs. (16)–(17), lines 640–669): `normalLik_eq`, `normalPrior`,
    `dicStat_normalPrior_quadratic`, `bpicStat_normalPrior_quadratic`,
    `wbicStat_normalPrior_quadratic`, `normal_model_criteria_limits`.
  - Section 3.4.2 (Eq. (18), lines 759–836):
    `wbicStat_normalPrior_eq`, `wbicStat_normalPrior_eq_trace`, `wbicStat_normalPrior_dim_one`,
    `neg_two_mul_popLogLik_normalLik_dim_one_unitVar`, `watanabeBeta`.
  - Appendix B.2 & Lemma 2 (Eq. (36),
    lines 1775–2010): `lem2_power_posterior_normal`, `sum_norm_sub_sq_eq_empMean`,
    `popLogLik_normalLik_bias_variance`, `assumesA1_normalLik`–`assumesA7_normalPrior`,
    `tendsto_posteriorMean_normalPrior`, `tendsto_bpicStat_normalPrior`,
    `tendsto_wbicStat_normalPrior`, `tendsto_dicStat_normalPrior`.

## Formalization Notes

- Assumption `AssumesA4` requires a proper compact subset `S ⊊ ℝ^{pDim}` containing `θ₀`, which
  holds if and only if `1 ≤ pDim` (matching the paper's `p ∈ ℕ₊` convention; when `pDim = 0`,
  `ℝ^0` is a singleton). Accordingly, `assumesA4_normalLik` and
  `normal_model_limits_infinitePi_gaussian` carry `1 ≤ pDim`, whereas `assumesA6_normalPrior`
  and `normal_model_criteria_limits` hold for all `pDim : ℕ`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Metric
open scoped Topology ENNReal NNReal BigOperators

namespace Papers.arxiv_2502_03846

private lemma integrable_sum_finset {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [show (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
      funext fun _ ↦ Finset.sum_cons _]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma integral_sum_finset {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hrest := integrable_sum_finset s fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    rw [show (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
      funext fun _ ↦ Finset.sum_cons _, Finset.sum_cons,
      integral_add (hf a (Finset.mem_cons_self a s)) hrest,
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

/-! ### 1. Multivariate normal parameter space, likelihood, and unit-covariance prior -/

/-- The unconstrained `pDim`-dimensional Euclidean parameter space `ℝ^{pDim}`. -/
def normalParamSet (pDim : ℕ) : Set (EuclideanSpace ℝ (Fin pDim)) := Set.univ

lemma normalParamSet_def (pDim : ℕ) : normalParamSet pDim = Set.univ := by rfl

@[simp]
theorem mem_normalParamSet {pDim : ℕ} (θ : EuclideanSpace ℝ (Fin pDim)) :
    θ ∈ normalParamSet pDim := trivial

theorem isLocallyClosed_normalParamSet (pDim : ℕ) : IsLocallyClosed (normalParamSet pDim) :=
  isOpen_univ.isLocallyClosed

theorem convex_normalParamSet (pDim : ℕ) : Convex ℝ (normalParamSet pDim) := convex_univ

/-- Canonical unit-covariance multivariate normal likelihood density `p(x | θ)` on
`EuclideanSpace ℝ (Fin pDim)`, defined via `TauCeti.Probability.multivariateGaussianPDFReal`. -/
noncomputable def normalLik {pDim : ℕ} (x θ : EuclideanSpace ℝ (Fin pDim)) : ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal θ (1 : Matrix (Fin pDim) (Fin pDim) ℝ) x

lemma normalLik_def {pDim : ℕ} :
    @normalLik pDim = fun x θ ↦
      TauCeti.Probability.multivariateGaussianPDFReal θ (1 : Matrix (Fin pDim) (Fin pDim) ℝ) x :=
  by rfl

@[simp]
theorem normalLik_apply {pDim : ℕ} (x θ : EuclideanSpace ℝ (Fin pDim)) :
    normalLik x θ =
      TauCeti.Probability.multivariateGaussianPDFReal θ (1 : Matrix (Fin pDim) (Fin pDim) ℝ) x :=
  by rfl

private lemma inner_inv_smul_one_toEuclideanLin {pDim : ℕ} {v : ℝ} (hv : v ≠ 0)
    (u : EuclideanSpace ℝ (Fin pDim)) :
    @inner ℝ _ _ u ((v • (1 : Matrix (Fin pDim) (Fin pDim) ℝ))⁻¹.toEuclideanLin u) =
      v⁻¹ * ‖u‖ ^ 2 := by
  have hinv : (v • (1 : Matrix (Fin pDim) (Fin pDim) ℝ))⁻¹ =
      v⁻¹ • (1 : Matrix (Fin pDim) (Fin pDim) ℝ) := Matrix.inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hv, one_smul, mul_one])
  have hone : Matrix.toEuclideanLin (1 : Matrix (Fin pDim) (Fin pDim) ℝ) u = u := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one, LinearMap.id_apply]
  rw [hinv, map_smul, LinearMap.smul_apply, hone, inner_smul_right, real_inner_self_eq_norm_sq]

/-- Explicit isotropic Gaussian formula `(2π)^{-p/2} exp(-‖x - θ‖² / 2)` for `normalLik`. -/
theorem normalLik_eq {pDim : ℕ} (x θ : EuclideanSpace ℝ (Fin pDim)) :
    normalLik x θ = (2 * Real.pi) ^ (-(pDim : ℝ) / 2) * Real.exp (-‖x - θ‖ ^ 2 / 2) := by
  rw [normalLik_apply, TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  have h1 : (1 : Matrix (Fin pDim) (Fin pDim) ℝ) =
      (1 : ℝ) • (1 : Matrix (Fin pDim) (Fin pDim) ℝ) := (one_smul _ _).symm
  rw [Fintype.card_fin, Matrix.det_one, Real.one_rpow, mul_one]
  conv_lhs => rw [h1, inner_inv_smul_one_toEuclideanLin one_ne_zero (x - θ), inv_one, one_mul]

/-- The normal likelihood `normalLik x θ` is strictly positive everywhere. -/
theorem normalLik_pos {pDim : ℕ} (x θ : EuclideanSpace ℝ (Fin pDim)) : 0 < normalLik x θ := by
  rw [normalLik_apply]
  exact TauCeti.Probability.multivariateGaussianPDFReal_pos (by simp) θ x

/-- Log-likelihood identity `log p(x | θ) = -(p/2) log(2π) - ‖x - θ‖² / 2`. -/
theorem log_normalLik {pDim : ℕ} (x θ : EuclideanSpace ℝ (Fin pDim)) :
    Real.log (normalLik x θ) =
      -(pDim : ℝ) / 2 * Real.log (2 * Real.pi) - ‖x - θ‖ ^ 2 / 2 := by
  have hrpow : 0 < (2 * Real.pi) ^ (-(pDim : ℝ) / 2) := Real.rpow_pos_of_pos Real.two_pi_pos _
  rw [normalLik_eq, Real.log_mul hrpow.ne' (Real.exp_pos _).ne', Real.log_rpow Real.two_pi_pos,
    Real.log_exp]
  ring

/-- Expanded inner-product form of `log p(x | θ)`. -/
theorem log_normalLik_expand {pDim : ℕ} (x θ : EuclideanSpace ℝ (Fin pDim)) :
    Real.log (normalLik x θ) =
      -(pDim : ℝ) / 2 * Real.log (2 * Real.pi) -
        (‖x‖ ^ 2 - 2 * @inner ℝ _ _ x θ + ‖θ‖ ^ 2) / 2 := by
  rw [log_normalLik, norm_sub_sq_real]

private lemma sum_log_normalLik {Ω : Type*} {pDim : ℕ}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin pDim)) (n : ℕ) (ω : Ω)
    (θ : EuclideanSpace ℝ (Fin pDim)) :
    (∑ i ∈ Finset.range n, Real.log (normalLik (X i ω) θ)) =
      (n : ℝ) * (-(pDim : ℝ) / 2 * Real.log (2 * Real.pi)) -
        (∑ i ∈ Finset.range n, ‖X i ω - θ‖ ^ 2) / 2 := by
  simp_rw [log_normalLik, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, Finset.sum_neg_distrib, ← Finset.sum_div]

/-- Empirical average log-likelihood of the normal model for `n ≠ 0`. -/
theorem avgLogLik_normalLik {Ω : Type*} {pDim : ℕ}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin pDim)) {n : ℕ} (hn : n ≠ 0) (ω : Ω)
    (θ : EuclideanSpace ℝ (Fin pDim)) :
    avgLogLik normalLik X n ω θ =
      -(pDim : ℝ) / 2 * Real.log (2 * Real.pi) -
        (2 * (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, ‖X i ω - θ‖ ^ 2 := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [avgLogLik_apply, sum_log_normalLik]; field_simp [hnr]

/-- Nonpositivity of `avgLogLik normalLik` for `n ≠ 0`. -/
theorem avgLogLik_normalLik_nonpos {Ω : Type*} {pDim : ℕ}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin pDim)) {n : ℕ} (hn : n ≠ 0) (ω : Ω)
    (θ : EuclideanSpace ℝ (Fin pDim)) :
    avgLogLik normalLik X n ω θ ≤ 0 := by
  rw [avgLogLik_normalLik X hn ω θ]
  have hlog : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.two_le_pi])
  have hsum : 0 ≤ ∑ i ∈ Finset.range n, ‖X i ω - θ‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h1 : 0 ≤ (pDim : ℝ) / 2 * Real.log (2 * Real.pi) := by positivity
  have h2 : 0 ≤ (2 * (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, ‖X i ω - θ‖ ^ 2 := by positivity
  linarith

/-- Unit-covariance multivariate normal prior `N(μ, I)` on `↥(normalParamSet pDim)`. -/
noncomputable def normalPrior {pDim : ℕ} (μ : EuclideanSpace ℝ (Fin pDim)) :
    Measure ↥(normalParamSet pDim) :=
  (ProbabilityTheory.multivariateGaussian μ (1 : Matrix (Fin pDim) (Fin pDim) ℝ)).comap
    Subtype.val

lemma normalPrior_def {pDim : ℕ} (μ : EuclideanSpace ℝ (Fin pDim)) :
    normalPrior μ =
      (ProbabilityTheory.multivariateGaussian μ (1 : Matrix (Fin pDim) (Fin pDim) ℝ)).comap
        Subtype.val := by rfl

private lemma measurableEmbedding_normalParam_val (pDim : ℕ) :
    MeasurableEmbedding (Subtype.val : ↥(normalParamSet pDim) → EuclideanSpace ℝ (Fin pDim)) :=
  MeasurableEmbedding.subtype_coe (by rw [normalParamSet_def]; exact MeasurableSet.univ)

private lemma image_subtype_val_univ (pDim : ℕ) :
    (Subtype.val : ↥(normalParamSet pDim) → EuclideanSpace ℝ (Fin pDim)) '' Set.univ = Set.univ :=
  Set.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ ⟨⟨x, mem_normalParamSet x⟩, trivial, rfl⟩⟩

/-- Pushing `normalPrior μ` forward along `Subtype.val` recovers `multivariateGaussian μ 1`. -/
@[simp]
theorem map_subtype_val_normalPrior {pDim : ℕ} (μ : EuclideanSpace ℝ (Fin pDim)) :
    (normalPrior μ).map Subtype.val =
      ProbabilityTheory.multivariateGaussian μ (1 : Matrix (Fin pDim) (Fin pDim) ℝ) := by
  rw [normalPrior_def, (measurableEmbedding_normalParam_val pDim).map_comap,
    ← image_univ, image_subtype_val_univ, Measure.restrict_univ]

instance isProbabilityMeasure_normalPrior {pDim : ℕ} (μ : EuclideanSpace ℝ (Fin pDim)) :
    IsProbabilityMeasure (normalPrior μ) := by
  refine ⟨?_⟩
  rw [normalPrior_def, (measurableEmbedding_normalParam_val pDim).comap_apply,
    image_subtype_val_univ, measure_univ]

/-- The normal prior `normalPrior μ` assigns positive mass to every open ball around `θ₀`. -/
theorem normalPrior_ball_ne_zero {pDim : ℕ} (μ θ₀ : EuclideanSpace ℝ (Fin pDim))
    {ρ : ℝ} (hρ : 0 < ρ) :
    normalPrior μ (ball ⟨θ₀, mem_normalParamSet θ₀⟩ ρ) ≠ 0 := by
  have himg : Subtype.val '' (ball (⟨θ₀, mem_normalParamSet θ₀⟩ : ↥(normalParamSet pDim)) ρ) =
      ball θ₀ ρ := Set.ext fun x ↦
    ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hx ↦ ⟨⟨x, mem_normalParamSet x⟩, hx, rfl⟩⟩
  rw [normalPrior_def, (measurableEmbedding_normalParam_val pDim).comap_apply, himg,
    TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one μ,
    withDensity_apply _ isOpen_ball.measurableSet]
  intro hzero
  have hae := (lintegral_eq_zero_iff
    (TauCeti.Probability.measurable_multivariateGaussianPDF μ _)).mp hzero
  have hvol : 0 < (volume : Measure (EuclideanSpace ℝ (Fin pDim))) (ball θ₀ ρ) :=
    isOpen_ball.measure_pos volume ⟨θ₀, mem_ball_self hρ⟩
  have hne : (volume : Measure (EuclideanSpace ℝ (Fin pDim))).restrict (ball θ₀ ρ) ≠ 0 := by
    intro h0
    have hu : (volume.restrict (ball θ₀ ρ)) Set.univ = 0 := by simp [h0]
    rw [Measure.restrict_apply_univ] at hu
    exact hvol.ne' hu
  have _ : NeZero ((volume : Measure (EuclideanSpace ℝ (Fin pDim))).restrict (ball θ₀ ρ)) := ⟨hne⟩
  obtain ⟨x, hx⟩ := hae.exists
  exact (TauCeti.Probability.multivariateGaussianPDF_pos (by simp) μ x).ne' hx

/-! ### 2. Lemma 2: Exact Gaussian power posterior and closed-form WBIC -/

/-- Posterior mean `m_n = (n * β_n + 1)⁻¹ • (β_n • ∑_{i < n} X_i + μ)` of the normal power
posterior. -/
noncomputable def normalPostMean {Ω : Type*} {pDim : ℕ}
    (μ : EuclideanSpace ℝ (Fin pDim)) (X : ℕ → Ω → EuclideanSpace ℝ (Fin pDim))
    (β : ℕ → ℝ) (n : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin pDim) :=
  ((n : ℝ) * β n + 1)⁻¹ • (β n • (∑ i ∈ Finset.range n, X i ω) + μ)

lemma normalPostMean_def {Ω : Type*} {pDim : ℕ}
    (μ : EuclideanSpace ℝ (Fin pDim)) (X : ℕ → Ω → EuclideanSpace ℝ (Fin pDim)) (β : ℕ → ℝ) :
    normalPostMean μ X β = fun (n : ℕ) ω ↦
      ((n : ℝ) * β n + 1)⁻¹ • (β n • (∑ i ∈ Finset.range n, X i ω) + μ) := by rfl

@[simp]
theorem normalPostMean_apply {Ω : Type*} {pDim : ℕ}
    (μ : EuclideanSpace ℝ (Fin pDim)) (X : ℕ → Ω → EuclideanSpace ℝ (Fin pDim))
    (β : ℕ → ℝ) (n : ℕ) (ω : Ω) :
    normalPostMean μ X β n ω =
      ((n : ℝ) * β n + 1)⁻¹ • (β n • (∑ i ∈ Finset.range n, X i ω) + μ) := by rfl

/-- Sample-mean representation `m_n = ((n * β_n + 1)⁻¹) • ((n * β_n) • X̄_n + μ)` for `n ≠ 0`. -/
theorem normalPostMean_eq_empMean {Ω : Type*} {pDim : ℕ}
    (μ : EuclideanSpace ℝ (Fin pDim)) (X : ℕ → Ω → EuclideanSpace ℝ (Fin pDim))
    (β : ℕ → ℝ) {n : ℕ} (hn : n ≠ 0) (ω : Ω) :
    normalPostMean μ X β n ω =
      ((n : ℝ) * β n + 1)⁻¹ •
        (((n : ℝ) * β n) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω) + μ) := by
  rw [normalPostMean_apply, smul_smul, mul_right_comm,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn), one_mul]

/-- Posterior scalar variance `v_n = (n * β_n + 1)⁻¹` of the isotropic normal power posterior. -/
noncomputable def normalPostVar (β : ℕ → ℝ) (n : ℕ) : ℝ := ((n : ℝ) * β n + 1)⁻¹

lemma normalPostVar_def (β : ℕ → ℝ) :
    normalPostVar β = fun (n : ℕ) ↦ ((n : ℝ) * β n + 1)⁻¹ := by rfl

@[simp]
theorem normalPostVar_apply (β : ℕ → ℝ) (n : ℕ) :
    normalPostVar β n = ((n : ℝ) * β n + 1)⁻¹ := by rfl

theorem normalPostVar_pos {β : ℕ → ℝ} {n : ℕ} (hβ : 0 < (n : ℝ) * β n + 1) :
    0 < normalPostVar β n := inv_pos.mpr hβ

private lemma sum_norm_sub_sq_expand {Ω : Type*} {pDim : ℕ}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin pDim)) (n : ℕ) (ω : Ω)
    (θ : EuclideanSpace ℝ (Fin pDim)) :
    (∑ i ∈ Finset.range n, ‖X i ω - θ‖ ^ 2) =
      (∑ i ∈ Finset.range n, ‖X i ω‖ ^ 2) -
        2 * @inner ℝ _ _ (∑ i ∈ Finset.range n, X i ω) θ + (n : ℝ) * ‖θ‖ ^ 2 := by
  have hS := (sum_inner (𝕜 := ℝ) (Finset.range n) (fun i ↦ X i ω) θ).symm
  simp_rw [norm_sub_sq_real]
  simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, hS]

/-- Empirical bias-variance decomposition
`∑_{i < n} ‖X_i - θ‖² = n ‖θ - X̄_n‖² + ∑_{i < n} ‖X_i - X̄_n‖²`. -/
theorem sum_norm_sub_sq_eq_empMean {Ω : Type*} {pDim : ℕ}
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin pDim)) {n : ℕ} (hn : n ≠ 0) (ω : Ω)
    (θ : EuclideanSpace ℝ (Fin pDim)) :
    (∑ i ∈ Finset.range n, ‖X i ω - θ‖ ^ 2) =
      (n : ℝ) * ‖θ - (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω‖ ^ 2 +
        ∑ i ∈ Finset.range n, ‖X i ω - (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, X j ω‖ ^ 2 := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  let S : EuclideanSpace ℝ (Fin pDim) := ∑ i ∈ Finset.range n, X i ω
  let xbar : EuclideanSpace ℝ (Fin pDim) := (n : ℝ)⁻¹ • S
  have hnx : (n : ℝ) * @inner ℝ _ _ θ xbar = @inner ℝ _ _ S θ := by
    dsimp [xbar]; rw [real_inner_comm, inner_smul_left]
    simp only [conj_trivial]; field_simp [hnr]
  have hnx2 : (n : ℝ) * ‖xbar‖ ^ 2 = @inner ℝ _ _ S xbar := by
    rw [← real_inner_self_eq_norm_sq, inner_smul_left]
    simp only [xbar, conj_trivial]; field_simp [hnr]
  rw [sum_norm_sub_sq_expand X n ω θ, sum_norm_sub_sq_expand X n ω xbar, norm_sub_sq_real]
  dsimp [S] at hnx hnx2 ⊢
  linear_combination 2 * hnx - 2 * hnx2

private lemma map_gibbsPosterior_comap_univ {E : Type*} [MeasurableSpace E]
    (ν : Measure E) (Φ : E → ℝ) :
    (ProbabilityTheory.gibbsPosterior (ν.comap (Subtype.val : ↥(Set.univ : Set E) → E))
        (fun y : ↥(Set.univ : Set E) ↦ Φ y)).map Subtype.val =
      ProbabilityTheory.gibbsPosterior ν Φ := by
  let e : ↥(Set.univ : Set E) ≃ᵐ E := MeasurableEquiv.Set.univ E
  have hcomap : ν.comap (Subtype.val : ↥(Set.univ : Set E) → E) = ν.map e.symm :=
    Measure.ext fun s hs ↦ by
      rw [(MeasurableEmbedding.subtype_coe MeasurableSet.univ).comap_apply,
        Measure.map_apply e.symm.measurable hs]
      exact congrArg ν (Set.ext fun x ↦
        ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hx ↦ ⟨⟨x, trivial⟩, hx, rfl⟩⟩)
  rw [hcomap]
  have hZ : gibbsPartition (ν.map e.symm) (fun y : ↥(Set.univ : Set E) ↦ Φ y) =
      gibbsPartition ν Φ := by
    rw [gibbsPartition_eq_integral, gibbsPartition_eq_integral,
      integral_map_equiv e.symm (fun y : ↥(Set.univ : Set E) ↦ Real.exp (-Φ y))]
    rfl
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply measurable_subtype_coe hs,
    gibbsPosterior_apply _ _ (measurable_subtype_coe hs), gibbsPosterior_apply _ _ hs,
    ← lintegral_indicator (measurable_subtype_coe hs), ← lintegral_indicator hs,
    lintegral_map_equiv _ e.symm]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ s
  · have hx' : e.symm x ∈ Subtype.val ⁻¹' s := hx
    simp only [indicator_of_mem hx, indicator_of_mem hx', gibbsDensity_apply, hZ]; rfl
  · have hx' : e.symm x ∉ Subtype.val ⁻¹' s := hx
    simp [hx, hx']

private lemma weightedGibbsPosterior_eq_of_proportional {Θ : Type*} [MeasurableSpace Θ]
    {m ν : Measure Θ} [IsProbabilityMeasure ν] {A Φ q : Θ → ℝ} {K : ℝ}
    (hq_meas : Measurable q) (hq_nn : ∀ θ, 0 ≤ q θ)
    (hν : ν = m.withDensity (fun θ ↦ ENNReal.ofReal (q θ)))
    (hK : 0 < K) (hprop : ∀ θ, weightedGibbsLikelihood A Φ θ = K * q θ) :
    ProbabilityTheory.weightedGibbsPosterior m A Φ = ν := by
  have hlint : ∫⁻ θ, ENNReal.ofReal (q θ) ∂m = 1 := by
    have hu : ν Set.univ = 1 := measure_univ
    rwa [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
  have hq_one : ∫ θ, q θ ∂m = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hq_nn)
      hq_meas.aestronglyMeasurable, hlint, ENNReal.toReal_one]
  have hZ : weightedGibbsPartition m A Φ = K := by
    rw [weightedGibbsPartition_def]; simp_rw [hprop]; rw [integral_const_mul, hq_one, mul_one]
  have hD : weightedGibbsDensity m A Φ = q :=
    funext fun θ ↦ by rw [weightedGibbsDensity_apply, hZ, hprop θ, inv_mul_cancel_left₀ hK.ne']
  rw [weightedGibbsPosterior_def, hD, ← hν]

/-- Whenever `0 < (n : ℝ) * β n + 1`, the normal power posterior `Π_n^{β_n}` pushed forward to
`ℝ^{pDim}` has the exact isotropic Gaussian distribution
`multivariateGaussian (normalPostMean μ X β n ω) (normalPostVar β n • 1)`. -/
theorem lem2_power_posterior_normal {Ω : Type*} {pDim : ℕ}
    (μ : EuclideanSpace ℝ (Fin pDim)) (X : ℕ → Ω → EuclideanSpace ℝ (Fin pDim))
    (β : ℕ → ℝ) (n : ℕ) (ω : Ω) (hβ : 0 < (n : ℝ) * β n + 1) :
    (powerPosterior (normalPrior μ) (fun x (θ : ↥(normalParamSet pDim)) ↦ normalLik x θ)
        X β n ω).map Subtype.val =
      ProbabilityTheory.multivariateGaussian (normalPostMean μ X β n ω)
        (normalPostVar β n • (1 : Matrix (Fin pDim) (Fin pDim) ℝ)) := by
  set a : ℝ := (n : ℝ) * β n + 1
  set v : ℝ := normalPostVar β n
  set m_n : EuclideanSpace ℝ (Fin pDim) := normalPostMean μ X β n ω
  set S_x : EuclideanSpace ℝ (Fin pDim) := ∑ i ∈ Finset.range n, X i ω
  set S_mat : Matrix (Fin pDim) (Fin pDim) ℝ := v • (1 : Matrix (Fin pDim) (Fin pDim) ℝ)
  have hv_pos : 0 < v := normalPostVar_pos hβ
  have hv_inv : v⁻¹ = a := by dsimp [v, a]; rw [normalPostVar_apply, inv_inv]
  have hS_pd : S_mat.PosDef := Matrix.PosDef.smul Matrix.PosDef.one hv_pos
  let Φ_amb : EuclideanSpace ℝ (Fin pDim) → ℝ :=
    fun θ ↦ -(β n * ∑ i ∈ Finset.range n, Real.log (normalLik (X i ω) θ))
  rw [powerPosterior_def, normalPrior_def, normalParamSet_def,
    map_gibbsPosterior_comap_univ _ Φ_amb,
    TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one μ,
    TauCeti.Probability.multivariateGaussianPDF_def,
    gibbsPosterior_withDensity_eq_weightedGibbsPosterior
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal μ _)
      (TauCeti.Probability.multivariateGaussianPDFReal_nonneg μ _)]
  have hν_eq : ProbabilityTheory.multivariateGaussian m_n S_mat =
      volume.withDensity (fun θ ↦
        ENNReal.ofReal (TauCeti.Probability.multivariateGaussianPDFReal m_n S_mat θ)) := by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS_pd m_n,
      TauCeti.Probability.multivariateGaussianPDF_def]
  have hcdet : 0 < S_mat.det ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hS_pd.det_pos _
  set C_const : ℝ :=
    -((n : ℝ) * β n * ((pDim : ℝ) / 2 * Real.log (2 * Real.pi))) +
      (a * ‖m_n‖ ^ 2 - ‖μ‖ ^ 2 - β n * ∑ i ∈ Finset.range n, ‖X i ω‖ ^ 2) / 2
  refine weightedGibbsPosterior_eq_of_proportional
    (TauCeti.Probability.measurable_multivariateGaussianPDFReal m_n S_mat)
    (TauCeti.Probability.multivariateGaussianPDFReal_nonneg m_n S_mat) hν_eq
    (K := (S_mat.det ^ (-(1 : ℝ) / 2))⁻¹ * Real.exp C_const) (by positivity) fun θ ↦ ?_
  have ham_n : a • m_n = β n • S_x + μ := by
    dsimp [m_n, a, S_x]; rw [normalPostMean_apply, smul_inv_smul₀ hβ.ne']
  have hquad : ‖θ - μ‖ ^ 2 + β n * (∑ i ∈ Finset.range n, ‖X i ω - θ‖ ^ 2) =
      a * ‖θ - m_n‖ ^ 2 - a * ‖m_n‖ ^ 2 + ‖μ‖ ^ 2 +
        β n * ∑ i ∈ Finset.range n, ‖X i ω‖ ^ 2 := by
    have hin_m : a * @inner ℝ _ _ θ m_n = β n * @inner ℝ _ _ S_x θ + @inner ℝ _ _ μ θ := by
      calc a * @inner ℝ _ _ θ m_n = @inner ℝ _ _ (a • m_n) θ := by
            rw [real_inner_comm, inner_smul_left]; simp
        _ = @inner ℝ _ _ (β n • S_x + μ) θ := by rw [ham_n]
        _ = β n * @inner ℝ _ _ S_x θ + @inner ℝ _ _ μ θ := by
            rw [inner_add_left, inner_smul_left]; simp
    have hin_μ : @inner ℝ _ _ θ μ = @inner ℝ _ _ μ θ := real_inner_comm μ θ
    rw [sum_norm_sub_sq_expand X n ω θ, norm_sub_sq_real, norm_sub_sq_real, hin_μ]
    dsimp [a, S_x] at hin_m ⊢; linear_combination 2 * hin_m
  have hlog_sum : β n * (∑ i ∈ Finset.range n, Real.log (normalLik (X i ω) θ)) =
      -((n : ℝ) * β n * ((pDim : ℝ) / 2 * Real.log (2 * Real.pi))) -
        β n * (∑ i ∈ Finset.range n, ‖X i ω - θ‖ ^ 2) / 2 := by
    rw [sum_log_normalLik]; ring
  have hpdf_μ : TauCeti.Probability.multivariateGaussianPDFReal μ
      (1 : Matrix (Fin pDim) (Fin pDim) ℝ) θ =
        (2 * Real.pi) ^ (-(pDim : ℝ) / 2) * Real.exp (-‖θ - μ‖ ^ 2 / 2) := by
    rw [← normalLik_apply, normalLik_eq]
  have hpdf_post : TauCeti.Probability.multivariateGaussianPDFReal m_n S_mat θ =
      (2 * Real.pi) ^ (-(pDim : ℝ) / 2) * S_mat.det ^ (-(1 : ℝ) / 2) *
        Real.exp (-a * ‖θ - m_n‖ ^ 2 / 2) := by
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    dsimp only [S_mat]
    rw [Fintype.card_fin, inner_inv_smul_one_toEuclideanLin hv_pos.ne' (θ - m_n), hv_inv]
    ring_nf
  rw [weightedGibbsLikelihood_apply, hpdf_μ, hpdf_post]
  dsimp only [Φ_amb]; rw [neg_neg, hlog_sum]
  have hexp : Real.exp (-‖θ - μ‖ ^ 2 / 2) *
      Real.exp (-((n : ℝ) * β n * ((pDim : ℝ) / 2 * Real.log (2 * Real.pi))) -
        β n * (∑ i ∈ Finset.range n, ‖X i ω - θ‖ ^ 2) / 2) =
      Real.exp C_const * Real.exp (-a * ‖θ - m_n‖ ^ 2 / 2) := by
    dsimp only [C_const]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; linarith [hquad]
  calc (2 * Real.pi) ^ (-(pDim : ℝ) / 2) * Real.exp (-‖θ - μ‖ ^ 2 / 2) *
        Real.exp (-((n : ℝ) * β n * ((pDim : ℝ) / 2 * Real.log (2 * Real.pi))) -
          β n * (∑ i ∈ Finset.range n, ‖X i ω - θ‖ ^ 2) / 2)
      = (2 * Real.pi) ^ (-(pDim : ℝ) / 2) *
          (Real.exp C_const * Real.exp (-a * ‖θ - m_n‖ ^ 2 / 2)) := by
          rw [mul_assoc, hexp]
    _ = (S_mat.det ^ (-(1 : ℝ) / 2))⁻¹ * Real.exp C_const *
          ((2 * Real.pi) ^ (-(pDim : ℝ) / 2) * S_mat.det ^ (-(1 : ℝ) / 2) *
            Real.exp (-a * ‖θ - m_n‖ ^ 2 / 2)) := by
          have hc_inv := inv_mul_cancel₀ hcdet.ne'
          linear_combination -((2 * Real.pi) ^ (-(pDim : ℝ) / 2) * Real.exp C_const *
            Real.exp (-a * ‖θ - m_n‖ ^ 2 / 2)) * hc_inv

/-- Specialization of `lem2_power_posterior_normal` to nonnegative inverse temperatures `0 ≤ β n`.
-/
theorem lem2_power_posterior_normal_of_nonneg {Ω : Type*} {pDim : ℕ}
    (μ : EuclideanSpace ℝ (Fin pDim)) (X : ℕ → Ω → EuclideanSpace ℝ (Fin pDim))
    (β : ℕ → ℝ) (n : ℕ) (ω : Ω) (hβ : 0 ≤ β n) :
    (powerPosterior (normalPrior μ) (fun x (θ : ↥(normalParamSet pDim)) ↦ normalLik x θ)
        X β n ω).map Subtype.val =
      ProbabilityTheory.multivariateGaussian (normalPostMean μ X β n ω)
        (normalPostVar β n • (1 : Matrix (Fin pDim) (Fin pDim) ℝ)) :=
  lem2_power_posterior_normal μ X β n ω (by positivity)

/-- Second moment `∫ ‖θ‖² dN(m, S) = ‖m‖² + tr(S)` for any positive-semidefinite covariance
matrix `S`. -/
theorem integral_norm_sq_multivariateGaussian {pDim : ℕ}
    (m : EuclideanSpace ℝ (Fin pDim)) {S : Matrix (Fin pDim) (Fin pDim) ℝ} (hS : S.PosSemidef) :
    ∫ θ, ‖θ‖ ^ 2 ∂(ProbabilityTheory.multivariateGaussian m S) = ‖m‖ ^ 2 + S.trace := by
  let ν := ProbabilityTheory.multivariateGaussian m S
  have hmem : ∀ j : Fin pDim, MemLp (fun θ : EuclideanSpace ℝ (Fin pDim) ↦ θ j) 2 ν := fun j ↦
    ProbabilityTheory.IsGaussian.memLp_dual ν (EuclideanSpace.proj (𝕜 := ℝ) j) 2 (by simp)
  have hcoord_eq : ∀ j : Fin pDim,
      ∫ θ : EuclideanSpace ℝ (Fin pDim), (θ j) ^ 2 ∂ν = (m j) ^ 2 + S j j := fun j ↦ by
    have hvar := ProbabilityTheory.variance_eval_multivariateGaussian (μ := m) hS j
    rw [ProbabilityTheory.variance_eq_sub (hmem j)] at hvar
    have hmean := TauCeti.Probability.integral_eval_multivariateGaussian m S j
    change ν[(fun θ : EuclideanSpace ℝ (Fin pDim) ↦ θ j) ^ 2] -
      ν[fun θ : EuclideanSpace ℝ (Fin pDim) ↦ θ j] ^ 2 = S j j at hvar
    rw [hmean] at hvar
    have hsq : ν[(fun θ : EuclideanSpace ℝ (Fin pDim) ↦ θ j) ^ 2] =
        ∫ θ : EuclideanSpace ℝ (Fin pDim), (θ j) ^ 2 ∂ν := rfl
    linarith
  calc ∫ θ, ‖θ‖ ^ 2 ∂ν
      = ∫ θ, (∑ j : Fin pDim, (θ j) ^ 2) ∂ν :=
          integral_congr_ae (Eventually.of_forall EuclideanSpace.real_norm_sq_eq)
    _ = ∑ j : Fin pDim, ∫ θ, (θ j) ^ 2 ∂ν :=
          integral_sum_finset Finset.univ fun j _ ↦ by simpa using (hmem j).integrable_sq
    _ = (∑ j : Fin pDim, (m j) ^ 2) + ∑ j : Fin pDim, S j j := by
          simp_rw [hcoord_eq]; exact Finset.sum_add_distrib
    _ = ‖m‖ ^ 2 + S.trace := by rw [← EuclideanSpace.real_norm_sq_eq m]; rfl

/-- Second moment `∫ ‖θ‖² dN(m, v • 1) = ‖m‖² + p * v` for `0 ≤ v`. -/
theorem integral_norm_sq_multivariateGaussian_smul_one {pDim : ℕ}
    (m : EuclideanSpace ℝ (Fin pDim)) {v : ℝ} (hv : 0 ≤ v) :
    ∫ θ, ‖θ‖ ^ 2
        ∂(ProbabilityTheory.multivariateGaussian m
          (v • (1 : Matrix (Fin pDim) (Fin pDim) ℝ))) =
      ‖m‖ ^ 2 + (pDim : ℝ) * v := by
  rw [integral_norm_sq_multivariateGaussian m (Matrix.PosSemidef.smul Matrix.PosSemidef.one hv),
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm]

section PosteriorIdentities

variable {Ω : Type*} {pDim : ℕ} (μ : EuclideanSpace ℝ (Fin pDim))
  (X : ℕ → Ω → EuclideanSpace ℝ (Fin pDim)) (β : ℕ → ℝ)

/-- Whenever `0 < (n : ℝ) * β n + 1`, the normal power posterior `Π_n^{β_n}` on
`↥(normalParamSet pDim)` is a probability measure. -/
theorem isProbabilityMeasure_powerPosterior_normalPrior (n : ℕ) (ω : Ω)
    (hβ : 0 < (n : ℝ) * β n + 1) :
    IsProbabilityMeasure
      (powerPosterior (normalPrior μ) (fun x (θ : ↥(normalParamSet pDim)) ↦ normalLik x θ)
        X β n ω) := by
  refine ⟨?_⟩
  have hmap := congrArg (fun ν ↦ ν Set.univ) (lem2_power_posterior_normal μ X β n ω hβ)
  simpa [Measure.map_apply measurable_subtype_coe MeasurableSet.univ] using hmap

/-- Exact posterior mean identity `posteriorMean Π_n^{β_n} = normalPostMean μ X β n ω` for
`0 < (n : ℝ) * β n + 1`. -/
theorem posteriorMean_powerPosterior_normalPrior (n : ℕ) (ω : Ω)
    (hβ : 0 < (n : ℝ) * β n + 1) :
    posteriorMean
        (powerPosterior (normalPrior μ) (fun x (θ : ↥(normalParamSet pDim)) ↦ normalLik x θ)
          X β n ω) =
      normalPostMean μ X β n ω := by
  rw [posteriorMean_def]
  have hint := integral_map (μ := powerPosterior (normalPrior μ)
    (fun x (θ : ↥(normalParamSet pDim)) ↦ normalLik x θ) X β n ω)
    (f := fun x : EuclideanSpace ℝ (Fin pDim) ↦ x)
    measurable_subtype_coe.aemeasurable measurable_id.aestronglyMeasurable
  rw [← hint, lem2_power_posterior_normal μ X β n ω hβ,
    ProbabilityTheory.integral_id_multivariateGaussian]

/-- Second moment of the normal power posterior on `↥(normalParamSet pDim)` for
`0 < (n : ℝ) * β n + 1`. -/
theorem integral_norm_sq_powerPosterior_normalPrior (n : ℕ) (ω : Ω)
    (hβ : 0 < (n : ℝ) * β n + 1) :
    ∫ θ : ↥(normalParamSet pDim), ‖(θ : EuclideanSpace ℝ (Fin pDim))‖ ^ 2
        ∂(powerPosterior (normalPrior μ) (fun x (θ : ↥(normalParamSet pDim)) ↦ normalLik x θ)
          X β n ω) =
      ‖normalPostMean μ X β n ω‖ ^ 2 + (pDim : ℝ) * normalPostVar β n := by
  have hint := integral_map (μ := powerPosterior (normalPrior μ)
    (fun x (θ : ↥(normalParamSet pDim)) ↦ normalLik x θ) X β n ω)
    (f := fun x : EuclideanSpace ℝ (Fin pDim) ↦ ‖x‖ ^ 2) measurable_subtype_coe.aemeasurable
    (continuous_norm.pow 2).measurable.aestronglyMeasurable
  rw [← hint, lem2_power_posterior_normal μ X β n ω hβ]
  exact integral_norm_sq_multivariateGaussian_smul_one _ (normalPostVar_pos hβ).le

private lemma integrable_id_and_norm_sq_powerPosterior (n : ℕ) (ω : Ω)
    (hβ : 0 < (n : ℝ) * β n + 1) :
    let Q := powerPosterior (normalPrior μ)
      (fun x (θ : ↥(normalParamSet pDim)) ↦ normalLik x θ) X β n ω
    Integrable ((↑) : ↥(normalParamSet pDim) → EuclideanSpace ℝ (Fin pDim)) Q ∧
      Integrable
        (fun θ : ↥(normalParamSet pDim) ↦ ‖(θ : EuclideanSpace ℝ (Fin pDim))‖ ^ 2) Q := by
  set Q := powerPosterior (normalPrior μ)
    (fun x (θ : ↥(normalParamSet pDim)) ↦ normalLik x θ) X β n ω
  have hmap := lem2_power_posterior_normal μ X β n ω hβ
  have hid : Integrable (id : EuclideanSpace ℝ (Fin pDim) → EuclideanSpace ℝ (Fin pDim))
      (Q.map Subtype.val) := by rw [hmap]; exact ProbabilityTheory.IsGaussian.integrable_id
  have hsq : Integrable (fun x : EuclideanSpace ℝ (Fin pDim) ↦ ‖x‖ ^ 2) (Q.map Subtype.val) := by
    rw [hmap]
    exact ProbabilityTheory.IsGaussian.memLp_two_id.integrable_norm_pow two_ne_zero
  exact ⟨hid.comp_measurable measurable_subtype_coe, hsq.comp_measurable measurable_subtype_coe⟩

private lemma integrable_and_integral_avgLogLik_normalPrior {n : ℕ} (hn : n ≠ 0) (ω : Ω)
    (hβ : 0 < (n : ℝ) * β n + 1) :
    let Q := powerPosterior (normalPrior μ)
      (fun x (θ : ↥(normalParamSet pDim)) ↦ normalLik x θ) X β n ω
    Integrable (fun θ : ↥(normalParamSet pDim) ↦ avgLogLik normalLik X n ω θ) Q ∧
      (∫ θ : ↥(normalParamSet pDim), avgLogLik normalLik X n ω θ ∂Q) =
        -(pDim : ℝ) / 2 * Real.log (2 * Real.pi) -
          (2 * (n : ℝ))⁻¹ *
            ∫ θ : ↥(normalParamSet pDim),
              (∑ i ∈ Finset.range n, ‖X i ω - (θ : EuclideanSpace ℝ (Fin pDim))‖ ^ 2) ∂Q := by
  set Q := powerPosterior (normalPrior μ) (fun x (θ : ↥(normalParamSet pDim)) ↦ normalLik x θ)
    X β n ω
  have _ : IsProbabilityMeasure Q := isProbabilityMeasure_powerPosterior_normalPrior μ X β n ω hβ
  obtain ⟨hid_Q, hsq_Q⟩ := integrable_id_and_norm_sq_powerPosterior μ X β n ω hβ
  have hsum_int : Integrable (fun θ : ↥(normalParamSet pDim) ↦
      ∑ i ∈ Finset.range n, ‖X i ω - (θ : EuclideanSpace ℝ (Fin pDim))‖ ^ 2) Q := by
    refine integrable_sum_finset (Finset.range n) fun i _ ↦ ?_
    have hexp : (fun θ : ↥(normalParamSet pDim) ↦
        ‖X i ω - (θ : EuclideanSpace ℝ (Fin pDim))‖ ^ 2) =
        fun θ : ↥(normalParamSet pDim) ↦
          ‖X i ω‖ ^ 2 - 2 * @inner ℝ _ _ (X i ω) (θ : EuclideanSpace ℝ (Fin pDim)) +
            ‖(θ : EuclideanSpace ℝ (Fin pDim))‖ ^ 2 :=
      funext fun θ ↦ norm_sub_sq_real (X i ω) (θ : EuclideanSpace ℝ (Fin pDim))
    rw [hexp]
    exact ((integrable_const _).sub (((innerSL ℝ (X i ω)).integrable_comp hid_Q).const_mul 2)).add
      hsq_Q
  have hcongr : (fun θ : ↥(normalParamSet pDim) ↦ avgLogLik normalLik X n ω θ) =
      fun θ : ↥(normalParamSet pDim) ↦
        -(pDim : ℝ) / 2 * Real.log (2 * Real.pi) -
          (2 * (n : ℝ))⁻¹ *
            ∑ i ∈ Finset.range n, ‖X i ω - (θ : EuclideanSpace ℝ (Fin pDim))‖ ^ 2 :=
    funext fun θ ↦ avgLogLik_normalLik X hn ω θ
  refine ⟨hcongr ▸ (integrable_const _).sub (hsum_int.const_mul _), ?_⟩
  rw [hcongr, integral_sub (integrable_const _) (hsum_int.const_mul _), integral_const,
    probReal_univ, smul_eq_mul, one_mul, integral_const_mul]

/-- Quadratic representation of `wbicStat` in the normal model for `n ≠ 0` and
`0 < (n : ℝ) * β n + 1`. -/
theorem wbicStat_normalPrior_quadratic {n : ℕ} (hn : n ≠ 0) (ω : Ω)
    (hβ : 0 < (n : ℝ) * β n + 1) :
    wbicStat (normalPrior μ) normalLik X β n ω =
      (pDim : ℝ) * Real.log (2 * Real.pi) +
        (n : ℝ)⁻¹ *
          ∫ θ : ↥(normalParamSet pDim),
            (∑ i ∈ Finset.range n, ‖X i ω - (θ : EuclideanSpace ℝ (Fin pDim))‖ ^ 2)
            ∂(powerPosterior (normalPrior μ)
              (fun x (θ : ↥(normalParamSet pDim)) ↦ normalLik x θ) X β n ω) := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [wbicStat_def, (integrable_and_integral_avgLogLik_normalPrior μ X β hn ω hβ).2]
  field_simp [hnr]; ring

/-- Quadratic representation of `bpicStat` in the normal model for `n ≠ 0`. -/
theorem bpicStat_normalPrior_quadratic {n : ℕ} (hn : n ≠ 0) (ω : Ω) :
    bpicStat (normalPrior μ) normalLik X n ω =
      (pDim : ℝ) * Real.log (2 * Real.pi) +
        (n : ℝ)⁻¹ *
          (∫ θ : ↥(normalParamSet pDim),
            (∑ i ∈ Finset.range n, ‖X i ω - (θ : EuclideanSpace ℝ (Fin pDim))‖ ^ 2)
            ∂(powerPosterior (normalPrior μ)
              (fun x (θ : ↥(normalParamSet pDim)) ↦ normalLik x θ) X (fun _ ↦ 1) n ω)) +
        2 * ((pDim : ℝ) / (n : ℝ)) := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [bpicStat_def,
    (integrable_and_integral_avgLogLik_normalPrior μ X (fun _ ↦ 1) hn ω (by positivity)).2]
  field_simp [hnr]; ring

/-- Quadratic representation of `dicStat` in the normal model for `n ≠ 0`. -/
theorem dicStat_normalPrior_quadratic {n : ℕ} (hn : n ≠ 0) (ω : Ω) :
    dicStat (normalPrior μ) normalLik X n ω =
      (pDim : ℝ) * Real.log (2 * Real.pi) +
        2 / (n : ℝ) *
          (∫ θ : ↥(normalParamSet pDim),
            (∑ i ∈ Finset.range n, ‖X i ω - (θ : EuclideanSpace ℝ (Fin pDim))‖ ^ 2)
            ∂(powerPosterior (normalPrior μ)
              (fun x (θ : ↥(normalParamSet pDim)) ↦ normalLik x θ) X (fun _ ↦ 1) n ω)) -
        (n : ℝ)⁻¹ *
          ∑ i ∈ Finset.range n,
            ‖X i ω - posteriorMean (powerPosterior (normalPrior μ)
              (fun x (θ : ↥(normalParamSet pDim)) ↦ normalLik x θ) X (fun _ ↦ 1) n ω)‖ ^ 2 := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [dicStat_def,
    (integrable_and_integral_avgLogLik_normalPrior μ X (fun _ ↦ 1) hn ω (by positivity)).2,
    avgLogLik_normalLik X hn ω]
  field_simp [hnr]; ring

/-- Exact `pDim`-dimensional closed-form WBIC for the normal model (`n ≠ 0`,
`0 < (n : ℝ) * β n + 1`). -/
theorem wbicStat_normalPrior_eq {n : ℕ} (hn : n ≠ 0) (ω : Ω) (hβ : 0 < (n : ℝ) * β n + 1) :
    wbicStat (normalPrior μ) normalLik X β n ω =
      (pDim : ℝ) * Real.log (2 * Real.pi) +
        (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, ‖X i ω‖ ^ 2) -
        2 * @inner ℝ _ _ ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω)
          (normalPostMean μ X β n ω) +
        ‖normalPostMean μ X β n ω‖ ^ 2 +
        (pDim : ℝ) * normalPostVar β n := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  set Q := powerPosterior (normalPrior μ) (fun x (θ : ↥(normalParamSet pDim)) ↦ normalLik x θ)
    X β n ω
  set xbar : EuclideanSpace ℝ (Fin pDim) := (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω
  have _ : IsProbabilityMeasure Q := isProbabilityMeasure_powerPosterior_normalPrior μ X β n ω hβ
  obtain ⟨hid_Q, hsq_Q⟩ := integrable_id_and_norm_sq_powerPosterior μ X β n ω hβ
  have hin_Q : Integrable
      (fun θ : ↥(normalParamSet pDim) ↦
        @inner ℝ _ _ xbar (θ : EuclideanSpace ℝ (Fin pDim))) Q :=
    (innerSL ℝ xbar).integrable_comp hid_Q
  have hin_eq : (∫ θ : ↥(normalParamSet pDim),
      @inner ℝ _ _ xbar (θ : EuclideanSpace ℝ (Fin pDim)) ∂Q) =
        @inner ℝ _ _ xbar (normalPostMean μ X β n ω) := by
    have hc := (innerSL ℝ xbar).integral_comp_comm hid_Q
    rwa [← posteriorMean_def, posteriorMean_powerPosterior_normalPrior μ X β n ω hβ] at hc
  have hexpand : ∀ θ : ↥(normalParamSet pDim),
      (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, ‖X i ω - (θ : EuclideanSpace ℝ (Fin pDim))‖ ^ 2) =
        ((n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, ‖X i ω‖ ^ 2) -
          2 * @inner ℝ _ _ xbar (θ : EuclideanSpace ℝ (Fin pDim))) +
          ‖(θ : EuclideanSpace ℝ (Fin pDim))‖ ^ 2 := fun θ ↦ by
    have hxbar : @inner ℝ _ _ xbar (θ : EuclideanSpace ℝ (Fin pDim)) =
        (n : ℝ)⁻¹ *
          @inner ℝ _ _ (∑ i ∈ Finset.range n, X i ω) (θ : EuclideanSpace ℝ (Fin pDim)) := by
      dsimp [xbar]; rw [inner_smul_left]; simp
    rw [sum_norm_sub_sq_expand X n ω θ, hxbar]; field_simp [hnr]
  rw [wbicStat_normalPrior_quadratic μ X β hn ω hβ, ← integral_const_mul]
  have h1_int : Integrable (fun θ : ↥(normalParamSet pDim) ↦
      (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, ‖X i ω‖ ^ 2) -
        2 * @inner ℝ _ _ xbar (θ : EuclideanSpace ℝ (Fin pDim))) Q :=
    (integrable_const _).sub (hin_Q.const_mul 2)
  have hint_eq : (∫ θ : ↥(normalParamSet pDim),
      (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, ‖X i ω - (θ : EuclideanSpace ℝ (Fin pDim))‖ ^ 2) ∂Q) =
      ((n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, ‖X i ω‖ ^ 2) -
        2 * @inner ℝ _ _ xbar (normalPostMean μ X β n ω)) +
        (‖normalPostMean μ X β n ω‖ ^ 2 + (pDim : ℝ) * normalPostVar β n) := by
    rw [integral_congr_ae (Eventually.of_forall hexpand), integral_add h1_int hsq_Q,
      integral_sub (integrable_const _) (hin_Q.const_mul 2), integral_const, probReal_univ,
      smul_eq_mul, one_mul, integral_const_mul, hin_eq,
      integral_norm_sq_powerPosterior_normalPrior μ X β n ω hβ]
  rw [hint_eq]; ring

/-- `Matrix.trace` formulation of the `pDim`-dimensional closed-form WBIC:
`p log(2π) + tr(n⁻¹ ∑ X_i X_iᵀ) - 2 X̄_nᵀ m_n + ‖m_n‖² + tr(Σ_n)`. -/
theorem wbicStat_normalPrior_eq_trace {n : ℕ} (hn : n ≠ 0) (ω : Ω)
    (hβ : 0 < (n : ℝ) * β n + 1) :
    wbicStat (normalPrior μ) normalLik X β n ω =
      (pDim : ℝ) * Real.log (2 * Real.pi) +
        Matrix.trace ((n : ℝ)⁻¹ •
          ∑ i ∈ Finset.range n, Matrix.vecMulVec (X i ω) (X i ω)) -
        2 * @inner ℝ _ _ ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω)
          (normalPostMean μ X β n ω) +
        ‖normalPostMean μ X β n ω‖ ^ 2 +
        Matrix.trace (normalPostVar β n • (1 : Matrix (Fin pDim) (Fin pDim) ℝ)) := by
  have htr_emp : Matrix.trace ((n : ℝ)⁻¹ •
      ∑ i ∈ Finset.range n, Matrix.vecMulVec (X i ω) (X i ω)) =
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ‖X i ω‖ ^ 2 := by
    rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [Matrix.diag_apply, Matrix.vecMulVec_apply, sq]
  have htr_cov : Matrix.trace (normalPostVar β n • (1 : Matrix (Fin pDim) (Fin pDim) ℝ)) =
      (pDim : ℝ) * normalPostVar β n := by
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm]
  rw [wbicStat_normalPrior_eq μ X β hn ω hβ, htr_emp, htr_cov]

end PosteriorIdentities

/-- Univariate (`pDim = 1`) closed-form WBIC:
`WBIC_n = log(2π) + n⁻¹ ∑ X_i² - 2 X̄_n m_n + m_n² + v_n`. -/
theorem wbicStat_normalPrior_dim_one {Ω : Type*}
    (μ : EuclideanSpace ℝ (Fin 1)) (X : ℕ → Ω → EuclideanSpace ℝ (Fin 1))
    (β : ℕ → ℝ) {n : ℕ} (hn : n ≠ 0) (ω : Ω) (hβ : 0 < (n : ℝ) * β n + 1) :
    wbicStat (normalPrior μ) normalLik X β n ω =
      Real.log (2 * Real.pi) +
        (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, (X i ω 0) ^ 2) -
        2 * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω 0) * (normalPostMean μ X β n ω 0) +
        (normalPostMean μ X β n ω 0) ^ 2 +
        normalPostVar β n := by
  have hsq : ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ ^ 2 = (v 0) ^ 2 := fun v ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
  have hin : ∀ u v : EuclideanSpace ℝ (Fin 1), @inner ℝ _ _ u v = u 0 * v 0 := fun u v ↦ by
    simp [PiLp.inner_apply, mul_comm]
  have hsum_eval : ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω) 0 =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω 0 := by simp [PiLp.smul_apply]
  rw [wbicStat_normalPrior_eq μ X β hn ω hβ]
  simp only [Nat.cast_one, one_mul, hsq, hin, hsum_eval]; ring

/-! ### 3. Verification of `AssumesA1`–`AssumesA7` and almost-sure criterion limits -/

/-- Verification of `AssumesA1` for the multivariate normal likelihood `normalLik`. -/
theorem assumesA1_normalLik (pDim : ℕ) : AssumesA1 (normalParamSet pDim) normalLik := by
  rw [assumesA1_iff]
  refine ⟨?_, fun x θ _ ↦ normalLik_pos x θ⟩
  rw [normalParamSet_def]
  refine PaperLib.ProbabilityTheory.IsCaratheodory.isCaratheodoryOn ?_ Set.univ
  rw [PaperLib.ProbabilityTheory.isCaratheodory_iff]
  refine ⟨fun θ ↦ ?_, fun x ↦ ?_⟩
  · have hc : Continuous (fun x : EuclideanSpace ℝ (Fin pDim) ↦ normalLik x θ) := by
      simp_rw [normalLik_eq]
      exact continuous_const.mul (Real.continuous_exp.comp
        ((((continuous_id.sub continuous_const).norm.pow 2).neg).div_const 2))
    exact hc.measurable
  · change Continuous (fun θ : EuclideanSpace ℝ (Fin pDim) ↦ normalLik x θ)
    simp_rw [normalLik_eq]
    exact continuous_const.mul (Real.continuous_exp.comp
      ((((continuous_const.sub continuous_id).norm.pow 2).neg).div_const 2))

section PopulationMoments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {pDim : ℕ}
  {X₀ : Ω → EuclideanSpace ℝ (Fin pDim)}

private lemma integrable_of_integrable_norm_sq (hX₀ : AEMeasurable X₀ P)
    (hsq : Integrable (fun ω ↦ ‖X₀ ω‖ ^ 2) P) : Integrable X₀ P :=
  ((memLp_two_iff_integrable_sq_norm hX₀.aestronglyMeasurable).mpr hsq).integrable one_le_two

/-- Integrability of `ω ↦ log p(X₀(ω) | θ)` whenever `E[‖X₀‖²] < ∞`. -/
theorem integrable_log_normalLik (hX₀ : AEMeasurable X₀ P)
    (hsq : Integrable (fun ω ↦ ‖X₀ ω‖ ^ 2) P) (θ : EuclideanSpace ℝ (Fin pDim)) :
    Integrable (fun ω ↦ Real.log (normalLik (X₀ ω) θ)) P := by
  have hint_X₀ := integrable_of_integrable_norm_sq hX₀ hsq
  have hin : Integrable (fun ω ↦ @inner ℝ _ _ (X₀ ω) θ) P :=
    ((innerSL ℝ θ).integrable_comp hint_X₀).congr
      (Eventually.of_forall fun ω ↦ real_inner_comm (X₀ ω) θ)
  rw [show (fun ω ↦ Real.log (normalLik (X₀ ω) θ)) =
      fun ω ↦ -(pDim : ℝ) / 2 * Real.log (2 * Real.pi) -
        (‖X₀ ω‖ ^ 2 - 2 * @inner ℝ _ _ (X₀ ω) θ + ‖θ‖ ^ 2) / 2 from
    funext fun ω ↦ log_normalLik_expand (X₀ ω) θ]
  exact (integrable_const _).sub
    (((hsq.sub (hin.const_mul 2)).add (integrable_const _)).div_const 2)

/-- Population expected log-likelihood formula under `E[‖X₀‖²] < ∞`. -/
theorem popLogLik_normalLik_eq (hX₀ : AEMeasurable X₀ P)
    (hsq : Integrable (fun ω ↦ ‖X₀ ω‖ ^ 2) P) (θ : EuclideanSpace ℝ (Fin pDim)) :
    popLogLik P normalLik X₀ θ =
      -(pDim : ℝ) / 2 * Real.log (2 * Real.pi) -
        ((∫ ω, ‖X₀ ω‖ ^ 2 ∂P) - 2 * @inner ℝ _ _ (∫ ω, X₀ ω ∂P) θ + ‖θ‖ ^ 2) / 2 := by
  have hint_X₀ := integrable_of_integrable_norm_sq hX₀ hsq
  have hin_sym : (fun ω ↦ @inner ℝ _ _ (X₀ ω) θ) = fun ω ↦ (innerSL ℝ θ) (X₀ ω) :=
    funext fun ω ↦ (real_inner_comm (X₀ ω) θ).symm
  have hin : Integrable (fun ω ↦ @inner ℝ _ _ (X₀ ω) θ) P := by
    rw [hin_sym]; exact (innerSL ℝ θ).integrable_comp hint_X₀
  have hin_int : (∫ ω, @inner ℝ _ _ (X₀ ω) θ ∂P) = @inner ℝ _ _ (∫ ω, X₀ ω ∂P) θ := by
    rw [hin_sym, (innerSL ℝ θ).integral_comp_comm hint_X₀]
    exact real_inner_comm (∫ ω, X₀ ω ∂P) θ
  have h1_int : Integrable (fun ω ↦ ‖X₀ ω‖ ^ 2 - 2 * @inner ℝ _ _ (X₀ ω) θ) P :=
    hsq.sub (hin.const_mul 2)
  have hq_int : Integrable (fun ω ↦ (‖X₀ ω‖ ^ 2 - 2 * @inner ℝ _ _ (X₀ ω) θ) + ‖θ‖ ^ 2) P :=
    h1_int.add (integrable_const _)
  rw [popLogLik_apply, show (fun ω ↦ Real.log (normalLik (X₀ ω) θ)) =
      fun ω ↦ -(pDim : ℝ) / 2 * Real.log (2 * Real.pi) -
        ((‖X₀ ω‖ ^ 2 - 2 * @inner ℝ _ _ (X₀ ω) θ) + ‖θ‖ ^ 2) / 2 from
    funext fun ω ↦ log_normalLik_expand (X₀ ω) θ,
    integral_sub (integrable_const _) (hq_int.div_const 2), integral_const, probReal_univ,
    smul_eq_mul, one_mul, integral_div, integral_add h1_int (integrable_const _),
    integral_sub hsq (hin.const_mul 2), integral_const_mul, integral_const, probReal_univ,
    smul_eq_mul, one_mul, hin_int]

/-- Pythagorean bias-variance decomposition for `popLogLik`:
`E[log p(X₀ | θ)] = E[log p(X₀ | E[X₀])] - ‖θ - E[X₀]‖² / 2`. -/
theorem popLogLik_normalLik_sub_mean_sq (hX₀ : AEMeasurable X₀ P)
    (hsq : Integrable (fun ω ↦ ‖X₀ ω‖ ^ 2) P) (θ : EuclideanSpace ℝ (Fin pDim)) :
    popLogLik P normalLik X₀ θ =
      popLogLik P normalLik X₀ (∫ ω, X₀ ω ∂P) - ‖θ - ∫ ω, X₀ ω ∂P‖ ^ 2 / 2 := by
  rw [popLogLik_normalLik_eq hX₀ hsq θ, popLogLik_normalLik_eq hX₀ hsq (∫ ω, X₀ ω ∂P),
    norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_comm (∫ ω, X₀ ω ∂P) θ]
  ring

/-- Centered bias-variance formula for `popLogLik`:
`E[log p(X₀ | θ)] = -(p/2) log(2π) - (E[‖X₀ - E[X₀]‖²] + ‖θ - E[X₀]‖²) / 2`. -/
theorem popLogLik_normalLik_bias_variance (hX₀ : AEMeasurable X₀ P)
    (hsq : Integrable (fun ω ↦ ‖X₀ ω‖ ^ 2) P) (θ : EuclideanSpace ℝ (Fin pDim)) :
    popLogLik P normalLik X₀ θ =
      -(pDim : ℝ) / 2 * Real.log (2 * Real.pi) -
        ((∫ ω, ‖X₀ ω - ∫ ω', X₀ ω' ∂P‖ ^ 2 ∂P) + ‖θ - ∫ ω, X₀ ω ∂P‖ ^ 2) / 2 := by
  set θ₀ : EuclideanSpace ℝ (Fin pDim) := ∫ ω', X₀ ω' ∂P
  have hvar : popLogLik P normalLik X₀ θ₀ =
      -(pDim : ℝ) / 2 * Real.log (2 * Real.pi) - (∫ ω, ‖X₀ ω - θ₀‖ ^ 2 ∂P) / 2 := by
    have hlog_int := integrable_log_normalLik hX₀ hsq θ₀
    have hsub_int : Integrable (fun ω ↦ ‖X₀ ω - θ₀‖ ^ 2 / 2) P := by
      have hcongr : (fun ω ↦ ‖X₀ ω - θ₀‖ ^ 2 / 2) =
          fun ω ↦ -(pDim : ℝ) / 2 * Real.log (2 * Real.pi) -
            Real.log (normalLik (X₀ ω) θ₀) :=
        funext fun ω ↦ by rw [log_normalLik]; ring
      rw [hcongr]; exact (integrable_const _).sub hlog_int
    rw [popLogLik_apply, show (fun ω ↦ Real.log (normalLik (X₀ ω) θ₀)) =
        fun ω ↦ -(pDim : ℝ) / 2 * Real.log (2 * Real.pi) - ‖X₀ ω - θ₀‖ ^ 2 / 2 from
      funext fun ω ↦ log_normalLik (X₀ ω) θ₀,
      integral_sub (integrable_const _) hsub_int, integral_const, probReal_univ,
      smul_eq_mul, one_mul, integral_div]
  rw [popLogLik_normalLik_sub_mean_sq hX₀ hsq θ]
  dsimp only [θ₀] at hvar ⊢
  linarith

/-- Deviance-scale population limit
`-2 E[log p(X₀ | E[X₀])] = p log(2π) + E[‖X₀‖²] - ‖E[X₀]‖²`. -/
theorem neg_two_mul_popLogLik_normalLik_mean (hX₀ : AEMeasurable X₀ P)
    (hsq : Integrable (fun ω ↦ ‖X₀ ω‖ ^ 2) P) :
    -(2 : ℝ) * popLogLik P normalLik X₀ (∫ ω, X₀ ω ∂P) =
      (pDim : ℝ) * Real.log (2 * Real.pi) + (∫ ω, ‖X₀ ω‖ ^ 2 ∂P) - ‖∫ ω, X₀ ω ∂P‖ ^ 2 := by
  rw [popLogLik_normalLik_eq hX₀ hsq (∫ ω, X₀ ω ∂P), real_inner_self_eq_norm_sq]; ring

/-- Well-specified unit-covariance Gaussian population limit: if `X₀ ~ N(θ₀, I)`, then
`-2 E[log p(X₀ | θ₀)] = p * log(2π) + p`. -/
theorem neg_two_mul_popLogLik_normalLik_unitCov {θ₀ : EuclideanSpace ℝ (Fin pDim)}
    (hX₀ : AEMeasurable X₀ P)
    (hLaw : P.map X₀ =
      ProbabilityTheory.multivariateGaussian θ₀ (1 : Matrix (Fin pDim) (Fin pDim) ℝ)) :
    -(2 : ℝ) * popLogLik P normalLik X₀ θ₀ =
      (pDim : ℝ) * Real.log (2 * Real.pi) + (pDim : ℝ) := by
  have hsq_amb : Integrable (fun x : EuclideanSpace ℝ (Fin pDim) ↦ ‖x‖ ^ 2) (P.map X₀) := by
    rw [hLaw]; exact ProbabilityTheory.IsGaussian.memLp_two_id.integrable_norm_pow two_ne_zero
  have hsq : Integrable (fun ω ↦ ‖X₀ ω‖ ^ 2) P :=
    (integrable_map_measure hsq_amb.aestronglyMeasurable hX₀).mp hsq_amb
  have hmean : ∫ ω, X₀ ω ∂P = θ₀ := by
    have hint := integral_map (f := fun x : EuclideanSpace ℝ (Fin pDim) ↦ x) hX₀
      measurable_id.aestronglyMeasurable
    rw [← hint, hLaw, ProbabilityTheory.integral_id_multivariateGaussian]
  have hsq_val : ∫ ω, ‖X₀ ω‖ ^ 2 ∂P = ‖θ₀‖ ^ 2 + (pDim : ℝ) := by
    rw [← integral_map hX₀ hsq_amb.aestronglyMeasurable, hLaw]
    simpa [one_smul] using integral_norm_sq_multivariateGaussian_smul_one θ₀ zero_le_one
  rw [← hmean, neg_two_mul_popLogLik_normalLik_mean hX₀ hsq, hmean, hsq_val]; ring

/-- Univariate (`pDim = 1`) well-specified Gaussian limit: for `X₀ ~ N(θ₀, 1)`,
`-2 E[log p(X₀ | θ₀)] = log(2π) + 1`. -/
theorem neg_two_mul_popLogLik_normalLik_dim_one_unitVar
    {X₀ : Ω → EuclideanSpace ℝ (Fin 1)} {θ₀ : EuclideanSpace ℝ (Fin 1)}
    (hX₀ : AEMeasurable X₀ P)
    (hLaw : P.map X₀ =
      ProbabilityTheory.multivariateGaussian θ₀ (1 : Matrix (Fin 1) (Fin 1) ℝ)) :
    -(2 : ℝ) * popLogLik P normalLik X₀ θ₀ = Real.log (2 * Real.pi) + 1 := by
  simpa using neg_two_mul_popLogLik_normalLik_unitCov hX₀ hLaw

end PopulationMoments

private lemma convex_comb_norm_sq {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - ‖a • u + b • v‖ ^ 2 = a * b * ‖u - v‖ ^ 2 := by
  have hcomb : ‖a • u + b • v‖ ^ 2 =
      a ^ 2 * ‖u‖ ^ 2 + 2 * a * b * @inner ℝ _ _ u v + b ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
      inner_smul_left, inner_smul_right]
    simp only [conj_trivial]; ring
  rw [hcomb, norm_sub_sq_real]
  linear_combination -(a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2) * hab

/-- Strict concavity of `θ ↦ log p(x | θ)` on `normalParamSet pDim`. -/
theorem strictConcaveOn_log_normalLik {pDim : ℕ} (x : EuclideanSpace ℝ (Fin pDim)) :
    StrictConcaveOn ℝ (normalParamSet pDim) (fun θ ↦ Real.log (normalLik x θ)) := by
  refine ⟨convex_normalParamSet pDim, fun θ₁ _ θ₂ _ hne a b ha hb hab ↦ ?_⟩
  have hxcomb : x - (a • θ₁ + b • θ₂) = a • (x - θ₁) + b • (x - θ₂) := by
    calc x - (a • θ₁ + b • θ₂) = (a + b) • x - (a • θ₁ + b • θ₂) := by rw [hab, one_smul]
      _ = a • (x - θ₁) + b • (x - θ₂) := by rw [add_smul, smul_sub, smul_sub]; abel
  have huv_ne : (x - θ₁) - (x - θ₂) ≠ 0 := by
    rw [sub_sub_sub_cancel_left]; exact sub_ne_zero.mpr hne.symm
  have huv_pos : 0 < a * b * ‖(x - θ₁) - (x - θ₂)‖ ^ 2 := by
    have hn : 0 < ‖(x - θ₁) - (x - θ₂)‖ := norm_pos_iff.mpr huv_ne
    positivity
  have hid := convex_comb_norm_sq (x - θ₁) (x - θ₂) ha.le hb.le hab
  have hconst : a * (-(pDim : ℝ) / 2 * Real.log (2 * Real.pi)) +
      b * (-(pDim : ℝ) / 2 * Real.log (2 * Real.pi)) =
        -(pDim : ℝ) / 2 * Real.log (2 * Real.pi) := by
    linear_combination (-(pDim : ℝ) / 2 * Real.log (2 * Real.pi)) * hab
  simp only [smul_eq_mul, log_normalLik]
  rw [hxcomb]
  linarith

/-- Concavity of `θ ↦ log p(x | θ)` on `normalParamSet pDim`. -/
theorem concaveOn_log_normalLik {pDim : ℕ} (x : EuclideanSpace ℝ (Fin pDim)) :
    ConcaveOn ℝ (normalParamSet pDim) (fun θ ↦ Real.log (normalLik x θ)) :=
  (strictConcaveOn_log_normalLik x).concaveOn

section VerifyAssumptionsAndLimits

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {pDim : ℕ}
  {X : ℕ → Ω → EuclideanSpace ℝ (Fin pDim)}

/-- Verification of `AssumesA2b` (compact-set integrable envelope) for `normalLik` under
`E[‖X₀‖²] < ∞`. -/
theorem assumesA2b_normalLik {X₀ : Ω → EuclideanSpace ℝ (Fin pDim)}
    (hX₀ : AEMeasurable X₀ P) (hsq : Integrable (fun ω ↦ ‖X₀ ω‖ ^ 2) P) :
    AssumesA2b P (normalParamSet pDim) normalLik X₀ := by
  rw [assumesA2b_iff]
  intro K hK _
  obtain ⟨R, _, hR_le⟩ := hK.isBounded.exists_pos_norm_le
  have hnorm_int : Integrable (fun ω ↦ ‖X₀ ω‖) P :=
    (integrable_of_integrable_norm_sq hX₀ hsq).norm
  let c₀ : ℝ := (pDim : ℝ) / 2 * Real.log (2 * Real.pi)
  have hc₀_nn : 0 ≤ c₀ := by
    dsimp [c₀]
    have hlog : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.two_le_pi])
    positivity
  refine ⟨fun x ↦ c₀ + ‖x‖ ^ 2 / 2 + R * ‖x‖ + R ^ 2 / 2,
    (((integrable_const c₀).add (hsq.div_const 2)).add (hnorm_int.const_mul R)).add
      (integrable_const _),
    fun x θ hθK ↦ ?_⟩
  have hsub : ‖x - θ‖ ≤ ‖x‖ + R := (norm_sub_le x θ).trans (by linarith [hR_le θ hθK])
  have hsq_le : ‖x - θ‖ ^ 2 ≤ (‖x‖ + R) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (x - θ), norm_nonneg x]) hsub
  have hneg : Real.log (normalLik x θ) = -(c₀ + ‖x - θ‖ ^ 2 / 2) := by
    rw [log_normalLik]; dsimp [c₀]; ring
  rw [hneg, abs_neg, abs_of_nonneg (by positivity)]
  linarith [show (‖x‖ + R) ^ 2 = ‖x‖ ^ 2 + 2 * R * ‖x‖ + R ^ 2 by ring]

/-- Verification of `AssumesA2a` (pointwise integrability and strong law) for i.i.d. observations
with `E[‖X 0‖²] < ∞`. -/
theorem assumesA2a_normalLik (hX : ∀ i, AEMeasurable (X i) P)
    (hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hsq : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) P) :
    AssumesA2a P (normalParamSet pDim) normalLik X :=
  assumesA2a_of_assumesA1_assumesA2b hX hindep hident (assumesA1_normalLik pDim)
    (assumesA2b_normalLik (hX 0) hsq)

/-- Verification of `AssumesA2` (compact-uniform strong law) for i.i.d. observations with
`E[‖X 0‖²] < ∞`. -/
theorem assumesA2_normalLik (hX : ∀ i, AEMeasurable (X i) P)
    (hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hsq : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) P) :
    AssumesA2 P (normalParamSet pDim) normalLik X :=
  (assumesA2_of_assumesA1_assumesA2b (isLocallyClosed_normalParamSet pDim) hX hindep hident
    (assumesA1_normalLik pDim) (assumesA2b_normalLik (hX 0) hsq)).2

/-- Verification of `AssumesA3` (`θ₀ = E[X₀]` uniquely maximizes `popLogLik` on `ℝ^{pDim}`). -/
theorem assumesA3_normalLik {X₀ : Ω → EuclideanSpace ℝ (Fin pDim)}
    (hX₀ : AEMeasurable X₀ P) (hsq : Integrable (fun ω ↦ ‖X₀ ω‖ ^ 2) P) :
    AssumesA3 P (normalParamSet pDim) normalLik X₀ (∫ ω, X₀ ω ∂P) := by
  rw [assumesA3_iff]
  refine ⟨mem_normalParamSet _, fun θ _ hne ↦ ?_⟩
  rw [popLogLik_normalLik_sub_mean_sq hX₀ hsq θ]
  have hn : 0 < ‖θ - ∫ ω, X₀ ω ∂P‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hp : 0 < ‖θ - ∫ ω, X₀ ω ∂P‖ ^ 2 / 2 := by positivity
  linarith

/-- Verification of `AssumesA4` when `1 ≤ pDim` (`ℝ^{pDim}` contains a parameter distinct from
`θ₀`). -/
theorem assumesA4_normalLik (hpDim : 1 ≤ pDim) (hX : ∀ i, AEMeasurable (X i) P)
    (hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hsq : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) P) :
    AssumesA4 P (normalParamSet pDim) normalLik X (∫ ω, X 0 ω ∂P) := by
  let j₀ : Fin pDim := ⟨0, hpDim⟩
  let θ₀ : EuclideanSpace ℝ (Fin pDim) := ∫ ω, X 0 ω ∂P
  have hnt : ∃ θ₁ ∈ normalParamSet pDim, θ₁ ≠ θ₀ := by
    refine ⟨θ₀ + EuclideanSpace.single j₀ (1 : ℝ), mem_normalParamSet _, fun heq ↦ ?_⟩
    have h0 : (θ₀ + EuclideanSpace.single j₀ (1 : ℝ)) j₀ = θ₀ j₀ := congrArg (fun v ↦ v j₀) heq
    simp [EuclideanSpace.single] at h0
  exact assumesA4_of_concaveOn_log (convex_normalParamSet pDim)
    (Or.inr (isLocallyClosed_normalParamSet pDim)) hnt (assumesA1_normalLik pDim)
    concaveOn_log_normalLik (assumesA2_normalLik hX hindep hident hsq)
    (assumesA3_normalLik (hX 0) hsq)

private lemma slln_comp_ae (hX : ∀ i, AEMeasurable (X i) P)
    (hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {g : EuclideanSpace ℝ (Fin pDim) → ℝ} (hg : Measurable g)
    (hg_int : Integrable (fun ω ↦ g (X 0 ω)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (X i ω)) atTop
      (𝓝 (∫ ω, g (X 0 ω) ∂P)) := by
  filter_upwards [PaperLib.ProbabilityTheory.uniform_strong_law_ae_compact hX hindep hident
    (isCompact_singleton : IsCompact ({()} : Set Unit))
    (PaperLib.ProbabilityTheory.isCaratheodoryOn_of_measurable _ hg)
    ⟨fun x ↦ |g x|, hg_int.norm, fun _ _ _ ↦ le_rfl⟩] with ω hω
  exact hω.tendsto_at (mem_singleton ())

private lemma slln_empMean_ae (hX : ∀ i, AEMeasurable (X i) P)
    (hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hsq : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω) atTop
      (𝓝 (∫ ω, X 0 ω ∂P)) := by
  have hint_X₀ := integrable_of_integrable_norm_sq (hX 0) hsq
  have hcoord : ∀ j : Fin pDim, ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω j) atTop
        (𝓝 ((∫ ω, X 0 ω ∂P) j)) := fun j ↦ by
    have hj_eq : ∫ ω, X 0 ω j ∂P = (∫ ω, X 0 ω ∂P) j :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm hint_X₀
    have hs := slln_comp_ae hX hindep hident
      (g := fun x : EuclideanSpace ℝ (Fin pDim) ↦ x j)
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable
      ((EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp hint_X₀)
    rwa [hj_eq] at hs
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω
  let e := EuclideanSpace.equiv (Fin pDim) ℝ
  have hpi : Tendsto (fun n : ℕ ↦ e ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω)) atTop
      (𝓝 (e (∫ ω', X 0 ω' ∂P))) :=
    tendsto_pi_nhds.mpr fun j ↦ by simpa [e, PiLp.smul_apply] using hω j
  have hback := e.symm.continuous.continuousAt.tendsto.comp hpi
  rw [e.symm_apply_apply] at hback
  exact hback.congr fun _ ↦ e.symm_apply_apply _

private lemma tendsto_normalPostVar_zero {β : ℕ → ℝ}
    (hβ : Tendsto (fun n : ℕ ↦ (n : ℝ) * β n) atTop atTop) :
    Tendsto (normalPostVar β) atTop (𝓝 0) :=
  (tendsto_inv_atTop_zero.comp (Filter.Tendsto.atTop_add hβ tendsto_const_nhds)).congr
    fun n ↦ (normalPostVar_apply β n).symm

private lemma tendsto_normalPostMean_ae (μ : EuclideanSpace ℝ (Fin pDim))
    (hX : ∀ i, AEMeasurable (X i) P) (hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hsq : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) P)
    {β : ℕ → ℝ} (hβ : Tendsto (fun n : ℕ ↦ (n : ℝ) * β n) atTop atTop) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ normalPostMean μ X β n ω) atTop (𝓝 (∫ ω', X 0 ω' ∂P)) := by
  have hv0 := tendsto_normalPostVar_zero hβ
  have hw1 : Tendsto (fun n ↦ 1 - normalPostVar β n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hv0
  have hμ0 : Tendsto (fun n ↦ normalPostVar β n • μ) atTop
      (𝓝 (0 : EuclideanSpace ℝ (Fin pDim))) := by simpa using hv0.smul_const μ
  have hev_pos : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) * β n + 1 :=
    (hβ.eventually_gt_atTop 0).mono fun _ hn ↦ by linarith
  filter_upwards [slln_empMean_ae hX hindep hident hsq] with ω hω_emp
  have hcomb : Tendsto
      (fun n : ℕ ↦ (1 - normalPostVar β n) • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω) +
        normalPostVar β n • μ)
      atTop (𝓝 (∫ ω', X 0 ω' ∂P)) := by simpa using (hw1.smul hω_emp).add hμ0
  refine hcomb.congr' ?_
  filter_upwards [hev_pos, eventually_ne_atTop 0] with n hn_pos hn_ne
  have hsc : 1 - ((n : ℝ) * β n + 1)⁻¹ = ((n : ℝ) * β n + 1)⁻¹ * ((n : ℝ) * β n) := by
    field_simp [hn_pos.ne']; ring
  rw [normalPostMean_eq_empMean μ X β hn_ne ω]
  simp only [smul_add, smul_smul, normalPostVar_apply, hsc, mul_assoc]

private lemma tendsto_wbicStat_closed_form_ae (μ : EuclideanSpace ℝ (Fin pDim))
    (hX : ∀ i, AEMeasurable (X i) P) (hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hsq : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) P)
    {β : ℕ → ℝ} (hβ : Tendsto (fun n : ℕ ↦ (n : ℝ) * β n) atTop atTop) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ wbicStat (normalPrior μ) normalLik X β n ω) atTop
      (𝓝 (-(2 : ℝ) * popLogLik P normalLik (X 0) (∫ ω', X 0 ω' ∂P))) := by
  set θ₀ : EuclideanSpace ℝ (Fin pDim) := ∫ ω', X 0 ω' ∂P
  have hslln_sq := slln_comp_ae hX hindep hident
    (g := fun x : EuclideanSpace ℝ (Fin pDim) ↦ ‖x‖ ^ 2) (continuous_norm.pow 2).measurable hsq
  have hv0 := tendsto_normalPostVar_zero hβ
  have hev_pos : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) * β n + 1 :=
    (hβ.eventually_gt_atTop 0).mono fun _ hn ↦ by linarith
  filter_upwards [hslln_sq, slln_empMean_ae hX hindep hident hsq,
    tendsto_normalPostMean_ae μ hX hindep hident hsq hβ] with ω hω_sq hω_emp hω_m
  have hin := Filter.Tendsto.inner (𝕜 := ℝ) hω_emp hω_m
  have hpv : Tendsto (fun n : ℕ ↦ (pDim : ℝ) * normalPostVar β n) atTop (𝓝 0) := by
    simpa using hv0.const_mul (pDim : ℝ)
  have htot := ((((tendsto_const_nhds (x := (pDim : ℝ) * Real.log (2 * Real.pi))).add hω_sq).sub
    (hin.const_mul 2)).add ((hω_m.norm).pow 2)).add hpv
  have hlim_eq : (pDim : ℝ) * Real.log (2 * Real.pi) + (∫ ω', ‖X 0 ω'‖ ^ 2 ∂P) -
      2 * @inner ℝ _ _ θ₀ θ₀ + ‖θ₀‖ ^ 2 + 0 =
        -(2 : ℝ) * popLogLik P normalLik (X 0) θ₀ := by
    rw [real_inner_self_eq_norm_sq, neg_two_mul_popLogLik_normalLik_mean (hX 0) hsq]
    dsimp [θ₀]; ring
  rw [hlim_eq] at htot
  refine htot.congr' ?_
  filter_upwards [hev_pos, eventually_ne_atTop 0] with n hn_pos hn_ne
  exact (wbicStat_normalPrior_eq μ X β hn_ne ω hn_pos).symm

/-- Verification of `AssumesA6` (`Π_n^{β_n} ⇒ δ_{E[X 0]}` `P`-a.s.w.) whenever `n * β_n → ∞`. -/
theorem assumesA6_normalPrior (μ : EuclideanSpace ℝ (Fin pDim))
    (hX : ∀ i, AEMeasurable (X i) P) (hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hsq : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) P)
    {β : ℕ → ℝ} (hβ : Tendsto (fun n : ℕ ↦ (n : ℝ) * β n) atTop atTop) :
    AssumesA6 P (normalParamSet pDim) (normalPrior μ) normalLik X β
      (Measure.dirac ⟨∫ ω, X 0 ω ∂P, mem_normalParamSet _⟩) := by
  rcases Nat.eq_zero_or_pos pDim with rfl | hpDim
  · rw [assumesA6_iff, asWeaklyConvergent_iff]
    intro f
    have hev_pos : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) * β n + 1 :=
      (hβ.eventually_gt_atTop 0).mono fun _ hn ↦ by linarith
    refine Eventually.of_forall fun ω ↦ ?_
    rw [integral_dirac]
    refine tendsto_const_nhds.congr' (hev_pos.mono fun n hn_pos ↦ ?_)
    dsimp only
    have _ := isProbabilityMeasure_powerPosterior_normalPrior μ X β n ω hn_pos
    have hconst : (fun θ : ↥(normalParamSet 0) ↦ f θ) =
        fun _ ↦ f ⟨∫ ω', X 0 ω' ∂P, mem_normalParamSet _⟩ :=
      funext fun θ ↦ congrArg f (Subtype.ext (by ext j; exact Fin.elim0 j))
    rw [hconst, integral_const, probReal_univ, smul_eq_mul, one_mul]
  · exact prop1_assumesA6_dirac (isLocallyClosed_normalParamSet pDim) (mem_normalParamSet _)
      (fun _ hρ ↦ normalPrior_ball_ne_zero μ _ hρ) (assumesA1_normalLik pDim)
      (assumesA2_normalLik hX hindep hident hsq) (assumesA3_normalLik (hX 0) hsq)
      (assumesA4_normalLik hpDim hX hindep hident hsq) hβ

/-- Verification of `AssumesA7` (`‖θ‖` is `P`-a.s. AUI under the standard posterior `β = 1`). -/
theorem assumesA7_normalPrior (μ : EuclideanSpace ℝ (Fin pDim))
    (hX : ∀ i, AEMeasurable (X i) P) (hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hsq : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) P) :
    AssumesA7 P (normalParamSet pDim) (normalPrior μ) normalLik X := by
  rw [assumesA7_iff]
  have hβ1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 : ℝ)) atTop atTop := by
    simpa using tendsto_natCast_atTop_atTop
  refine asAUI_of_limsup_lintegral_rpow_lt_top one_lt_two
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦
      (continuous_norm.comp continuous_subtype_val).measurable.aestronglyMeasurable) ?_
  have hv0 := tendsto_normalPostVar_zero (β := fun _ ↦ 1) hβ1
  filter_upwards [tendsto_normalPostMean_ae μ hX hindep hident hsq hβ1] with ω hω_m
  have hmom_tend : Tendsto
      (fun n : ℕ ↦ ENNReal.ofReal
        (‖normalPostMean μ X (fun _ ↦ 1) n ω‖ ^ 2 + (pDim : ℝ) * normalPostVar (fun _ ↦ 1) n))
      atTop (𝓝 (ENNReal.ofReal (‖∫ ω', X 0 ω' ∂P‖ ^ 2))) :=
    ENNReal.tendsto_ofReal (by simpa using ((hω_m.norm).pow 2).add (hv0.const_mul (pDim : ℝ)))
  have hl_eq : ∀ n : ℕ,
      (∫⁻ θ : ↥(normalParamSet pDim),
        ENNReal.ofReal (|‖(θ : EuclideanSpace ℝ (Fin pDim))‖| ^ (2 : ℝ))
        ∂(powerPosterior (normalPrior μ) (fun x (θ : ↥(normalParamSet pDim)) ↦ normalLik x θ)
          X (fun _ ↦ 1) n ω)) =
        ENNReal.ofReal (‖normalPostMean μ X (fun _ ↦ 1) n ω‖ ^ 2 +
          (pDim : ℝ) * normalPostVar (fun _ ↦ 1) n) := fun n ↦ by
    have hsq_Q := (integrable_id_and_norm_sq_powerPosterior μ X (fun _ ↦ 1) n ω (by positivity)).2
    have hpt : (fun θ : ↥(normalParamSet pDim) ↦
        ENNReal.ofReal (|‖(θ : EuclideanSpace ℝ (Fin pDim))‖| ^ (2 : ℝ))) =
        fun θ : ↥(normalParamSet pDim) ↦
          ENNReal.ofReal (‖(θ : EuclideanSpace ℝ (Fin pDim))‖ ^ 2) :=
      funext fun θ ↦ by rw [abs_of_nonneg (norm_nonneg _), Real.rpow_two]
    rw [hpt,
      ← ofReal_integral_eq_lintegral_ofReal hsq_Q (Eventually.of_forall fun _ ↦ sq_nonneg _),
      integral_norm_sq_powerPosterior_normalPrior μ X (fun _ ↦ 1) n ω (by positivity)]
  simp_rw [hl_eq]; rw [hmom_tend.limsup_eq]; exact ENNReal.ofReal_lt_top

/-- Verification of `AssumesA5` (`avgLogLik` is `P`-a.s. AUI under `Π_n^{β_n}`) whenever
`n * β_n → ∞`. -/
theorem assumesA5_normalPrior (μ : EuclideanSpace ℝ (Fin pDim))
    (hX : ∀ i, AEMeasurable (X i) P) (hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hsq : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) P)
    {β : ℕ → ℝ} (hβ : Tendsto (fun n : ℕ ↦ (n : ℝ) * β n) atTop atTop) :
    AssumesA5 P (normalParamSet pDim) (normalPrior μ) normalLik X β := by
  have _ : LocallyCompactSpace ↥(normalParamSet pDim) :=
    (isLocallyClosed_normalParamSet pDim).locallyCompactSpace
  rw [assumesA5_iff]
  set θ₀ : EuclideanSpace ℝ (Fin pDim) := ∫ ω, X 0 ω ∂P
  let Q₀ : Measure ↥(normalParamSet pDim) := Measure.dirac ⟨θ₀, mem_normalParamSet θ₀⟩
  have hev_pos : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) * β n + 1 :=
    (hβ.eventually_gt_atTop 0).mono fun _ hn ↦ by linarith
  have hQ : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, IsProbabilityMeasure
      (powerPosterior (normalPrior μ) (fun x (θ : ↥(normalParamSet pDim)) ↦ normalLik x θ)
        X β n ω) :=
    Eventually.of_forall fun ω ↦ hev_pos.mono fun n hn ↦
      isProbabilityMeasure_powerPosterior_normalPrior μ X β n ω hn
  have hA6 := assumesA6_normalPrior μ hX hindep hident hsq hβ
  have hcc_avg := (asContinuousConverges_avgLogLik (assumesA1_normalLik pDim)
    (assumesA2_normalLik hX hindep hident hsq)).2
  have hcc_neg : AsContinuousConverges P
      (fun n ω (θ : ↥(normalParamSet pDim)) ↦ -avgLogLik normalLik X n ω θ)
      (fun θ : ↥(normalParamSet pDim) ↦ -popLogLik P normalLik (X 0) θ) := by
    rw [asContinuousConverges_iff] at hcc_avg ⊢
    filter_upwards [hcc_avg] with ω hω
    rw [continuousConverges_iff] at hω ⊢
    exact fun θ θs hθs ↦ (hω θ θs hθs).neg
  refine asAUI_of_dominated_tendsto hQ ((assumesA6_iff _ _ _ _ _ _ _).mp hA6) hcc_neg
    (Q₀ := Q₀) (integrable_dirac (by simp)) ?_
  filter_upwards [tendsto_wbicStat_closed_form_ae μ hX hindep hident hsq hβ] with ω hω_wbic
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hev_pos, eventually_ne_atTop 0] with n hn_pos hn_ne
    exact (integrable_and_integral_avgLogLik_normalPrior μ X β hn_ne ω hn_pos).1.neg
  · filter_upwards [eventually_ne_atTop 0] with n hn_ne θ
    rw [abs_of_nonpos (avgLogLik_normalLik_nonpos X hn_ne ω θ)]
  · rw [integral_dirac]
    have hhalf := hω_wbic.const_mul (2⁻¹ : ℝ)
    rw [show (2⁻¹ : ℝ) * (-(2 : ℝ) * popLogLik P normalLik (X 0) θ₀) =
      -popLogLik P normalLik (X 0) θ₀ by ring] at hhalf
    exact hhalf.congr fun n ↦ by rw [wbicStat_def, integral_neg]; ring

/-- Almost-sure convergence of the normal posterior mean (`β = 1`) to `E[X 0]`. -/
theorem tendsto_posteriorMean_normalPrior (μ : EuclideanSpace ℝ (Fin pDim))
    (hX : ∀ i, AEMeasurable (X i) P) (hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hsq : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ posteriorMean (powerPosterior (normalPrior μ)
        (fun x (θ : ↥(normalParamSet pDim)) ↦ normalLik x θ) X (fun _ ↦ 1) n ω))
      atTop (𝓝 (∫ ω', X 0 ω' ∂P)) := by
  have hβ1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 : ℝ)) atTop atTop := by
    simpa using tendsto_natCast_atTop_atTop
  have hconv := (tendsto_posteriorMean_of_assumesA6_assumesA7
    (isLocallyClosed_normalParamSet pDim) (assumesA6_normalPrior μ hX hindep hident hsq hβ1)
    (assumesA7_normalPrior μ hX hindep hident hsq)).2.2
  rwa [posteriorMean_def, integral_dirac] at hconv

/-- Almost-sure convergence of `bpicStat` for the normal model under `E[‖X 0‖²] < ∞`. -/
theorem tendsto_bpicStat_normalPrior (μ : EuclideanSpace ℝ (Fin pDim))
    (hX : ∀ i, AEMeasurable (X i) P) (hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hsq : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ bpicStat (normalPrior μ) normalLik X n ω) atTop
      (𝓝 ((pDim : ℝ) * Real.log (2 * Real.pi) + (∫ ω', ‖X 0 ω'‖ ^ 2 ∂P) -
        ‖∫ ω', X 0 ω' ∂P‖ ^ 2)) := by
  have hβ1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 : ℝ)) atTop atTop := by
    simpa using tendsto_natCast_atTop_atTop
  have hconv := prop2_bpic_convergence (isLocallyClosed_normalParamSet pDim)
    (assumesA1_normalLik pDim) (assumesA2_normalLik hX hindep hident hsq)
    (assumesA5_normalPrior μ hX hindep hident hsq hβ1)
    (assumesA6_normalPrior μ hX hindep hident hsq hβ1)
  rw [integral_dirac, neg_two_mul_popLogLik_normalLik_mean (hX 0) hsq] at hconv
  exact hconv

/-- Almost-sure convergence of `wbicStat` for the normal model whenever `n * β_n → ∞`. -/
theorem tendsto_wbicStat_normalPrior (μ : EuclideanSpace ℝ (Fin pDim))
    (hX : ∀ i, AEMeasurable (X i) P) (hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hsq : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) P)
    {β : ℕ → ℝ} (hβ : Tendsto (fun n : ℕ ↦ (n : ℝ) * β n) atTop atTop) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ wbicStat (normalPrior μ) normalLik X β n ω) atTop
      (𝓝 ((pDim : ℝ) * Real.log (2 * Real.pi) + (∫ ω', ‖X 0 ω'‖ ^ 2 ∂P) -
        ‖∫ ω', X 0 ω' ∂P‖ ^ 2)) := by
  have hconv := prop2_wbic_convergence (isLocallyClosed_normalParamSet pDim)
    (assumesA1_normalLik pDim) (assumesA2_normalLik hX hindep hident hsq)
    (assumesA5_normalPrior μ hX hindep hident hsq hβ)
    (assumesA6_normalPrior μ hX hindep hident hsq hβ)
  rw [integral_dirac, neg_two_mul_popLogLik_normalLik_mean (hX 0) hsq] at hconv
  exact hconv

/-- Almost-sure convergence of `dicStat` for the normal model under `E[‖X 0‖²] < ∞`. -/
theorem tendsto_dicStat_normalPrior (μ : EuclideanSpace ℝ (Fin pDim))
    (hX : ∀ i, AEMeasurable (X i) P) (hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hsq : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ dicStat (normalPrior μ) normalLik X n ω) atTop
      (𝓝 ((pDim : ℝ) * Real.log (2 * Real.pi) + (∫ ω', ‖X 0 ω'‖ ^ 2 ∂P) -
        ‖∫ ω', X 0 ω' ∂P‖ ^ 2)) := by
  have hβ1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 : ℝ)) atTop atTop := by
    simpa using tendsto_natCast_atTop_atTop
  have hconv := (prop3_dic_convergence_general (isLocallyClosed_normalParamSet pDim)
    (Or.inl (convex_normalParamSet pDim)) (assumesA1_normalLik pDim)
    (assumesA2_normalLik hX hindep hident hsq)
    (assumesA5_normalPrior μ hX hindep hident hsq hβ1)
    (assumesA6_normalPrior μ hX hindep hident hsq hβ1)
    (assumesA7_normalPrior μ hX hindep hident hsq)).2
  have hmean_dirac : posteriorMean
      (Measure.dirac (⟨∫ ω', X 0 ω' ∂P, mem_normalParamSet _⟩ : ↥(normalParamSet pDim))) =
        ∫ ω', X 0 ω' ∂P := by rw [posteriorMean_def, integral_dirac]
  have hlim_eq : -(4 : ℝ) * popLogLik P normalLik (X 0) (∫ ω', X 0 ω' ∂P) +
      2 * popLogLik P normalLik (X 0) (∫ ω', X 0 ω' ∂P) =
        (pDim : ℝ) * Real.log (2 * Real.pi) + (∫ ω', ‖X 0 ω'‖ ^ 2 ∂P) -
          ‖∫ ω', X 0 ω' ∂P‖ ^ 2 := by
    rw [← neg_two_mul_popLogLik_normalLik_mean (hX 0) hsq]; ring
  rw [integral_dirac, hmean_dirac, hlim_eq] at hconv
  exact hconv

/-- Combined normal-model convergence theorem: `dicStat`, `bpicStat`, and `wbicStat` all converge
almost surely to `p * log(2π) + E[‖X 0‖²] - ‖E[X 0]‖²`. -/
theorem normal_model_criteria_limits (μ : EuclideanSpace ℝ (Fin pDim))
    (hX : ∀ i, AEMeasurable (X i) P) (hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hsq : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) P)
    {β : ℕ → ℝ} (hβ : Tendsto (fun n : ℕ ↦ (n : ℝ) * β n) atTop atTop) :
    let L := (pDim : ℝ) * Real.log (2 * Real.pi) + (∫ ω', ‖X 0 ω'‖ ^ 2 ∂P) -
      ‖∫ ω', X 0 ω' ∂P‖ ^ 2
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ dicStat (normalPrior μ) normalLik X n ω) atTop (𝓝 L)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ bpicStat (normalPrior μ) normalLik X n ω) atTop (𝓝 L)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ wbicStat (normalPrior μ) normalLik X β n ω) atTop (𝓝 L)) :=
  ⟨tendsto_dicStat_normalPrior μ hX hindep hident hsq,
    tendsto_bpicStat_normalPrior μ hX hindep hident hsq,
    tendsto_wbicStat_normalPrior μ hX hindep hident hsq hβ⟩

end VerifyAssumptionsAndLimits

/-! ### 4. Concrete canonical i.i.d. Gaussian product-measure instantiation -/

/-- Canonical product probability measure `N(θ_true, I)^{⊗ ℕ}` for i.i.d. `pDim`-variate unit-
covariance Gaussian observations. -/
noncomputable def normalSampleMeasure {pDim : ℕ} (θ_true : EuclideanSpace ℝ (Fin pDim)) :
    Measure (ℕ → EuclideanSpace ℝ (Fin pDim)) :=
  Measure.infinitePi fun _ : ℕ ↦
    ProbabilityTheory.multivariateGaussian θ_true (1 : Matrix (Fin pDim) (Fin pDim) ℝ)

lemma normalSampleMeasure_def {pDim : ℕ} (θ_true : EuclideanSpace ℝ (Fin pDim)) :
    normalSampleMeasure θ_true =
      Measure.infinitePi fun _ : ℕ ↦
        ProbabilityTheory.multivariateGaussian θ_true (1 : Matrix (Fin pDim) (Fin pDim) ℝ) := by
  rfl

instance isProbabilityMeasure_normalSampleMeasure {pDim : ℕ}
    (θ_true : EuclideanSpace ℝ (Fin pDim)) :
    IsProbabilityMeasure (normalSampleMeasure θ_true) := by
  rw [normalSampleMeasure_def]; infer_instance

/-- Watanabe's canonical WBIC inverse-temperature schedule `β_n = (log n)⁻¹`. -/
noncomputable def watanabeBeta (n : ℕ) : ℝ := (Real.log (n : ℝ))⁻¹

lemma watanabeBeta_def : watanabeBeta = fun (n : ℕ) ↦ (Real.log (n : ℝ))⁻¹ := by rfl

@[simp]
theorem watanabeBeta_apply (n : ℕ) : watanabeBeta n = (Real.log (n : ℝ))⁻¹ := by rfl

/-- Divergence `n * watanabeBeta n = n / log n → ∞` as `n → ∞`. -/
theorem tendsto_mul_watanabeBeta :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * watanabeBeta n) atTop atTop := by
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) / 2) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const two_pos
  refine Filter.tendsto_atTop_mono' atTop ?_ hsqrt
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hnr : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hlog_eq : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
    conv_lhs => rw [← Real.sq_sqrt hn_pos.le]
    rw [Real.log_pow, Nat.cast_ofNat]
  have hlog_le : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hsq_pos]
  rw [watanabeBeta_apply]
  have hmul := mul_le_mul_of_nonneg_left (inv_anti₀ hlog_pos hlog_le) hn_pos.le
  have hlhs : (n : ℝ) * (2 * Real.sqrt (n : ℝ))⁻¹ = Real.sqrt (n : ℝ) / 2 := by
    have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    calc (n : ℝ) * (2 * Real.sqrt (n : ℝ))⁻¹
        = Real.sqrt (n : ℝ) ^ 2 * (2 * Real.sqrt (n : ℝ))⁻¹ := by rw [hsq]
      _ = Real.sqrt (n : ℝ) / 2 := by field_simp [hsq_pos.ne']
  linarith

/-- Concrete non-vacuity instantiation on `normalSampleMeasure θ_true = N(θ_true, I)^{⊗ ℕ}` with
coordinate observations `ω ↦ ω i`, prior `normalPrior μ`, and Watanabe's schedule `watanabeBeta`:
all regularity assumptions `AssumesA1`–`AssumesA7` hold jointly (for `1 ≤ pDim`) and `dicStat`,
`bpicStat`, and `wbicStat` converge almost surely to `p * log(2π) + p`. -/
theorem normal_model_limits_infinitePi_gaussian {pDim : ℕ} (hpDim : 1 ≤ pDim)
    (θ_true μ : EuclideanSpace ℝ (Fin pDim)) :
    let P₀ := normalSampleMeasure θ_true
    let X : ℕ → (ℕ → EuclideanSpace ℝ (Fin pDim)) → EuclideanSpace ℝ (Fin pDim) :=
      fun i ω ↦ ω i
    let L := (pDim : ℝ) * Real.log (2 * Real.pi) + (pDim : ℝ)
    AssumesA1 (normalParamSet pDim) normalLik ∧
      AssumesA2a P₀ (normalParamSet pDim) normalLik X ∧
      AssumesA2b P₀ (normalParamSet pDim) normalLik (X 0) ∧
      AssumesA2 P₀ (normalParamSet pDim) normalLik X ∧
      AssumesA3 P₀ (normalParamSet pDim) normalLik (X 0) θ_true ∧
      AssumesA4 P₀ (normalParamSet pDim) normalLik X θ_true ∧
      AssumesA5 P₀ (normalParamSet pDim) (normalPrior μ) normalLik X watanabeBeta ∧
      AssumesA6 P₀ (normalParamSet pDim) (normalPrior μ) normalLik X watanabeBeta
        (Measure.dirac ⟨θ_true, mem_normalParamSet θ_true⟩) ∧
      AssumesA7 P₀ (normalParamSet pDim) (normalPrior μ) normalLik X ∧
      (∀ᵐ ω ∂P₀, Tendsto (fun n ↦ dicStat (normalPrior μ) normalLik X n ω) atTop (𝓝 L)) ∧
      (∀ᵐ ω ∂P₀, Tendsto (fun n ↦ bpicStat (normalPrior μ) normalLik X n ω) atTop (𝓝 L)) ∧
      (∀ᵐ ω ∂P₀,
        Tendsto (fun n ↦ wbicStat (normalPrior μ) normalLik X watanabeBeta n ω) atTop (𝓝 L)) := by
  set Q_true := ProbabilityTheory.multivariateGaussian θ_true
    (1 : Matrix (Fin pDim) (Fin pDim) ℝ)
  let P₀ := normalSampleMeasure θ_true
  let X : ℕ → (ℕ → EuclideanSpace ℝ (Fin pDim)) → EuclideanSpace ℝ (Fin pDim) := fun i ω ↦ ω i
  have heval : ∀ i : ℕ, MeasurePreserving (X i) P₀ Q_true := fun i ↦ by
    change MeasurePreserving (X i) (normalSampleMeasure θ_true) Q_true
    rw [normalSampleMeasure_def]
    exact measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q_true) i
  have hX : ∀ i : ℕ, AEMeasurable (X i) P₀ := fun i ↦ (measurable_pi_apply i).aemeasurable
  have hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P₀] X j) := fun i j hij ↦ by
    change X i ⟂ᵢ[normalSampleMeasure θ_true] X j
    rw [normalSampleMeasure_def]
    exact (iIndepFun_infinitePi (P := fun _ : ℕ ↦ Q_true) (X := fun _ ↦ id)
      (fun _ ↦ measurable_id)).indepFun hij
  have hident : ∀ i : ℕ, IdentDistrib (X i) (X 0) P₀ P₀ := fun i ↦
    ⟨hX i, hX 0, by rw [(heval i).map_eq, (heval 0).map_eq]⟩
  have hsq : Integrable (fun ω ↦ ‖X 0 ω‖ ^ 2) P₀ :=
    (heval 0).integrable_comp_of_integrable
      ((ProbabilityTheory.IsGaussian.memLp_two_id (μ := Q_true)).integrable_norm_pow two_ne_zero)
  have hmean : ∫ ω, X 0 ω ∂P₀ = θ_true := by
    have hint := integral_map (f := fun x : EuclideanSpace ℝ (Fin pDim) ↦ x) (hX 0)
      measurable_id.aestronglyMeasurable
    rw [← hint, (heval 0).map_eq, ProbabilityTheory.integral_id_multivariateGaussian]
  have hlim_eq : (pDim : ℝ) * Real.log (2 * Real.pi) + (∫ ω, ‖X 0 ω‖ ^ 2 ∂P₀) -
      ‖∫ ω, X 0 ω ∂P₀‖ ^ 2 = (pDim : ℝ) * Real.log (2 * Real.pi) + (pDim : ℝ) := by
    rw [← neg_two_mul_popLogLik_normalLik_mean (hX 0) hsq, hmean,
      neg_two_mul_popLogLik_normalLik_unitCov (hX 0) (heval 0).map_eq]
  have hA3 := assumesA3_normalLik (hX 0) hsq
  have hA4 := assumesA4_normalLik hpDim hX hindep hident hsq
  have hA6 := assumesA6_normalPrior μ hX hindep hident hsq tendsto_mul_watanabeBeta
  rw [hmean] at hA3 hA4 hA6
  obtain ⟨hdic, hbpic, hwbic⟩ :=
    normal_model_criteria_limits μ hX hindep hident hsq tendsto_mul_watanabeBeta
  rw [hlim_eq] at hdic hbpic hwbic
  exact ⟨assumesA1_normalLik pDim, assumesA2a_normalLik hX hindep hident hsq,
    assumesA2b_normalLik (hX 0) hsq, assumesA2_normalLik hX hindep hident hsq,
    hA3, hA4, assumesA5_normalPrior μ hX hindep hident hsq tendsto_mul_watanabeBeta,
    hA6, assumesA7_normalPrior μ hX hindep hident hsq, hdic, hbpic, hwbic⟩

end Papers.arxiv_2502_03846
