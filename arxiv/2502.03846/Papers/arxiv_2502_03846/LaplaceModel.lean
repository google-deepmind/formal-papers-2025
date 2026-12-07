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

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2502_03846.CriteriaLimits
public import Papers.arxiv_2502_03846.Median
public import TauCeti.Probability.Distributions.Laplace.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Cdf

/-!
# Large-Sample Limits for the Laplace Location-Scale Model (`arXiv:2502.03846`)

Formalizes Section 3.3 and Appendix B.3 of `arXiv:2502.03846` (*On the large-sample limits of
some Bayesian model evaluation statistics*) under standard Lean axioms:

- **Canonical Laplace model on `EuclideanSpace ℝ (Fin 2)`**: the compact, locally closed, convex
  parameter box `laplaceParamSet m s = [-m, m] × [s⁻¹, s]` (`0 < m`, `1 < s`), the Laplace PDF
  `laplaceLik` built on `TauCeti.Probability.laplacePDFReal`, normalized Lebesgue-density priors
  `laplaceDensityPrior m s π` (`π` continuous and strictly positive on `laplaceParamSet m s`),
  multiplicative partition/posterior sandwich bounds between `π_min` and `π_max`, and the explicit
  finite-sample representations of `dicStat`, `bpicStat`, and `wbicStat`.
- **Sharp unique-median characterization and `L¹` location minimization**:
  `Papers.arxiv_2502_03846.Median` defines `IsUniqueMedian ν μ₀` (and the continuous-CDF
  specialization `IsStrictMedian ν μ₀`), proving `IsUniqueMedian` is both necessary and
  sufficient for `μ ↦ E|X₀ - μ|` to be strictly minimized at `μ₀`.
- **Verification of `AssumesA1`–`AssumesA7` and almost-sure limits**: full verification of all
  regularity conditions under `IsUniqueMedian` and almost-sure convergence of `dicStat`,
  `bpicStat`, and `wbicStat` to `2 * Real.log (2 * γ₀) + 2`, together with a concrete non-vacuity
  specialization on
  `Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.laplaceMeasure μ_true γ_true)`.

## Main declarations

- `Papers.arxiv_2502_03846.laplaceParamSet`, `Papers.arxiv_2502_03846.laplaceTrueParam`,
  `Papers.arxiv_2502_03846.laplaceLik`
- `Papers.arxiv_2502_03846.laplaceBoxVolume`, `Papers.arxiv_2502_03846.laplaceDensityPrior`,
  `Papers.arxiv_2502_03846.laplaceUniformPrior`,
  `Papers.arxiv_2502_03846.isProbabilityMeasure_laplaceDensityPrior`,
  `Papers.arxiv_2502_03846.laplaceDensityPrior_ball_ne_zero`,
  `Papers.arxiv_2502_03846.laplace_partition_sandwich`,
  `Papers.arxiv_2502_03846.laplace_powerPosterior_sandwich`
- `Papers.arxiv_2502_03846.dicStat_laplaceLik_eq`,
  `Papers.arxiv_2502_03846.bpicStat_laplaceLik_eq`,
  `Papers.arxiv_2502_03846.wbicStat_laplaceLik_eq`
- `Papers.arxiv_2502_03846.assumesA1_laplaceLik`,
  `Papers.arxiv_2502_03846.assumesA2a_laplaceLik`,
  `Papers.arxiv_2502_03846.assumesA2b_laplaceLik`,
  `Papers.arxiv_2502_03846.assumesA2_laplaceLik`,
  `Papers.arxiv_2502_03846.assumesA3_laplaceLik`,
  `Papers.arxiv_2502_03846.assumesA4_laplaceLik`,
  `Papers.arxiv_2502_03846.assumesA5_laplacePrior`,
  `Papers.arxiv_2502_03846.assumesA6_laplacePrior`,
  `Papers.arxiv_2502_03846.assumesA7_laplacePrior`
- `Papers.arxiv_2502_03846.tendsto_integral_avgLogLik_laplace`,
  `Papers.arxiv_2502_03846.tendsto_posteriorMean_laplace`,
  `Papers.arxiv_2502_03846.tendsto_avgLogLik_posteriorMean_laplace`,
  `Papers.arxiv_2502_03846.tendsto_dicStat_laplace`,
  `Papers.arxiv_2502_03846.tendsto_bpicStat_laplace`,
  `Papers.arxiv_2502_03846.tendsto_wbicStat_laplace`,
  `Papers.arxiv_2502_03846.laplace_criteria_limits_of_densityPrior`,
  `Papers.arxiv_2502_03846.isStrictMedian_laplaceMeasure`,
  `Papers.arxiv_2502_03846.isUniqueMedian_laplaceMeasure`,
  `Papers.arxiv_2502_03846.laplace_infinitePi_criteria_limits`

## Source correspondence

- `main.tex` (`arXiv:2502.03846`):
  - Section 3.3 (lines 671–705): `laplaceParamSet`, `laplaceLik`,
    `dicStat_laplaceLik_eq`, `bpicStat_laplaceLik_eq`, `wbicStat_laplaceLik_eq`,
    `tendsto_dicStat_laplace`, `tendsto_bpicStat_laplace`, `tendsto_wbicStat_laplace`.
  - Appendix B.3 (lines 2013–2123): `laplaceDensityPrior`, `laplace_partition_sandwich`,
    `laplace_powerPosterior_sandwich`, `assumesA1_laplaceLik`–`assumesA7_laplacePrior`,
    `laplace_criteria_limits_of_densityPrior`.

## Formalization Notes

- In Appendix B.3 (lines 2068–2070), continuity of the cumulative distribution function of `X`
  alone does not imply uniqueness of the median or unique minimization of `μ ↦ E|X - μ|` (see
  `Papers/arxiv_2502_03846/Errata.lean`). Replacing mere CDF continuity by `IsUniqueMedian`
  (matching `μ₀ = Med(X)` in Section 3.3, line 683, and equivalent to `IsStrictMedian` when the
  CDF is continuous) supplies the exact necessary and sufficient condition for unique minimization
  of `μ ↦ E|X - μ|` and `AssumesA3`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Metric
open scoped Topology ENNReal NNReal BigOperators

namespace Papers.arxiv_2502_03846

/-! ### 1. Laplace parameter box, likelihood, positive-density priors, and explicit criteria -/

/-- Compact rectangular parameter domain `[-m, m] × [s⁻¹, s]` in `EuclideanSpace ℝ (Fin 2)` for
the Laplace location-scale model. -/
def laplaceParamSet (m s : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {θ | θ 0 ∈ Icc (-m) m ∧ θ 1 ∈ Icc s⁻¹ s}

lemma laplaceParamSet_def (m s : ℝ) :
    laplaceParamSet m s =
      {θ : EuclideanSpace ℝ (Fin 2) | θ 0 ∈ Icc (-m) m ∧ θ 1 ∈ Icc s⁻¹ s} := by rfl

@[simp]
lemma mem_laplaceParamSet_iff {m s : ℝ} {θ : EuclideanSpace ℝ (Fin 2)} :
    θ ∈ laplaceParamSet m s ↔ θ 0 ∈ Icc (-m) m ∧ θ 1 ∈ Icc s⁻¹ s := by rfl

/-- Two-dimensional Euclidean parameter vector `(μ₀, γ₀)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def laplaceTrueParam (μ₀ γ₀ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![μ₀, γ₀]

lemma laplaceTrueParam_def (μ₀ γ₀ : ℝ) :
    laplaceTrueParam μ₀ γ₀ = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![μ₀, γ₀] := by rfl

@[simp] lemma laplaceTrueParam_zero (μ₀ γ₀ : ℝ) : laplaceTrueParam μ₀ γ₀ 0 = μ₀ := by rfl
@[simp] lemma laplaceTrueParam_one (μ₀ γ₀ : ℝ) : laplaceTrueParam μ₀ γ₀ 1 = γ₀ := by rfl

lemma laplaceTrueParam_mem_laplaceParamSet_iff {m s μ₀ γ₀ : ℝ} :
    laplaceTrueParam μ₀ γ₀ ∈ laplaceParamSet m s ↔ μ₀ ∈ Icc (-m) m ∧ γ₀ ∈ Icc s⁻¹ s := by
  simp [mem_laplaceParamSet_iff]

private lemma ext_euc2 {x y : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = y 0) (h1 : x 1 = y 1) :
    x = y := by ext i; fin_cases i <;> assumption

private lemma continuous_euc2_coord (i : Fin 2) :
    Continuous (fun θ : EuclideanSpace ℝ (Fin 2) ↦ θ i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

private lemma continuous_uncurry_laplaceTrueParam :
    Continuous (fun p : ℝ × ℝ ↦ laplaceTrueParam p.1 p.2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
    (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd])

/-- `laplaceParamSet m s` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_laplaceParamSet (m s : ℝ) : IsClosed (laplaceParamSet m s) :=
  (isClosed_Icc.preimage (continuous_euc2_coord 0)).inter
    (isClosed_Icc.preimage (continuous_euc2_coord 1))

/-- `laplaceParamSet m s` is compact in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_laplaceParamSet (m s : ℝ) : IsCompact (laplaceParamSet m s) := by
  have himg : laplaceParamSet m s =
      (fun p : ℝ × ℝ ↦ laplaceTrueParam p.1 p.2) '' (Icc (-m) m ×ˢ Icc s⁻¹ s) := by
    ext θ; refine ⟨fun h ↦ ⟨(θ 0, θ 1), h, ext_euc2 rfl rfl⟩, ?_⟩
    rintro ⟨⟨_, _⟩, hp, rfl⟩; exact hp
  rw [himg]
  exact (isCompact_Icc.prod isCompact_Icc).image continuous_uncurry_laplaceTrueParam

/-- `laplaceParamSet m s` is locally closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isLocallyClosed_laplaceParamSet (m s : ℝ) : IsLocallyClosed (laplaceParamSet m s) :=
  (isClosed_laplaceParamSet m s).isLocallyClosed

/-- `laplaceParamSet m s` is convex over `ℝ`. -/
theorem convex_laplaceParamSet (m s : ℝ) : Convex ℝ (laplaceParamSet m s) := fun _ hx _ hy _ _
    ha hb hab ↦ ⟨convex_Icc (-m) m hx.1 hy.1 ha hb hab, convex_Icc s⁻¹ s hx.2 hy.2 ha hb hab⟩

/-- When `0 ≤ m` and `1 ≤ s`, `laplaceParamSet m s` is nonempty. -/
theorem nonempty_laplaceParamSet {m s : ℝ} (hm : 0 ≤ m) (hs : 1 ≤ s) :
    (laplaceParamSet m s).Nonempty :=
  ⟨laplaceTrueParam 0 s, laplaceTrueParam_mem_laplaceParamSet_iff.mpr
    ⟨⟨by linarith, hm⟩, ⟨(inv_le_one_of_one_le₀ hs).trans hs, le_rfl⟩⟩⟩

/-- Every `θ ∈ laplaceParamSet m s` with `1 < s` has strictly positive scale `0 < θ 1`. -/
theorem scale_pos_of_mem_laplaceParamSet {m s : ℝ} (hs : 1 < s)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : θ ∈ laplaceParamSet m s) : 0 < θ 1 :=
  lt_of_lt_of_le (inv_pos.mpr (zero_lt_one.trans hs)) hθ.2.1

/-- For `0 ≤ m` and `1 ≤ s`, every `θ ∈ laplaceParamSet m s` satisfies
`‖θ‖ ≤ √(m ^ 2 + s ^ 2)`. -/
theorem norm_le_of_mem_laplaceParamSet {m s : ℝ} (hm : 0 ≤ m) (hs : 1 ≤ s)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : θ ∈ laplaceParamSet m s) :
    ‖θ‖ ≤ Real.sqrt (m ^ 2 + s ^ 2) := by
  have hs0 : 0 ≤ s := zero_le_one.trans hs
  have h0_sq : (θ 0) ^ 2 ≤ m ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg hm]; exact abs_le.mpr hθ.1)
  have h1_nn : 0 ≤ θ 1 := (inv_nonneg.mpr hs0).trans hθ.2.1
  have h1_sq : (θ 1) ^ 2 ≤ s ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg h1_nn, abs_of_nonneg hs0]; exact hθ.2.2)
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  exact Real.sqrt_le_sqrt (by simpa [Real.norm_eq_abs, sq_abs] using add_le_add h0_sq h1_sq)

/-- Parametric Laplace likelihood density `p(x | θ) = laplacePDFReal (θ 0) (θ 1) x` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def laplaceLik (x : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  TauCeti.Probability.laplacePDFReal (θ 0) (θ 1) x

lemma laplaceLik_def :
    laplaceLik = fun (x : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) ↦
      TauCeti.Probability.laplacePDFReal (θ 0) (θ 1) x := by rfl

@[simp]
lemma laplaceLik_apply (x : ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    laplaceLik x θ = TauCeti.Probability.laplacePDFReal (θ 0) (θ 1) x := by rfl

/-- Explicit log-density `log p(x | θ) = -log (2 * θ 1) - (θ 1)⁻¹ * |x - θ 0|` on
`laplaceParamSet m s` when `1 < s`. -/
theorem log_laplaceLik_of_mem_laplaceParamSet {m s : ℝ} (hs : 1 < s) (x : ℝ)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : θ ∈ laplaceParamSet m s) :
    Real.log (laplaceLik x θ) = -Real.log (2 * θ 1) - (θ 1)⁻¹ * |x - θ 0| := by
  have hγ : 0 < θ 1 := scale_pos_of_mem_laplaceParamSet hs hθ
  rw [laplaceLik_apply, TauCeti.Probability.laplacePDFReal_of_pos hγ,
    Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]
  ring

/-- Assumption **A1** holds for `laplaceLik` on `laplaceParamSet m s` whenever `1 < s`. -/
theorem assumesA1_laplaceLik {m s : ℝ} (hs : 1 < s) :
    AssumesA1 (laplaceParamSet m s) laplaceLik := by
  rw [assumesA1_iff, PaperLib.ProbabilityTheory.isCaratheodoryOn_iff]
  refine ⟨⟨fun θ _ ↦ TauCeti.Probability.measurable_laplacePDFReal (θ 0) (θ 1), fun x θ hθ ↦ ?_⟩,
    fun x θ hθ ↦ TauCeti.Probability.laplacePDFReal_pos
      (scale_pos_of_mem_laplaceParamSet hs hθ) (θ 0) x⟩
  have hγ : 0 < θ 1 := scale_pos_of_mem_laplaceParamSet hs hθ
  have hcont : ContinuousAt
      (fun τ : EuclideanSpace ℝ (Fin 2) ↦ (2 * τ 1)⁻¹ * Real.exp (-|x - τ 0| / τ 1)) θ := by
    refine ContinuousAt.mul ?_ (ContinuousAt.rexp ?_)
    · exact (continuousAt_const.mul (continuous_euc2_coord 1).continuousAt).inv₀
        (mul_pos zero_lt_two hγ).ne'
    · exact (((continuousAt_const.sub (continuous_euc2_coord 0).continuousAt).abs).neg).div
        (continuous_euc2_coord 1).continuousAt hγ.ne'
  refine hcont.continuousWithinAt.congr (fun τ hτ ↦ ?_) ?_
  · rw [laplaceLik_apply,
      TauCeti.Probability.laplacePDFReal_of_pos (scale_pos_of_mem_laplaceParamSet hs hτ)]
  · rw [laplaceLik_apply, TauCeti.Probability.laplacePDFReal_of_pos hγ]

/-- Explicit empirical average log-likelihood formula on `laplaceParamSet m s` (`n ≠ 0`, `1 < s`).
-/
theorem avgLogLik_laplaceLik_of_mem_laplaceParamSet {Ω : Type*} {m s : ℝ} (hs : 1 < s)
    (X : ℕ → Ω → ℝ) {n : ℕ} (hn : n ≠ 0) (ω : Ω)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : θ ∈ laplaceParamSet m s) :
    avgLogLik laplaceLik X n ω θ =
      -(Real.log (2 * θ 1) + (θ 1 * (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, |X i ω - θ 0|) := by
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [avgLogLik_apply]
  have hsum : (∑ i ∈ Finset.range n, Real.log (laplaceLik (X i ω) θ)) =
      -(n : ℝ) * Real.log (2 * θ 1) - (θ 1)⁻¹ * ∑ i ∈ Finset.range n, |X i ω - θ 0| := by
    simp_rw [log_laplaceLik_of_mem_laplaceParamSet hs _ hθ, sub_eq_add_neg]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Finset.sum_neg_distrib, ← Finset.mul_sum]
    ring
  rw [hsum]
  field_simp [hnr, (scale_pos_of_mem_laplaceParamSet hs hθ).ne']
  ring

/-- Explicit population expected log-likelihood formula on `laplaceParamSet m s` (`1 < s`). -/
theorem popLogLik_laplaceLik_of_mem_laplaceParamSet {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X₀ : Ω → ℝ} (hX₀ : Integrable X₀ P)
    {m s : ℝ} (hs : 1 < s) {θ : EuclideanSpace ℝ (Fin 2)} (hθ : θ ∈ laplaceParamSet m s) :
    popLogLik P laplaceLik X₀ θ =
      -Real.log (2 * θ 1) - (θ 1)⁻¹ * ∫ ω, |X₀ ω - θ 0| ∂P := by
  rw [popLogLik_apply]
  simp_rw [log_laplaceLik_of_mem_laplaceParamSet hs _ hθ]
  have hint : Integrable (fun ω ↦ (θ 1)⁻¹ * |X₀ ω - θ 0|) P :=
    ((hX₀.sub (integrable_const (θ 0))).norm).const_mul (θ 1)⁻¹
  rw [integral_sub (integrable_const _) hint, integral_const, probReal_univ, one_smul,
    integral_const_mul]

/-- Lebesgue reference measure restricted to `↥(laplaceParamSet m s)`. -/
noncomputable def laplaceBoxVolume (m s : ℝ) : Measure ↥(laplaceParamSet m s) :=
  (Measure.comap Subtype.val volume).restrict univ

lemma laplaceBoxVolume_def (m s : ℝ) :
    laplaceBoxVolume m s = (Measure.comap Subtype.val volume).restrict univ := by rfl

private lemma laplaceBoxVolume_apply (m s : ℝ) (A : Set ↥(laplaceParamSet m s)) :
    laplaceBoxVolume m s A =
      volume (((↑) : ↥(laplaceParamSet m s) → EuclideanSpace ℝ (Fin 2)) '' A) := by
  rw [laplaceBoxVolume_def, Measure.restrict_univ]
  exact (MeasurableEmbedding.subtype_coe (isClosed_laplaceParamSet m s).measurableSet).comap_apply
    volume A

/-- `laplaceBoxVolume m s` is a finite measure on `↥(laplaceParamSet m s)`. -/
instance isFiniteMeasure_laplaceBoxVolume (m s : ℝ) :
    IsFiniteMeasure (laplaceBoxVolume m s) := by
  refine ⟨?_⟩
  rw [laplaceBoxVolume_apply, Subtype.coe_image_univ]
  exact (isCompact_laplaceParamSet m s).measure_lt_top

/-- When `0 < m` and `1 < s`, every open ball in `↥(laplaceParamSet m s)` has nonzero
`laplaceBoxVolume` mass. -/
theorem laplaceBoxVolume_ball_ne_zero {m s : ℝ} (hm : 0 < m) (hs : 1 < s)
    {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : θ₀ ∈ laplaceParamSet m s) {ρ : ℝ} (hρ : 0 < ρ) :
    laplaceBoxVolume m s (ball ⟨θ₀, hθ₀⟩ ρ) ≠ 0 := by
  set c₀ : EuclideanSpace ℝ (Fin 2) := laplaceTrueParam 0 ((s⁻¹ + s) / 2)
  have hsinv_lt : s⁻¹ < s := (inv_lt_one_of_one_lt₀ hs).trans hs
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {θ | θ 0 ∈ Ioo (-m) m ∧ θ 1 ∈ Ioo s⁻¹ s}
  have hU_open : IsOpen U := (isOpen_Ioo.preimage (continuous_euc2_coord 0)).inter
    (isOpen_Ioo.preimage (continuous_euc2_coord 1))
  have hc₀_U : c₀ ∈ U := ⟨⟨by simp [c₀, hm], by simp [c₀, hm]⟩,
    ⟨by simp [c₀]; linarith, by simp [c₀]; linarith⟩⟩
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.isOpen_iff.mp hU_open c₀ hc₀_U
  set t : ℝ := min 1 (ρ / (2 * (dist θ₀ c₀ + r₀ + 1)))
  have hden_pos : 0 < 2 * (dist θ₀ c₀ + r₀ + 1) := by positivity
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hρ hden_pos)
  have ht_bound : t * (dist θ₀ c₀ + r₀) < ρ := by
    have hmul : t * (2 * (dist θ₀ c₀ + r₀ + 1)) ≤ ρ :=
      (le_div_iff₀ hden_pos).mp (min_le_right _ _)
    exact (mul_lt_mul_of_pos_left (by linarith [dist_nonneg (x := θ₀) (y := c₀)]) ht_pos).trans_le
      hmul
  set z₀ : EuclideanSpace ℝ (Fin 2) := (1 - t) • θ₀ + t • c₀
  have hsub : ball z₀ (t * r₀) ⊆
      ((↑) : ↥(laplaceParamSet m s) → EuclideanSpace ℝ (Fin 2)) '' ball ⟨θ₀, hθ₀⟩ ρ := by
    intro z hz
    have hz' : ‖z - z₀‖ < t * r₀ := by simpa [mem_ball, dist_eq_norm] using hz
    let w : EuclideanSpace ℝ (Fin 2) := c₀ + t⁻¹ • (z - z₀)
    have hw_U : w ∈ U := hr₀_ball <| by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr ht_pos)]
      exact (inv_mul_lt_iff₀ ht_pos).mpr hz'
    have hw_T : w ∈ laplaceParamSet m s :=
      ⟨Ioo_subset_Icc_self hw_U.1, Ioo_subset_Icc_self hw_U.2⟩
    have hz_eq : (1 - t) • θ₀ + t • w = z := by
      simp only [w, z₀, smul_add, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]; abel
    have hz_T : z ∈ laplaceParamSet m s := hz_eq ▸
      convex_laplaceParamSet m s hθ₀ hw_T (sub_nonneg.mpr (min_le_left _ _)) ht_pos.le (by ring)
    have hz₀_dist : dist z₀ θ₀ = t * dist θ₀ c₀ := by
      rw [dist_eq_norm, show z₀ - θ₀ = t • (c₀ - θ₀) by simp only [z₀]; module,
        norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, ← dist_eq_norm, dist_comm]
    refine ⟨⟨z, hz_T⟩, ?_, rfl⟩
    rw [mem_ball, Subtype.dist_eq]
    linarith [dist_triangle z z₀ θ₀, mem_ball.mp hz, hz₀_dist,
      show t * r₀ + t * dist θ₀ c₀ = t * (dist θ₀ c₀ + r₀) by ring]
  rw [laplaceBoxVolume_apply]
  exact fun hzero ↦ isOpen_ball.measure_ne_zero volume
    (nonempty_ball.mpr (mul_pos ht_pos hr₀_pos)) (measure_mono_null hsub hzero)

/-- When `0 < m` and `1 < s`, `laplaceBoxVolume m s` is nonzero. -/
theorem neZero_laplaceBoxVolume {m s : ℝ} (hm : 0 < m) (hs : 1 < s) :
    NeZero (laplaceBoxVolume m s) := by
  obtain ⟨θ₀, hθ₀⟩ := nonempty_laplaceParamSet hm.le hs.le
  exact ⟨fun h0 ↦ laplaceBoxVolume_ball_ne_zero hm hs hθ₀ zero_lt_one (by simp [h0])⟩

/-- Normalized probability prior on `↥(laplaceParamSet m s)` with Lebesgue density `π`. -/
noncomputable def laplaceDensityPrior (m s : ℝ) (π : EuclideanSpace ℝ (Fin 2) → ℝ) :
    Measure ↥(laplaceParamSet m s) :=
  ProbabilityTheory.gibbsPosterior
    ((Measure.comap Subtype.val volume).restrict univ)
    (fun θ : ↥(laplaceParamSet m s) ↦ -Real.log (π θ))

lemma laplaceDensityPrior_def (m s : ℝ) (π : EuclideanSpace ℝ (Fin 2) → ℝ) :
    laplaceDensityPrior m s π =
      ProbabilityTheory.gibbsPosterior
        ((Measure.comap Subtype.val volume).restrict univ)
        (fun θ : ↥(laplaceParamSet m s) ↦ -Real.log (π θ)) := by rfl

/-- Uniform Lebesgue prior on `↥(laplaceParamSet m s)`. -/
noncomputable def laplaceUniformPrior (m s : ℝ) : Measure ↥(laplaceParamSet m s) :=
  laplaceDensityPrior m s (fun _ ↦ 1)

lemma laplaceUniformPrior_def (m s : ℝ) :
    laplaceUniformPrior m s = laplaceDensityPrior m s (fun _ ↦ 1) := by rfl

/-- Continuous strictly positive densities `π` on `laplaceParamSet m s` admit positive sandwich
bounds `0 < π_min ≤ π θ ≤ π_max`. -/
theorem exists_pos_bounds_of_continuousOn_laplaceParamSet {m s : ℝ} (hm : 0 ≤ m) (hs : 1 ≤ s)
    {π : EuclideanSpace ℝ (Fin 2) → ℝ} (hπ_cont : ContinuousOn π (laplaceParamSet m s))
    (hπ_pos : ∀ θ ∈ laplaceParamSet m s, 0 < π θ) :
    ∃ π_min π_max : ℝ, 0 < π_min ∧ π_min ≤ π_max ∧
      ∀ θ ∈ laplaceParamSet m s, π_min ≤ π θ ∧ π θ ≤ π_max := by
  have hcomp := isCompact_laplaceParamSet m s
  have hne := nonempty_laplaceParamSet hm hs
  obtain ⟨θ_min, hθ_min_mem, hmin⟩ := hcomp.exists_isMinOn hne hπ_cont
  obtain ⟨θ_max, hθ_max_mem, hmax⟩ := hcomp.exists_isMaxOn hne hπ_cont
  exact ⟨π θ_min, π θ_max, hπ_pos θ_min hθ_min_mem, hmin hθ_max_mem,
    fun θ hθ ↦ ⟨hmin hθ, hmax hθ⟩⟩

private lemma integrable_of_continuous_on_box {F : Type*} [NormedAddCommGroup F] {m s : ℝ}
    {μ : Measure ↥(laplaceParamSet m s)} [IsFiniteMeasure μ]
    {g : ↥(laplaceParamSet m s) → F} (hg : Continuous g) : Integrable g μ := by
  have _ : CompactSpace ↥(laplaceParamSet m s) :=
    isCompact_iff_compactSpace.mp (isCompact_laplaceParamSet m s)
  exact hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integrable_prior_exp_neg_neg_log {m s : ℝ}
    {π : EuclideanSpace ℝ (Fin 2) → ℝ} (hπ_cont : ContinuousOn π (laplaceParamSet m s))
    (hπ_pos : ∀ θ ∈ laplaceParamSet m s, 0 < π θ) :
    Integrable (fun θ : ↥(laplaceParamSet m s) ↦ Real.exp (- -Real.log (π θ)))
      (laplaceBoxVolume m s) := by
  have heq : (fun θ : ↥(laplaceParamSet m s) ↦ Real.exp (- -Real.log (π θ))) =
      fun θ : ↥(laplaceParamSet m s) ↦ π θ :=
    funext fun θ ↦ by rw [neg_neg, Real.exp_log (hπ_pos θ θ.2)]
  rw [heq]
  exact integrable_of_continuous_on_box (continuousOn_iff_continuous_domRestrict.mp hπ_cont)

/-- When `0 < m`, `1 < s`, and `π` is continuous and strictly positive on `laplaceParamSet m s`,
`laplaceDensityPrior m s π` is a probability measure. -/
theorem isProbabilityMeasure_laplaceDensityPrior {m s : ℝ} (hm : 0 < m) (hs : 1 < s)
    {π : EuclideanSpace ℝ (Fin 2) → ℝ} (hπ_cont : ContinuousOn π (laplaceParamSet m s))
    (hπ_pos : ∀ θ ∈ laplaceParamSet m s, 0 < π θ) :
    IsProbabilityMeasure (laplaceDensityPrior m s π) := by
  have _ : NeZero (laplaceBoxVolume m s) := neZero_laplaceBoxVolume hm hs
  rw [laplaceDensityPrior_def, ← laplaceBoxVolume_def]
  exact ProbabilityTheory.isProbabilityMeasure_gibbsPosterior
    (integrable_prior_exp_neg_neg_log hπ_cont hπ_pos)

/-- When `0 < m` and `1 < s`, `laplaceUniformPrior m s` is a probability measure. -/
theorem isProbabilityMeasure_laplaceUniformPrior {m s : ℝ} (hm : 0 < m) (hs : 1 < s) :
    IsProbabilityMeasure (laplaceUniformPrior m s) :=
  isProbabilityMeasure_laplaceDensityPrior hm hs continuousOn_const fun _ _ ↦ zero_lt_one

/-- `laplaceDensityPrior m s π` assigns nonzero mass to every open ball around `θ₀`. -/
theorem laplaceDensityPrior_ball_ne_zero {m s : ℝ} (hm : 0 < m) (hs : 1 < s)
    {π : EuclideanSpace ℝ (Fin 2) → ℝ} (hπ_cont : ContinuousOn π (laplaceParamSet m s))
    (hπ_pos : ∀ θ ∈ laplaceParamSet m s, 0 < π θ)
    {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : θ₀ ∈ laplaceParamSet m s) {ρ : ℝ} (hρ : 0 < ρ) :
    laplaceDensityPrior m s π (ball ⟨θ₀, hθ₀⟩ ρ) ≠ 0 := by
  have _ : NeZero (laplaceBoxVolume m s) := neZero_laplaceBoxVolume hm hs
  obtain ⟨π_min, _, hπ_min_pos, _, hπ_bounds⟩ :=
    exists_pos_bounds_of_continuousOn_laplaceParamSet hm.le hs.le hπ_cont hπ_pos
  have hZ_pos : 0 < ProbabilityTheory.gibbsPartition (laplaceBoxVolume m s)
      (fun θ : ↥(laplaceParamSet m s) ↦ -Real.log (π θ)) :=
    ProbabilityTheory.gibbsPartition_pos (integrable_prior_exp_neg_neg_log hπ_cont hπ_pos)
  let c : ℝ≥0∞ := ENNReal.ofReal
    ((ProbabilityTheory.gibbsPartition (laplaceBoxVolume m s)
      (fun θ : ↥(laplaceParamSet m s) ↦ -Real.log (π θ)))⁻¹ * π_min)
  have hc_ne : c ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos (inv_pos.mpr hZ_pos) hπ_min_pos)).ne'
  rw [laplaceDensityPrior_def, ← laplaceBoxVolume_def,
    ProbabilityTheory.gibbsPosterior_apply _ _ isOpen_ball.measurableSet]
  have hlb : c * laplaceBoxVolume m s (ball ⟨θ₀, hθ₀⟩ ρ) ≤
      ∫⁻ θ in ball ⟨θ₀, hθ₀⟩ ρ, ENNReal.ofReal
        (ProbabilityTheory.gibbsDensity (laplaceBoxVolume m s)
          (fun τ : ↥(laplaceParamSet m s) ↦ -Real.log (π τ)) θ) ∂(laplaceBoxVolume m s) := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono' isOpen_ball.measurableSet fun θ _ ↦ ?_
    rw [ProbabilityTheory.gibbsDensity_apply, neg_neg, Real.exp_log (hπ_pos θ θ.2)]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (hπ_bounds θ θ.2).1 (inv_nonneg.mpr hZ_pos.le))
  intro hzero
  rw [hzero, nonpos_iff_eq_zero, mul_eq_zero] at hlb
  exact hlb.elim hc_ne (laplaceBoxVolume_ball_ne_zero hm hs hθ₀ hρ)

/-- `laplaceUniformPrior m s` assigns nonzero mass to every open ball around `θ₀`. -/
theorem laplaceUniformPrior_ball_ne_zero {m s : ℝ} (hm : 0 < m) (hs : 1 < s)
    {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : θ₀ ∈ laplaceParamSet m s) {ρ : ℝ} (hρ : 0 < ρ) :
    laplaceUniformPrior m s (ball ⟨θ₀, hθ₀⟩ ρ) ≠ 0 :=
  laplaceDensityPrior_ball_ne_zero hm hs continuousOn_const (fun _ _ ↦ zero_lt_one) hθ₀ hρ

/-- Normalization of `π` cancels in `powerPosterior`: `laplaceDensityPrior m s π` yields the same
power posterior as `(laplaceBoxVolume m s).withDensity (fun θ ↦ ENNReal.ofReal (π θ))`. -/
theorem powerPosterior_laplaceDensityPrior_eq_withDensity {Ω : Type*} {m s : ℝ}
    (hm : 0 < m) (hs : 1 < s)
    {π : EuclideanSpace ℝ (Fin 2) → ℝ} (hπ_cont : ContinuousOn π (laplaceParamSet m s))
    (hπ_pos : ∀ θ ∈ laplaceParamSet m s, 0 < π θ)
    (X : ℕ → Ω → ℝ) (β : ℕ → ℝ) (n : ℕ) (ω : Ω) :
    powerPosterior (laplaceDensityPrior m s π)
        (fun x (θ : ↥(laplaceParamSet m s)) ↦ laplaceLik x θ) X β n ω =
      powerPosterior ((laplaceBoxVolume m s).withDensity (fun θ ↦ ENNReal.ofReal (π θ)))
        (fun x (θ : ↥(laplaceParamSet m s)) ↦ laplaceLik x θ) X β n ω := by
  have _ : NeZero (laplaceBoxVolume m s) := neZero_laplaceBoxVolume hm hs
  let μ₀ := laplaceBoxVolume m s
  let Φ : ↥(laplaceParamSet m s) → ℝ :=
    fun θ ↦ -(β n * ∑ i ∈ Finset.range n, Real.log (laplaceLik (X i ω) θ))
  have hπ_meas : Measurable (fun θ : ↥(laplaceParamSet m s) ↦ π θ) :=
    (continuousOn_iff_continuous_domRestrict.mp hπ_cont).measurable
  have hZ₀_pos : 0 < ProbabilityTheory.gibbsPartition μ₀
      (fun θ : ↥(laplaceParamSet m s) ↦ -Real.log (π θ)) :=
    ProbabilityTheory.gibbsPartition_pos (integrable_prior_exp_neg_neg_log hπ_cont hπ_pos)
  let c : ℝ := (ProbabilityTheory.gibbsPartition μ₀
    (fun θ : ↥(laplaceParamSet m s) ↦ -Real.log (π θ)))⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hZ₀_pos
  have hprior_eq : laplaceDensityPrior m s π =
      μ₀.withDensity (fun θ ↦ ENNReal.ofReal (c * π θ)) := by
    rw [laplaceDensityPrior_def, ← laplaceBoxVolume_def,
      ProbabilityTheory.gibbsPosterior_def, ProbabilityTheory.weightedGibbsPosterior_def]
    refine withDensity_congr_ae (ae_of_all _ fun θ ↦ ?_)
    dsimp only
    rw [ProbabilityTheory.weightedGibbsDensity_apply,
      ProbabilityTheory.weightedGibbsLikelihood_apply, one_mul,
      ← ProbabilityTheory.gibbsPartition_def, neg_neg, Real.exp_log (hπ_pos θ θ.2)]
  rw [powerPosterior_def, powerPosterior_def, hprior_eq,
    gibbsPosterior_withDensity_eq_weightedGibbsPosterior (m := μ₀) (π := fun θ ↦ c * π θ)
      (measurable_const.mul hπ_meas) (fun θ ↦ mul_nonneg hc_pos.le (hπ_pos θ θ.2).le),
    gibbsPosterior_withDensity_eq_weightedGibbsPosterior (m := μ₀) (π := fun θ ↦ π θ)
      hπ_meas (fun θ ↦ (hπ_pos θ θ.2).le)]
  have hZc : ProbabilityTheory.weightedGibbsPartition μ₀ (fun θ ↦ c * π θ) Φ =
      c * ProbabilityTheory.weightedGibbsPartition μ₀ (fun θ ↦ π θ) Φ := by
    rw [ProbabilityTheory.weightedGibbsPartition_def,
      ProbabilityTheory.weightedGibbsPartition_def, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun θ ↦ by
      simp only [ProbabilityTheory.weightedGibbsLikelihood_apply]; ring)
  refine Measure.ext fun A hA ↦ ?_
  rw [ProbabilityTheory.weightedGibbsPosterior_apply _ _ _ hA,
    ProbabilityTheory.weightedGibbsPosterior_apply _ _ _ hA]
  refine setLIntegral_congr_fun hA fun θ _ ↦ ?_
  congr 1
  rw [ProbabilityTheory.weightedGibbsDensity_apply, ProbabilityTheory.weightedGibbsDensity_apply,
    ProbabilityTheory.weightedGibbsLikelihood_apply,
    ProbabilityTheory.weightedGibbsLikelihood_apply]
  change (ProbabilityTheory.weightedGibbsPartition μ₀ (fun θ ↦ c * π θ) Φ)⁻¹ *
      (c * π θ * Real.exp (-Φ θ)) =
    (ProbabilityTheory.weightedGibbsPartition μ₀ (fun θ ↦ π θ) Φ)⁻¹ * (π θ * Real.exp (-Φ θ))
  rw [hZc, mul_inv]
  field_simp [hc_pos.ne']

/-- Partition function sandwich bound for the Laplace power posterior between `π_min` and `π_max`.
-/
theorem laplace_partition_sandwich {Ω : Type*} {m s : ℝ} (hs : 1 < s)
    {π : EuclideanSpace ℝ (Fin 2) → ℝ} (hπ_cont : ContinuousOn π (laplaceParamSet m s))
    {π_min π_max : ℝ} (hπ_min_nn : 0 ≤ π_min)
    (hπ_bounds : ∀ θ ∈ laplaceParamSet m s, π_min ≤ π θ ∧ π θ ≤ π_max)
    (X : ℕ → Ω → ℝ) (β : ℕ → ℝ) (n : ℕ) (ω : Ω) :
    let E : ↥(laplaceParamSet m s) → ℝ :=
      fun θ ↦ Real.exp ((n : ℝ) * β n * avgLogLik laplaceLik X n ω θ)
    let Z : ℝ := ProbabilityTheory.gibbsPartition
      ((laplaceBoxVolume m s).withDensity (fun θ ↦ ENNReal.ofReal (π θ)))
      (fun θ : ↥(laplaceParamSet m s) ↦ -((n : ℝ) * β n) * avgLogLik laplaceLik X n ω θ)
    Z = (∫ θ : ↥(laplaceParamSet m s), E θ * π θ ∂(laplaceBoxVolume m s)) ∧
      π_min * (∫ θ : ↥(laplaceParamSet m s), E θ ∂(laplaceBoxVolume m s)) ≤ Z ∧
      Z ≤ π_max * (∫ θ : ↥(laplaceParamSet m s), E θ ∂(laplaceBoxVolume m s)) := by
  let μ₀ := laplaceBoxVolume m s
  let E : ↥(laplaceParamSet m s) → ℝ :=
    fun θ ↦ Real.exp ((n : ℝ) * β n * avgLogLik laplaceLik X n ω θ)
  have hπ_sub_cont : Continuous (fun θ : ↥(laplaceParamSet m s) ↦ π θ) :=
    continuousOn_iff_continuous_domRestrict.mp hπ_cont
  have hE_cont : Continuous E := Real.continuous_exp.comp
    (continuous_const.mul (continuous_avgLogLik_subtype_of_assumesA1 (assumesA1_laplaceLik hs)
      X n ω))
  have hE_int : Integrable E μ₀ := integrable_of_continuous_on_box hE_cont
  have hEπ_int : Integrable (fun θ ↦ E θ * π θ) μ₀ :=
    integrable_of_continuous_on_box (hE_cont.mul hπ_sub_cont)
  have hZ_eq : ProbabilityTheory.gibbsPartition
      (μ₀.withDensity (fun θ ↦ ENNReal.ofReal (π θ)))
      (fun θ : ↥(laplaceParamSet m s) ↦ -((n : ℝ) * β n) * avgLogLik laplaceLik X n ω θ) =
      ∫ θ : ↥(laplaceParamSet m s), E θ * π θ ∂μ₀ := by
    rw [ProbabilityTheory.gibbsPartition_eq_integral,
      integral_withDensity_eq_integral_toReal_smul₀
        hπ_sub_cont.measurable.ennreal_ofReal.aemeasurable
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
    dsimp only [E]
    rw [ENNReal.toReal_ofReal (hπ_min_nn.trans (hπ_bounds θ θ.2).1), smul_eq_mul, neg_mul,
      neg_neg, mul_comm]
  refine ⟨hZ_eq, ?_, ?_⟩
  · rw [hZ_eq, ← integral_const_mul]
    exact integral_mono (hE_int.const_mul π_min) hEπ_int fun θ ↦ by
      change π_min * E θ ≤ E θ * π θ
      rw [mul_comm π_min (E θ)]
      exact mul_le_mul_of_nonneg_left (hπ_bounds θ θ.2).1 (Real.exp_pos _).le
  · rw [hZ_eq, ← integral_const_mul]
    exact integral_mono hEπ_int (hE_int.const_mul π_max) fun θ ↦ by
      change E θ * π θ ≤ π_max * E θ
      rw [mul_comm π_max (E θ)]
      exact mul_le_mul_of_nonneg_left (hπ_bounds θ θ.2).2 (Real.exp_pos _).le

/-- Power-posterior sandwich bound for the Laplace model between `(π_min / π_max)` and
`(π_max / π_min)` times the unweighted Lebesgue likelihood ratio on `A`. -/
theorem laplace_powerPosterior_sandwich {Ω : Type*} {m s : ℝ} (hm : 0 < m) (hs : 1 < s)
    {π : EuclideanSpace ℝ (Fin 2) → ℝ} (hπ_cont : ContinuousOn π (laplaceParamSet m s))
    {π_min π_max : ℝ} (hπ_min_pos : 0 < π_min)
    (hπ_bounds : ∀ θ ∈ laplaceParamSet m s, π_min ≤ π θ ∧ π θ ≤ π_max)
    (X : ℕ → Ω → ℝ) (β : ℕ → ℝ) (n : ℕ) (ω : Ω)
    {A : Set ↥(laplaceParamSet m s)} (hA : MeasurableSet A) :
    let E : ↥(laplaceParamSet m s) → ℝ :=
      fun θ ↦ Real.exp ((n : ℝ) * β n * avgLogLik laplaceLik X n ω θ)
    (π_min / π_max) *
        ((∫ θ in A, E θ ∂(laplaceBoxVolume m s)) /
          ∫ θ : ↥(laplaceParamSet m s), E θ ∂(laplaceBoxVolume m s)) ≤
      (powerPosterior (laplaceDensityPrior m s π)
        (fun x (θ : ↥(laplaceParamSet m s)) ↦ laplaceLik x θ) X β n ω).real A ∧
    (powerPosterior (laplaceDensityPrior m s π)
        (fun x (θ : ↥(laplaceParamSet m s)) ↦ laplaceLik x θ) X β n ω).real A ≤
      (π_max / π_min) *
        ((∫ θ in A, E θ ∂(laplaceBoxVolume m s)) /
          ∫ θ : ↥(laplaceParamSet m s), E θ ∂(laplaceBoxVolume m s)) := by
  have _ : NeZero (laplaceBoxVolume m s) := neZero_laplaceBoxVolume hm hs
  have hπ_pos : ∀ θ ∈ laplaceParamSet m s, 0 < π θ :=
    fun θ hθ ↦ lt_of_lt_of_le hπ_min_pos (hπ_bounds θ hθ).1
  obtain ⟨θ₀, hθ₀⟩ := nonempty_laplaceParamSet hm.le hs.le
  have hπ_max_pos : 0 < π_max := lt_of_lt_of_le (hπ_pos θ₀ hθ₀) (hπ_bounds θ₀ hθ₀).2
  let μ₀ := laplaceBoxVolume m s
  let Φ : ↥(laplaceParamSet m s) → ℝ :=
    fun θ ↦ -(β n * ∑ i ∈ Finset.range n, Real.log (laplaceLik (X i ω) θ))
  let E : ↥(laplaceParamSet m s) → ℝ :=
    fun θ ↦ Real.exp ((n : ℝ) * β n * avgLogLik laplaceLik X n ω θ)
  have hΦ_eq : ∀ θ : ↥(laplaceParamSet m s),
      -Φ θ = (n : ℝ) * β n * avgLogLik laplaceLik X n ω θ := fun θ ↦ by
    by_cases hn0 : n = 0
    · subst hn0; simp [Φ]
    · have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
      rw [avgLogLik_apply]; dsimp only [Φ]; field_simp [hnr]
  have hE_eq : (fun θ ↦ Real.exp (-Φ θ)) = E := funext fun θ ↦ congrArg Real.exp (hΦ_eq θ)
  have hπ_sub_cont : Continuous (fun θ : ↥(laplaceParamSet m s) ↦ π θ) :=
    continuousOn_iff_continuous_domRestrict.mp hπ_cont
  have hE_cont : Continuous E := Real.continuous_exp.comp
    (continuous_const.mul (continuous_avgLogLik_subtype_of_assumesA1 (assumesA1_laplaceLik hs)
      X n ω))
  have hE_int : Integrable E μ₀ := integrable_of_continuous_on_box hE_cont
  have hEπ_int : Integrable (fun θ ↦ E θ * π θ) μ₀ :=
    integrable_of_continuous_on_box (hE_cont.mul hπ_sub_cont)
  have hIE_pos : 0 < ∫ θ, E θ ∂μ₀ := by
    have hpos : 0 < ProbabilityTheory.gibbsPartition μ₀ Φ :=
      ProbabilityTheory.gibbsPartition_pos (by rwa [hE_eq])
    rwa [ProbabilityTheory.gibbsPartition_eq_integral, hE_eq] at hpos
  obtain ⟨hZ_eq, hZ_lb, hZ_ub⟩ :=
    laplace_partition_sandwich hs hπ_cont hπ_min_pos.le hπ_bounds X β n ω
  set Z : ℝ := ∫ θ, E θ * π θ ∂μ₀
  have hZ_pos : 0 < Z := lt_of_lt_of_le (mul_pos hπ_min_pos hIE_pos) (hZ_eq ▸ hZ_lb)
  have hreal_eq :
      (powerPosterior (laplaceDensityPrior m s π)
        (fun x (θ : ↥(laplaceParamSet m s)) ↦ laplaceLik x θ) X β n ω).real A =
      (∫ θ in A, E θ * π θ ∂μ₀) / Z := by
    rw [powerPosterior_laplaceDensityPrior_eq_withDensity hm hs hπ_cont hπ_pos X β n ω,
      powerPosterior_def,
      gibbsPosterior_withDensity_eq_weightedGibbsPosterior (m := μ₀) (π := fun θ ↦ π θ)
        hπ_sub_cont.measurable (fun θ ↦ (hπ_pos θ θ.2).le),
      Measure.real, ProbabilityTheory.weightedGibbsPosterior_apply _ _ _ hA]
    have hZ_w : ProbabilityTheory.weightedGibbsPartition μ₀ (fun θ ↦ π θ) Φ = Z := by
      rw [ProbabilityTheory.weightedGibbsPartition_def]
      exact integral_congr_ae (ae_of_all _ fun θ ↦ by
        simp only [ProbabilityTheory.weightedGibbsLikelihood_apply, hΦ_eq θ, E]; ring)
    have hd_nn : 0 ≤ᵐ[μ₀.restrict A] ProbabilityTheory.weightedGibbsDensity μ₀ (fun θ ↦ π θ) Φ :=
      ae_of_all _ fun θ ↦ by
        rw [ProbabilityTheory.weightedGibbsDensity_apply,
          ProbabilityTheory.weightedGibbsLikelihood_apply, hZ_w]
        exact mul_nonneg (inv_nonneg.mpr hZ_pos.le)
          (mul_nonneg (hπ_pos θ θ.2).le (Real.exp_pos _).le)
    have hd_int : Integrable (ProbabilityTheory.weightedGibbsDensity μ₀ (fun θ ↦ π θ) Φ)
        (μ₀.restrict A) := by
      refine ((hEπ_int.const_mul Z⁻¹).congr (ae_of_all _ fun θ ↦ ?_)).restrict
      rw [ProbabilityTheory.weightedGibbsDensity_apply,
        ProbabilityTheory.weightedGibbsLikelihood_apply, hZ_w]
      simp only [hΦ_eq θ, E]; ring
    change (∫⁻ θ in A, ENNReal.ofReal
      (ProbabilityTheory.weightedGibbsDensity μ₀ (fun τ ↦ π τ) Φ θ) ∂μ₀).toReal = _
    rw [← integral_eq_lintegral_of_nonneg_ae hd_nn hd_int.aestronglyMeasurable,
      setIntegral_congr_fun (g := fun θ ↦ Z⁻¹ * (E θ * π θ)) hA fun θ _ ↦ by
        rw [ProbabilityTheory.weightedGibbsDensity_apply,
          ProbabilityTheory.weightedGibbsLikelihood_apply, hZ_w]
        simp only [hΦ_eq θ, E]; ring,
      integral_const_mul, div_eq_inv_mul]
  have hnum_lb : π_min * (∫ θ in A, E θ ∂μ₀) ≤ ∫ θ in A, E θ * π θ ∂μ₀ := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hE_int.const_mul π_min).integrableOn hEπ_int.integrableOn hA
      fun θ _ ↦ by
        change π_min * E θ ≤ E θ * π θ
        rw [mul_comm π_min (E θ)]
        exact mul_le_mul_of_nonneg_left (hπ_bounds θ θ.2).1 (Real.exp_pos _).le
  have hnum_ub : ∫ θ in A, E θ * π θ ∂μ₀ ≤ π_max * (∫ θ in A, E θ ∂μ₀) := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hEπ_int.integrableOn (hE_int.const_mul π_max).integrableOn hA
      fun θ _ ↦ by
        change E θ * π θ ≤ π_max * E θ
        rw [mul_comm π_max (E θ)]
        exact mul_le_mul_of_nonneg_left (hπ_bounds θ θ.2).2 (Real.exp_pos _).le
  rw [hZ_eq] at hZ_lb hZ_ub
  dsimp only
  rw [hreal_eq]
  refine ⟨?_, ?_⟩
  · rw [div_mul_div_comm]
    exact div_le_div₀
      (setIntegral_nonneg hA fun θ _ ↦ mul_nonneg (Real.exp_pos _).le (hπ_pos θ θ.2).le)
      hnum_lb hZ_pos hZ_ub
  · rw [div_mul_div_comm]
    exact div_le_div₀
      (mul_nonneg hπ_max_pos.le (setIntegral_nonneg hA fun _ _ ↦ (Real.exp_pos _).le))
      hnum_ub (mul_pos hπ_min_pos hIE_pos) hZ_lb

/-- For any finite nonzero prior `π₀` on `↥(laplaceParamSet m s)` (`1 < s`), every power posterior
is a probability measure and its posterior mean belongs to `laplaceParamSet m s`. -/
theorem posteriorMean_powerPosterior_laplace_mem {Ω : Type*} {m s : ℝ} (hs : 1 < s)
    {π₀ : Measure ↥(laplaceParamSet m s)} [IsFiniteMeasure π₀] [NeZero π₀]
    (X : ℕ → Ω → ℝ) (β : ℕ → ℝ) (n : ℕ) (ω : Ω) :
    IsProbabilityMeasure
        (powerPosterior π₀ (fun x (θ : ↥(laplaceParamSet m s)) ↦ laplaceLik x θ) X β n ω) ∧
      posteriorMean
        (powerPosterior π₀ (fun x (θ : ↥(laplaceParamSet m s)) ↦ laplaceLik x θ) X β n ω) ∈
        laplaceParamSet m s := by
  have hcont_sum : Continuous (fun θ : ↥(laplaceParamSet m s) ↦
      ∑ i ∈ Finset.range n, Real.log (laplaceLik (X i ω) θ)) := by
    have hlog := ((assumesA1_iff _ _).mp (assumesA1_laplaceLik (m := m) hs)).1.log
      ((assumesA1_iff _ _).mp (assumesA1_laplaceLik (m := m) hs)).2
    exact continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_finsetSum _ fun i _ ↦ hlog.continuousOn_snd (X i ω))
  have hprob : IsProbabilityMeasure
      (powerPosterior π₀ (fun x (θ : ↥(laplaceParamSet m s)) ↦ laplaceLik x θ) X β n ω) := by
    rw [powerPosterior_def]
    exact ProbabilityTheory.isProbabilityMeasure_gibbsPosterior
      (integrable_of_continuous_on_box
        (Real.continuous_exp.comp ((continuous_const.mul hcont_sum).neg.neg)))
  have _ := hprob
  exact ⟨hprob, posteriorMean_def _ ▸ integral_subtype_mem (convex_laplaceParamSet m s)
    (integrable_of_continuous_on_box continuous_subtype_val)⟩

/-- Explicit finite-sample representation of `wbicStat` for the Laplace model (`n ≥ 1`, `1 < s`).
-/
theorem wbicStat_laplaceLik_eq {Ω : Type*} {m s : ℝ} (hs : 1 < s)
    (π₀ : Measure ↥(laplaceParamSet m s)) (X : ℕ → Ω → ℝ) (β : ℕ → ℝ)
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    wbicStat π₀ laplaceLik X β n ω =
      2 * ∫ θ : ↥(laplaceParamSet m s),
        (Real.log (2 * (θ : EuclideanSpace ℝ (Fin 2)) 1) +
          ((θ : EuclideanSpace ℝ (Fin 2)) 1 * (n : ℝ))⁻¹ *
            ∑ i ∈ Finset.range n, |X i ω - (θ : EuclideanSpace ℝ (Fin 2)) 0|)
        ∂(powerPosterior π₀ (fun x (θ : ↥(laplaceParamSet m s)) ↦ laplaceLik x θ) X β n ω) := by
  rw [wbicStat_def]
  have hcongr : (fun θ : ↥(laplaceParamSet m s) ↦ avgLogLik laplaceLik X n ω θ) =
      fun θ : ↥(laplaceParamSet m s) ↦ -(Real.log (2 * (θ : EuclideanSpace ℝ (Fin 2)) 1) +
        ((θ : EuclideanSpace ℝ (Fin 2)) 1 * (n : ℝ))⁻¹ *
          ∑ i ∈ Finset.range n, |X i ω - (θ : EuclideanSpace ℝ (Fin 2)) 0|) :=
    funext fun θ ↦
      avgLogLik_laplaceLik_of_mem_laplaceParamSet hs X (Nat.one_le_iff_ne_zero.mp hn) ω θ.2
  rw [hcongr, integral_neg]; ring

/-- Explicit finite-sample representation of `bpicStat` for the Laplace model (`n ≥ 1`, `1 < s`).
-/
theorem bpicStat_laplaceLik_eq {Ω : Type*} {m s : ℝ} (hs : 1 < s)
    (π₀ : Measure ↥(laplaceParamSet m s)) (X : ℕ → Ω → ℝ)
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    bpicStat π₀ laplaceLik X n ω =
      2 * (∫ θ : ↥(laplaceParamSet m s),
        (Real.log (2 * (θ : EuclideanSpace ℝ (Fin 2)) 1) +
          ((θ : EuclideanSpace ℝ (Fin 2)) 1 * (n : ℝ))⁻¹ *
            ∑ i ∈ Finset.range n, |X i ω - (θ : EuclideanSpace ℝ (Fin 2)) 0|)
        ∂(powerPosterior π₀ (fun x (θ : ↥(laplaceParamSet m s)) ↦ laplaceLik x θ) X
          (fun _ ↦ 1) n ω)) + 4 / (n : ℝ) := by
  rw [bpicStat_def]
  have hcongr : (fun θ : ↥(laplaceParamSet m s) ↦ avgLogLik laplaceLik X n ω θ) =
      fun θ : ↥(laplaceParamSet m s) ↦ -(Real.log (2 * (θ : EuclideanSpace ℝ (Fin 2)) 1) +
        ((θ : EuclideanSpace ℝ (Fin 2)) 1 * (n : ℝ))⁻¹ *
          ∑ i ∈ Finset.range n, |X i ω - (θ : EuclideanSpace ℝ (Fin 2)) 0|) :=
    funext fun θ ↦
      avgLogLik_laplaceLik_of_mem_laplaceParamSet hs X (Nat.one_le_iff_ne_zero.mp hn) ω θ.2
  rw [hcongr, integral_neg]; norm_num; ring

/-- Explicit finite-sample representation of `dicStat` for the Laplace model (`n ≥ 1`, `1 < s`)
under any finite nonzero prior `π₀`. -/
theorem dicStat_laplaceLik_eq {Ω : Type*} {m s : ℝ} (hs : 1 < s)
    (π₀ : Measure ↥(laplaceParamSet m s)) [IsFiniteMeasure π₀] [NeZero π₀]
    (X : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    let Qn := powerPosterior π₀ (fun x (θ : ↥(laplaceParamSet m s)) ↦ laplaceLik x θ)
      X (fun _ ↦ 1) n ω
    let θbar := posteriorMean Qn
    dicStat π₀ laplaceLik X n ω =
      4 * (∫ θ : ↥(laplaceParamSet m s),
        (Real.log (2 * (θ : EuclideanSpace ℝ (Fin 2)) 1) +
          ((θ : EuclideanSpace ℝ (Fin 2)) 1 * (n : ℝ))⁻¹ *
            ∑ i ∈ Finset.range n, |X i ω - (θ : EuclideanSpace ℝ (Fin 2)) 0|) ∂Qn) -
      2 * (Real.log (2 * θbar 1) +
        (θbar 1 * (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, |X i ω - θbar 0|) := by
  have hne : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
  have hmem := (posteriorMean_powerPosterior_laplace_mem hs (π₀ := π₀) X (fun _ ↦ 1) n ω).2
  dsimp only
  rw [dicStat_def, avgLogLik_laplaceLik_of_mem_laplaceParamSet hs X hne ω hmem]
  have hcongr : (fun θ : ↥(laplaceParamSet m s) ↦ avgLogLik laplaceLik X n ω θ) =
      fun θ : ↥(laplaceParamSet m s) ↦ -(Real.log (2 * (θ : EuclideanSpace ℝ (Fin 2)) 1) +
        ((θ : EuclideanSpace ℝ (Fin 2)) 1 * (n : ℝ))⁻¹ *
          ∑ i ∈ Finset.range n, |X i ω - (θ : EuclideanSpace ℝ (Fin 2)) 0|) :=
    funext fun θ ↦ avgLogLik_laplaceLik_of_mem_laplaceParamSet hs X hne ω θ.2
  rw [hcongr, integral_neg]; ring

/-! ### 2. Verification of `AssumesA2`–`AssumesA7` and large-sample limits -/

private lemma abs_log_laplaceLik_le {m s : ℝ} (hs : 1 < s) (x : ℝ)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : θ ∈ laplaceParamSet m s) :
    |Real.log (laplaceLik x θ)| ≤
      max |Real.log (2 * s⁻¹)| |Real.log (2 * s)| + s * |x| + m * s := by
  have hs_pos : 0 < s := zero_lt_one.trans hs
  have hγ_pos : 0 < θ 1 := scale_pos_of_mem_laplaceParamSet hs hθ
  have hlog_lb : Real.log (2 * s⁻¹) ≤ Real.log (2 * θ 1) :=
    Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hθ.2.1 zero_le_two)
  have hlog_ub : Real.log (2 * θ 1) ≤ Real.log (2 * s) :=
    Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hθ.2.2 zero_le_two)
  have hm1 := le_max_left |Real.log (2 * s⁻¹)| |Real.log (2 * s)|
  have hm2 := le_max_right |Real.log (2 * s⁻¹)| |Real.log (2 * s)|
  have habs_log : |Real.log (2 * θ 1)| ≤ max |Real.log (2 * s⁻¹)| |Real.log (2 * s)| :=
    abs_le.mpr ⟨by linarith [neg_abs_le (Real.log (2 * s⁻¹))],
      by linarith [le_abs_self (Real.log (2 * s))]⟩
  have hinv_le : (θ 1)⁻¹ ≤ s := by simpa [inv_inv] using inv_anti₀ (inv_pos.mpr hs_pos) hθ.2.1
  have habs_xμ : |x - θ 0| ≤ |x| + m :=
    (abs_sub x (θ 0)).trans (add_le_add_right (abs_le.mpr hθ.1) |x|)
  have hterm2 : (θ 1)⁻¹ * |x - θ 0| ≤ s * |x| + m * s := by
    calc (θ 1)⁻¹ * |x - θ 0| ≤ s * (|x| + m) :=
          mul_le_mul hinv_le habs_xμ (abs_nonneg _) hs_pos.le
      _ = s * |x| + m * s := by ring
  rw [log_laplaceLik_of_mem_laplaceParamSet hs x hθ]
  have htri : |(-Real.log (2 * θ 1) - (θ 1)⁻¹ * |x - θ 0|)| ≤
      |Real.log (2 * θ 1)| + (θ 1)⁻¹ * |x - θ 0| := by
    calc |(-Real.log (2 * θ 1) - (θ 1)⁻¹ * |x - θ 0|)|
        = |-(Real.log (2 * θ 1) + (θ 1)⁻¹ * |x - θ 0|)| := by ring_nf
      _ = |(Real.log (2 * θ 1) + (θ 1)⁻¹ * |x - θ 0|)| := abs_neg _
      _ ≤ |Real.log (2 * θ 1)| + |((θ 1)⁻¹ * |x - θ 0|)| := abs_add_le _ _
      _ = |Real.log (2 * θ 1)| + (θ 1)⁻¹ * |x - θ 0| := by
          rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hγ_pos.le) (abs_nonneg _))]
  linarith

section LaplaceAssumptionsAndLimits

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Assumption **A2b** holds for `laplaceLik` on `laplaceParamSet m s` (`1 < s`) whenever
`Integrable X₀ P`. -/
theorem assumesA2b_laplaceLik [IsProbabilityMeasure P] {m s : ℝ} (hs : 1 < s)
    {X₀ : Ω → ℝ} (hX₀ : Integrable X₀ P) :
    AssumesA2b P (laplaceParamSet m s) laplaceLik X₀ := by
  rw [assumesA2b_iff]
  refine fun K _ hKT ↦ ⟨fun x ↦ max |Real.log (2 * s⁻¹)| |Real.log (2 * s)| + s * |x| + m * s,
    ((integrable_const _).add (hX₀.norm.const_mul s)).add (integrable_const _),
    fun x θ hθK ↦ abs_log_laplaceLik_le hs x (hKT hθK)⟩

/-- Assumption **A2a** holds for `laplaceLik` on `laplaceParamSet m s` (`1 < s`) along
pairwise-independent identically distributed observations with `Integrable (X 0) P`. -/
theorem assumesA2a_laplaceLik [IsProbabilityMeasure P] {m s : ℝ} (hs : 1 < s)
    {X : ℕ → Ω → ℝ} (hX₀ : Integrable (X 0) P)
    (hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    AssumesA2a P (laplaceParamSet m s) laplaceLik X :=
  assumesA2a_of_assumesA1_assumesA2b (fun i ↦ (hident i).aemeasurable_fst) hindep hident
    (assumesA1_laplaceLik hs) (assumesA2b_laplaceLik hs hX₀)

/-- Assumption **A2** holds for `laplaceLik` on `laplaceParamSet m s` (`1 < s`) along
pairwise-independent identically distributed observations with `Integrable (X 0) P`. -/
theorem assumesA2_laplaceLik [IsProbabilityMeasure P] {m s : ℝ} (hs : 1 < s)
    {X : ℕ → Ω → ℝ} (hX₀ : Integrable (X 0) P)
    (hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    AssumesA2 P (laplaceParamSet m s) laplaceLik X :=
  (assumesA2_of_assumesA1_assumesA2b (isLocallyClosed_laplaceParamSet m s)
    (fun i ↦ (hident i).aemeasurable_fst) hindep hident
    (assumesA1_laplaceLik hs) (assumesA2b_laplaceLik hs hX₀)).2

/-- Value of `popLogLik` at `θ₀ = (μ₀, E|X₀ - μ₀|)`: `-log (2 * γ₀) - 1`. -/
theorem popLogLik_laplaceLik_trueParam [IsProbabilityMeasure P] {X₀ : Ω → ℝ}
    (hX₀ : Integrable X₀ P) {m s μ₀ : ℝ} (hs : 1 < s) (hμ₀ : μ₀ ∈ Icc (-m) m)
    (hγ₀ : (∫ ω, |X₀ ω - μ₀| ∂P) ∈ Icc s⁻¹ s) :
    popLogLik P laplaceLik X₀ (laplaceTrueParam μ₀ (∫ ω, |X₀ ω - μ₀| ∂P)) =
      -Real.log (2 * ∫ ω, |X₀ ω - μ₀| ∂P) - 1 := by
  have hθ₀ : laplaceTrueParam μ₀ (∫ ω, |X₀ ω - μ₀| ∂P) ∈ laplaceParamSet m s :=
    laplaceTrueParam_mem_laplaceParamSet_iff.mpr ⟨hμ₀, hγ₀⟩
  have hγ₀_pos : 0 < ∫ ω, |X₀ ω - μ₀| ∂P := by
    simpa using scale_pos_of_mem_laplaceParamSet hs hθ₀
  rw [popLogLik_laplaceLik_of_mem_laplaceParamSet hX₀ hs hθ₀, laplaceTrueParam_zero,
    laplaceTrueParam_one, inv_mul_cancel₀ hγ₀_pos.ne']

/-- Assumption **A3** holds for `laplaceLik` at `θ₀ = (μ₀, E|X₀ - μ₀|)` under `IsUniqueMedian`. -/
theorem assumesA3_laplaceLik [IsProbabilityMeasure P] {X₀ : Ω → ℝ} (hX₀ : Integrable X₀ P)
    {m s μ₀ : ℝ} (hs : 1 < s) (hmed : IsUniqueMedian (P.map X₀) μ₀)
    (hμ₀ : μ₀ ∈ Icc (-m) m) (hγ₀ : (∫ ω, |X₀ ω - μ₀| ∂P) ∈ Icc s⁻¹ s) :
    AssumesA3 P (laplaceParamSet m s) laplaceLik X₀
      (laplaceTrueParam μ₀ (∫ ω, |X₀ ω - μ₀| ∂P)) := by
  set γ₀ : ℝ := ∫ ω, |X₀ ω - μ₀| ∂P
  have hθ₀ : laplaceTrueParam μ₀ γ₀ ∈ laplaceParamSet m s :=
    laplaceTrueParam_mem_laplaceParamSet_iff.mpr ⟨hμ₀, hγ₀⟩
  have hγ₀_pos : 0 < γ₀ := scale_pos_of_mem_laplaceParamSet hs hθ₀
  rw [assumesA3_iff]
  refine ⟨hθ₀, fun θ hθ hne ↦ ?_⟩
  have hγ_pos : 0 < θ 1 := scale_pos_of_mem_laplaceParamSet hs hθ
  rw [popLogLik_laplaceLik_of_mem_laplaceParamSet hX₀ hs hθ,
    popLogLik_laplaceLik_trueParam hX₀ hs hμ₀ hγ₀]
  have hlog_diff : Real.log (2 * γ₀) - Real.log (2 * θ 1) = Real.log (γ₀ / θ 1) := by
    rw [← Real.log_div (by positivity) (by positivity),
      show (2 * γ₀) / (2 * θ 1) = γ₀ / θ 1 by field_simp]
  have hlog_le : Real.log (γ₀ / θ 1) ≤ γ₀ / θ 1 - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hγ₀_pos hγ_pos)
  have hE_le : γ₀ ≤ ∫ ω, |X₀ ω - θ 0| ∂P :=
    le_integral_abs_sub_of_isUniqueMedian hX₀ hmed (θ 0)
  by_cases hμ_eq : θ 0 = μ₀
  · have hγ_ne : θ 1 ≠ γ₀ := fun h1 ↦ hne (ext_euc2 hμ_eq h1)
    have hlog_lt : Real.log (γ₀ / θ 1) < γ₀ / θ 1 - 1 :=
      Real.log_lt_sub_one_of_pos (div_pos hγ₀_pos hγ_pos)
        (by rw [ne_eq, div_eq_one_iff_eq hγ_pos.ne']; exact hγ_ne.symm)
    have hmul_le : (θ 1)⁻¹ * γ₀ ≤ (θ 1)⁻¹ * ∫ ω, |X₀ ω - θ 0| ∂P :=
      mul_le_mul_of_nonneg_left hE_le (inv_nonneg.mpr hγ_pos.le)
    linarith [show γ₀ / θ 1 = (θ 1)⁻¹ * γ₀ by ring]
  · have hmul_lt : (θ 1)⁻¹ * γ₀ < (θ 1)⁻¹ * ∫ ω, |X₀ ω - θ 0| ∂P :=
      mul_lt_mul_of_pos_left (lt_integral_abs_sub_of_isUniqueMedian hX₀ hmed hμ_eq)
        (inv_pos.mpr hγ_pos)
    linarith [show γ₀ / θ 1 = (θ 1)⁻¹ * γ₀ by ring]

/-- Assumption **A4** holds for `laplaceLik` on `laplaceParamSet m s` (`0 < m`, `1 < s`). -/
theorem assumesA4_laplaceLik [IsProbabilityMeasure P] {m s : ℝ} (hm : 0 < m) (hs : 1 < s)
    {X : ℕ → Ω → ℝ} (hX₀ : Integrable (X 0) P)
    (hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {μ₀ : ℝ} (hmed : IsUniqueMedian (P.map (X 0)) μ₀)
    (hμ₀ : μ₀ ∈ Icc (-m) m) (hγ₀ : (∫ ω, |X 0 ω - μ₀| ∂P) ∈ Icc s⁻¹ s) :
    AssumesA4 P (laplaceParamSet m s) laplaceLik X
      (laplaceTrueParam μ₀ (∫ ω, |X 0 ω - μ₀| ∂P)) := by
  let μ₁ : ℝ := if μ₀ = m then -m else m
  have hμ₁_mem : μ₁ ∈ Icc (-m) m := by dsimp [μ₁]; split_ifs <;> exact ⟨by linarith, by linarith⟩
  have hs_mem : s ∈ Icc s⁻¹ s := ⟨(inv_le_one_of_one_le₀ hs.le).trans hs.le, le_rfl⟩
  have hnt : ∃ θ₁ ∈ laplaceParamSet m s,
      θ₁ ≠ laplaceTrueParam μ₀ (∫ ω, |X 0 ω - μ₀| ∂P) := by
    refine ⟨laplaceTrueParam μ₁ s, laplaceTrueParam_mem_laplaceParamSet_iff.mpr ⟨hμ₁_mem, hs_mem⟩,
      fun heq ↦ ?_⟩
    have h0 : μ₁ = μ₀ := by simpa using congrArg (fun v ↦ v 0) heq
    dsimp [μ₁] at h0
    split_ifs at h0 with h_eq
    · linarith
    · exact h_eq h0.symm
  exact assumesA4_of_isCompact (isCompact_laplaceParamSet m s) hnt
    (assumesA1_laplaceLik hs) (assumesA2_laplaceLik hs hX₀ hindep hident)
    (assumesA3_laplaceLik hX₀ hs hmed hμ₀ hγ₀)

/-- Assumption **A6** (`Π_n^{β_n} ⇒ δ_{θ₀}` `P`-a.s.w.) holds for the Laplace model whenever
`n * β n → ∞` and `π₀` assigns positive mass to every ball around `θ₀`. -/
theorem assumesA6_laplacePrior [IsProbabilityMeasure P] {m s : ℝ} (hm : 0 < m) (hs : 1 < s)
    {π₀ : Measure ↥(laplaceParamSet m s)} [IsFiniteMeasure π₀]
    {X : ℕ → Ω → ℝ} (hX₀ : Integrable (X 0) P)
    (hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {μ₀ : ℝ} (hmed : IsUniqueMedian (P.map (X 0)) μ₀)
    (hμ₀ : μ₀ ∈ Icc (-m) m) (hγ₀ : (∫ ω, |X 0 ω - μ₀| ∂P) ∈ Icc s⁻¹ s)
    (hπ₀ : ∀ ρ > 0, π₀ (ball
      ⟨laplaceTrueParam μ₀ (∫ ω, |X 0 ω - μ₀| ∂P),
        laplaceTrueParam_mem_laplaceParamSet_iff.mpr ⟨hμ₀, hγ₀⟩⟩ ρ) ≠ 0)
    {β : ℕ → ℝ} (hβ : Tendsto (fun n : ℕ ↦ (n : ℝ) * β n) atTop atTop) :
    AssumesA6 P (laplaceParamSet m s) π₀ laplaceLik X β
      (Measure.dirac ⟨laplaceTrueParam μ₀ (∫ ω, |X 0 ω - μ₀| ∂P),
        laplaceTrueParam_mem_laplaceParamSet_iff.mpr ⟨hμ₀, hγ₀⟩⟩) :=
  prop1_assumesA6_dirac (isLocallyClosed_laplaceParamSet m s)
    (laplaceTrueParam_mem_laplaceParamSet_iff.mpr ⟨hμ₀, hγ₀⟩) hπ₀
    (assumesA1_laplaceLik hs) (assumesA2_laplaceLik hs hX₀ hindep hident)
    (assumesA3_laplaceLik hX₀ hs hmed hμ₀ hγ₀)
    (assumesA4_laplaceLik hm hs hX₀ hindep hident hmed hμ₀ hγ₀) hβ

/-- Assumption **A5** (almost-sure AUI of `avgLogLik`) holds for the Laplace model (`0 ≤ m`,
`1 < s`) for any prior `π₀` and any inverse-temperature sequence `β`. -/
theorem assumesA5_laplacePrior {m s : ℝ} (hm : 0 ≤ m) (hs : 1 < s)
    (π₀ : Measure ↥(laplaceParamSet m s)) {X : ℕ → Ω → ℝ} (hX₀ : Integrable (X 0) P)
    (hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (β : ℕ → ℝ) :
    AssumesA5 P (laplaceParamSet m s) π₀ laplaceLik X β := by
  rw [assumesA5_iff]
  let Y : ℕ → Ω → ℝ := fun i ω ↦ |X i ω|
  have hslln := ProbabilityTheory.strong_law_ae_real Y hX₀.norm
    (fun _ _ hij ↦ (hindep hij).comp continuous_abs.measurable continuous_abs.measurable)
    (fun i ↦ (hident i).comp continuous_abs.measurable)
  set C₀ : ℝ := max |Real.log (2 * s⁻¹)| |Real.log (2 * s)|
  set L : ℝ := ∫ ω, Y 0 ω ∂P
  refine asAUI_of_ae_bdd ?_
  filter_upwards [hslln] with ω hω
  refine ⟨C₀ + m * s + s * (L + 1), ?_⟩
  filter_upwards [(tendsto_order.mp hω).2 (L + 1) (by linarith)] with n hn θ
  have hs_pos : 0 < s := zero_lt_one.trans hs
  by_cases hn0 : n = 0
  · subst hn0
    rw [avgLogLik_apply]
    simp only [Nat.cast_zero, inv_zero, Finset.range_zero, Finset.sum_empty, mul_zero, abs_zero]
    have hC₀_nn : 0 ≤ C₀ := (abs_nonneg _).trans (le_max_left _ _)
    have hL_nn : 0 ≤ L := integral_nonneg fun _ ↦ abs_nonneg _
    nlinarith
  · have hnr_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    rw [avgLogLik_apply, abs_mul, abs_of_pos (inv_pos.mpr hnr_pos)]
    have hsum_le : |∑ i ∈ Finset.range n, Real.log (laplaceLik (X i ω) θ)| ≤
        (n : ℝ) * (C₀ + m * s) + s * ∑ i ∈ Finset.range n, Y i ω := by
      calc |∑ i ∈ Finset.range n, Real.log (laplaceLik (X i ω) θ)|
          ≤ ∑ i ∈ Finset.range n, (C₀ + s * Y i ω + m * s) :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ ↦ abs_log_laplaceLik_le hs (X i ω) θ.2)
        _ = (n : ℝ) * (C₀ + m * s) + s * ∑ i ∈ Finset.range n, Y i ω := by
            simp_rw [add_right_comm C₀ (s * Y _ ω) (m * s), Finset.sum_add_distrib,
              Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]; ring
    have havg_Y : (n : ℝ)⁻¹ * (∑ i ∈ Finset.range n, Y i ω) < L + 1 := by
      simpa [div_eq_inv_mul] using hn
    calc (n : ℝ)⁻¹ * |∑ i ∈ Finset.range n, Real.log (laplaceLik (X i ω) θ)|
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (C₀ + m * s) + s * ∑ i ∈ Finset.range n, Y i ω) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hnr_pos.le)
      _ = C₀ + m * s + s * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Y i ω) := by
          field_simp [hnr_pos.ne']
      _ ≤ C₀ + m * s + s * (L + 1) := by nlinarith

/-- Assumption **A7** (almost-sure AUI of `‖θ‖` under `Π_n`) holds on compact
`laplaceParamSet m s` (`0 ≤ m`, `1 ≤ s`). -/
theorem assumesA7_laplacePrior (P : Measure Ω) {m s : ℝ} (hm : 0 ≤ m) (hs : 1 ≤ s)
    (π₀ : Measure ↥(laplaceParamSet m s)) (X : ℕ → Ω → ℝ) :
    AssumesA7 P (laplaceParamSet m s) π₀ laplaceLik X := by
  rw [assumesA7_iff]
  refine asAUI_of_bdd P _ _ (b := Real.sqrt (m ^ 2 + s ^ 2)) fun _ _ θ ↦ ?_
  rw [abs_of_nonneg (norm_nonneg _)]
  exact norm_le_of_mem_laplaceParamSet hm hs θ.2

/-- Almost-sure convergence of posterior-integrated `avgLogLik` to `-log (2 * γ₀) - 1` when
`n * β n → ∞`. -/
theorem tendsto_integral_avgLogLik_laplace [IsProbabilityMeasure P] {m s : ℝ}
    (hm : 0 < m) (hs : 1 < s) {π₀ : Measure ↥(laplaceParamSet m s)} [IsFiniteMeasure π₀]
    {X : ℕ → Ω → ℝ} (hX₀ : Integrable (X 0) P)
    (hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {μ₀ : ℝ} (hmed : IsUniqueMedian (P.map (X 0)) μ₀)
    (hμ₀ : μ₀ ∈ Icc (-m) m) (hγ₀ : (∫ ω, |X 0 ω - μ₀| ∂P) ∈ Icc s⁻¹ s)
    (hπ₀ : ∀ ρ > 0, π₀ (ball
      ⟨laplaceTrueParam μ₀ (∫ ω, |X 0 ω - μ₀| ∂P),
        laplaceTrueParam_mem_laplaceParamSet_iff.mpr ⟨hμ₀, hγ₀⟩⟩ ρ) ≠ 0)
    {β : ℕ → ℝ} (hβ : Tendsto (fun n : ℕ ↦ (n : ℝ) * β n) atTop atTop) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ ∫ θ : ↥(laplaceParamSet m s), avgLogLik laplaceLik X n ω θ
        ∂(powerPosterior π₀ (fun x (θ : ↥(laplaceParamSet m s)) ↦ laplaceLik x θ) X β n ω))
      atTop (𝓝 (-Real.log (2 * ∫ ω, |X 0 ω - μ₀| ∂P) - 1)) := by
  have hint := (tendsto_integral_avgLogLik_powerPosterior (isLocallyClosed_laplaceParamSet m s)
    (assumesA1_laplaceLik hs) (assumesA2_laplaceLik hs hX₀ hindep hident)
    (assumesA5_laplacePrior hm.le hs π₀ hX₀ hindep hident β)
    (assumesA6_laplacePrior hm hs hX₀ hindep hident hmed hμ₀ hγ₀ hπ₀ hβ)).2
  rwa [integral_dirac, popLogLik_laplaceLik_trueParam hX₀ hs hμ₀ hγ₀] at hint

/-- Almost-sure convergence of the Laplace posterior mean `θ̄_n` to `(μ₀, E|X₀ - μ₀|)`. -/
theorem tendsto_posteriorMean_laplace [IsProbabilityMeasure P] {m s : ℝ}
    (hm : 0 < m) (hs : 1 < s) {π₀ : Measure ↥(laplaceParamSet m s)} [IsFiniteMeasure π₀]
    {X : ℕ → Ω → ℝ} (hX₀ : Integrable (X 0) P)
    (hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {μ₀ : ℝ} (hmed : IsUniqueMedian (P.map (X 0)) μ₀)
    (hμ₀ : μ₀ ∈ Icc (-m) m) (hγ₀ : (∫ ω, |X 0 ω - μ₀| ∂P) ∈ Icc s⁻¹ s)
    (hπ₀ : ∀ ρ > 0, π₀ (ball
      ⟨laplaceTrueParam μ₀ (∫ ω, |X 0 ω - μ₀| ∂P),
        laplaceTrueParam_mem_laplaceParamSet_iff.mpr ⟨hμ₀, hγ₀⟩⟩ ρ) ≠ 0) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ posteriorMean
        (powerPosterior π₀ (fun x (θ : ↥(laplaceParamSet m s)) ↦ laplaceLik x θ)
          X (fun _ ↦ 1) n ω))
      atTop (𝓝 (laplaceTrueParam μ₀ (∫ ω, |X 0 ω - μ₀| ∂P))) := by
  have hβ1 : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 : ℝ)) atTop atTop := by
    simpa using tendsto_natCast_atTop_atTop
  have hmean := (tendsto_posteriorMean_of_assumesA6_assumesA7
    (isLocallyClosed_laplaceParamSet m s)
    (assumesA6_laplacePrior hm hs hX₀ hindep hident hmed hμ₀ hγ₀ hπ₀ hβ1)
    (assumesA7_laplacePrior P hm.le hs.le π₀ X)).2.2
  rwa [posteriorMean_def, integral_dirac] at hmean

/-- Almost-sure plug-in log-likelihood convergence `2 * avgLogLik(θ̄_n) → -2 * log (2 * γ₀) - 2`
for the Laplace posterior mean `θ̄_n`. -/
theorem tendsto_avgLogLik_posteriorMean_laplace [IsProbabilityMeasure P] {m s : ℝ}
    (hm : 0 < m) (hs : 1 < s) {π₀ : Measure ↥(laplaceParamSet m s)} [IsFiniteMeasure π₀]
    {X : ℕ → Ω → ℝ} (hX₀ : Integrable (X 0) P)
    (hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {μ₀ : ℝ} (hmed : IsUniqueMedian (P.map (X 0)) μ₀)
    (hμ₀ : μ₀ ∈ Icc (-m) m) (hγ₀ : (∫ ω, |X 0 ω - μ₀| ∂P) ∈ Icc s⁻¹ s)
    (hπ₀ : ∀ ρ > 0, π₀ (ball
      ⟨laplaceTrueParam μ₀ (∫ ω, |X 0 ω - μ₀| ∂P),
        laplaceTrueParam_mem_laplaceParamSet_iff.mpr ⟨hμ₀, hγ₀⟩⟩ ρ) ≠ 0) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ 2 * avgLogLik laplaceLik X n ω
        (posteriorMean
          (powerPosterior π₀ (fun x (θ : ↥(laplaceParamSet m s)) ↦ laplaceLik x θ)
            X (fun _ ↦ 1) n ω)))
      atTop (𝓝 (-2 * Real.log (2 * ∫ ω, |X 0 ω - μ₀| ∂P) - 2)) := by
  have _ : NeZero π₀ := ⟨fun h0 ↦ hπ₀ 1 zero_lt_one (by simp [h0])⟩
  have hmem : ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      posteriorMean
        (powerPosterior π₀ (fun x (θ : ↥(laplaceParamSet m s)) ↦ laplaceLik x θ)
          X (fun _ ↦ 1) n ω) ∈ laplaceParamSet m s :=
    Eventually.of_forall fun ω ↦ Eventually.of_forall fun n ↦
      (posteriorMean_powerPosterior_laplace_mem hs (π₀ := π₀) X (fun _ ↦ 1) n ω).2
  have hplug := tendsto_avgLogLik_posteriorMean
    (laplaceTrueParam_mem_laplaceParamSet_iff.mpr ⟨hμ₀, hγ₀⟩) hmem
    (tendsto_posteriorMean_laplace hm hs hX₀ hindep hident hmed hμ₀ hγ₀ hπ₀)
    (assumesA1_laplaceLik hs) (assumesA2_laplaceLik hs hX₀ hindep hident)
  have heq : 2 * (-Real.log (2 * ∫ ω, |X 0 ω - μ₀| ∂P) - 1) =
      -2 * Real.log (2 * ∫ ω, |X 0 ω - μ₀| ∂P) - 2 := by ring
  rwa [popLogLik_laplaceLik_trueParam hX₀ hs hμ₀ hγ₀, heq] at hplug

/-- Almost-sure convergence `BPIC_n → 2 * log (2 * γ₀) + 2` for the Laplace model. -/
theorem tendsto_bpicStat_laplace [IsProbabilityMeasure P] {m s : ℝ}
    (hm : 0 < m) (hs : 1 < s) {π₀ : Measure ↥(laplaceParamSet m s)} [IsFiniteMeasure π₀]
    {X : ℕ → Ω → ℝ} (hX₀ : Integrable (X 0) P)
    (hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {μ₀ : ℝ} (hmed : IsUniqueMedian (P.map (X 0)) μ₀)
    (hμ₀ : μ₀ ∈ Icc (-m) m) (hγ₀ : (∫ ω, |X 0 ω - μ₀| ∂P) ∈ Icc s⁻¹ s)
    (hπ₀ : ∀ ρ > 0, π₀ (ball
      ⟨laplaceTrueParam μ₀ (∫ ω, |X 0 ω - μ₀| ∂P),
        laplaceTrueParam_mem_laplaceParamSet_iff.mpr ⟨hμ₀, hγ₀⟩⟩ ρ) ≠ 0) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ bpicStat π₀ laplaceLik X n ω) atTop
      (𝓝 (2 * Real.log (2 * ∫ ω, |X 0 ω - μ₀| ∂P) + 2)) := by
  have hconv := cor1_bpic_delta_convergence (isLocallyClosed_laplaceParamSet m s)
    (laplaceTrueParam_mem_laplaceParamSet_iff.mpr ⟨hμ₀, hγ₀⟩) hπ₀
    (assumesA1_laplaceLik hs) (assumesA2_laplaceLik hs hX₀ hindep hident)
    (assumesA3_laplaceLik hX₀ hs hmed hμ₀ hγ₀)
    (assumesA4_laplaceLik hm hs hX₀ hindep hident hmed hμ₀ hγ₀)
    (assumesA5_laplacePrior hm.le hs π₀ hX₀ hindep hident (fun _ ↦ 1))
  have heq : -(2 : ℝ) * (-Real.log (2 * ∫ ω, |X 0 ω - μ₀| ∂P) - 1) =
      2 * Real.log (2 * ∫ ω, |X 0 ω - μ₀| ∂P) + 2 := by ring
  rwa [popLogLik_laplaceLik_trueParam hX₀ hs hμ₀ hγ₀, heq] at hconv

/-- Almost-sure convergence `WBIC_n → 2 * log (2 * γ₀) + 2` for the Laplace model whenever
`n * β n → ∞`. -/
theorem tendsto_wbicStat_laplace [IsProbabilityMeasure P] {m s : ℝ}
    (hm : 0 < m) (hs : 1 < s) {π₀ : Measure ↥(laplaceParamSet m s)} [IsFiniteMeasure π₀]
    {X : ℕ → Ω → ℝ} (hX₀ : Integrable (X 0) P)
    (hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {μ₀ : ℝ} (hmed : IsUniqueMedian (P.map (X 0)) μ₀)
    (hμ₀ : μ₀ ∈ Icc (-m) m) (hγ₀ : (∫ ω, |X 0 ω - μ₀| ∂P) ∈ Icc s⁻¹ s)
    (hπ₀ : ∀ ρ > 0, π₀ (ball
      ⟨laplaceTrueParam μ₀ (∫ ω, |X 0 ω - μ₀| ∂P),
        laplaceTrueParam_mem_laplaceParamSet_iff.mpr ⟨hμ₀, hγ₀⟩⟩ ρ) ≠ 0)
    {β : ℕ → ℝ} (hβ : Tendsto (fun n : ℕ ↦ (n : ℝ) * β n) atTop atTop) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ wbicStat π₀ laplaceLik X β n ω) atTop
      (𝓝 (2 * Real.log (2 * ∫ ω, |X 0 ω - μ₀| ∂P) + 2)) := by
  have hconv := cor1_wbic_delta_convergence (isLocallyClosed_laplaceParamSet m s)
    (laplaceTrueParam_mem_laplaceParamSet_iff.mpr ⟨hμ₀, hγ₀⟩) hπ₀
    (assumesA1_laplaceLik hs) (assumesA2_laplaceLik hs hX₀ hindep hident)
    (assumesA3_laplaceLik hX₀ hs hmed hμ₀ hγ₀)
    (assumesA4_laplaceLik hm hs hX₀ hindep hident hmed hμ₀ hγ₀)
    (assumesA5_laplacePrior hm.le hs π₀ hX₀ hindep hident β) hβ
  have heq : -(2 : ℝ) * (-Real.log (2 * ∫ ω, |X 0 ω - μ₀| ∂P) - 1) =
      2 * Real.log (2 * ∫ ω, |X 0 ω - μ₀| ∂P) + 2 := by ring
  rwa [popLogLik_laplaceLik_trueParam hX₀ hs hμ₀ hγ₀, heq] at hconv

/-- Almost-sure convergence `DIC_n → 2 * log (2 * γ₀) + 2` for the Laplace model. -/
theorem tendsto_dicStat_laplace [IsProbabilityMeasure P] {m s : ℝ}
    (hm : 0 < m) (hs : 1 < s) {π₀ : Measure ↥(laplaceParamSet m s)} [IsFiniteMeasure π₀]
    {X : ℕ → Ω → ℝ} (hX₀ : Integrable (X 0) P)
    (hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {μ₀ : ℝ} (hmed : IsUniqueMedian (P.map (X 0)) μ₀)
    (hμ₀ : μ₀ ∈ Icc (-m) m) (hγ₀ : (∫ ω, |X 0 ω - μ₀| ∂P) ∈ Icc s⁻¹ s)
    (hπ₀ : ∀ ρ > 0, π₀ (ball
      ⟨laplaceTrueParam μ₀ (∫ ω, |X 0 ω - μ₀| ∂P),
        laplaceTrueParam_mem_laplaceParamSet_iff.mpr ⟨hμ₀, hγ₀⟩⟩ ρ) ≠ 0) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ dicStat π₀ laplaceLik X n ω) atTop
      (𝓝 (2 * Real.log (2 * ∫ ω, |X 0 ω - μ₀| ∂P) + 2)) := by
  have hconv := prop3_dic_convergence_consistent (isLocallyClosed_laplaceParamSet m s)
    (laplaceTrueParam_mem_laplaceParamSet_iff.mpr ⟨hμ₀, hγ₀⟩)
    (Or.inl (convex_laplaceParamSet m s)) hπ₀
    (assumesA1_laplaceLik hs) (assumesA2_laplaceLik hs hX₀ hindep hident)
    (assumesA3_laplaceLik hX₀ hs hmed hμ₀ hγ₀)
    (assumesA4_laplaceLik hm hs hX₀ hindep hident hmed hμ₀ hγ₀)
    (assumesA5_laplacePrior hm.le hs π₀ hX₀ hindep hident (fun _ ↦ 1))
    (assumesA7_laplacePrior P hm.le hs.le π₀ X)
  have heq : -(2 : ℝ) * (-Real.log (2 * ∫ ω, |X 0 ω - μ₀| ∂P) - 1) =
      2 * Real.log (2 * ∫ ω, |X 0 ω - μ₀| ∂P) + 2 := by ring
  rwa [popLogLik_laplaceLik_trueParam hX₀ hs hμ₀ hγ₀, heq] at hconv

/-- Complete large-sample limit theorem for `DIC_n`, `BPIC_n`, and `WBIC_n` in the Laplace model
equipped with any continuous strictly positive prior density `π` on `laplaceParamSet m s`. -/
theorem laplace_criteria_limits_of_densityPrior [IsProbabilityMeasure P] {m s : ℝ}
    (hm : 0 < m) (hs : 1 < s)
    {π : EuclideanSpace ℝ (Fin 2) → ℝ} (hπ_cont : ContinuousOn π (laplaceParamSet m s))
    (hπ_pos : ∀ θ ∈ laplaceParamSet m s, 0 < π θ)
    {X : ℕ → Ω → ℝ} (hX₀ : Integrable (X 0) P)
    (hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j))
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {μ₀ : ℝ} (hmed : IsUniqueMedian (P.map (X 0)) μ₀)
    (hμ₀ : μ₀ ∈ Icc (-m) m) (hγ₀ : (∫ ω, |X 0 ω - μ₀| ∂P) ∈ Icc s⁻¹ s)
    {β : ℕ → ℝ} (hβ : Tendsto (fun n : ℕ ↦ (n : ℝ) * β n) atTop atTop) :
    let π₀ := laplaceDensityPrior m s π
    let L := 2 * Real.log (2 * ∫ ω, |X 0 ω - μ₀| ∂P) + 2
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ dicStat π₀ laplaceLik X n ω) atTop (𝓝 L)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ bpicStat π₀ laplaceLik X n ω) atTop (𝓝 L)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ wbicStat π₀ laplaceLik X β n ω) atTop (𝓝 L)) := by
  have _ : IsProbabilityMeasure (laplaceDensityPrior m s π) :=
    isProbabilityMeasure_laplaceDensityPrior hm hs hπ_cont hπ_pos
  have hball : ∀ ρ > 0, laplaceDensityPrior m s π (ball
      ⟨laplaceTrueParam μ₀ (∫ ω, |X 0 ω - μ₀| ∂P),
        laplaceTrueParam_mem_laplaceParamSet_iff.mpr ⟨hμ₀, hγ₀⟩⟩ ρ) ≠ 0 :=
    fun _ hρ ↦ laplaceDensityPrior_ball_ne_zero hm hs hπ_cont hπ_pos _ hρ
  exact ⟨tendsto_dicStat_laplace hm hs hX₀ hindep hident hmed hμ₀ hγ₀ hball,
    tendsto_bpicStat_laplace hm hs hX₀ hindep hident hmed hμ₀ hγ₀ hball,
    tendsto_wbicStat_laplace hm hs hX₀ hindep hident hmed hμ₀ hγ₀ hball hβ⟩

end LaplaceAssumptionsAndLimits

/-! ### 3. Concrete non-vacuity specialization on `Measure.infinitePi` of `laplaceMeasure` -/

/-- Every canonical Laplace distribution `TauCeti.Probability.laplaceMeasure μ_true γ_true`
(`0 < γ_true`) satisfies `IsStrictMedian` at `μ_true`. -/
theorem isStrictMedian_laplaceMeasure (μ_true : ℝ) {γ_true : ℝ} (hγ : 0 < γ_true) :
    IsStrictMedian (TauCeti.Probability.laplaceMeasure μ_true γ_true) μ_true := by
  rw [isStrictMedian_iff]
  refine ⟨?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [TauCeti.Probability.cdf_laplaceMeasure_eq hγ μ_true μ_true]
    simp; norm_num
  · rw [TauCeti.Probability.cdf_laplaceMeasure_eq hγ μ_true x]
    simp only [hx, ↓reduceIte]
    have hexp_lt : Real.exp ((x - μ_true) / γ_true) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (sub_neg.mpr hx) hγ)
    linarith
  · rw [TauCeti.Probability.cdf_laplaceMeasure_eq hγ μ_true x]
    simp only [not_lt.mpr hx.le, ↓reduceIte]
    have hexp_lt : Real.exp (-(x - μ_true) / γ_true) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr hx)) hγ)
    linarith

/-- Every canonical Laplace distribution `TauCeti.Probability.laplaceMeasure μ_true γ_true`
(`0 < γ_true`) has unique statistical median `μ_true`. -/
theorem isUniqueMedian_laplaceMeasure (μ_true : ℝ) {γ_true : ℝ} (hγ : 0 < γ_true) :
    IsUniqueMedian (TauCeti.Probability.laplaceMeasure μ_true γ_true) μ_true := by
  have _ : IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure μ_true γ_true) :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hγ μ_true
  exact (isStrictMedian_laplaceMeasure μ_true hγ).isUniqueMedian

/-- First absolute centered moment of `TauCeti.Probability.laplaceMeasure μ_true γ_true`
(`0 < γ_true`): `∫ x, |x - μ_true| ∂(laplaceMeasure μ_true γ_true) = γ_true`. -/
theorem integral_abs_sub_laplaceMeasure (μ_true : ℝ) {γ_true : ℝ} (hγ : 0 < γ_true) :
    ∫ x, |x - μ_true| ∂(TauCeti.Probability.laplaceMeasure μ_true γ_true) = γ_true := by
  simpa using TauCeti.Probability.integral_pow_abs_sub_laplaceMeasure hγ μ_true 1

/-- Intended-domain non-vacuity specialization on
`Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.laplaceMeasure μ_true γ_true)` with
`0 < m`, `1 < s`, `μ_true ∈ [-m, m]`, `γ_true ∈ [s⁻¹, s]`, and `laplaceUniformPrior m s`. -/
theorem laplace_infinitePi_criteria_limits {m s μ_true γ_true : ℝ}
    (hm : 0 < m) (hs : 1 < s)
    (hμ_true : μ_true ∈ Icc (-m) m) (hγ_true : γ_true ∈ Icc s⁻¹ s)
    {β : ℕ → ℝ} (hβ : Tendsto (fun n : ℕ ↦ (n : ℝ) * β n) atTop atTop) :
    let ν := TauCeti.Probability.laplaceMeasure μ_true γ_true
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ν
    let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
    let π₀ := laplaceUniformPrior m s
    let θ_true := laplaceTrueParam μ_true γ_true
    let L := 2 * Real.log (2 * γ_true) + 2
    AssumesA1 (laplaceParamSet m s) laplaceLik ∧
      AssumesA2 P (laplaceParamSet m s) laplaceLik X ∧
      AssumesA3 P (laplaceParamSet m s) laplaceLik (X 0) θ_true ∧
      AssumesA4 P (laplaceParamSet m s) laplaceLik X θ_true ∧
      AssumesA5 P (laplaceParamSet m s) π₀ laplaceLik X β ∧
      AssumesA6 P (laplaceParamSet m s) π₀ laplaceLik X β
        (Measure.dirac
          ⟨θ_true, laplaceTrueParam_mem_laplaceParamSet_iff.mpr ⟨hμ_true, hγ_true⟩⟩) ∧
      AssumesA7 P (laplaceParamSet m s) π₀ laplaceLik X ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ dicStat π₀ laplaceLik X n ω) atTop (𝓝 L)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ bpicStat π₀ laplaceLik X n ω) atTop (𝓝 L)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ wbicStat π₀ laplaceLik X β n ω) atTop (𝓝 L)) := by
  have hγ_pos : 0 < γ_true := lt_of_lt_of_le (inv_pos.mpr (zero_lt_one.trans hs)) hγ_true.1
  let ν := TauCeti.Probability.laplaceMeasure μ_true γ_true
  have _ : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hγ_pos μ_true
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ν
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  have heval (i : ℕ) : MeasurePreserving (X i) P ν :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) i
  have hX_meas (i : ℕ) : AEMeasurable (X i) P := (measurable_pi_apply i).aemeasurable
  have hindep : Pairwise (fun i j ↦ X i ⟂ᵢ[P] X j) :=
    fun _ _ hij ↦
      (iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (X := fun _ ↦ id)
        (fun _ ↦ measurable_id)).indepFun hij
  have hident (i : ℕ) : IdentDistrib (X i) (X 0) P P :=
    ⟨hX_meas i, hX_meas 0, by rw [(heval i).map_eq, (heval 0).map_eq]⟩
  have hX₀_int : Integrable (X 0) P :=
    (heval 0).integrable_comp_of_integrable
      (TauCeti.Probability.integrable_id_laplaceMeasure μ_true)
  have hmed : IsUniqueMedian (P.map (X 0)) μ_true := by
    rw [(heval 0).map_eq]
    exact isUniqueMedian_laplaceMeasure μ_true hγ_pos
  have hγ_eq : ∫ ω, |X 0 ω - μ_true| ∂P = γ_true := by
    calc ∫ ω, |X 0 ω - μ_true| ∂P
        = ∫ x, |x - μ_true| ∂(P.map (X 0)) :=
          (integral_map (hX_meas 0)
            (continuous_id.sub continuous_const).abs.aestronglyMeasurable).symm
      _ = ∫ x, |x - μ_true| ∂ν := by rw [(heval 0).map_eq]
      _ = γ_true := integral_abs_sub_laplaceMeasure μ_true hγ_pos
  have hγ₀_mem : (∫ ω, |X 0 ω - μ_true| ∂P) ∈ Icc s⁻¹ s := hγ_eq ▸ hγ_true
  have _ : IsProbabilityMeasure (laplaceUniformPrior m s) :=
    isProbabilityMeasure_laplaceUniformPrior hm hs
  have hball : ∀ ρ > 0, laplaceUniformPrior m s (ball
      ⟨laplaceTrueParam μ_true (∫ ω, |X 0 ω - μ_true| ∂P),
        laplaceTrueParam_mem_laplaceParamSet_iff.mpr ⟨hμ_true, hγ₀_mem⟩⟩ ρ) ≠ 0 :=
    fun _ hρ ↦ laplaceUniformPrior_ball_ne_zero hm hs _ hρ
  have hlims := laplace_criteria_limits_of_densityPrior hm hs continuousOn_const
    (fun _ _ ↦ zero_lt_one) hX₀_int hindep hident hmed hμ_true hγ₀_mem hβ
  have hA3 := assumesA3_laplaceLik hX₀_int hs hmed hμ_true hγ₀_mem
  have hA4 := assumesA4_laplaceLik hm hs hX₀_int hindep hident hmed hμ_true hγ₀_mem
  have hA6 := assumesA6_laplacePrior hm hs hX₀_int hindep hident hmed hμ_true hγ₀_mem hball hβ
  dsimp only at hlims ⊢
  rw [← laplaceUniformPrior_def] at hlims
  simp_rw [hγ_eq] at hA3 hA4 hA6 hlims
  exact ⟨assumesA1_laplaceLik hs, assumesA2_laplaceLik hs hX₀_int hindep hident,
    hA3, hA4, assumesA5_laplacePrior hm.le hs _ hX₀_int hindep hident β, hA6,
    assumesA7_laplacePrior P hm.le hs.le _ X, hlims.1, hlims.2.1, hlims.2.2⟩

end Papers.arxiv_2502_03846
