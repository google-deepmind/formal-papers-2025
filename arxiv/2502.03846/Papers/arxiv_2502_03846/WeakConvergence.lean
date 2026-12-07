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

public import Papers.arxiv_2502_03846.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Weak Convergence, Continuous Convergence, and AUI (`arXiv:2502.03846`)

General convergence machinery for random probability measures and random integrands in
`arXiv:2502.03846` (*On the large-sample limits of some Bayesian model evaluation statistics*),
verified under standard Lean axioms:

- **Gibbs and power posterior dichotomy**: every `gibbsPosterior` and `powerPosterior` is either
  `0` or a probability measure, and almost-sure weak convergence to a probability measure upgrades
  `(Q n ω)` to probability measures eventually in `n` almost surely.
- **Countable test-function equivalence**: on second-countable pseudo-metric spaces, almost-sure
  weak convergence (`∀ f : Θ →ᵇ ℝ, ∀ᵐ ω, ...`) is equivalent to pathwise weak convergence on a
  single full-measure event (`∀ᵐ ω, ∀ f : Θ →ᵇ ℝ, ...`).
- **Posterior consistency and Dirac weak convergence**: equivalence between almost-sure weak
  convergence to `Measure.dirac θ₀` and concentration `Q n ω (closedBall θ₀ ε) → 1`, together
  with the Dirac continuous mapping and evaluation identities.
- **Continuous convergence characterization**: equivalence between continuous convergence and
  continuity of the limit together with uniform convergence on compact sets, plus hemicompact
  almost-sure reduction.
- **Stochastic Feinberg dominated convergence**: integrability of the limit and almost-sure
  convergence `∫ f n ω θ ∂(Q n ω) → ∫ f₀ θ ∂Q₀` under almost-sure weak convergence, continuous
  convergence, and asymptotic uniform integrability.
- **Practical criteria for AUI**: Bochner tail-integral bridge, domination, scalar multiples,
  uniform boundedness, dominated `limsup` / `Tendsto` criteria, and `L^q` moment bounds.

## Main declarations

- `Papers.arxiv_2502_03846.gibbsPosterior_eq_zero_or_isProbabilityMeasure`,
  `Papers.arxiv_2502_03846.eventually_isProbabilityMeasure_of_asWeaklyConvergent`
- `Papers.arxiv_2502_03846.asWeaklyConvergent_iff_ae_forall_integral_tendsto`
- `Papers.arxiv_2502_03846.asWeaklyConvergent_dirac_iff_tendsto_closedBall`,
  `Papers.arxiv_2502_03846.asWeaklyConvergent_dirac_of_tendsto_ae`,
  `Papers.arxiv_2502_03846.tendsto_integral_dirac_of_asContinuousConverges`
- `Papers.arxiv_2502_03846.ContinuousConverges.continuous_limit`,
  `Papers.arxiv_2502_03846.continuousConverges_iff_continuous_and_tendstoUniformlyOn`,
  `Papers.arxiv_2502_03846.asContinuousConverges_iff_continuous_and_tendstoUniformlyOn`
- `Papers.arxiv_2502_03846.tendsto_integral_of_continuousConverges_of_isAUI`,
  `Papers.arxiv_2502_03846.thm1_feinberg`,
  `Papers.arxiv_2502_03846.thm1_feinberg_powerPosterior`
- `Papers.arxiv_2502_03846.asAUI_of_ae_bdd`,
  `Papers.arxiv_2502_03846.asAUI_of_dominated_limsup`,
  `Papers.arxiv_2502_03846.asAUI_rpow_of_limsup_lintegral_lt_top`,
  `Papers.arxiv_2502_03846.asAUI_pow_of_limsup_lintegral_lt_top`,
  `Papers.arxiv_2502_03846.asAUI_of_limsup_lintegral_rpow_lt_top`

## Source correspondence

- `main.tex` (`arXiv:2502.03846`):
  - Section 1.2 (Eq. (1), lines 278–297) and
    Section 2.1 (Proposition 1, Eq. (9), lines 413–416).
  - Section 2.2 (Theorem 1, lines 443–524).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Metric TopologicalSpace
open scoped Topology ENNReal NNReal BigOperators BoundedContinuousFunction

namespace Papers.arxiv_2502_03846

private lemma probReal_compl_eq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {s : Set α} (hs : MeasurableSet s) :
    μ.real sᶜ = 1 - μ.real s := by
  rw [measureReal_compl hs, probReal_univ]

private lemma integral_abs_le_add_compl {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {h : α → ℝ} (hh : Integrable h μ) {s : Set α} (hs : MeasurableSet s)
    {a b : ℝ} (h_in : ∀ x ∈ s, |h x| ≤ a) (h_out : ∀ x, |h x| ≤ b) (ha : 0 ≤ a) :
    |∫ x, h x ∂μ| ≤ a + b * (1 - μ.real s) := by
  have hnorm : |∫ x, h x ∂μ| ≤ ∫ x, |h x| ∂μ := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm h
  have hind : Integrable (fun x ↦ b * sᶜ.indicator 1 x) μ :=
    Integrable.const_mul ((integrable_indicator_iff hs.compl).mpr
      (integrable_const (1 : ℝ)).integrableOn) b
  have hpt : ∀ x, |h x| ≤ a + b * sᶜ.indicator 1 x := fun x ↦ by
    by_cases hx : x ∈ s
    · simp [hx, h_in x hx]
    · have : x ∈ sᶜ := hx
      simp only [indicator_of_mem this, Pi.one_apply, mul_one]
      linarith [h_out x]
  have hint_le : ∫ x, |h x| ∂μ ≤ a + b * (1 - μ.real s) := by
    have hnorm_int : Integrable (fun x ↦ |h x|) μ := by simpa [Real.norm_eq_abs] using hh.norm
    calc ∫ x, |h x| ∂μ ≤ ∫ x, (a + b * sᶜ.indicator 1 x) ∂μ :=
          integral_mono hnorm_int ((integrable_const a).add hind) hpt
      _ = a + b * μ.real sᶜ := by
          rw [integral_add (integrable_const a) hind, integral_const, probReal_univ, smul_eq_mul,
            one_mul, integral_const_mul, integral_indicator_one hs.compl]
      _ = a + b * (1 - μ.real s) := by rw [probReal_compl_eq μ hs]
  exact hnorm.trans hint_le

/-! ### 1. Gibbs and power posterior probability-measure dichotomy -/

/-- For any prior `π₀` and potential `Φ`, `gibbsPosterior π₀ Φ` is either `0` or a probability
measure. -/
theorem gibbsPosterior_eq_zero_or_isProbabilityMeasure {Θ : Type*} [MeasurableSpace Θ]
    (π₀ : Measure Θ) (Φ : Θ → ℝ) :
    ProbabilityTheory.gibbsPosterior π₀ Φ = 0 ∨
      IsProbabilityMeasure (ProbabilityTheory.gibbsPosterior π₀ Φ) := by
  by_cases hZ : 0 < ProbabilityTheory.gibbsPartition π₀ Φ
  · right
    have : NeZero π₀ := ⟨fun h0 ↦ by
      rw [h0, ProbabilityTheory.gibbsPartition_eq_integral, integral_zero_measure] at hZ
      exact lt_irrefl 0 hZ⟩
    have hInt : Integrable (fun θ ↦ Real.exp (-Φ θ)) π₀ :=
      Integrable.of_integral_ne_zero
        (ProbabilityTheory.gibbsPartition_eq_integral π₀ Φ ▸ hZ.ne')
    exact ProbabilityTheory.isProbabilityMeasure_gibbsPosterior hInt
  · left
    have hZ_nn : 0 ≤ ProbabilityTheory.gibbsPartition π₀ Φ := by
      rw [ProbabilityTheory.gibbsPartition_eq_integral]
      exact integral_nonneg fun _ ↦ Real.exp_nonneg _
    have hZ_zero : ProbabilityTheory.gibbsPartition π₀ Φ = 0 := le_antisymm (not_lt.mp hZ) hZ_nn
    refine Measure.ext fun s hs ↦ ?_
    simp [ProbabilityTheory.gibbsPosterior_apply _ _ hs, ProbabilityTheory.gibbsDensity_apply,
      hZ_zero]

/-- Every generalized power posterior `powerPosterior π₀ p X β n ω` is either `0` or a probability
measure. -/
theorem powerPosterior_eq_zero_or_isProbabilityMeasure {Ω E Θ : Type*} [MeasurableSpace Θ]
    (π₀ : Measure Θ) (p : E → Θ → ℝ) (X : ℕ → Ω → E) (β : ℕ → ℝ) (n : ℕ) (ω : Ω) :
    powerPosterior π₀ p X β n ω = 0 ∨
      IsProbabilityMeasure (powerPosterior π₀ p X β n ω) := by
  rw [powerPosterior_def]
  exact gibbsPosterior_eq_zero_or_isProbabilityMeasure _ _

/-- Every rescaled Gibbs posterior `rescaledGibbsPosterior π₀ η γ u n` is either `0` or a
probability measure. -/
theorem rescaledGibbsPosterior_eq_zero_or_isProbabilityMeasure {Θ : Type*} [MeasurableSpace Θ]
    (π₀ : Measure Θ) (η : ℝ → ℝ) (γ : ℕ → ℝ) (u : ℕ → Θ → ℝ) (n : ℕ) :
    rescaledGibbsPosterior π₀ η γ u n = 0 ∨
      IsProbabilityMeasure (rescaledGibbsPosterior π₀ η γ u n) := by
  rw [rescaledGibbsPosterior_def]
  exact gibbsPosterior_eq_zero_or_isProbabilityMeasure _ _

/-- If `(Q n ω)` satisfies the zero-or-probability dichotomy and converges `P`-almost surely
weakly to a probability measure `Q₀`, then almost surely `Q n ω` is eventually a probability
measure. -/
theorem eventually_isProbabilityMeasure_of_asWeaklyConvergent
    {Ω Θ : Type*} [MeasurableSpace Ω] [TopologicalSpace Θ] [MeasurableSpace Θ]
    {P : Measure Ω} {Q : ℕ → Ω → Measure Θ} {Q₀ : Measure Θ} [IsProbabilityMeasure Q₀]
    (hw : AsWeaklyConvergent P Q Q₀)
    (hdich : ∀ n ω, Q n ω = 0 ∨ IsProbabilityMeasure (Q n ω)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, IsProbabilityMeasure (Q n ω) := by
  rw [asWeaklyConvergent_iff] at hw
  filter_upwards [hw (BoundedContinuousFunction.const Θ (1 : ℝ))] with ω hω
  have hQ₀ : ∫ θ : Θ, (BoundedContinuousFunction.const Θ (1 : ℝ)) θ ∂Q₀ = 1 := by simp
  rw [hQ₀] at hω
  filter_upwards [(tendsto_order.mp hω).1 0 zero_lt_one] with n hn
  refine (hdich n ω).resolve_left fun hzero ↦ ?_
  rw [hzero, integral_zero_measure] at hn
  exact lt_irrefl 0 hn

/-- If `(powerPosterior π₀ p X β)` converges `P`-almost surely weakly to a probability measure
`Q₀`, then almost surely `powerPosterior π₀ p X β n ω` is eventually a probability measure. -/
theorem eventually_isProbabilityMeasure_powerPosterior_of_asWeaklyConvergent
    {Ω E Θ : Type*} [MeasurableSpace Ω] [TopologicalSpace Θ] [MeasurableSpace Θ]
    {P : Measure Ω} {π₀ : Measure Θ} {p : E → Θ → ℝ} {X : ℕ → Ω → E} {β : ℕ → ℝ}
    {Q₀ : Measure Θ} [IsProbabilityMeasure Q₀]
    (hw : AsWeaklyConvergent P (powerPosterior π₀ p X β) Q₀) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, IsProbabilityMeasure (powerPosterior π₀ p X β n ω) :=
  eventually_isProbabilityMeasure_of_asWeaklyConvergent hw fun n ω ↦
    powerPosterior_eq_zero_or_isProbabilityMeasure π₀ p X β n ω

/-! ### 2. Countable test-function equivalence for almost-sure weak convergence -/

private noncomputable def basisUnionComplTest {Θ : Type*} [PseudoMetricSpace Θ]
    [SecondCountableTopology Θ] (T : Finset ↥(countableBasis Θ)) (m : ℕ) : Θ →ᵇ ℝ :=
  let ti := thickenedIndicator (δ := (1 : ℝ) / ((m : ℝ) + 1)) (by positivity)
    (⋃ b ∈ T, (b : Set Θ))ᶜ
  BoundedContinuousFunction.ofNormedAddCommGroup (fun θ ↦ (ti θ : ℝ))
    (NNReal.continuous_coe.comp ti.continuous) 1 fun θ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
      exact NNReal.coe_le_one.mpr (thickenedIndicator_le_one _ _ θ)

private lemma limsup_measureReal_compl_le_of_tendsto_basisUnionComplTest
    {Θ : Type*} [PseudoMetricSpace Θ] [SecondCountableTopology Θ]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    {μs : ℕ → ProbabilityMeasure Θ} {μ : ProbabilityMeasure Θ}
    (T : Finset ↥(countableBasis Θ))
    (hT : ∀ m : ℕ, Tendsto (fun n ↦ ∫ θ, basisUnionComplTest T m θ ∂(μs n : Measure Θ)) atTop
      (𝓝 (∫ θ, basisUnionComplTest T m θ ∂(μ : Measure Θ)))) :
    limsup (fun n ↦ (μs n : Measure Θ).real (⋃ b ∈ T, (b : Set Θ))ᶜ) atTop ≤
      (μ : Measure Θ).real (⋃ b ∈ T, (b : Set Θ))ᶜ := by
  set s : Set Θ := (⋃ b ∈ T, (b : Set Θ))ᶜ
  have hs_closed : IsClosed s :=
    isClosed_compl_iff.mpr (isOpen_biUnion fun b _ ↦ (isBasis_countableBasis Θ).isOpen b.2)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have key₁ : Tendsto (fun m : ℕ ↦ ∫ θ, basisUnionComplTest T m θ ∂(μ : Measure Θ)) atTop
      (𝓝 ((μ : Measure Θ).real s)) :=
    tendsto_integral_thickenedIndicator_of_isClosed (μ : Measure Θ) hs_closed
      (δs := fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) (fun _ ↦ by positivity)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (key₁.eventually_lt_const
      (by linarith : (μ : Measure Θ).real s < (μ : Measure Θ).real s + ε / 2))
  have ev_near : ∀ᶠ n in atTop,
      (μs n : Measure Θ).real s ≤
        ∫ θ, basisUnionComplTest T M θ ∂(μ : Measure Θ) + ε / 2 := by
    refine ((hT M).eventually_le_const (by linarith)).mono fun n hn ↦ le_trans ?_ hn
    rw [← integral_indicator_one hs_closed.measurableSet]
    refine integral_mono ((integrable_indicator_iff hs_closed.measurableSet).mpr
      (integrable_const _).integrableOn) (BoundedContinuousFunction.integrable _ _) fun θ ↦ ?_
    by_cases hθ : θ ∈ s
    · rw [indicator_of_mem hθ, Pi.one_apply]
      change (1 : ℝ) ≤
        (thickenedIndicator (δ := (1 : ℝ) / ((M : ℝ) + 1)) (by positivity) s θ : ℝ)
      rw [thickenedIndicator_one _ s hθ, NNReal.coe_one]
    · simp [hθ, basisUnionComplTest]
  refine (Filter.limsup_le_of_le (isCoboundedUnder_le_of_le atTop (x := 0) (by simp))
    ev_near).trans ?_
  linarith [hM M le_rfl]

/-- On a second-countable pseudo-metric space `Θ`, there is a countable family `𝓕` of bounded
continuous functions determining weak convergence of sequences of probability measures. -/
theorem exists_countable_bcf_tendsto_probabilityMeasure_iff
    {Θ : Type*} [PseudoMetricSpace Θ] [SecondCountableTopology Θ]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ] :
    ∃ 𝓕 : Set (Θ →ᵇ ℝ), 𝓕.Countable ∧
      ∀ (μs : ℕ → ProbabilityMeasure Θ) (μ : ProbabilityMeasure Θ),
        Tendsto μs atTop (𝓝 μ) ↔
          ∀ f ∈ 𝓕, Tendsto (fun n ↦ ∫ θ, f θ ∂(μs n : Measure Θ)) atTop
            (𝓝 (∫ θ, f θ ∂(μ : Measure Θ))) := by
  classical
  have : Countable ↥(countableBasis Θ) := (countable_countableBasis Θ).to_subtype
  let 𝓕 : Set (Θ →ᵇ ℝ) :=
    range (fun p : Finset ↥(countableBasis Θ) × ℕ ↦ basisUnionComplTest p.1 p.2)
  refine ⟨𝓕, countable_range _, fun μs μ ↦ ⟨fun h f _ ↦
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h f, fun h ↦ ?_⟩⟩
  refine tendsto_of_forall_isOpen_le_liminf fun G hG ↦ ?_
  refine (le_liminf_iff (isCoboundedUnder_ge_of_le (x := 1) atTop (by simp))
    (by isBoundedDefault)).mpr fun r hr ↦ ?_
  have hbasis_nhds : ∀ u : Set Θ, IsOpen u → ∀ x ∈ u,
      ∃ s ∈ countableBasis Θ, s ∈ 𝓝 x ∧ s ⊆ u := fun u hu x hx ↦ by
    obtain ⟨s, hsB, hxs, hsu⟩ := (isBasis_countableBasis Θ).exists_subset_of_mem_open hx hu
    exact ⟨s, hsB, ((isBasis_countableBasis Θ).isOpen hsB).mem_nhds hxs, hsu⟩
  obtain ⟨T₀, hT₀B, hr_lt, hT₀G⟩ := μ.exists_lt_measure_biUnion_of_isOpen hbasis_nhds hG hr
  let T : Finset ↥(countableBasis Θ) := T₀.attach.image fun b ↦ ⟨b.1, hT₀B b.1 b.2⟩
  have hUT : (⋃ b ∈ T, (b : Set Θ)) = ⋃ t ∈ T₀, t := by
    refine Subset.antisymm (iUnion₂_subset fun b hb x hxb ↦ ?_)
      (iUnion₂_subset fun t ht x hxt ↦ ?_)
    · rcases Finset.mem_image.mp hb with ⟨a, _, rfl⟩
      exact mem_iUnion₂.mpr ⟨a.1, a.2, hxb⟩
    · exact mem_iUnion₂.mpr ⟨⟨t, hT₀B t ht⟩,
        Finset.mem_image.mpr ⟨⟨t, ht⟩, Finset.mem_attach _ _, rfl⟩, hxt⟩
  have hlim := limsup_measureReal_compl_le_of_tendsto_basisUnionComplTest
    (μs := μs) (μ := μ) T fun m ↦ h _ ⟨(T, m), rfl⟩
  have hU_open : IsOpen (⋃ b ∈ T, (b : Set Θ)) :=
    isOpen_biUnion fun b _ ↦ (isBasis_countableBasis Θ).isOpen b.2
  have hr_real : (r : ℝ) < (μ : Measure Θ).real (⋃ b ∈ T, (b : Set Θ)) := by
    rw [hUT]; exact mod_cast hr_lt
  have hcompl_μ :=
    probReal_compl_eq (μ : Measure Θ) hU_open.measurableSet (s := ⋃ b ∈ T, (b : Set Θ))
  have hev_compl : ∀ᶠ n in atTop,
      (μs n : Measure Θ).real (⋃ b ∈ T, (b : Set Θ))ᶜ < 1 - (r : ℝ) :=
    eventually_lt_of_limsup_lt (lt_of_le_of_lt hlim (by linarith))
      ⟨1, eventually_map.mpr (Eventually.of_forall fun _ ↦ measureReal_le_one)⟩
  filter_upwards [hev_compl] with n hn
  have hcompl_n := probReal_compl_eq (μs n : Measure Θ) hU_open.measurableSet
    (s := ⋃ b ∈ T, (b : Set Θ))
  have hr_n : (r : ℝ) < (μs n : Measure Θ).real (⋃ b ∈ T, (b : Set Θ)) := by linarith
  have hr_nn : r < μs n (⋃ b ∈ T, (b : Set Θ)) := by
    rw [← NNReal.coe_lt_coe]
    simpa [Measure.real, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using hr_n
  exact hr_nn.trans_le ((μs n).apply_mono (hUT.trans_subset hT₀G))

/-- On a second-countable pseudo-metric space, if almost surely `Q n ω` is eventually a
probability measure, then `AsWeaklyConvergent P Q Q₀` is equivalent to pathwise weak convergence
on a single `P`-full event. -/
theorem asWeaklyConvergent_iff_ae_forall_integral_tendsto
    {Ω Θ : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Θ] [SecondCountableTopology Θ]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    {P : Measure Ω} {Q : ℕ → Ω → Measure Θ} {Q₀ : Measure Θ} [IsProbabilityMeasure Q₀]
    (hQ : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, IsProbabilityMeasure (Q n ω)) :
    AsWeaklyConvergent P Q Q₀ ↔
      ∀ᵐ ω ∂P, ∀ f : Θ →ᵇ ℝ,
        Tendsto (fun n ↦ ∫ θ, f θ ∂(Q n ω)) atTop (𝓝 (∫ θ, f θ ∂Q₀)) := by
  classical
  rw [asWeaklyConvergent_iff]
  refine ⟨fun hw ↦ ?_, fun h f ↦ h.mono fun _ hω ↦ hω f⟩
  obtain ⟨𝓕, h𝓕_count, h𝓕_iff⟩ := exists_countable_bcf_tendsto_probabilityMeasure_iff (Θ := Θ)
  have : Countable ↥𝓕 := h𝓕_count.to_subtype
  let μ₀ : ProbabilityMeasure Θ := ⟨Q₀, inferInstance⟩
  filter_upwards [hQ, ae_all_iff.mpr fun f : ↥𝓕 ↦ hw f.1] with ω hωQ hω𝓕 f
  let μs : ℕ → ProbabilityMeasure Θ := fun n ↦
    if h : IsProbabilityMeasure (Q n ω) then ⟨Q n ω, h⟩ else μ₀
  have hμs_eq : ∀ᶠ n in atTop, (μs n : Measure Θ) = Q n ω :=
    hωQ.mono fun n hn ↦ by simp [μs, hn]
  have hμs : Tendsto μs atTop (𝓝 μ₀) := (h𝓕_iff μs μ₀).mpr fun g hg ↦
    (hω𝓕 ⟨g, hg⟩).congr' (hμs_eq.mono fun _ hn ↦ by dsimp only; rw [hn])
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμs f).congr'
    (hμs_eq.mono fun _ hn ↦ by dsimp only; rw [hn])

/-- Bridge between `AsWeaklyConvergent` and almost-sure convergence in `ProbabilityMeasure Θ` on a
second-countable pseudo-metric space. -/
theorem asWeaklyConvergent_coe_probabilityMeasure_iff
    {Ω Θ : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Θ] [SecondCountableTopology Θ]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    {P : Measure Ω} (μs : ℕ → Ω → ProbabilityMeasure Θ) (μ₀ : ProbabilityMeasure Θ) :
    AsWeaklyConvergent P (fun n ω ↦ (μs n ω : Measure Θ)) (μ₀ : Measure Θ) ↔
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ μs n ω) atTop (𝓝 μ₀) := by
  have hQ : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, IsProbabilityMeasure ((μs n ω : Measure Θ)) :=
    Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ inferInstance
  rw [asWeaklyConvergent_iff_ae_forall_integral_tendsto hQ]
  simp_rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]

/-! ### 3. Posterior consistency and Dirac weak convergence -/

private noncomputable def closedBallTent {Θ : Type*} [PseudoMetricSpace Θ]
    (θ₀ : Θ) {ε : ℝ} (hε : 0 < ε) : Θ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun θ ↦ max 0 (1 - ε⁻¹ * dist θ θ₀))
    (continuous_const.max
      (continuous_const.sub (continuous_const.mul (continuous_id.dist continuous_const))))
    1 fun θ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one
        (by linarith [mul_nonneg (inv_nonneg.mpr hε.le) (dist_nonneg (x := θ) (y := θ₀))])

/-- Posterior consistency in closed balls is equivalent to almost-sure weak convergence to the
Dirac mass `Measure.dirac θ₀` (real-valued measure formulation). -/
theorem asWeaklyConvergent_dirac_iff_tendsto_closedBall
    {Ω Θ : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Θ]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    {P : Measure Ω} {Q : ℕ → Ω → Measure Θ} {θ₀ : Θ}
    (hQ : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, IsProbabilityMeasure (Q n ω)) :
    AsWeaklyConvergent P Q (Measure.dirac θ₀) ↔
      ∀ ε > 0, ∀ᵐ ω ∂P, Tendsto (fun n ↦ (Q n ω).real (closedBall θ₀ ε)) atTop (𝓝 1) := by
  rw [asWeaklyConvergent_iff]
  constructor
  · intro hw ε hε
    let g : Θ →ᵇ ℝ := closedBallTent θ₀ hε
    have hg_dirac : ∫ θ, g θ ∂(Measure.dirac θ₀) = 1 := by
      rw [integral_dirac' g θ₀ g.continuous.measurable.stronglyMeasurable]
      simp [g, closedBallTent]
    have hg_le : ∀ θ : Θ, g θ ≤ (closedBall θ₀ ε).indicator 1 θ := fun θ ↦ by
      by_cases hθ : θ ∈ closedBall θ₀ ε
      · simp [hθ, g, closedBallTent,
          mul_nonneg (inv_nonneg.mpr hε.le) (dist_nonneg (x := θ) (y := θ₀))]
      · rw [indicator_of_notMem hθ]
        rw [mem_closedBall, not_le] at hθ
        have : 1 < ε⁻¹ * dist θ θ₀ := by
          rw [← inv_mul_cancel₀ hε.ne']; exact mul_lt_mul_of_pos_left hθ (inv_pos.mpr hε)
        simpa [g, closedBallTent] using this.le
    filter_upwards [hQ, hw g] with ω hωQ hωg
    rw [hg_dirac] at hωg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hωg tendsto_const_nhds ?_
      (hωQ.mono fun _ _ ↦ measureReal_le_one)
    filter_upwards [hωQ] with n hn
    rw [← integral_indicator_one isClosed_closedBall.measurableSet]
    exact integral_mono (BoundedContinuousFunction.integrable _ _)
      ((integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
        (integrable_const _).integrableOn) hg_le
  · intro hball f
    have hseq : ∀ᵐ ω ∂P, ∀ k : ℕ,
        Tendsto (fun n ↦ (Q n ω).real (closedBall θ₀ (1 / ((k : ℝ) + 1)))) atTop (𝓝 1) :=
      ae_all_iff.mpr fun k ↦ hball (1 / ((k : ℝ) + 1)) (by positivity)
    rw [integral_dirac' f θ₀ f.continuous.measurable.stronglyMeasurable]
    filter_upwards [hQ, hseq] with ω hωQ hωk
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨r, hr_pos, hr⟩ :=
      Metric.continuousAt_iff.mp f.continuous.continuousAt (δ / 2) (half_pos hδ)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr_pos
    set ε : ℝ := 1 / ((k : ℝ) + 1)
    have hcompl : Tendsto (fun n ↦ (2 * ‖f‖) * (1 - (Q n ω).real (closedBall θ₀ ε)))
        atTop (𝓝 0) := by
      simpa [ε] using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hωk k)).const_mul (2 * ‖f‖)
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hωQ.and ((tendsto_order.mp hcompl).2 (δ / 2) (half_pos hδ)))
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hn_prob, hn_tail⟩ := hN n hn
    have hdiff_int : Integrable (fun θ ↦ f θ - f θ₀) (Q n ω) :=
      (BoundedContinuousFunction.integrable (Q n ω) f).sub (integrable_const (f θ₀))
    have hsub : ∫ θ, f θ ∂(Q n ω) - f θ₀ = ∫ θ, (f θ - f θ₀) ∂(Q n ω) := by
      rw [integral_sub (BoundedContinuousFunction.integrable _ _) (integrable_const _),
        integral_const, probReal_univ, one_smul]
    rw [Real.dist_eq, hsub]
    have hbound := integral_abs_le_add_compl hdiff_int
      (isClosed_closedBall (x := θ₀) (ε := ε)).measurableSet
      (a := δ / 2) (b := 2 * ‖f‖)
      (fun θ hθ ↦ (Real.dist_eq (f θ) (f θ₀) ▸ hr ((mem_closedBall.mp hθ).trans_lt hk)).le)
      (fun θ ↦ by
        have h1 : |f θ| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm θ
        have h2 : |f θ₀| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm θ₀
        linarith [abs_sub (f θ) (f θ₀)])
      (half_pos hδ).le
    linarith

/-- Posterior consistency in closed balls (`ℝ≥0∞`-valued measure formulation) is equivalent to
almost-sure weak convergence to `Measure.dirac θ₀`. -/
theorem asWeaklyConvergent_dirac_iff_tendsto_measure_closedBall
    {Ω Θ : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Θ]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    {P : Measure Ω} {Q : ℕ → Ω → Measure Θ} {θ₀ : Θ}
    (hQ : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, IsProbabilityMeasure (Q n ω)) :
    AsWeaklyConvergent P Q (Measure.dirac θ₀) ↔
      ∀ ε > 0, ∀ᵐ ω ∂P, Tendsto (fun n ↦ Q n ω (closedBall θ₀ ε)) atTop (𝓝 1) := by
  rw [asWeaklyConvergent_dirac_iff_tendsto_closedBall hQ]
  refine forall₂_congr fun ε _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [hQ, h] with ω hωQ hω
    have h1 := ENNReal.tendsto_ofReal hω
    rw [ENNReal.ofReal_one] at h1
    exact h1.congr' (hωQ.mono fun _ _ ↦ ofReal_measureReal)
  · filter_upwards [h] with ω hω
    have h1 := (ENNReal.tendsto_toReal (by simp : (1 : ℝ≥0∞) ≠ ⊤)).comp hω
    simpa [Measure.real, Function.comp_def] using h1

/-- Open-ball posterior consistency is equivalent to almost-sure weak convergence to
`Measure.dirac θ₀`. -/
theorem asWeaklyConvergent_dirac_iff_tendsto_ball
    {Ω Θ : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Θ]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    {P : Measure Ω} {Q : ℕ → Ω → Measure Θ} {θ₀ : Θ}
    (hQ : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, IsProbabilityMeasure (Q n ω)) :
    AsWeaklyConvergent P Q (Measure.dirac θ₀) ↔
      ∀ ε > 0, ∀ᵐ ω ∂P, Tendsto (fun n ↦ (Q n ω).real (ball θ₀ ε)) atTop (𝓝 1) := by
  rw [asWeaklyConvergent_dirac_iff_tendsto_closedBall hQ]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · filter_upwards [hQ, h (ε / 2) (half_pos hε)] with ω hωQ hω
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hω tendsto_const_nhds
      (hωQ.mono fun _ _ ↦ measureReal_mono (closedBall_subset_ball (half_lt_self hε)))
      (hωQ.mono fun _ _ ↦ measureReal_le_one)
  · filter_upwards [hQ, h ε hε] with ω hωQ hω
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hω tendsto_const_nhds
      (hωQ.mono fun _ _ ↦ measureReal_mono ball_subset_closedBall)
      (hωQ.mono fun _ _ ↦ measureReal_le_one)

/-- Almost-sure convergence `θs n ω → θ₀` implies almost-sure weak convergence of the Dirac
measures `Measure.dirac (θs n ω)` to `Measure.dirac θ₀`. -/
theorem asWeaklyConvergent_dirac_of_tendsto_ae
    {Ω Θ : Type*} [MeasurableSpace Ω] [TopologicalSpace Θ]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    {P : Measure Ω} {θs : ℕ → Ω → Θ} {θ₀ : Θ}
    (hθs : ∀ᵐ ω ∂P, Tendsto (fun n ↦ θs n ω) atTop (𝓝 θ₀)) :
    AsWeaklyConvergent P (fun n ω ↦ Measure.dirac (θs n ω)) (Measure.dirac θ₀) := by
  rw [asWeaklyConvergent_iff]
  intro f
  have hsm : StronglyMeasurable f := f.continuous.measurable.stronglyMeasurable
  filter_upwards [hθs] with ω hω
  simp_rw [integral_dirac' f _ hsm]
  exact f.continuous.continuousAt.tendsto.comp hω

/-- If `θs n ω → θ₀` almost surely and `f` continuously converges to `f₀` almost surely, then
`f n ω (θs n ω) → f₀ θ₀` almost surely. -/
theorem tendsto_eval_of_asContinuousConverges
    {Ω Θ : Type*} [MeasurableSpace Ω] [TopologicalSpace Θ]
    {P : Measure Ω} {θs : ℕ → Ω → Θ} {θ₀ : Θ} {f : ℕ → Ω → Θ → ℝ} {f₀ : Θ → ℝ}
    (hθs : ∀ᵐ ω ∂P, Tendsto (fun n ↦ θs n ω) atTop (𝓝 θ₀))
    (hcc : AsContinuousConverges P f f₀) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ f n ω (θs n ω)) atTop (𝓝 (f₀ θ₀)) := by
  rw [asContinuousConverges_iff] at hcc
  filter_upwards [hθs, hcc] with ω hω hccω
  exact (continuousConverges_iff _ _).mp hccω θ₀ (fun n ↦ θs n ω) hω

/-- Dirac-measure integral formulation of almost-sure continuous evaluation convergence: if
`θs n ω → θ₀` almost surely and `f` continuously converges to `f₀` almost surely, then
`∫ θ, f n ω θ ∂(Measure.dirac (θs n ω)) → ∫ θ, f₀ θ ∂(Measure.dirac θ₀)` almost surely. -/
theorem tendsto_integral_dirac_of_asContinuousConverges
    {Ω Θ : Type*} [MeasurableSpace Ω] [TopologicalSpace Θ]
    [MeasurableSpace Θ] [MeasurableSingletonClass Θ]
    {P : Measure Ω} {θs : ℕ → Ω → Θ} {θ₀ : Θ} {f : ℕ → Ω → Θ → ℝ} {f₀ : Θ → ℝ}
    (hθs : ∀ᵐ ω ∂P, Tendsto (fun n ↦ θs n ω) atTop (𝓝 θ₀))
    (hcc : AsContinuousConverges P f f₀) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ∫ θ, f n ω θ ∂(Measure.dirac (θs n ω))) atTop
      (𝓝 (∫ θ, f₀ θ ∂(Measure.dirac θ₀))) := by
  filter_upwards [tendsto_eval_of_asContinuousConverges hθs hcc] with ω hω
  simpa [integral_dirac] using hω

/-! ### 4. Continuous convergence and compact uniform convergence -/

private noncomputable def padSubseq {Θ : Type*} (m : ℕ → ℕ) (z : ℕ → Θ) (θ : Θ) (n : ℕ) : Θ := by
  classical
  exact if h : ∃ j, m j = n then z h.choose else θ

private lemma padSubseq_apply_eq {Θ : Type*} {m : ℕ → ℕ} (hm : StrictMono m)
    (z : ℕ → Θ) (θ : Θ) (j : ℕ) :
    padSubseq m z θ (m j) = z j := by
  classical
  simp only [padSubseq]
  split_ifs with hex
  · exact congrArg z (hm.injective hex.choose_spec)
  · exact False.elim (hex ⟨j, rfl⟩)

private lemma tendsto_padSubseq {Θ : Type*} [TopologicalSpace Θ] {m : ℕ → ℕ} (hm : StrictMono m)
    {z : ℕ → Θ} {θ : Θ} (hz : Tendsto z atTop (𝓝 θ)) :
    Tendsto (padSubseq m z θ) atTop (𝓝 θ) := by
  classical
  rw [_root_.tendsto_nhds]
  intro U hU hθU
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hz (hU.mem_nhds hθU))
  refine eventually_atTop.mpr ⟨m J, fun n hn ↦ ?_⟩
  simp only [padSubseq]
  split_ifs with hex
  · exact hJ hex.choose (hm.le_iff_le.mp (hex.choose_spec.symm ▸ hn))
  · exact hθU

/-- If `f` continuously converges to `f₀` on a pseudo-metric space `Θ`, then `f₀` is
continuous. -/
theorem ContinuousConverges.continuous_limit {Θ : Type*} [PseudoMetricSpace Θ]
    {f : ℕ → Θ → ℝ} {f₀ : Θ → ℝ} (hcc : ContinuousConverges f f₀) :
    Continuous f₀ := by
  rw [continuousConverges_iff] at hcc
  rw [continuous_iff_seqContinuous]
  intro x θ hx
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra! hnot
  choose k hk_ge hk_dist using fun j : ℕ ↦ hnot j
  let z : ℕ → Θ := fun j ↦ x (k j)
  have hz : Tendsto z atTop (𝓝 θ) := hx.comp (tendsto_atTop_mono hk_ge tendsto_id)
  choose M hM using fun j : ℕ ↦ Metric.tendsto_atTop.mp
    (hcc (z j) (fun _ ↦ z j) tendsto_const_nhds) (ε / 2) (half_pos hε)
  let m : ℕ → ℕ := Nat.rec (M 0) fun j prev ↦ max (prev + 1) (M (j + 1))
  have hm_strict : StrictMono m := strictMono_nat_of_lt_succ fun j ↦
    Nat.lt_of_succ_le (le_max_left (m j + 1) (M (j + 1)))
  have hm_ge : ∀ j, M j ≤ m j := fun j ↦ by
    cases j with
    | zero => exact le_rfl
    | succ j => exact le_max_right (m j + 1) (M (j + 1))
  have hlim_sub : Tendsto (fun j ↦ f (m j) (z j)) atTop (𝓝 (f₀ θ)) := by
    have hconv := (hcc θ (padSubseq m z θ) (tendsto_padSubseq hm_strict hz)).comp
      hm_strict.tendsto_atTop
    simpa [Function.comp_def, padSubseq_apply_eq hm_strict] using hconv
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp hlim_sub (ε / 2) (half_pos hε)
  have h1 : dist (f (m J) (z J)) (f₀ θ) < ε / 2 := hJ J le_rfl
  have h2 : dist (f (m J) (z J)) (f₀ (z J)) < ε / 2 := hM J (m J) (hm_ge J)
  have h3 : ε ≤ dist (f₀ (z J)) (f₀ θ) := hk_dist J
  have htri := dist_triangle (f₀ (z J)) (f (m J) (z J)) (f₀ θ)
  rw [dist_comm (f₀ (z J)) (f (m J) (z J))] at htri
  linarith

/-- On a pseudo-metric space, `ContinuousConverges f f₀` is equivalent to continuity of `f₀`
together with uniform convergence of `f` to `f₀` on every compact subset `K`. -/
theorem continuousConverges_iff_continuous_and_tendstoUniformlyOn
    {Θ : Type*} [PseudoMetricSpace Θ] {f : ℕ → Θ → ℝ} {f₀ : Θ → ℝ} :
    ContinuousConverges f f₀ ↔
      Continuous f₀ ∧ ∀ K : Set Θ, IsCompact K → TendstoUniformlyOn f f₀ atTop K := by
  constructor
  · intro hcc
    have hf₀ : Continuous f₀ := hcc.continuous_limit
    rw [continuousConverges_iff] at hcc
    refine ⟨hf₀, fun K hK ↦ ?_⟩
    rw [Metric.tendstoUniformlyOn_iff]
    simp only [eventually_atTop]
    intro ε hε
    by_contra! hnot
    choose n hn_ge y hyK hy_dist using fun j : ℕ ↦ hnot j
    let idx : ℕ → ℕ := Nat.rec 0 fun j prev ↦ max (n prev + 1) (j + 1)
    have hn_idx_strict : StrictMono (fun j ↦ n (idx j)) :=
      strictMono_nat_of_lt_succ fun j ↦
        Nat.lt_of_succ_le ((le_max_left _ _).trans (hn_ge (idx (j + 1))))
    obtain ⟨θ, _, ψ, hψ_strict, hψ_lim⟩ := hK.isSeqCompact fun j ↦ hyK (idx j)
    let m' : ℕ → ℕ := fun j ↦ n (idx (ψ j))
    let z : ℕ → Θ := fun j ↦ y (idx (ψ j))
    have hm'_strict : StrictMono m' := hn_idx_strict.comp hψ_strict
    have hconv_f : Tendsto (fun j ↦ f (m' j) (z j)) atTop (𝓝 (f₀ θ)) := by
      have hconv := (hcc θ (padSubseq m' z θ) (tendsto_padSubseq hm'_strict hψ_lim)).comp
        hm'_strict.tendsto_atTop
      simpa [Function.comp_def, padSubseq_apply_eq hm'_strict, m', z] using hconv
    have hdist_zero : Tendsto (fun j ↦ dist (f₀ (z j)) (f (m' j) (z j))) atTop (𝓝 0) := by
      simpa using (hf₀.continuousAt.tendsto.comp hψ_lim).dist hconv_f
    obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp hdist_zero ε hε
    have hlt : dist (f₀ (z J)) (f (m' J) (z J)) < ε := by
      simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hJ J le_rfl
    exact not_le_of_gt hlt (hy_dist (idx (ψ J)))
  · rintro ⟨hf₀, hunif⟩
    rw [continuousConverges_iff]
    intro θ θs hθs
    have hu := Metric.tendstoUniformlyOn_iff.mp (hunif _ hθs.isCompact_insert_range)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hu (ε / 2) (half_pos hε))
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hf₀.continuousAt.tendsto.comp hθs)
      (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have h1 := hN₁ n ((le_max_left _ _).trans hn) (θs n) (mem_insert_of_mem _ ⟨n, rfl⟩)
    have h2 : dist (f₀ (θs n)) (f₀ θ) < ε / 2 := hN₂ n ((le_max_right _ _).trans hn)
    have htri := dist_triangle (f n (θs n)) (f₀ (θs n)) (f₀ θ)
    rw [dist_comm (f n (θs n)) (f₀ (θs n))] at htri
    linarith

/-- Continuity of `f₀` and almost-sure uniform convergence on compact sets imply
`AsContinuousConverges P f f₀`. -/
theorem asContinuousConverges_of_continuous_of_tendstoUniformlyOn
    {Ω Θ : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Θ]
    {P : Measure Ω} {f : ℕ → Ω → Θ → ℝ} {f₀ : Θ → ℝ}
    (hf₀ : Continuous f₀)
    (hunif : ∀ᵐ ω ∂P, ∀ K : Set Θ, IsCompact K →
      TendstoUniformlyOn (fun n ↦ f n ω) f₀ atTop K) :
    AsContinuousConverges P f f₀ := by
  rw [asContinuousConverges_iff]
  filter_upwards [hunif] with ω hω
  exact continuousConverges_iff_continuous_and_tendstoUniformlyOn.mpr ⟨hf₀, hω⟩

/-- Stochastic continuous convergence equivalence: when `P ≠ 0`, `AsContinuousConverges P f f₀` is
equivalent to continuity of `f₀` together with almost-sure uniform convergence on compact sets. -/
theorem asContinuousConverges_iff_continuous_and_tendstoUniformlyOn
    {Ω Θ : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Θ]
    {P : Measure Ω} [NeZero P] {f : ℕ → Ω → Θ → ℝ} {f₀ : Θ → ℝ} :
    AsContinuousConverges P f f₀ ↔
      Continuous f₀ ∧ ∀ᵐ ω ∂P, ∀ K : Set Θ, IsCompact K →
        TendstoUniformlyOn (fun n ↦ f n ω) f₀ atTop K := by
  refine ⟨fun hcc ↦ ?_, fun ⟨hf₀, hunif⟩ ↦
    asContinuousConverges_of_continuous_of_tendstoUniformlyOn hf₀ hunif⟩
  rw [asContinuousConverges_iff] at hcc
  obtain ⟨ω₀, hω₀⟩ := hcc.exists
  exact ⟨hω₀.continuous_limit, hcc.mono fun _ hω ↦
    (continuousConverges_iff_continuous_and_tendstoUniformlyOn.mp hω).2⟩

/-- Hemicompact reduction: on a locally compact second-countable space `Θ`, compact-by-compact
almost-sure uniform convergence upgrades to uniform convergence on all compact sets on a single
`P`-full event. -/
theorem ae_forall_isCompact_tendstoUniformlyOn_iff
    {Ω Θ : Type*} [MeasurableSpace Ω] [TopologicalSpace Θ]
    [LocallyCompactSpace Θ] [SecondCountableTopology Θ]
    {P : Measure Ω} {f : ℕ → Ω → Θ → ℝ} {f₀ : Θ → ℝ} :
    (∀ᵐ ω ∂P, ∀ K : Set Θ, IsCompact K →
      TendstoUniformlyOn (fun n ↦ f n ω) f₀ atTop K) ↔
      (∀ K : Set Θ, IsCompact K →
        ∀ᵐ ω ∂P, TendstoUniformlyOn (fun n ↦ f n ω) f₀ atTop K) := by
  refine ⟨fun h K hK ↦ h.mono fun _ hω ↦ hω K hK, fun h ↦ ?_⟩
  let K_ex := CompactExhaustion.choice Θ
  filter_upwards [ae_all_iff.mpr fun m ↦ h (K_ex m) (K_ex.isCompact m)] with ω hω K hK
  obtain ⟨m, hm⟩ := K_ex.exists_superset_of_isCompact hK
  exact (hω m).mono hm

/-! ### 5. Stochastic Feinberg dominated convergence -/

private def realClamp (M y : ℝ) : ℝ := max (-M) (min M y)

private lemma lipschitzWith_one_max_min (a b : ℝ) :
    LipschitzWith 1 (fun y : ℝ ↦ max a (min b y)) := by
  simpa using (LipschitzWith.const a).max ((LipschitzWith.const b).min LipschitzWith.id)

private lemma abs_realClamp_le {M : ℝ} (hM : 0 ≤ M) (y : ℝ) : |realClamp M y| ≤ M := by
  rw [realClamp, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma abs_realClamp_le_abs {M : ℝ} (hM : 0 ≤ M) (y : ℝ) : |realClamp M y| ≤ |y| := by
  rw [realClamp, abs_le]
  refine ⟨?_, ?_⟩
  · rcases le_or_gt (-M) (min M y) with h | h
    · rw [max_eq_right h]
      exact le_min (by linarith [abs_nonneg y]) (neg_abs_le y)
    · rw [max_eq_left h.le]
      have : y < -M := by
        by_contra! hy
        exact not_le_of_gt h (le_min (by linarith) hy)
      linarith [neg_abs_le y]
  · exact max_le (by linarith [abs_nonneg y]) ((min_le_right _ _).trans (le_abs_self y))

private lemma abs_sub_realClamp_eq_zero {M y : ℝ} (hy : |y| < M) :
    |y - realClamp M y| = 0 := by
  obtain ⟨h1, h2⟩ := abs_lt.mp hy
  simp [realClamp, min_eq_right h2.le, max_eq_right h1.le]

private lemma abs_sub_realClamp_le_abs {M y : ℝ} (hM : 0 ≤ M) :
    |y - realClamp M y| ≤ |y| := by
  rcases lt_or_ge |y| M with hy | hy
  · rw [abs_sub_realClamp_eq_zero hy]; exact abs_nonneg y
  · rcases le_or_gt 0 y with h0 | h0
    · have hMy : M ≤ y := by rwa [abs_of_nonneg h0] at hy
      rw [realClamp, min_eq_left hMy, max_eq_right (by linarith),
        abs_of_nonneg (sub_nonneg.mpr hMy), abs_of_nonneg h0]
      linarith
    · have hyM : y ≤ -M := by linarith [abs_of_neg h0 ▸ hy]
      rw [realClamp, min_eq_right (by linarith), max_eq_left hyM,
        abs_of_nonpos (by linarith), abs_of_neg h0]
      linarith

/-- Under `IsAUI f Q`, if `Q n` is eventually a probability measure and `f n` is eventually
`AEStronglyMeasurable`, then `f n` is eventually `Q n`-integrable. -/
theorem eventually_integrable_of_isAUI
    {Θ : Type*} [MeasurableSpace Θ] {f : ℕ → Θ → ℝ} {Q : ℕ → Measure Θ}
    (hQ : ∀ᶠ n in atTop, IsProbabilityMeasure (Q n))
    (hf_meas : ∀ᶠ n in atTop, AEStronglyMeasurable (f n) (Q n))
    (haui : IsAUI f Q) :
    ∀ᶠ n in atTop, Integrable (f n) (Q n) := by
  rw [isAUI_iff] at haui
  obtain ⟨δ, hlimsup_lt, hδ_pos⟩ :=
    (((tendsto_order.mp haui).2 1 zero_lt_one).and (eventually_gt_atTop (0 : ℝ))).exists
  filter_upwards [hQ, hf_meas, eventually_lt_of_limsup_lt hlimsup_lt] with n hnQ hfm htail
  refine ⟨hfm, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp_rw [Real.norm_eq_abs]
  have hs : NullMeasurableSet {τ | δ ≤ |f n τ|} (Q n) :=
    hfm.norm.aemeasurable.nullMeasurable measurableSet_Ici
  rw [← Measure.restrict_add_restrict_compl₀ hs, lintegral_add_measure]
  have hcompl : ∫⁻ θ in {τ | δ ≤ |f n τ|}ᶜ, ENNReal.ofReal |f n θ| ∂(Q n) ≤ ENNReal.ofReal δ := by
    calc ∫⁻ θ in {τ | δ ≤ |f n τ|}ᶜ, ENNReal.ofReal |f n θ| ∂(Q n)
        ≤ ∫⁻ _ in {τ | δ ≤ |f n τ|}ᶜ, ENNReal.ofReal δ ∂(Q n) :=
          lintegral_mono_ae ((ae_restrict_mem₀ hs.compl).mono fun _ hθ ↦
            ENNReal.ofReal_le_ofReal (not_le.mp hθ).le)
      _ = ENNReal.ofReal δ * (Q n) {τ | δ ≤ |f n τ|}ᶜ := by
          rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ENNReal.ofReal δ * 1 := by gcongr; exact prob_le_one
      _ = ENNReal.ofReal δ := mul_one _
  exact ENNReal.add_lt_top.mpr
    ⟨htail.trans ENNReal.one_lt_top, hcompl.trans_lt ENNReal.ofReal_lt_top⟩

private lemma exists_open_compact_tight_eventually
    {Θ : Type*} [PseudoMetricSpace Θ] [LocallyCompactSpace Θ] [SecondCountableTopology Θ]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    {Q : ℕ → Measure Θ} {Q₀ : Measure Θ} [IsProbabilityMeasure Q₀]
    (hQ : ∀ᶠ n in atTop, IsProbabilityMeasure (Q n))
    (hw : ∀ g : Θ →ᵇ ℝ, Tendsto (fun n ↦ ∫ θ, g θ ∂(Q n)) atTop (𝓝 (∫ θ, g θ ∂Q₀)))
    {η : ℝ} (hη : 0 < η) :
    ∃ G K : Set Θ, IsOpen G ∧ IsCompact K ∧ G ⊆ K ∧
      ∀ᶠ n in atTop, (Q n).real Gᶜ ≤ η := by
  classical
  let μ₀ : ProbabilityMeasure Θ := ⟨Q₀, inferInstance⟩
  let μs : ℕ → ProbabilityMeasure Θ := fun n ↦
    if h : IsProbabilityMeasure (Q n) then ⟨Q n, h⟩ else μ₀
  have hμs_eq : ∀ᶠ n in atTop, (μs n : Measure Θ) = Q n :=
    hQ.mono fun n hn ↦ by simp [μs, hn]
  have hμs_lim : Tendsto μs atTop (𝓝 μ₀) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun g ↦
      (hw g).congr' (hμs_eq.mono fun _ hn ↦ by dsimp only; rw [hn])
  let K_ex := CompactExhaustion.choice Θ
  let U : ℕ → Set Θ := fun k ↦ interior (K_ex (k + 1))
  have hU_union : ⋃ k, U k = univ := Subset.antisymm (subset_univ _) fun x _ ↦
    let ⟨k, hk⟩ := K_ex.exists_mem x
    mem_iUnion.mpr ⟨k, K_ex.subset_interior_succ k hk⟩
  have hU_lim : Tendsto (fun k ↦ Q₀ (U k)) atTop (𝓝 1) := by
    rw [← measure_univ (μ := Q₀), ← hU_union]
    exact tendsto_measure_iUnion_atTop fun i j hij ↦
      interior_mono (K_ex.subset (Nat.succ_le_succ hij))
  set δ : ℝ := min (η / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hη) (by norm_num)
  have hδ_lt_one : ENNReal.ofReal (1 - δ) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)
  obtain ⟨k, hk⟩ := ((tendsto_order.mp hU_lim).1 _ hδ_lt_one).exists
  have hport := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμs_lim
    (isOpen_interior (s := K_ex (k + 1)))
  have hev_gt : ∀ᶠ n in atTop, ENNReal.ofReal (1 - δ) < (μs n : Measure Θ) (U k) :=
    eventually_lt_of_lt_liminf (lt_of_lt_of_le hk hport)
  refine ⟨U k, K_ex (k + 1), isOpen_interior, K_ex.isCompact (k + 1), interior_subset, ?_⟩
  filter_upwards [hQ, hμs_eq, hev_gt] with n hnQ hneq hngt
  rw [hneq] at hngt
  have h1 : 1 - δ ≤ (Q n).real (U k) := by
    have hle := ENNReal.toReal_mono (measure_ne_top (Q n) (U k)) hngt.le
    rwa [ENNReal.toReal_ofReal (by linarith [min_le_right (η / 2) (1 / 2)]),
      ← Measure.real] at hle
  have hcompl := probReal_compl_eq (Q n) (isOpen_interior (s := K_ex (k + 1))).measurableSet
  have hδ_le : δ ≤ η := (min_le_left _ _).trans (half_le_self hη.le)
  linarith

private lemma tendsto_integral_comp_lipschitz_bdd_of_continuousConverges
    {Θ : Type*} [PseudoMetricSpace Θ] [LocallyCompactSpace Θ] [SecondCountableTopology Θ]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    {Q : ℕ → Measure Θ} {Q₀ : Measure Θ} [IsProbabilityMeasure Q₀]
    {f : ℕ → Θ → ℝ} {f₀ : Θ → ℝ} {φ : ℝ → ℝ} {B : ℝ}
    (hQ : ∀ᶠ n in atTop, IsProbabilityMeasure (Q n))
    (hw : ∀ g : Θ →ᵇ ℝ, Tendsto (fun n ↦ ∫ θ, g θ ∂(Q n)) atTop (𝓝 (∫ θ, g θ ∂Q₀)))
    (hf_meas : ∀ᶠ n in atTop, AEStronglyMeasurable (f n) (Q n))
    (hcc : ContinuousConverges f f₀)
    (hφ_lip : LipschitzWith 1 φ) (hB : 0 < B) (hφ_bdd : ∀ y, |φ y| ≤ B) :
    Tendsto (fun n ↦ ∫ θ, φ (f n θ) ∂(Q n)) atTop (𝓝 (∫ θ, φ (f₀ θ) ∂Q₀)) := by
  obtain ⟨hf₀_cont, hunif⟩ := continuousConverges_iff_continuous_and_tendstoUniformlyOn.mp hcc
  let g₀ : Θ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun θ ↦ φ (f₀ θ)) (hφ_lip.continuous.comp hf₀_cont) B
    fun θ ↦ by simpa [Real.norm_eq_abs] using hφ_bdd (f₀ θ)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h8B : 0 < 8 * B := by positivity
  obtain ⟨G, K, hG_open, hK_comp, hGK, hev_tight⟩ :=
    exists_open_compact_tight_eventually hQ hw (div_pos hε h8B)
  have hev_unif : ∀ᶠ n in atTop, ∀ θ ∈ G, |φ (f n θ) - φ (f₀ θ)| ≤ ε / 4 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hunif K hK_comp) (ε / 4) (by positivity)]
      with n hn θ hθG
    have hd : |f n θ - f₀ θ| ≤ ε / 4 := by
      rw [← Real.dist_eq, dist_comm]; exact (hn θ (hGK hθG)).le
    have hlip : |φ (f n θ) - φ (f₀ θ)| ≤ |f n θ - f₀ θ| := by
      simpa [Real.dist_eq] using hφ_lip.dist_le_mul (f n θ) (f₀ θ)
    exact hlip.trans hd
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hQ.and (hf_meas.and (hev_tight.and hev_unif)))
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hw g₀) (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  obtain ⟨hnQ, hfm, hn_tight, hn_unif⟩ := hN₁ n ((le_max_left _ _).trans hn)
  have hn_weak : dist (∫ θ, φ (f₀ θ) ∂(Q n)) (∫ θ, φ (f₀ θ) ∂Q₀) < ε / 2 :=
    hN₂ n ((le_max_right _ _).trans hn)
  have hint_φn : Integrable (fun θ ↦ φ (f n θ)) (Q n) :=
    Integrable.of_bound (hφ_lip.continuous.comp_aestronglyMeasurable hfm) B
      (Eventually.of_forall fun θ ↦ by simpa [Real.norm_eq_abs] using hφ_bdd (f n θ))
  have hint_g₀ : Integrable (fun θ ↦ φ (f₀ θ)) (Q n) := BoundedContinuousFunction.integrable _ g₀
  have hint_diff : Integrable (fun θ ↦ φ (f n θ) - φ (f₀ θ)) (Q n) := hint_φn.sub hint_g₀
  have hdiff₁ : dist (∫ θ, φ (f n θ) ∂(Q n)) (∫ θ, φ (f₀ θ) ∂(Q n)) ≤ ε / 2 := by
    rw [Real.dist_eq, ← integral_sub hint_φn hint_g₀]
    have hb := integral_abs_le_add_compl hint_diff hG_open.measurableSet hn_unif
      (b := 2 * B)
      (fun θ ↦ by linarith [abs_sub (φ (f n θ)) (φ (f₀ θ)), hφ_bdd (f n θ), hφ_bdd (f₀ θ)])
      (by positivity)
    rw [← probReal_compl_eq (Q n) hG_open.measurableSet] at hb
    have hmul : (2 * B) * (Q n).real Gᶜ ≤ ε / 4 := by
      calc (2 * B) * (Q n).real Gᶜ ≤ (2 * B) * (ε / (8 * B)) :=
            mul_le_mul_of_nonneg_left hn_tight (by positivity)
        _ = ε / 4 := by field_simp [hB.ne']; ring
    linarith
  exact (dist_triangle _ (∫ θ, φ (f₀ θ) ∂(Q n)) _).trans_lt (by linarith)

/-- Deterministic generalized dominated convergence theorem on a locally compact second-countable
pseudo-metric space: weak convergence of `(Q n)` to `Q₀`, continuous convergence of `(f n)` to
`f₀`, and `IsAUI f Q` imply `Integrable f₀ Q₀` and `∫ θ, f n θ ∂(Q n) → ∫ θ, f₀ θ ∂Q₀`. -/
theorem tendsto_integral_of_continuousConverges_of_isAUI
    {Θ : Type*} [PseudoMetricSpace Θ] [LocallyCompactSpace Θ] [SecondCountableTopology Θ]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    {Q : ℕ → Measure Θ} {Q₀ : Measure Θ} [IsProbabilityMeasure Q₀]
    {f : ℕ → Θ → ℝ} {f₀ : Θ → ℝ}
    (hQ : ∀ᶠ n in atTop, IsProbabilityMeasure (Q n))
    (hw : ∀ g : Θ →ᵇ ℝ, Tendsto (fun n ↦ ∫ θ, g θ ∂(Q n)) atTop (𝓝 (∫ θ, g θ ∂Q₀)))
    (hf_meas : ∀ᶠ n in atTop, AEStronglyMeasurable (f n) (Q n))
    (hcc : ContinuousConverges f f₀)
    (haui : IsAUI f Q) :
    Integrable f₀ Q₀ ∧
      Tendsto (fun n ↦ ∫ θ, f n θ ∂(Q n)) atTop (𝓝 (∫ θ, f₀ θ ∂Q₀)) := by
  have hf₀_cont : Continuous f₀ := hcc.continuous_limit
  have hf_int : ∀ᶠ n in atTop, Integrable (f n) (Q n) :=
    eventually_integrable_of_isAUI hQ hf_meas haui
  have haui' := (isAUI_iff f Q).mp haui
  obtain ⟨δ₀, hlimsup_δ₀, hδ₀_pos⟩ :=
    (((tendsto_order.mp haui').2 1 zero_lt_one).and (eventually_gt_atTop (0 : ℝ))).exists
  have hev_L1 : ∀ᶠ n in atTop,
      ∫⁻ θ, ENNReal.ofReal |f n θ| ∂(Q n) ≤ ENNReal.ofReal (1 + δ₀) := by
    filter_upwards [hQ, hf_meas, eventually_lt_of_limsup_lt hlimsup_δ₀] with n hnQ hfm htail
    have hs : NullMeasurableSet {τ | δ₀ ≤ |f n τ|} (Q n) :=
      hfm.norm.aemeasurable.nullMeasurable measurableSet_Ici
    rw [← Measure.restrict_add_restrict_compl₀ hs, lintegral_add_measure,
      ENNReal.ofReal_add zero_le_one hδ₀_pos.le, ENNReal.ofReal_one]
    refine add_le_add htail.le ?_
    calc ∫⁻ θ in {τ | δ₀ ≤ |f n τ|}ᶜ, ENNReal.ofReal |f n θ| ∂(Q n)
        ≤ ∫⁻ _ in {τ | δ₀ ≤ |f n τ|}ᶜ, ENNReal.ofReal δ₀ ∂(Q n) :=
          lintegral_mono_ae ((ae_restrict_mem₀ hs.compl).mono fun _ hθ ↦
            ENNReal.ofReal_le_ofReal (not_le.mp hθ).le)
      _ = ENNReal.ofReal δ₀ * (Q n) {τ | δ₀ ≤ |f n τ|}ᶜ := by
          rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ENNReal.ofReal δ₀ * 1 := by gcongr; exact prob_le_one
      _ = ENNReal.ofReal δ₀ := mul_one _
  have hf₀_int : Integrable f₀ Q₀ := by
    refine ⟨hf₀_cont.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [Real.norm_eq_abs]
    have hm_le : ∀ m : ℕ,
        ∫⁻ θ, ENNReal.ofReal (min ((m : ℝ) + 1) |f₀ θ|) ∂Q₀ ≤
          ENNReal.ofReal (1 + δ₀) := fun m ↦ by
      let φm : ℝ → ℝ := fun y ↦ min ((m : ℝ) + 1) |y|
      have hφm_lip : LipschitzWith 1 φm := by
        have habs : LipschitzWith 1 (fun y : ℝ ↦ |y|) :=
          lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by
            simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub x y
        simpa [φm] using (LipschitzWith.const ((m : ℝ) + 1)).min habs
      have hφm_bdd : ∀ y, |φm y| ≤ (m : ℝ) + 1 := fun y ↦ by
        rw [abs_of_nonneg (le_min (by positivity) (abs_nonneg y))]; exact min_le_left _ _
      have hlim_m := tendsto_integral_comp_lipschitz_bdd_of_continuousConverges
        hQ hw hf_meas hcc hφm_lip (by positivity) hφm_bdd
      have hev_m : ∀ᶠ n in atTop, ∫ θ, φm (f n θ) ∂(Q n) ≤ 1 + δ₀ := by
        filter_upwards [hf_int, hev_L1] with n hfn_int hnL1
        have hφn_asm : AEStronglyMeasurable (fun θ ↦ φm (f n θ)) (Q n) :=
          hφm_lip.continuous.comp_aestronglyMeasurable hfn_int.aestronglyMeasurable
        rw [integral_eq_lintegral_of_nonneg_ae
          (Eventually.of_forall fun _ ↦ le_min (by positivity) (abs_nonneg _)) hφn_asm]
        have hmono : ∫⁻ θ, ENNReal.ofReal (φm (f n θ)) ∂(Q n) ≤ ENNReal.ofReal (1 + δ₀) :=
          (lintegral_mono fun θ ↦ ENNReal.ofReal_le_ofReal
            (min_le_right ((m : ℝ) + 1) |f n θ|)).trans hnL1
        exact ((ENNReal.toReal_le_toReal
          (ne_of_lt (lt_of_le_of_lt hmono ENNReal.ofReal_lt_top))
          ENNReal.ofReal_ne_top).mpr hmono).trans_eq (ENNReal.toReal_ofReal (by positivity))
      have hint_le : ∫ θ, φm (f₀ θ) ∂Q₀ ≤ 1 + δ₀ := le_of_tendsto hlim_m hev_m
      have hφ₀_int : Integrable (fun θ ↦ φm (f₀ θ)) Q₀ :=
        Integrable.of_bound (hφm_lip.continuous.comp hf₀_cont).aestronglyMeasurable ((m : ℝ) + 1)
          (Eventually.of_forall fun θ ↦ by simpa [Real.norm_eq_abs] using hφm_bdd (f₀ θ))
      have hfin : ∫⁻ θ, ENNReal.ofReal (φm (f₀ θ)) ∂Q₀ ≠ ⊤ :=
        ne_of_lt ((lintegral_ofReal_le_lintegral_eNorm _).trans_lt hφ₀_int.2)
      rw [← ENNReal.ofReal_toReal hfin,
        ← integral_eq_lintegral_of_nonneg_ae
          (Eventually.of_forall fun _ ↦ le_min (by positivity) (abs_nonneg _))
          hφ₀_int.aestronglyMeasurable]
      exact ENNReal.ofReal_le_ofReal hint_le
    have hsup : (fun θ ↦ ENNReal.ofReal |f₀ θ|) =
        fun θ ↦ ⨆ m : ℕ, ENNReal.ofReal (min ((m : ℝ) + 1) |f₀ θ|) := by
      ext θ
      refine le_antisymm ?_ (iSup_le fun _ ↦ ENNReal.ofReal_le_ofReal (min_le_right _ _))
      obtain ⟨m, hm⟩ := exists_nat_gt |f₀ θ|
      exact le_iSup_of_le m (by rw [min_eq_right (hm.le.trans (by linarith))])
    rw [hsup, lintegral_iSup
      (fun _ ↦ (continuous_const.min hf₀_cont.abs).measurable.ennreal_ofReal)
      (fun _ _ hm _ ↦ ENNReal.ofReal_le_ofReal
        (min_le_min_right _ (by exact_mod_cast Nat.add_le_add_right hm 1)))]
    exact (iSup_le hm_le).trans_lt ENNReal.ofReal_lt_top
  refine ⟨hf₀_int, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  have hclamp_lim : Tendsto (fun m : ℕ ↦ ∫ θ, realClamp ((m : ℝ) + 1) (f₀ θ) ∂Q₀) atTop
      (𝓝 (∫ θ, f₀ θ ∂Q₀)) := by
    refine tendsto_integral_of_dominated_convergence (fun θ ↦ |f₀ θ|)
      (fun m ↦ ((continuous_const.max (continuous_const.min continuous_id)).comp
        hf₀_cont).aestronglyMeasurable) hf₀_int.norm (fun m ↦ Eventually.of_forall fun θ ↦ ?_) ?_
    · rw [Real.norm_eq_abs]
      exact abs_realClamp_le_abs (by positivity) (f₀ θ)
    · refine Eventually.of_forall fun θ ↦ tendsto_const_nhds.congr' ?_
      obtain ⟨m₀, hm₀⟩ := exists_nat_gt |f₀ θ|
      filter_upwards [eventually_ge_atTop m₀] with m hm
      have hlt : |f₀ θ| < (m : ℝ) + 1 :=
        hm₀.trans_le (by linarith [show (m₀ : ℝ) ≤ m from Nat.cast_le.mpr hm])
      exact sub_eq_zero.mp (abs_eq_zero.mp (abs_sub_realClamp_eq_zero hlt))
  have hcomap : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  obtain ⟨m, hm₁, hm₂⟩ := ((Metric.tendsto_nhds.mp hclamp_lim (ε / 3) (by positivity)).and
    (hcomap.eventually ((tendsto_order.mp haui').2 (ENNReal.ofReal (ε / 3))
      (ENNReal.ofReal_pos.mpr (by positivity))))).exists
  set M : ℝ := (m : ℝ) + 1
  have hM_pos : 0 < M := by positivity
  have hclamp_lip : LipschitzWith 1 (realClamp M) := lipschitzWith_one_max_min (-M) M
  have hclamp_conv := tendsto_integral_comp_lipschitz_bdd_of_continuousConverges
    hQ hw hf_meas hcc hclamp_lip hM_pos (abs_realClamp_le hM_pos.le)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hQ.and (hf_int.and
    ((eventually_lt_of_limsup_lt hm₂).and
      (Metric.tendsto_nhds.mp hclamp_conv (ε / 3) (by positivity)))))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hnQ, hfn_int, hn_tail, hn_mid⟩ := hN n hn
  have hclamp_int : Integrable (fun θ ↦ realClamp M (f n θ)) (Q n) :=
    Integrable.of_bound
      (hclamp_lip.continuous.comp_aestronglyMeasurable hfn_int.aestronglyMeasurable) M
      (Eventually.of_forall fun θ ↦ by
        simpa [Real.norm_eq_abs] using abs_realClamp_le hM_pos.le (f n θ))
  have hterm₁ : dist (∫ θ, f n θ ∂(Q n)) (∫ θ, realClamp M (f n θ) ∂(Q n)) < ε / 3 := by
    rw [Real.dist_eq, ← integral_sub hfn_int hclamp_int]
    have hnorm : |∫ θ, (f n θ - realClamp M (f n θ)) ∂(Q n)| ≤
        ∫ θ, |f n θ - realClamp M (f n θ)| ∂(Q n) := by
      simpa [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun θ ↦ f n θ - realClamp M (f n θ))
    have hlint_eq : ∫ θ, |f n θ - realClamp M (f n θ)| ∂(Q n) =
        (∫⁻ θ, ENNReal.ofReal |f n θ - realClamp M (f n θ)| ∂(Q n)).toReal :=
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (by simpa [Real.norm_eq_abs] using (hfn_int.sub hclamp_int).norm.aestronglyMeasurable)
    have hs : NullMeasurableSet {τ | M ≤ |f n τ|} (Q n) :=
      hfn_int.aestronglyMeasurable.norm.aemeasurable.nullMeasurable measurableSet_Ici
    have hlint_le : ∫⁻ θ, ENNReal.ofReal |f n θ - realClamp M (f n θ)| ∂(Q n) ≤
        ∫⁻ θ in {τ | M ≤ |f n τ|}, ENNReal.ofReal |f n θ| ∂(Q n) := by
      conv_lhs => rw [← Measure.restrict_add_restrict_compl₀ hs, lintegral_add_measure]
      have hsc : ∫⁻ θ in {τ | M ≤ |f n τ|}ᶜ,
          ENNReal.ofReal |f n θ - realClamp M (f n θ)| ∂(Q n) = 0 :=
        nonpos_iff_eq_zero.mp ((lintegral_mono_ae
          ((ae_restrict_mem₀ hs.compl).mono fun θ hθ ↦ by
            have hlt : |f n θ| < M := not_le.mp hθ
            rw [abs_sub_realClamp_eq_zero hlt, ENNReal.ofReal_zero])).trans (by simp))
      rw [hsc, add_zero]
      exact lintegral_mono fun _ ↦ ENNReal.ofReal_le_ofReal (abs_sub_realClamp_le_abs hM_pos.le)
    have hlt := lt_of_le_of_lt hlint_le hn_tail
    have htoReal := (ENNReal.toReal_lt_toReal
      (ne_of_lt (hlt.trans ENNReal.ofReal_lt_top)) ENNReal.ofReal_ne_top).mpr hlt
    rw [ENNReal.toReal_ofReal (by positivity)] at htoReal
    linarith
  linarith [hm₁,
    dist_triangle (∫ θ, f n θ ∂(Q n)) (∫ θ, realClamp M (f n θ) ∂(Q n))
      (∫ θ, f₀ θ ∂Q₀),
    dist_triangle (∫ θ, realClamp M (f n θ) ∂(Q n)) (∫ θ, realClamp M (f₀ θ) ∂Q₀)
      (∫ θ, f₀ θ ∂Q₀)]

/-- Stochastic generalized dominated convergence theorem: on a locally compact second-countable
pseudo-metric space `Θ`, if `(Q n)` converges `P`-almost surely weakly to `Q₀`, `(f n)`
continuously converges to `f₀` `P`-almost surely, and `(f n)` is `P`-almost surely AUI with
respect to `(Q n)`, then `f₀` is `Q₀`-integrable and `∫ θ, f n ω θ ∂(Q n ω) → ∫ θ, f₀ θ ∂Q₀` for
`P`-almost every `ω`. -/
theorem thm1_feinberg
    {Ω Θ : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Θ] [LocallyCompactSpace Θ]
    [SecondCountableTopology Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    {P : Measure Ω} [NeZero P]
    {Q : ℕ → Ω → Measure Θ} {Q₀ : Measure Θ} [IsProbabilityMeasure Q₀]
    {f : ℕ → Ω → Θ → ℝ} {f₀ : Θ → ℝ}
    (hQ : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, IsProbabilityMeasure (Q n ω))
    (hf_meas : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, AEStronglyMeasurable (f n ω) (Q n ω))
    (hw : AsWeaklyConvergent P Q Q₀)
    (hcc : AsContinuousConverges P f f₀)
    (haui : AsAUI P f Q) :
    Integrable f₀ Q₀ ∧
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ ∫ θ, f n ω θ ∂(Q n ω)) atTop (𝓝 (∫ θ, f₀ θ ∂Q₀)) := by
  have hw_ae := (asWeaklyConvergent_iff_ae_forall_integral_tendsto hQ).mp hw
  rw [asContinuousConverges_iff] at hcc
  rw [asAUI_iff] at haui
  have hall : ∀ᵐ ω ∂P, Integrable f₀ Q₀ ∧
      Tendsto (fun n ↦ ∫ θ, f n ω θ ∂(Q n ω)) atTop (𝓝 (∫ θ, f₀ θ ∂Q₀)) := by
    filter_upwards [hQ, hf_meas, hw_ae, hcc, haui] with ω hωQ hωm hωw hωcc hωaui
    exact tendsto_integral_of_continuousConverges_of_isAUI hωQ hωw hωm hωcc hωaui
  obtain ⟨_, hint, -⟩ := hall.exists
  exact ⟨hint, hall.mono fun _ h ↦ h.2⟩

/-- Specialization of `thm1_feinberg` to `powerPosterior π₀ p X β`, discharging the eventual
probability-measure hypothesis automatically from almost-sure weak convergence. -/
theorem thm1_feinberg_powerPosterior
    {Ω E Θ : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Θ] [LocallyCompactSpace Θ]
    [SecondCountableTopology Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    {P : Measure Ω} [NeZero P] {π₀ : Measure Θ} {p : E → Θ → ℝ} {X : ℕ → Ω → E} {β : ℕ → ℝ}
    {Q₀ : Measure Θ} [IsProbabilityMeasure Q₀] {f : ℕ → Ω → Θ → ℝ} {f₀ : Θ → ℝ}
    (hf_meas : ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      AEStronglyMeasurable (f n ω) (powerPosterior π₀ p X β n ω))
    (hw : AsWeaklyConvergent P (powerPosterior π₀ p X β) Q₀)
    (hcc : AsContinuousConverges P f f₀)
    (haui : AsAUI P f (powerPosterior π₀ p X β)) :
    Integrable f₀ Q₀ ∧
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ ∫ θ, f n ω θ ∂(powerPosterior π₀ p X β n ω)) atTop
        (𝓝 (∫ θ, f₀ θ ∂Q₀)) :=
  thm1_feinberg (eventually_isProbabilityMeasure_powerPosterior_of_asWeaklyConvergent hw)
    hf_meas hw hcc haui

/-! ### 6. Practical sufficient conditions for asymptotic uniform integrability -/

/-- Bochner-to-Lebesgue tail-integral bridge: when `f` is `μ`-integrable, the `ℝ≥0∞` tail integral
over `{τ | δ ≤ |f τ|}` equals `ENNReal.ofReal (∫ θ in {τ | δ ≤ |f τ|}, |f θ| ∂μ)`. -/
theorem lintegral_tail_eq_ofReal_setIntegral
    {Θ : Type*} [MeasurableSpace Θ] {f : Θ → ℝ} {μ : Measure Θ}
    (hf : Integrable f μ) (δ : ℝ) :
    ∫⁻ θ in {τ | δ ≤ |f τ|}, ENNReal.ofReal |f θ| ∂μ =
      ENNReal.ofReal (∫ θ in {τ | δ ≤ |f τ|}, |f θ| ∂μ) := by
  have hf_on : IntegrableOn (fun θ ↦ |f θ|) {τ | δ ≤ |f τ|} μ :=
    by simpa [Real.norm_eq_abs] using hf.norm.integrableOn
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _)
    hf_on.aestronglyMeasurable, ENNReal.ofReal_toReal]
  exact ne_of_lt ((setLIntegral_le_lintegral _ _).trans_lt
    (by simpa [hasFiniteIntegral_iff_norm, Real.norm_eq_abs] using hf.norm.hasFiniteIntegral))

/-- Domination criterion for `IsAUI`: if `|f n θ| ≤ |g n θ|` eventually and `IsAUI g Q`, then
`IsAUI f Q`. -/
theorem isAUI_of_eventually_abs_le
    {Θ : Type*} [MeasurableSpace Θ] {f g : ℕ → Θ → ℝ} {Q : ℕ → Measure Θ}
    (hg : IsAUI g Q) (hle : ∀ᶠ n in atTop, ∀ θ, |f n θ| ≤ |g n θ|) :
    IsAUI f Q := by
  rw [isAUI_iff] at hg ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall fun δ ↦ limsup_le_limsup ?_)
  filter_upwards [hle] with n hn
  exact lintegral_mono' (Measure.restrict_mono (fun τ hτ ↦ le_trans hτ (hn τ)) le_rfl) fun θ ↦
    ENNReal.ofReal_le_ofReal (hn θ)

/-- Almost-sure domination criterion for `AsAUI`. -/
theorem asAUI_of_ae_abs_le
    {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    {P : Measure Ω} {f g : ℕ → Ω → Θ → ℝ} {Q : ℕ → Ω → Measure Θ}
    (hg : AsAUI P g Q) (hle : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ θ, |f n ω θ| ≤ |g n ω θ|) :
    AsAUI P f Q := by
  rw [asAUI_iff] at hg ⊢
  filter_upwards [hg, hle] with ω hωg hωle
  exact isAUI_of_eventually_abs_le hωg hωle

/-- Scalar multiplication preserves `IsAUI`. -/
theorem IsAUI.const_mul
    {Θ : Type*} [MeasurableSpace Θ] {f : ℕ → Θ → ℝ} {Q : ℕ → Measure Θ}
    (hf : IsAUI f Q) (c : ℝ) :
    IsAUI (fun n θ ↦ c * f n θ) Q := by
  rw [isAUI_iff] at hf ⊢
  by_cases hc : c = 0
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with δ hδ
    have hz : (fun n ↦ ∫⁻ θ in {τ | δ ≤ |c * f n τ|}, ENNReal.ofReal |c * f n θ| ∂(Q n)) =
        fun _ ↦ 0 := funext fun n ↦ by simp [hc]
    rw [hz, limsup_const 0]
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    have hε' : 0 < ε / ENNReal.ofReal (|c| + 1) :=
      ENNReal.div_pos hε.ne' ENNReal.ofReal_ne_top
    have hev_div := (tendsto_id.atTop_div_const hc_pos).eventually
      ((tendsto_order.mp hf).2 _ hε')
    filter_upwards [eventually_gt_atTop (0 : ℝ), hev_div] with δ _ hδ
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_lt_of_limsup_lt hδ] with n hn
    have hset : {τ | δ ≤ |c * f n τ|} = {τ | δ / |c| ≤ |f n τ|} := by
      ext τ; simp [abs_mul, div_le_iff₀' hc_pos]
    rw [hset]
    simp_rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg c)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ENNReal.ofReal |c| * ∫⁻ θ in {τ | δ / |c| ≤ |f n τ|}, ENNReal.ofReal |f n θ| ∂(Q n)
        ≤ ENNReal.ofReal (|c| + 1) * (ε / ENNReal.ofReal (|c| + 1)) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) hn.le
      _ = ε := ENNReal.mul_div_cancel
          (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top

/-- Scalar multiplication preserves `AsAUI`. -/
theorem AsAUI.const_mul
    {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    {P : Measure Ω} {f : ℕ → Ω → Θ → ℝ} {Q : ℕ → Ω → Measure Θ}
    (hf : AsAUI P f Q) (c : ℝ) :
    AsAUI P (fun n ω θ ↦ c * f n ω θ) Q := by
  rw [asAUI_iff] at hf ⊢
  exact hf.mono fun _ hω ↦ hω.const_mul c

/-- Uniformly bounded criterion for `IsAUI`: if `(f n)` is eventually uniformly bounded by `b`,
then `IsAUI f Q`. -/
theorem isAUI_of_eventually_bdd
    {Θ : Type*} [MeasurableSpace Θ] {f : ℕ → Θ → ℝ} {Q : ℕ → Measure Θ}
    (hbdd : ∃ b : ℝ, ∀ᶠ n in atTop, ∀ θ, |f n θ| ≤ b) :
    IsAUI f Q := by
  obtain ⟨b, hb⟩ := hbdd
  rw [isAUI_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (max b 0)] with δ hδ
  have hδb : b < δ := (le_max_left b 0).trans_lt hδ
  have hev_zero : ∀ᶠ n in atTop,
      ∫⁻ θ in {τ | δ ≤ |f n τ|}, ENNReal.ofReal |f n θ| ∂(Q n) = 0 := by
    filter_upwards [hb] with n hn
    have hemp : {τ | δ ≤ |f n τ|} = ∅ := by
      ext τ; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      exact (hn τ).trans_lt hδb
    simp [hemp]
  exact ((limsup_congr hev_zero).trans (limsup_const 0)).symm

/-- Almost-sure uniform boundedness criterion for `AsAUI`. -/
theorem asAUI_of_ae_bdd
    {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    {P : Measure Ω} {f : ℕ → Ω → Θ → ℝ} {Q : ℕ → Ω → Measure Θ}
    (hbdd : ∀ᵐ ω ∂P, ∃ b : ℝ, ∀ᶠ n in atTop, ∀ θ, |f n ω θ| ≤ b) :
    AsAUI P f Q := by
  rw [asAUI_iff]
  exact hbdd.mono fun _ ↦ isAUI_of_eventually_bdd

/-- Global uniform bound criterion for `AsAUI`. -/
theorem asAUI_of_bdd
    {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    (P : Measure Ω) (f : ℕ → Ω → Θ → ℝ) (Q : ℕ → Ω → Measure Θ)
    {b : ℝ} (hb : ∀ n ω θ, |f n ω θ| ≤ b) :
    AsAUI P f Q :=
  asAUI_of_ae_bdd (Eventually.of_forall fun ω ↦ ⟨b, Eventually.of_forall fun n θ ↦ hb n ω θ⟩)

/-- Deterministic dominated `limsup` criterion for `IsAUI`: if `Q n → Q₀` weakly, `g n → g₀`
continuously with `Integrable g₀ Q₀`, `|f n θ| ≤ g n θ` eventually, and
`limsup (ENNReal.ofReal (∫ g n dQ_n)) ≤ ENNReal.ofReal (∫ g₀ dQ₀)`, then `IsAUI f Q`. -/
theorem isAUI_of_dominated_limsup
    {Θ : Type*} [PseudoMetricSpace Θ] [LocallyCompactSpace Θ] [SecondCountableTopology Θ]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    {Q : ℕ → Measure Θ} {Q₀ : Measure Θ} [IsProbabilityMeasure Q₀]
    {f g : ℕ → Θ → ℝ} {g₀ : Θ → ℝ}
    (hQ : ∀ᶠ n in atTop, IsProbabilityMeasure (Q n))
    (hw : ∀ φ : Θ →ᵇ ℝ, Tendsto (fun n ↦ ∫ θ, φ θ ∂(Q n)) atTop (𝓝 (∫ θ, φ θ ∂Q₀)))
    (hcc_g : ContinuousConverges g g₀)
    (hg₀_int : Integrable g₀ Q₀)
    (hg_int : ∀ᶠ n in atTop, Integrable (g n) (Q n))
    (hdom : ∀ᶠ n in atTop, ∀ θ, |f n θ| ≤ g n θ)
    (hlimsup : limsup (fun n ↦ ENNReal.ofReal (∫ θ, g n θ ∂(Q n))) atTop ≤
      ENNReal.ofReal (∫ θ, g₀ θ ∂Q₀)) :
    IsAUI f Q := by
  have hg_nn : ∀ᶠ n in atTop, ∀ θ, 0 ≤ g n θ :=
    hdom.mono fun _ hn θ ↦ (abs_nonneg _).trans (hn θ)
  have hg₀_nn : ∀ θ, 0 ≤ g₀ θ := fun θ ↦
    ge_of_tendsto ((continuousConverges_iff g g₀).mp hcc_g θ (fun _ ↦ θ) tendsto_const_nhds)
      (hg_nn.mono fun _ hn ↦ hn θ)
  suffices hg_aui : IsAUI g Q by
    refine isAUI_of_eventually_abs_le hg_aui ?_
    filter_upwards [hdom, hg_nn] with n hn hnn θ
    rw [abs_of_nonneg (hnn θ)]
    exact hn θ
  rw [isAUI_iff]
  let posClamp : ℝ → ℝ → ℝ := fun c y ↦ max 0 (min c y)
  have htrunc_lim : Tendsto
      (fun δ : ℝ ↦ ENNReal.ofReal (2 * (∫ θ, g₀ θ ∂Q₀ - ∫ θ, posClamp (δ / 2) (g₀ θ) ∂Q₀)))
      atTop (𝓝 0) := by
    have hseq : Tendsto (fun δ : ℝ ↦ ∫ θ, posClamp (δ / 2) (g₀ θ) ∂Q₀) atTop
        (𝓝 (∫ θ, g₀ θ ∂Q₀)) := by
      refine Filter.tendsto_of_seq_tendsto fun u hu ↦
        tendsto_integral_of_dominated_convergence (fun θ ↦ g₀ θ)
          (fun k ↦ (continuous_const.max
            (continuous_const.min hcc_g.continuous_limit)).aestronglyMeasurable)
          hg₀_int
          (fun k ↦ Eventually.of_forall fun θ ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
            exact max_le (hg₀_nn θ) (min_le_right _ _))
          (Eventually.of_forall fun θ ↦ tendsto_const_nhds.congr' ?_)
      filter_upwards [hu.eventually (eventually_ge_atTop (2 * g₀ θ))] with k hk
      simp [posClamp, min_eq_right (by linarith : g₀ θ ≤ u k / 2), max_eq_right (hg₀_nn θ)]
    have hdiff : Tendsto
        (fun δ : ℝ ↦ 2 * (∫ θ, g₀ θ ∂Q₀ - ∫ θ, posClamp (δ / 2) (g₀ θ) ∂Q₀)) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := ∫ θ, g₀ θ ∂Q₀)).sub hseq).const_mul 2
    simpa using ENNReal.tendsto_ofReal hdiff
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htrunc_lim
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with δ hδ
  have hpos_lip : LipschitzWith 1 (posClamp (δ / 2)) := lipschitzWith_one_max_min 0 (δ / 2)
  have hpos_bdd : ∀ y, |posClamp (δ / 2) y| ≤ δ / 2 := fun y ↦ by
    rw [abs_of_nonneg (le_max_left _ _)]; exact max_le (by positivity) (min_le_left _ _)
  have hconv_pos := tendsto_integral_comp_lipschitz_bdd_of_continuousConverges
    hQ hw (hg_int.mono fun _ h ↦ h.aestronglyMeasurable) hcc_g hpos_lip (half_pos hδ) hpos_bdd
  have hbound_eps : ∀ ε > 0,
      limsup (fun n ↦ ∫⁻ θ in {τ | δ ≤ |g n τ|}, ENNReal.ofReal |g n θ| ∂(Q n)) atTop ≤
        ENNReal.ofReal (2 * (∫ θ, g₀ θ ∂Q₀ - ∫ θ, posClamp (δ / 2) (g₀ θ) ∂Q₀) + 4 * ε) := by
    intro ε hε
    have hg₀_int_nn : 0 ≤ ∫ θ, g₀ θ ∂Q₀ := integral_nonneg hg₀_nn
    have hev_a : ∀ᶠ n in atTop,
        ENNReal.ofReal (∫ θ, g n θ ∂(Q n)) < ENNReal.ofReal (∫ θ, g₀ θ ∂Q₀ + ε) :=
      eventually_lt_of_limsup_lt (lt_of_le_of_lt hlimsup
        ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)))
    have hev_b := (tendsto_order.mp hconv_pos).1
      (∫ θ, posClamp (δ / 2) (g₀ θ) ∂Q₀ - ε) (by linarith)
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hQ, hg_int, hg_nn, hev_a, hev_b] with n hnQ hgn_int hgn_nn hna hnb
    have han_real : ∫ θ, g n θ ∂(Q n) < ∫ θ, g₀ θ ∂Q₀ + ε := by
      by_contra! hge; exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hge) hna
    have hpos_int : Integrable (fun θ ↦ posClamp (δ / 2) (g n θ)) (Q n) :=
      Integrable.of_bound
        (hpos_lip.continuous.comp_aestronglyMeasurable hgn_int.aestronglyMeasurable) (δ / 2)
        (Eventually.of_forall fun θ ↦ by simpa [Real.norm_eq_abs] using hpos_bdd (g n θ))
    have hs : NullMeasurableSet {τ | δ ≤ |g n τ|} (Q n) :=
      hgn_int.aestronglyMeasurable.norm.aemeasurable.nullMeasurable measurableSet_Ici
    have hstep₁ : ∫⁻ θ in {τ | δ ≤ |g n τ|}, ENNReal.ofReal |g n θ| ∂(Q n) ≤
        ∫⁻ θ, ENNReal.ofReal (2 * (g n θ - posClamp (δ / 2) (g n θ))) ∂(Q n) := by
      refine (lintegral_mono_ae ?_).trans (setLIntegral_le_lintegral _ _)
      filter_upwards [ae_restrict_mem₀ hs] with θ hθ
      have hgnθ : δ ≤ g n θ := by
        change δ ≤ |g n θ| at hθ
        rwa [abs_of_nonneg (hgn_nn θ)] at hθ
      have hpc : posClamp (δ / 2) (g n θ) = δ / 2 := by
        simp [posClamp, min_eq_left (by linarith : δ / 2 ≤ g n θ), max_eq_right (half_pos hδ).le]
      rw [abs_of_nonneg (hgn_nn θ), hpc]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    have hdiff_nn : ∀ θ, 0 ≤ 2 * (g n θ - posClamp (δ / 2) (g n θ)) := fun θ ↦ by
      linarith [show posClamp (δ / 2) (g n θ) ≤ g n θ from max_le (hgn_nn θ) (min_le_right _ _)]
    have hdiff_int : Integrable (fun θ ↦ 2 * (g n θ - posClamp (δ / 2) (g n θ))) (Q n) :=
      (hgn_int.sub hpos_int).const_mul 2
    have hfin : ∫⁻ θ, ENNReal.ofReal (2 * (g n θ - posClamp (δ / 2) (g n θ))) ∂(Q n) ≠ ⊤ :=
      ne_of_lt ((lintegral_ofReal_le_lintegral_eNorm _).trans_lt hdiff_int.2)
    refine hstep₁.trans ?_
    rw [← ENNReal.ofReal_toReal hfin,
      ← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hdiff_nn)
        hdiff_int.aestronglyMeasurable,
      integral_const_mul, integral_sub hgn_int hpos_int]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  set C₀ : ℝ := 2 * (∫ θ, g₀ θ ∂Q₀ - ∫ θ, posClamp (δ / 2) (g₀ θ) ∂Q₀)
  have heps_tendsto : Tendsto
      (fun k : ℕ ↦ ENNReal.ofReal (C₀ + 4 * (1 / ((k : ℝ) + 1)))) atTop
      (𝓝 (ENNReal.ofReal C₀)) := by
    refine ENNReal.tendsto_ofReal ?_
    simpa using (tendsto_const_nhds (x := C₀)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 4)
  exact ge_of_tendsto heps_tendsto (Eventually.of_forall fun k ↦
    hbound_eps (1 / ((k : ℝ) + 1)) (by positivity))

/-- Stochastic dominated `limsup` criterion for `AsAUI`. -/
theorem asAUI_of_dominated_limsup
    {Ω Θ : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Θ] [LocallyCompactSpace Θ]
    [SecondCountableTopology Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    {P : Measure Ω} {Q : ℕ → Ω → Measure Θ} {Q₀ : Measure Θ} [IsProbabilityMeasure Q₀]
    {f g : ℕ → Ω → Θ → ℝ} {g₀ : Θ → ℝ}
    (hQ : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, IsProbabilityMeasure (Q n ω))
    (hw : AsWeaklyConvergent P Q Q₀)
    (hcc_g : AsContinuousConverges P g g₀)
    (hg₀_int : Integrable g₀ Q₀)
    (hdom : ∀ᵐ ω ∂P, (∀ᶠ n in atTop, Integrable (g n ω) (Q n ω)) ∧
      (∀ᶠ n in atTop, ∀ θ, |f n ω θ| ≤ g n ω θ) ∧
      limsup (fun n ↦ ENNReal.ofReal (∫ θ, g n ω θ ∂(Q n ω))) atTop ≤
        ENNReal.ofReal (∫ θ, g₀ θ ∂Q₀)) :
    AsAUI P f Q := by
  have hw_ae := (asWeaklyConvergent_iff_ae_forall_integral_tendsto hQ).mp hw
  rw [asContinuousConverges_iff] at hcc_g
  rw [asAUI_iff]
  filter_upwards [hQ, hw_ae, hcc_g, hdom] with ω hωQ hωw hωcc ⟨hωint, hωle, hωlim⟩
  exact isAUI_of_dominated_limsup hωQ hωw hωcc hg₀_int hωint hωle hωlim

/-- Guarded real-valued `limsup` formulation of `asAUI_of_dominated_limsup`, where boundedness
above of `n ↦ ∫ θ, g n ω θ ∂(Q n ω)` guards the conditional `ℝ`-`limsup`. -/
theorem asAUI_of_dominated_limsup_real
    {Ω Θ : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Θ] [LocallyCompactSpace Θ]
    [SecondCountableTopology Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    {P : Measure Ω} {Q : ℕ → Ω → Measure Θ} {Q₀ : Measure Θ} [IsProbabilityMeasure Q₀]
    {f g : ℕ → Ω → Θ → ℝ} {g₀ : Θ → ℝ}
    (hQ : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, IsProbabilityMeasure (Q n ω))
    (hw : AsWeaklyConvergent P Q Q₀)
    (hcc_g : AsContinuousConverges P g g₀)
    (hg₀_int : Integrable g₀ Q₀)
    (hdom : ∀ᵐ ω ∂P, (∀ᶠ n in atTop, Integrable (g n ω) (Q n ω)) ∧
      (∀ᶠ n in atTop, ∀ θ, |f n ω θ| ≤ g n ω θ) ∧
      IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ∫ θ, g n ω θ ∂(Q n ω)) ∧
      limsup (fun n ↦ ∫ θ, g n ω θ ∂(Q n ω)) atTop ≤ ∫ θ, g₀ θ ∂Q₀) :
    AsAUI P f Q := by
  refine asAUI_of_dominated_limsup hQ hw hcc_g hg₀_int ?_
  filter_upwards [hdom] with ω ⟨hωint, hωle, hωbdd, hωlim⟩
  refine ⟨hωint, hωle, ?_⟩
  set I₀ : ℝ := ∫ θ, g₀ θ ∂Q₀
  have hbound_eps : ∀ ε > 0,
      limsup (fun n ↦ ENNReal.ofReal (∫ θ, g n ω θ ∂(Q n ω))) atTop ≤
        ENNReal.ofReal (I₀ + ε) := fun ε hε ↦ by
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_lt_of_limsup_lt (lt_of_le_of_lt hωlim (lt_add_of_pos_right I₀ hε))
      hωbdd] with n hn
    exact ENNReal.ofReal_le_ofReal hn.le
  have heps_tendsto : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (I₀ + 1 / ((k : ℝ) + 1))) atTop
      (𝓝 (ENNReal.ofReal I₀)) := by
    refine ENNReal.tendsto_ofReal ?_
    simpa using (tendsto_const_nhds (x := I₀)).add tendsto_one_div_add_atTop_nhds_zero_nat
  exact ge_of_tendsto heps_tendsto (Eventually.of_forall fun k ↦
    hbound_eps (1 / ((k : ℝ) + 1)) (by positivity))

/-- Dominated integral-convergence criterion for `AsAUI`. -/
theorem asAUI_of_dominated_tendsto
    {Ω Θ : Type*} [MeasurableSpace Ω] [PseudoMetricSpace Θ] [LocallyCompactSpace Θ]
    [SecondCountableTopology Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    {P : Measure Ω} {Q : ℕ → Ω → Measure Θ} {Q₀ : Measure Θ} [IsProbabilityMeasure Q₀]
    {f g : ℕ → Ω → Θ → ℝ} {g₀ : Θ → ℝ}
    (hQ : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, IsProbabilityMeasure (Q n ω))
    (hw : AsWeaklyConvergent P Q Q₀)
    (hcc_g : AsContinuousConverges P g g₀)
    (hg₀_int : Integrable g₀ Q₀)
    (hdom : ∀ᵐ ω ∂P, (∀ᶠ n in atTop, Integrable (g n ω) (Q n ω)) ∧
      (∀ᶠ n in atTop, ∀ θ, |f n ω θ| ≤ g n ω θ) ∧
      Tendsto (fun n ↦ ∫ θ, g n ω θ ∂(Q n ω)) atTop (𝓝 (∫ θ, g₀ θ ∂Q₀))) :
    AsAUI P f Q := by
  refine asAUI_of_dominated_limsup hQ hw hcc_g hg₀_int ?_
  filter_upwards [hdom] with ω ⟨hωint, hωle, hωtend⟩
  exact ⟨hωint, hωle, (ENNReal.tendsto_ofReal hωtend).limsup_eq.le⟩

/-- Deterministic `L^q` moment criterion for `IsAUI`: if `0 < r < q`, `(f n)` is eventually
`AEStronglyMeasurable`, and `limsup_n ∫⁻ θ, ENNReal.ofReal (|f n θ| ^ q) ∂(Q n) < ⊤`, then
`(θ ↦ |f n θ| ^ r)` is AUI with respect to `Q`. -/
theorem isAUI_rpow_of_limsup_lintegral_lt_top
    {Θ : Type*} [MeasurableSpace Θ] {f : ℕ → Θ → ℝ} {Q : ℕ → Measure Θ}
    {r q : ℝ} (hr : 0 < r) (hrq : r < q)
    (hf_meas : ∀ᶠ n in atTop, AEStronglyMeasurable (f n) (Q n))
    (hL : limsup (fun n ↦ ∫⁻ θ, ENNReal.ofReal (|f n θ| ^ q) ∂(Q n)) atTop < ⊤) :
    IsAUI (fun n θ ↦ |f n θ| ^ r) Q := by
  rw [isAUI_iff]
  set L : ℝ≥0∞ := limsup (fun n ↦ ∫⁻ θ, ENNReal.ofReal (|f n θ| ^ q) ∂(Q n)) atTop
  have hL1_ne_top : L + 1 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hL.ne, ENNReal.one_ne_top⟩
  have hev_L := eventually_lt_of_limsup_lt (ENNReal.lt_add_right hL.ne one_ne_zero)
  set α : ℝ := (q - r) / r
  have hα_pos : 0 < α := div_pos (sub_pos.mpr hrq) hr
  have hrpow_zero : Tendsto
      (fun δ : ℝ ↦ ENNReal.ofReal (δ ^ (-α)) * (L + 1)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (δ ^ (-α))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (tendsto_rpow_neg_atTop hα_pos)
    simpa using ENNReal.Tendsto.mul_const h0 (Or.inr hL1_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrpow_zero
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with δ hδ
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hf_meas, hev_L] with n hfm hnL
  let s : Set Θ := {τ | δ ≤ |(|f n τ| ^ r)|}
  have hs : NullMeasurableSet s (Q n) :=
    (((Real.continuous_rpow_const hr.le).abs).comp_aestronglyMeasurable
      hfm.norm).aemeasurable.nullMeasurable measurableSet_Ici
  have hpoint : ∫⁻ θ in s, ENNReal.ofReal |(|f n θ| ^ r)| ∂(Q n) ≤
      ∫⁻ θ in s, ENNReal.ofReal (δ ^ (-α)) * ENNReal.ofReal (|f n θ| ^ q) ∂(Q n) := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem₀ hs] with θ hθ
    have hnn_r : 0 ≤ |f n θ| ^ r := Real.rpow_nonneg (abs_nonneg _) r
    have hδ_le : δ ≤ |f n θ| ^ r := by
      change δ ≤ |(|f n θ| ^ r)| at hθ
      rwa [abs_of_nonneg hnn_r] at hθ
    have hf_pos : 0 < |f n θ| := by
      by_contra! hle0
      rw [le_antisymm hle0 (abs_nonneg _), Real.zero_rpow hr.ne'] at hδ_le
      linarith
    have hpow_α : δ ^ α ≤ |f n θ| ^ (q - r) := by
      calc δ ^ α ≤ (|f n θ| ^ r) ^ α := Real.rpow_le_rpow hδ.le hδ_le hα_pos.le
        _ = |f n θ| ^ (r * α) := (Real.rpow_mul (abs_nonneg _) r α).symm
        _ = |f n θ| ^ (q - r) := by rw [mul_div_cancel₀ _ hr.ne']
    have hmul_q : δ ^ α * |f n θ| ^ r ≤ |f n θ| ^ q := by
      calc δ ^ α * |f n θ| ^ r ≤ |f n θ| ^ (q - r) * |f n θ| ^ r :=
            mul_le_mul_of_nonneg_right hpow_α hnn_r
        _ = |f n θ| ^ (q - r + r) := (Real.rpow_add hf_pos (q - r) r).symm
        _ = |f n θ| ^ q := by ring_nf
    have hle_neg : |f n θ| ^ r ≤ δ ^ (-α) * |f n θ| ^ q := by
      calc |f n θ| ^ r = (δ ^ (-α) * δ ^ α) * |f n θ| ^ r := by
            rw [← Real.rpow_add hδ, neg_add_cancel, Real.rpow_zero, one_mul]
        _ = δ ^ (-α) * (δ ^ α * |f n θ| ^ r) := mul_assoc _ _ _
        _ ≤ δ ^ (-α) * |f n θ| ^ q :=
            mul_le_mul_of_nonneg_left hmul_q (Real.rpow_pos_of_pos hδ (-α)).le
    rw [abs_of_nonneg hnn_r, ← ENNReal.ofReal_mul (Real.rpow_nonneg hδ.le (-α))]
    exact ENNReal.ofReal_le_ofReal hle_neg
  calc ∫⁻ θ in s, ENNReal.ofReal |(|f n θ| ^ r)| ∂(Q n)
      ≤ ∫⁻ θ in s, ENNReal.ofReal (δ ^ (-α)) * ENNReal.ofReal (|f n θ| ^ q) ∂(Q n) := hpoint
    _ = ENNReal.ofReal (δ ^ (-α)) * ∫⁻ θ in s, ENNReal.ofReal (|f n θ| ^ q) ∂(Q n) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (δ ^ (-α)) * ∫⁻ θ, ENNReal.ofReal (|f n θ| ^ q) ∂(Q n) :=
        mul_le_mul_right (setLIntegral_le_lintegral _ _) _
    _ ≤ ENNReal.ofReal (δ ^ (-α)) * (L + 1) := mul_le_mul_right hnL.le _

/-- Stochastic `L^q` moment criterion for `AsAUI`. -/
theorem asAUI_rpow_of_limsup_lintegral_lt_top
    {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    {P : Measure Ω} {f : ℕ → Ω → Θ → ℝ} {Q : ℕ → Ω → Measure Θ}
    {r q : ℝ} (hr : 0 < r) (hrq : r < q)
    (hf_meas : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, AEStronglyMeasurable (f n ω) (Q n ω))
    (hL : ∀ᵐ ω ∂P,
      limsup (fun n ↦ ∫⁻ θ, ENNReal.ofReal (|f n ω θ| ^ q) ∂(Q n ω)) atTop < ⊤) :
    AsAUI P (fun n ω θ ↦ |f n ω θ| ^ r) Q := by
  rw [asAUI_iff]
  filter_upwards [hf_meas, hL] with ω hωm hωL
  exact isAUI_rpow_of_limsup_lintegral_lt_top hr hrq hωm hωL

/-- Deterministic `L^q` (`q > 1`) moment criterion directly yielding `IsAUI f Q`. -/
theorem isAUI_of_limsup_lintegral_rpow_lt_top
    {Θ : Type*} [MeasurableSpace Θ] {f : ℕ → Θ → ℝ} {Q : ℕ → Measure Θ}
    {q : ℝ} (hq : 1 < q)
    (hf_meas : ∀ᶠ n in atTop, AEStronglyMeasurable (f n) (Q n))
    (hL : limsup (fun n ↦ ∫⁻ θ, ENNReal.ofReal (|f n θ| ^ q) ∂(Q n)) atTop < ⊤) :
    IsAUI f Q := by
  refine isAUI_of_eventually_abs_le
    (isAUI_rpow_of_limsup_lintegral_lt_top zero_lt_one hq hf_meas hL) ?_
  exact Eventually.of_forall fun n θ ↦ by simp

/-- Stochastic `L^q` (`q > 1`) moment criterion directly yielding `AsAUI P f Q`. -/
theorem asAUI_of_limsup_lintegral_rpow_lt_top
    {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    {P : Measure Ω} {f : ℕ → Ω → Θ → ℝ} {Q : ℕ → Ω → Measure Θ}
    {q : ℝ} (hq : 1 < q)
    (hf_meas : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, AEStronglyMeasurable (f n ω) (Q n ω))
    (hL : ∀ᵐ ω ∂P,
      limsup (fun n ↦ ∫⁻ θ, ENNReal.ofReal (|f n ω θ| ^ q) ∂(Q n ω)) atTop < ⊤) :
    AsAUI P f Q := by
  rw [asAUI_iff]
  filter_upwards [hf_meas, hL] with ω hωm hωL
  exact isAUI_of_limsup_lintegral_rpow_lt_top hq hωm hωL

/-- Deterministic `L^q` moment criterion for natural powers `θ ↦ f n θ ^ m` (`0 < m`,
`(m : ℝ) < q`). -/
theorem isAUI_pow_of_limsup_lintegral_lt_top
    {Θ : Type*} [MeasurableSpace Θ] {f : ℕ → Θ → ℝ} {Q : ℕ → Measure Θ}
    {m : ℕ} {q : ℝ} (hm : 0 < m) (hmq : (m : ℝ) < q)
    (hf_meas : ∀ᶠ n in atTop, AEStronglyMeasurable (f n) (Q n))
    (hL : limsup (fun n ↦ ∫⁻ θ, ENNReal.ofReal (|f n θ| ^ q) ∂(Q n)) atTop < ⊤) :
    IsAUI (fun n θ ↦ f n θ ^ m) Q := by
  refine isAUI_of_eventually_abs_le
    (isAUI_rpow_of_limsup_lintegral_lt_top (Nat.cast_pos.mpr hm) hmq hf_meas hL) ?_
  exact Eventually.of_forall fun n θ ↦ by
    rw [abs_pow, Real.rpow_natCast, abs_pow, abs_abs]

/-- Stochastic `L^q` moment criterion for natural powers `(n, ω, θ) ↦ f n ω θ ^ m` (`0 < m`,
`(m : ℝ) < q`). -/
theorem asAUI_pow_of_limsup_lintegral_lt_top
    {Ω Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    {P : Measure Ω} {f : ℕ → Ω → Θ → ℝ} {Q : ℕ → Ω → Measure Θ}
    {m : ℕ} {q : ℝ} (hm : 0 < m) (hmq : (m : ℝ) < q)
    (hf_meas : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, AEStronglyMeasurable (f n ω) (Q n ω))
    (hL : ∀ᵐ ω ∂P,
      limsup (fun n ↦ ∫⁻ θ, ENNReal.ofReal (|f n ω θ| ^ q) ∂(Q n ω)) atTop < ⊤) :
    AsAUI P (fun n ω θ ↦ f n ω θ ^ m) Q := by
  rw [asAUI_iff]
  filter_upwards [hf_meas, hL] with ω hωm hωL
  exact isAUI_pow_of_limsup_lintegral_lt_top hm hmq hωm hωL

end Papers.arxiv_2502_03846
