module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José A. Carrillo, Young-Pil Choi, Dowan Koo,
   Oliver Tse, "Exponential and algebraic decay in Euler--alignment system with nonlocal
   interaction forces", arXiv:2510.14123, https://arxiv.org/abs/2510.14123v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Topology.Algebra.Support
public import Papers.arxiv_2510_14123.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.CDF
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Infinity.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Density Measures, Wasserstein Estimates, and Asymptotic Reference Maps

Measure-theoretic, optimal-transport, and asymptotic-profile correspondence results for
José A. Carrillo, Young-Pil Choi, Dowan Koo, and Oliver Tse, *Exponential and algebraic decay in
Euler--alignment system with nonlocal interaction forces* (`arXiv:2510.14123`).

## Main declarations

- Section 1 (`densityMeasure` API): `isProbabilityMeasure_densityMeasure`,
  `noAtoms_densityMeasure`, `densityMeasure_support_eq_closure`,
  `isCompact_support_densityMeasure`, `nonempty_support_densityMeasure`,
  `exists_lt_mem_support_densityMeasure`, `diam_support_densityMeasure_pos`,
  `diam_image_support_densityMeasure_pos`, `integral_densityMeasure`,
  `integral_densityMeasure_real`, `densityMeasure_real_Iic`.
- Section 2 (Lemma 2.1): `lem_wst_le_eLpNorm`, `lem_wst_lp_bound`,
  `integral_norm_sq_eq_half_double_integral_add_norm_integral_sq`, `lem_wst_two_symm`,
  `wassersteinEDist_top_map_dirac`, `lem_wst_dirac_essDiam`,
  `eLpNorm_top_sub_prod_eq_ofReal_diam`, `lem_wst_dirac`,
  `eLpNorm_top_vel_sub_le_diam_1D`, `eLpNorm_two_vel_sub_eq`.
- Section 3 (Lemma 5.4, `LT_hydro_final_v2.tex:2422-2428`, & `etaRef`): `measureAsympCoulomb_eq`,
  `isProbabilityMeasure_measureAsympCoulomb`, `etaRef_mono`, `etaRef_mem_Icc`, `etaRef_sub_eq`,
  `abs_etaRef_sub_le`, `etaRef_continuous`, `etaRef_eq_neg_one_of_le`, `etaRef_eq_one_of_ge`,
  `integral_sign_sub_eq_etaRef`, `map_etaRef_eq_measureAsympCoulomb`, `lem_rin_chr`,
  `integral_etaRef_eq_zero`.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

public section

namespace Papers.arxiv_2510_14123

/-! ### Section 1: `densityMeasure` API -/

/-- A nonnegative integrable density with unit integral defines a probability measure. -/
theorem isProbabilityMeasure_densityMeasure {E : Type*} [MeasureSpace E] {ρ : E → ℝ}
    (hρ0 : ∀ x, 0 ≤ ρ x) (hρ1 : ∫ x, ρ x = 1) :
    IsProbabilityMeasure (densityMeasure ρ) := by
  have hint : Integrable ρ volume := integrable_of_integral_eq_one hρ1
  constructor
  rw [densityMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall hρ0), hρ1, ENNReal.ofReal_one]

/-- The density measure wrt an atomless ambient volume has no atoms. -/
theorem noAtoms_densityMeasure {E : Type*} [MeasureSpace E]
    [NullSingletonClass (volume : Measure E)] (ρ : E → ℝ) :
    NullSingletonClass (densityMeasure ρ) :=
  ⟨fun x ↦ by
    rw [densityMeasure_def]
    exact withDensity_absolutelyContinuous _ _ (measure_singleton x)⟩

/-- For a continuous nonnegative density on a space whose volume charges every nonempty open set,
the support of `densityMeasure ρ` equals the closure of `{x | 0 < ρ x}`. -/
theorem densityMeasure_support_eq_closure {E : Type*} [TopologicalSpace E] [MeasureSpace E]
    [OpensMeasurableSpace E] [Measure.IsOpenPosMeasure (volume : Measure E)] {ρ : E → ℝ}
    (hρ0 : ∀ x, 0 ≤ ρ x) (hρc : Continuous ρ) :
    (densityMeasure ρ).support = closure {x | 0 < ρ x} := by
  apply Set.Subset.antisymm
  · refine Measure.support_subset_of_isClosed isClosed_closure ?_
    rw [mem_ae_iff, densityMeasure_def,
      withDensity_apply _ isClosed_closure.isOpen_compl.measurableSet]
    refine (setLIntegral_eq_zero_iff' isClosed_closure.isOpen_compl.measurableSet
      hρc.measurable.ennreal_ofReal.aemeasurable).2 (.of_forall fun x hx ↦ ?_)
    have hle : ρ x ≤ 0 := by by_contra hlt; exact hx (subset_closure (lt_of_not_ge hlt))
    simp [le_antisymm hle (hρ0 x)]
  · refine closure_minimal (fun x hx ↦ ?_) Measure.isClosed_support
    have hx' : 0 < ρ x := Set.mem_ofPred.1 hx
    rw [Measure.support_eq_forall_isOpen]
    intro U hxU hUo
    have hV : IsOpen (U ∩ {y | ρ x / 2 < ρ y}) := hUo.inter (isOpen_lt continuous_const hρc)
    have hpos : 0 < volume (U ∩ {y | ρ x / 2 < ρ y}) :=
      hV.measure_pos volume ⟨x, hxU, Set.mem_ofPred.2 (half_lt_self hx')⟩
    calc (0 : ℝ≥0∞)
        < ENNReal.ofReal (ρ x / 2) * volume (U ∩ {y | ρ x / 2 < ρ y}) :=
          ENNReal.mul_pos (ENNReal.ofReal_pos.2 (half_pos hx')).ne' hpos.ne'
      _ = ∫⁻ _ in U ∩ {y | ρ x / 2 < ρ y}, ENNReal.ofReal (ρ x / 2) := (setLIntegral_const ..).symm
      _ ≤ ∫⁻ y in U ∩ {y | ρ x / 2 < ρ y}, ENNReal.ofReal (ρ y) :=
          setLIntegral_mono' hV.measurableSet fun _ hy ↦ ENNReal.ofReal_le_ofReal hy.2.le
      _ ≤ ∫⁻ y in U, ENNReal.ofReal (ρ y) := lintegral_mono_set inter_subset_left
      _ = (densityMeasure ρ) U := by rw [densityMeasure_def, withDensity_apply _ hUo.measurableSet]

/-- If `ρ` is continuous, nonnegative, and compactly supported, then `(densityMeasure ρ).support`
is compact. -/
theorem isCompact_support_densityMeasure {E : Type*} [TopologicalSpace E] [MeasureSpace E]
    [OpensMeasurableSpace E] [Measure.IsOpenPosMeasure (volume : Measure E)] {ρ : E → ℝ}
    (hρ0 : ∀ x, 0 ≤ ρ x) (hρc : Continuous ρ) (hcomp : HasCompactSupport ρ) :
    IsCompact (densityMeasure ρ).support := by
  rw [densityMeasure_support_eq_closure hρ0 hρc]
  have hsub : {x | 0 < ρ x} = Function.support ρ := by
    ext x; simp only [Set.mem_ofPred_eq, Function.mem_support]
    exact ⟨fun h ↦ h.ne', fun h ↦ lt_of_le_of_ne (hρ0 x) (Ne.symm h)⟩
  rwa [hsub]

/-- A nonnegative density with unit integral has nonempty measure support on a hereditarily
Lindelöf space. -/
theorem nonempty_support_densityMeasure {E : Type*} [TopologicalSpace E] [MeasureSpace E]
    [HereditarilyLindelofSpace E] {ρ : E → ℝ} (hρ0 : ∀ x, 0 ≤ ρ x) (hρ1 : ∫ x, ρ x = 1) :
    (densityMeasure ρ).support.Nonempty := by
  have := isProbabilityMeasure_densityMeasure hρ0 hρ1
  exact Measure.nonempty_support (IsProbabilityMeasure.ne_zero _)

/-- Any continuous nonnegative unit-mass density on `ℝ` has two strictly ordered points in the
support of `densityMeasure ρ`. -/
theorem exists_lt_mem_support_densityMeasure {ρ : ℝ → ℝ} (hρ0 : ∀ x, 0 ≤ ρ x)
    (hρc : Continuous ρ) (hρ1 : ∫ x, ρ x = 1) :
    ∃ x ∈ (densityMeasure ρ).support, ∃ y ∈ (densityMeasure ρ).support, y < x := by
  have hex : ∃ x₀ : ℝ, 0 < ρ x₀ := by
    by_contra h; push Not at h
    have hz : ρ = 0 := funext fun x ↦ le_antisymm (h x) (hρ0 x)
    simp [hz] at hρ1
  obtain ⟨x₀, hx₀⟩ := hex
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_lt continuous_const hρc) x₀ hx₀
  have hmem : ∀ z ∈ Metric.ball x₀ ε, z ∈ (densityMeasure ρ).support := fun z hz ↦ by
    rw [densityMeasure_support_eq_closure hρ0 hρc]; exact subset_closure (hball hz)
  refine ⟨x₀ + ε / 2, hmem _ ?_, x₀ - ε / 2, hmem _ ?_, by linarith⟩
  · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  · rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hε)]
    exact half_lt_self hε

/-- The diameter of the image of `(densityMeasure ρ).support` under a continuous strictly
increasing map is strictly positive. -/
theorem diam_image_support_densityMeasure_pos {ρ η : ℝ → ℝ} (hρ0 : ∀ x, 0 ≤ ρ x)
    (hρc : Continuous ρ) (hρ1 : ∫ x, ρ x = 1) (hcomp : HasCompactSupport ρ)
    (hηc : Continuous η) (hηm : StrictMono η) :
    0 < Metric.diam (η '' (densityMeasure ρ).support) := by
  obtain ⟨x, hx, y, hy, hyx⟩ := exists_lt_mem_support_densityMeasure hρ0 hρc hρ1
  calc (0 : ℝ) < η x - η y := sub_pos.2 (hηm hyx)
    _ ≤ dist (η x) (η y) := by rw [Real.dist_eq]; exact le_abs_self _
    _ ≤ Metric.diam (η '' (densityMeasure ρ).support) :=
      Metric.dist_le_diam_of_mem
        ((isCompact_support_densityMeasure hρ0 hρc hcomp).image hηc).isBounded
        ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩

/-- The support diameter of a compactly supported continuous unit-mass density on `ℝ` is strictly
positive. -/
theorem diam_support_densityMeasure_pos {ρ : ℝ → ℝ} (hρ0 : ∀ x, 0 ≤ ρ x) (hρc : Continuous ρ)
    (hρ1 : ∫ x, ρ x = 1) (hcomp : HasCompactSupport ρ) :
    0 < Metric.diam (densityMeasure ρ).support := by
  simpa using diam_image_support_densityMeasure_pos hρ0 hρc hρ1 hcomp continuous_id strictMono_id

/-- Integration against `densityMeasure ρ` equals integration against `ρ x • f x` wrt `volume`. -/
theorem integral_densityMeasure {E F : Type*} [TopologicalSpace E] [MeasureSpace E]
    [OpensMeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {ρ : E → ℝ}
    (hρ0 : ∀ x, 0 ≤ ρ x) (hρc : Continuous ρ) (f : E → F) :
    ∫ x, f x ∂(densityMeasure ρ) = ∫ x, ρ x • f x := by
  rw [densityMeasure_def, integral_withDensity_eq_integral_toReal_smul
    hρc.measurable.ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  congr 1 with x; rw [ENNReal.toReal_ofReal (hρ0 x)]

/-- Real-valued version of `integral_densityMeasure`. -/
theorem integral_densityMeasure_real {E : Type*} [TopologicalSpace E] [MeasureSpace E]
    [OpensMeasurableSpace E] {ρ : E → ℝ} (hρ0 : ∀ x, 0 ≤ ρ x) (hρc : Continuous ρ) (f : E → ℝ) :
    ∫ x, f x ∂(densityMeasure ρ) = ∫ x, ρ x * f x := by
  simpa [smul_eq_mul] using integral_densityMeasure hρ0 hρc f

/-- The real measure of `(-∞, x]` under `densityMeasure ρ` is the set integral of `ρ`. -/
theorem densityMeasure_real_Iic {ρ : ℝ → ℝ} (hρ0 : ∀ x, 0 ≤ ρ x) (hρint : Integrable ρ volume)
    (x : ℝ) : (densityMeasure ρ).real (Set.Iic x) = ∫ y in Set.Iic x, ρ y := by
  rw [measureReal_def, densityMeasure_def, withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal hρint.integrableOn (.of_forall hρ0),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun y _ ↦ hρ0 y)]

/-! ### Section 2: Lemma 2.1 -/

/-- Pushforward Wasserstein comparison bound: `W_p(T₁#μ₀, T₂#μ₀) ≤ ‖T₁ - T₂‖_{L^p(μ₀)}` for all
`p ∈ [0, ∞]`. -/
theorem lem_wst_le_eLpNorm {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {μ₀ : Measure E} {T₁ T₂ : E → E}
    (hT₁ : Measurable T₁) (hT₂ : Measurable T₂) (p : ℝ≥0∞) :
    TauCeti.wassersteinEDist p (μ₀.map T₁) (μ₀.map T₂) ≤
      eLpNorm (fun x ↦ T₁ x - T₂ x) p μ₀ := by
  refine (TauCeti.wassersteinEDist_map_le_eLpNorm (p := p) (TauCeti.isCoupling_graphPlan_id μ₀)
    hT₁.aestronglyMeasurable hT₂.aestronglyMeasurable).trans_eq ?_
  have hmeas_ed : Measurable fun q : E × E ↦ edist (T₁ q.1) (T₂ q.2) :=
    measurable_edist.comp ((hT₁.comp measurable_fst).prodMk (hT₂.comp measurable_snd))
  have hdiag : Measurable fun x : E ↦ (x, x) := measurable_id.prodMk measurable_id
  simp only [TauCeti.graphPlan_def, id_eq]
  rw [eLpNorm_map_measure hmeas_ed.aestronglyMeasurable hdiag.aemeasurable]
  refine eLpNorm_congr_eNorm_ae (measurable_edist.comp (hT₁.prodMk hT₂)).aestronglyMeasurable
    (hT₁.sub hT₂).aestronglyMeasurable (.of_forall fun _ ↦ by simp [eDist_eq_eNorm_sub])

/-- Pushforward `L^p` Wasserstein bound for finite `p ∈ (0, ∞)`. -/
theorem lem_wst_lp_bound {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {μ₀ : Measure E} {T₁ T₂ : E → E} {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hpt : p ≠ ⊤) (hT₁ : Measurable T₁) (hT₂ : Measurable T₂)
    (hLp : MemLp (fun x ↦ T₁ x - T₂ x) p μ₀) :
    TauCeti.wassersteinEDist p (μ₀.map T₁) (μ₀.map T₂) ≤
      ENNReal.ofReal ((∫ x, ‖T₁ x - T₂ x‖ ^ p.toReal ∂μ₀) ^ (1 / p.toReal)) := by
  refine (lem_wst_le_eLpNorm hT₁ hT₂ p).trans_eq ?_
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hLp.aestronglyMeasurable]
  have hlin : ∫⁻ x, ‖T₁ x - T₂ x‖ₑ ^ p.toReal ∂μ₀ =
      ENNReal.ofReal (∫ x, ‖T₁ x - T₂ x‖ ^ p.toReal ∂μ₀) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hLp.integrable_norm_rpow hp0 hpt)
      (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    exact lintegral_congr fun _ ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
  rw [hlin, ENNReal.ofReal_rpow_of_nonneg
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (by positivity)]

/-- Symmetrized variance identity in a real inner product space:
`∫ ‖f‖² dμ₀ = (1/2) ∬ ‖f(x) - f(y)‖² dμ₀(x) dμ₀(y) + ‖∫ f dμ₀‖²`. -/
theorem integral_norm_sq_eq_half_double_integral_add_norm_integral_sq {α E : Type*}
    [MeasurableSpace α] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ₀ : Measure α} [IsProbabilityMeasure μ₀] {f : α → E} (hf : MemLp f 2 μ₀) :
    ∫ x, ‖f x‖ ^ 2 ∂μ₀ =
      (1 / 2 : ℝ) * ∫ x, ∫ y, ‖f x - f y‖ ^ 2 ∂μ₀ ∂μ₀ + ‖∫ x, f x ∂μ₀‖ ^ 2 := by
  have hf1 : Integrable f μ₀ := hf.integrable one_le_two
  have hf2 : Integrable (fun x ↦ ‖f x‖ ^ 2) μ₀ := hf.integrable_norm_pow two_ne_zero
  have hinner : ∀ x, ∫ y, ‖f x - f y‖ ^ 2 ∂μ₀ =
      ‖f x‖ ^ 2 - 2 * inner ℝ (f x) (∫ y, f y ∂μ₀) + ∫ y, ‖f y‖ ^ 2 ∂μ₀ := fun x ↦ by
    have hin : Integrable (fun y ↦ inner ℝ (f x) (f y)) μ₀ :=
      (innerSL ℝ (f x)).integrable_comp hf1
    have hcomm : ∫ y, inner ℝ (f x) (f y) ∂μ₀ = inner ℝ (f x) (∫ y, f y ∂μ₀) := by
      simpa [innerSL_apply_apply] using (innerSL ℝ (f x)).integral_comp_comm hf1
    have hstep : (fun y ↦ ‖f x - f y‖ ^ 2) =
        fun y ↦ (‖f x‖ ^ 2 - 2 * inner ℝ (f x) (f y)) + ‖f y‖ ^ 2 := funext fun y ↦
      norm_sub_sq_real (f x) (f y)
    have h12 : Integrable (fun y ↦ ‖f x‖ ^ 2 - 2 * inner ℝ (f x) (f y)) μ₀ :=
      (integrable_const _).sub (hin.const_mul 2)
    rw [hstep, integral_add h12 hf2, integral_sub (integrable_const _) (hin.const_mul 2),
      integral_const_mul, integral_const, probReal_univ, one_smul, hcomm]
  simp_rw [hinner]
  have hswap : (fun x ↦ inner ℝ (f x) (∫ y, f y ∂μ₀)) = fun x ↦ inner ℝ (∫ y, f y ∂μ₀) (f x) :=
    funext fun _ ↦ real_inner_comm _ _
  have hout : Integrable (fun x ↦ inner ℝ (f x) (∫ y, f y ∂μ₀)) μ₀ :=
    hswap ▸ (innerSL ℝ (∫ y, f y ∂μ₀)).integrable_comp hf1
  have hcomm2 : ∫ x, inner ℝ (f x) (∫ y, f y ∂μ₀) ∂μ₀ = ‖∫ x, f x ∂μ₀‖ ^ 2 := by
    rw [hswap]
    simpa [innerSL_apply_apply, real_inner_self_eq_norm_sq] using
      (innerSL ℝ (∫ y, f y ∂μ₀)).integral_comp_comm hf1
  have hsub : Integrable (fun x ↦ ‖f x‖ ^ 2 - 2 * inner ℝ (f x) (∫ y, f y ∂μ₀)) μ₀ :=
    hf2.sub (hout.const_mul 2)
  rw [integral_add hsub (integrable_const _), integral_sub hf2 (hout.const_mul 2),
    integral_const_mul, integral_const, probReal_univ, one_smul, hcomm2]
  ring

/-- Symmetrized `W_2` pushforward bound under zero mean difference. -/
theorem lem_wst_two_symm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {μ₀ : Measure E} [IsProbabilityMeasure μ₀] {T₁ T₂ : E → E}
    (hT₁ : Measurable T₁) (hT₂ : Measurable T₂) (hLp : MemLp (fun x ↦ T₁ x - T₂ x) 2 μ₀)
    (hmean : ∫ x, (T₁ x - T₂ x) ∂μ₀ = 0) :
    TauCeti.wassersteinEDist 2 (μ₀.map T₁) (μ₀.map T₂) ≤
      ENNReal.ofReal (Real.sqrt ((1 / 2 : ℝ) *
        ∫ x, ∫ y, ‖(T₁ x - T₂ x) - (T₁ y - T₂ y)‖ ^ 2 ∂μ₀ ∂μ₀)) := by
  have h := lem_wst_lp_bound (p := 2) two_ne_zero ENNReal.ofNat_ne_top hT₁ hT₂ hLp
  have hid := integral_norm_sq_eq_half_double_integral_add_norm_integral_sq hLp
  rw [hmean, norm_zero, zero_pow two_ne_zero, add_zero] at hid
  refine h.trans_eq ?_
  have hrpow : (fun x : E ↦ ‖T₁ x - T₂ x‖ ^ (2 : ℝ)) = fun x ↦ ‖T₁ x - T₂ x‖ ^ (2 : ℕ) :=
    funext fun x ↦ Real.rpow_two _
  simp only [ENNReal.toReal_ofNat, Real.sqrt_eq_rpow, hrpow, hid]

/-- Exact `W_∞` distance between a pushforward `T₁#μ₀` and a Dirac measure `δ_{x_c}`. -/
theorem wassersteinEDist_top_map_dirac {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {μ₀ : Measure E}
    [IsProbabilityMeasure μ₀] {T₁ : E → E} (hT₁ : Measurable T₁) (x_c : E) :
    TauCeti.wassersteinEDist ∞ (μ₀.map T₁) (Measure.dirac x_c) =
      eLpNorm (fun x ↦ T₁ x - x_c) ∞ μ₀ := by
  have hmeas_ed : Measurable fun y : E ↦ edist y x_c :=
    measurable_edist.comp (measurable_id.prodMk measurable_const)
  rw [TauCeti.wassersteinEDist_dirac_right measurable_edist,
    eLpNorm_map_measure hmeas_ed.aestronglyMeasurable hT₁.aemeasurable]
  exact eLpNorm_congr_eNorm_ae (hmeas_ed.comp hT₁).aestronglyMeasurable
    (hT₁.sub measurable_const).aestronglyMeasurable
    (.of_forall fun _ ↦ by simp [eDist_eq_eNorm_sub])

/-- General essential-diameter equivalence for `W_∞(T₁#μ₀, δ_{x_c})` when `x_c = ∫ T₁ dμ₀` and the
essential diameter `D_{T₁}` is finite. -/
theorem lem_wst_dirac_essDiam {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {μ₀ : Measure E} [IsProbabilityMeasure μ₀] {T₁ : E → E} (hT₁ : Measurable T₁)
    (hD : eLpNorm (fun p : E × E ↦ T₁ p.1 - T₁ p.2) ∞ (μ₀.prod μ₀) ≠ ⊤) :
    (1 / 2 : ℝ≥0∞) * eLpNorm (fun p : E × E ↦ T₁ p.1 - T₁ p.2) ∞ (μ₀.prod μ₀) ≤
      TauCeti.wassersteinEDist ∞ (μ₀.map T₁) (Measure.dirac (∫ x, T₁ x ∂μ₀)) ∧
    TauCeti.wassersteinEDist ∞ (μ₀.map T₁) (Measure.dirac (∫ x, T₁ x ∂μ₀)) ≤
      eLpNorm (fun p : E × E ↦ T₁ p.1 - T₁ p.2) ∞ (μ₀.prod μ₀) := by
  set x_c : E := ∫ x, T₁ x ∂μ₀
  set D : ℝ≥0∞ := eLpNorm (fun p : E × E ↦ T₁ p.1 - T₁ p.2) ∞ (μ₀.prod μ₀)
  have hsub_m : Measurable (fun p : E × E ↦ T₁ p.1 - T₁ p.2) :=
    (hT₁.comp measurable_fst).sub (hT₁.comp measurable_snd)
  have hxc_m : Measurable (fun x : E ↦ T₁ x - x_c) := hT₁.sub measurable_const
  rw [wassersteinEDist_top_map_dirac hT₁ x_c]
  constructor
  · set R : ℝ≥0∞ := eLpNorm (fun x ↦ T₁ x - x_c) ∞ μ₀
    have hae : ∀ᵐ x ∂μ₀, ‖T₁ x - x_c‖ₑ ≤ R := by
      have h1 := ae_le_eLpNormEssSup (f := fun x ↦ T₁ x - x_c) (μ := μ₀)
      rwa [← eLpNorm_exponent_top hxc_m.aestronglyMeasurable] at h1
    have hDle : D ≤ 2 * R := by
      change eLpNorm (fun p : E × E ↦ T₁ p.1 - T₁ p.2) ∞ (μ₀.prod μ₀) ≤ 2 * R
      rw [eLpNorm_exponent_top hsub_m.aestronglyMeasurable]
      refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae,
        Measure.quasiMeasurePreserving_snd.ae hae] with p h1 h2
      calc ‖T₁ p.1 - T₁ p.2‖ₑ = ‖(T₁ p.1 - x_c) - (T₁ p.2 - x_c)‖ₑ := by
            rw [sub_sub_sub_cancel_right]
        _ ≤ ‖T₁ p.1 - x_c‖ₑ + ‖T₁ p.2 - x_c‖ₑ := eNorm_sub_le
        _ ≤ R + R := add_le_add h1 h2
        _ = 2 * R := (two_mul R).symm
    calc (1 / 2 : ℝ≥0∞) * D ≤ (1 / 2 : ℝ≥0∞) * (2 * R) := by gcongr
      _ = R := by rw [← mul_assoc, one_div, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
          one_mul]
  · have hDae : ∀ᵐ x ∂μ₀, ∀ᵐ y ∂μ₀, ‖T₁ x - T₁ y‖ ≤ D.toReal := by
      have h1 := ae_le_eLpNormEssSup (f := fun p : E × E ↦ T₁ p.1 - T₁ p.2) (μ := μ₀.prod μ₀)
      rw [← eLpNorm_exponent_top hsub_m.aestronglyMeasurable] at h1
      filter_upwards [Measure.ae_ae_of_ae_prod h1] with x hx
      filter_upwards [hx] with y hy
      rwa [← ENNReal.ofReal_le_iff_le_toReal hD, ofReal_norm]
    obtain ⟨x₀, hx₀⟩ := hDae.exists
    have hT1_int : Integrable T₁ μ₀ :=
      Integrable.mono' (integrable_const (‖T₁ x₀‖ + D.toReal)) hT₁.aestronglyMeasurable
        (hx₀.mono fun y hy ↦ by
          calc ‖T₁ y‖ = ‖T₁ x₀ - (T₁ x₀ - T₁ y)‖ := by rw [sub_sub_cancel]
            _ ≤ ‖T₁ x₀‖ + ‖T₁ x₀ - T₁ y‖ := norm_sub_le _ _
            _ ≤ ‖T₁ x₀‖ + D.toReal := add_le_add_right hy _)
    rw [eLpNorm_exponent_top hxc_m.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (hDae.mono fun x hx ↦ ?_)
    have hdiff : T₁ x - x_c = ∫ y, (T₁ x - T₁ y) ∂μ₀ := by
      rw [integral_sub (integrable_const _) hT1_int, integral_const, probReal_univ, one_smul]
    have hnorm : ‖T₁ x - x_c‖ ≤ D.toReal := by
      calc ‖T₁ x - x_c‖ = ‖∫ y, (T₁ x - T₁ y) ∂μ₀‖ := by rw [hdiff]
        _ ≤ ∫ y, ‖T₁ x - T₁ y‖ ∂μ₀ := norm_integral_le_integral_norm _
        _ ≤ ∫ _, D.toReal ∂μ₀ :=
          integral_mono_ae (((integrable_const _).sub hT1_int :
            Integrable (fun y ↦ T₁ x - T₁ y) μ₀).norm) (integrable_const _) hx
        _ = D.toReal := by rw [integral_const, probReal_univ, one_smul]
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal hnorm).trans (ENNReal.ofReal_toReal hD).le

/-- For a continuous map on a probability space with compact support, the `L^∞` essential diameter
of `(x, y) ↦ T₁ x - T₁ y` equals `Metric.diam (T₁ '' μ₀.support)`. -/
theorem eLpNorm_top_sub_prod_eq_ofReal_diam {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {μ₀ : Measure E}
    [IsProbabilityMeasure μ₀] {T₁ : E → E} (hT₁ : Continuous T₁) (hsupp : IsCompact μ₀.support) :
    eLpNorm (fun p : E × E ↦ T₁ p.1 - T₁ p.2) ∞ (μ₀.prod μ₀) =
      ENNReal.ofReal (Metric.diam (T₁ '' μ₀.support)) := by
  have hsub_m : Measurable (fun p : E × E ↦ T₁ p.1 - T₁ p.2) :=
    (hT₁.measurable.comp measurable_fst).sub (hT₁.measurable.comp measurable_snd)
  rw [eLpNorm_exponent_top hsub_m.aestronglyMeasurable]
  have hle : eLpNormEssSup (fun p : E × E ↦ T₁ p.1 - T₁ p.2) (μ₀.prod μ₀) ≤
      ENNReal.ofReal (Metric.diam (T₁ '' μ₀.support)) := by
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae Measure.support_mem_ae,
      Measure.quasiMeasurePreserving_snd.ae Measure.support_mem_ae] with p hx hy
    rw [← ofReal_norm, ← dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal
      (Metric.dist_le_diam_of_mem (hsupp.image hT₁).isBounded ⟨p.1, hx, rfl⟩ ⟨p.2, hy, rfl⟩)
  refine le_antisymm hle ?_
  set D : ℝ≥0∞ := eLpNormEssSup (fun p : E × E ↦ T₁ p.1 - T₁ p.2) (μ₀.prod μ₀)
  have hDtop : D ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  rw [ENNReal.ofReal_le_iff_le_toReal hDtop]
  refine Metric.diam_le_of_forall_dist_le ENNReal.toReal_nonneg ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set U := T₁ ⁻¹' Metric.ball (T₁ x) (ε / 2)
  set V := T₁ ⁻¹' Metric.ball (T₁ y) (ε / 2)
  have hUVpos : 0 < (μ₀.prod μ₀) (U ×ˢ V) := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos
      ((Measure.mem_support_iff_forall x).1 hx U
        (hT₁.continuousAt (Metric.ball_mem_nhds _ (half_pos hε)))).ne'
      ((Measure.mem_support_iff_forall y).1 hy V
        (hT₁.continuousAt (Metric.ball_mem_nhds _ (half_pos hε)))).ne'
  have hex : ∃ p ∈ U ×ˢ V, ‖T₁ p.1 - T₁ p.2‖ₑ ≤ D := by
    by_contra h; push Not at h
    exact hUVpos.ne' (measure_mono_null (fun p hp ↦ not_le_of_gt (h p hp))
      (ae_le_eLpNormEssSup (f := fun p : E × E ↦ T₁ p.1 - T₁ p.2) (μ := μ₀.prod μ₀)))
  obtain ⟨⟨x', y'⟩, ⟨hx', hy'⟩, hxy'⟩ := hex
  have hd : dist (T₁ x') (T₁ y') ≤ D.toReal := by
    rwa [dist_eq_norm, ← ENNReal.ofReal_le_iff_le_toReal hDtop, ofReal_norm]
  calc dist (T₁ x) (T₁ y)
      ≤ dist (T₁ x) (T₁ x') + dist (T₁ x') (T₁ y') + dist (T₁ y') (T₁ y) :=
        (dist_triangle _ _ _).trans (add_le_add_left (dist_triangle _ _ _) _)
    _ ≤ D.toReal + ε := by
        rw [dist_comm (T₁ x) (T₁ x')]
        linarith [show dist (T₁ x') (T₁ x) < ε / 2 from hx',
          show dist (T₁ y') (T₁ y) < ε / 2 from hy', hd]

/-- Lemma 2.1(ii): for continuous `T₁` on a probability space with compact support,
`W_∞(T₁#μ₀, δ_{x_c}) = ‖T₁ - x_c‖_{L^∞(μ₀)}` is equivalent to `diam(T₁(supp μ₀))` up to a
factor of `2`. -/
theorem lem_wst_dirac {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {μ₀ : Measure E}
    [IsProbabilityMeasure μ₀] {T₁ : E → E} (hT₁ : Continuous T₁) (hsupp : IsCompact μ₀.support) :
    TauCeti.wassersteinEDist ∞ (μ₀.map T₁) (Measure.dirac (∫ x, T₁ x ∂μ₀)) =
      eLpNorm (fun x ↦ T₁ x - ∫ y, T₁ y ∂μ₀) ∞ μ₀ ∧
    (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (Metric.diam (T₁ '' μ₀.support)) ≤
      TauCeti.wassersteinEDist ∞ (μ₀.map T₁) (Measure.dirac (∫ x, T₁ x ∂μ₀)) ∧
    TauCeti.wassersteinEDist ∞ (μ₀.map T₁) (Measure.dirac (∫ x, T₁ x ∂μ₀)) ≤
      ENNReal.ofReal (Metric.diam (T₁ '' μ₀.support)) := by
  have hdiam := eLpNorm_top_sub_prod_eq_ofReal_diam hT₁ hsupp
  obtain ⟨hl, hu⟩ := lem_wst_dirac_essDiam hT₁.measurable (hdiam ▸ ENNReal.ofReal_ne_top)
  rw [hdiam] at hl hu
  exact ⟨wassersteinEDist_top_map_dirac hT₁.measurable _, hl, hu⟩

/-- 1D Eulerian velocity `L^∞` fluctuation bound:
`‖u(t, ·) - u_∞‖_{L^∞(ρ(t))} ≤ diam(v(t, supp μ₀))`. -/
theorem eLpNorm_top_vel_sub_le_diam_1D {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    {ρt ut ηt vt : ℝ → ℝ} {u_inf : ℝ}
    (hmap : densityMeasure ρt = μ₀.map ηt) (hη : Continuous ηt) (hu : Continuous ut)
    (hv : ∀ x, vt x = ut (ηt x)) (hmean : ∫ x, vt x ∂μ₀ = u_inf)
    (hsupp : IsCompact μ₀.support) :
    eLpNorm (fun z ↦ ut z - u_inf) ∞ (densityMeasure ρt) ≤
      ENNReal.ofReal (Metric.diam (vt '' μ₀.support)) := by
  have hv_cont : Continuous vt := (funext hv : vt = ut ∘ ηt) ▸ hu.comp hη
  have h1 : eLpNorm (fun z ↦ ut z - u_inf) ∞ (densityMeasure ρt) =
      eLpNorm (fun x ↦ vt x - u_inf) ∞ μ₀ := by
    rw [hmap, eLpNorm_map_measure (hu.fun_sub continuous_const).aestronglyMeasurable
      hη.measurable.aemeasurable]
    congr 1 with x; exact congrArg (· - u_inf) (hv x).symm
  rw [h1, ← hmean]
  have ⟨heq, _, hle⟩ := lem_wst_dirac hv_cont hsupp
  rwa [← heq]

/-- Hilbert-space Eulerian velocity `L^2` fluctuation identity:
`‖u(t, ·) - u_∞‖_{L^2(ρ(t))} = √((1/2) ∬ ‖v(t, x) - v(t, y)‖² dμ₀(x) dμ₀(y))`. -/
theorem eLpNorm_two_vel_sub_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasureSpace E] [BorelSpace E]
    {μ₀ : Measure E} [IsProbabilityMeasure μ₀] {ρt : E → ℝ} {ut ηt vt : E → E} {u_inf : E}
    (hmap : densityMeasure ρt = μ₀.map ηt) (hη : Measurable ηt) (hu : Measurable ut)
    (hv : ∀ x, vt x = ut (ηt x)) (hLp : MemLp vt 2 μ₀) (hmean : ∫ x, vt x ∂μ₀ = u_inf) :
    eLpNorm (fun z ↦ ut z - u_inf) 2 (densityMeasure ρt) =
      ENNReal.ofReal (Real.sqrt ((1 / 2 : ℝ) *
        ∫ x, ∫ y, ‖vt x - vt y‖ ^ 2 ∂μ₀ ∂μ₀)) := by
  have h1 : eLpNorm (fun z ↦ ut z - u_inf) 2 (densityMeasure ρt) =
      eLpNorm (fun x ↦ vt x - u_inf) 2 μ₀ := by
    have hsub_m : Measurable fun z ↦ ut z - u_inf := hu.sub measurable_const
    rw [hmap, eLpNorm_map_measure hsub_m.aestronglyMeasurable hη.aemeasurable]
    congr 1 with x; exact congrArg (· - u_inf) (hv x).symm
  have hLp_sub : MemLp (fun x ↦ vt x - u_inf) 2 μ₀ := hLp.sub (memLp_const u_inf)
  have hmean0 : ∫ x, (vt x - u_inf) ∂μ₀ = 0 := by
    rw [integral_sub (hLp.integrable one_le_two) (integrable_const _), hmean,
      integral_const, probReal_univ, one_smul, sub_self]
  have hid := integral_norm_sq_eq_half_double_integral_add_norm_integral_sq hLp_sub
  rw [hmean0, norm_zero, zero_pow two_ne_zero, add_zero] at hid
  rw [h1, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hLp_sub.aestronglyMeasurable]
  have hlin : ∫⁻ x, ‖vt x - u_inf‖ₑ ^ (2 : ℝ≥0∞).toReal ∂μ₀ =
      ENNReal.ofReal (∫ x, ‖vt x - u_inf‖ ^ (2 : ℕ) ∂μ₀) := by
    rw [ENNReal.toReal_ofNat, ofReal_integral_eq_lintegral_ofReal
      (hLp_sub.integrable_norm_pow two_ne_zero) (.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun _ ↦ by
      rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [hlin, ENNReal.toReal_ofNat, ENNReal.ofReal_rpow_of_nonneg
    (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity), ← Real.sqrt_eq_rpow, hid]
  congr 2; simp_rw [sub_sub_sub_cancel_right]

/-! ### Section 3: Lemma 5.4 & `etaRef` API -/

/-- Explicit characterization of the 1D Coulomb--quadratic asymptotic measure as
`(1 / 2) • volume.restrict [c - 1, c + 1]`. -/
theorem measureAsympCoulomb_eq (c : ℝ) :
    measureAsympCoulomb c = (1 / 2 : ℝ≥0∞) • volume.restrict (Set.Icc (c - 1) (c + 1)) := by
  rw [measureAsympCoulomb_def, densityMeasure_def, rhoAsympCoulomb_def]
  have hind : (fun x : ℝ ↦
      ENNReal.ofReal (Set.indicator (Set.Icc (c - 1) (c + 1)) (fun _ ↦ (1 : ℝ) / 2) x)) =
      Set.indicator (Set.Icc (c - 1) (c + 1)) (fun _ ↦ (1 / 2 : ℝ≥0∞)) := by
    ext x; by_cases hx : x ∈ Set.Icc (c - 1) (c + 1) <;> simp [hx]
  rw [hind, withDensity_indicator measurableSet_Icc, withDensity_const]

/-- The asymptotic uniform profile `measureAsympCoulomb c` is a probability measure. -/
theorem isProbabilityMeasure_measureAsympCoulomb (c : ℝ) :
    IsProbabilityMeasure (measureAsympCoulomb c) := by
  constructor
  rw [measureAsympCoulomb_eq, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Icc, show (c + 1) - (c - 1) = (2 : ℝ) by ring, ENNReal.ofReal_ofNat, one_div,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- `etaRef μ₀` is nondecreasing for any finite measure `μ₀`. -/
theorem etaRef_mono {μ₀ : Measure ℝ} [IsFiniteMeasure μ₀] : Monotone (etaRef μ₀) := fun _ _ hxy ↦ by
  simp only [etaRef_apply]
  linarith [measureReal_mono (Set.Iic_subset_Iic.2 hxy) (measure_ne_top μ₀ _)]

/-- `etaRef μ₀` takes values in `[-1, 1]` for any probability measure `μ₀`. -/
theorem etaRef_mem_Icc {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] (x : ℝ) :
    etaRef μ₀ x ∈ Set.Icc (-1 : ℝ) 1 := by
  simp only [etaRef_apply, Set.mem_Icc]
  have h1 : μ₀.real (Set.Iic x) ≤ 1 :=
    (measureReal_mono (Set.subset_univ (Set.Iic x)) (measure_ne_top μ₀ _)).trans_eq probReal_univ
  exact ⟨by linarith [measureReal_nonneg (μ := μ₀) (s := Set.Iic x)], by linarith⟩

/-- Increment identity `etaRef μ₀ x - etaRef μ₀ y = 2 * μ₀.real (y, x]` for `y ≤ x`. -/
theorem etaRef_sub_eq {μ₀ : Measure ℝ} [IsFiniteMeasure μ₀] {x y : ℝ} (hyx : y ≤ x) :
    etaRef μ₀ x - etaRef μ₀ y = 2 * μ₀.real (Set.Ioc y x) := by
  simp only [etaRef_apply]
  rw [← Set.Iic_union_Ioc_eq_Iic hyx,
    measureReal_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc]
  ring

/-- `|etaRef μ₀ x - etaRef μ₀ y| ≤ 2` for any probability measure `μ₀`. -/
theorem abs_etaRef_sub_le {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] (x y : ℝ) :
    |etaRef μ₀ x - etaRef μ₀ y| ≤ 2 := by
  have hx := etaRef_mem_Icc (μ₀ := μ₀) x; have hy := etaRef_mem_Icc (μ₀ := μ₀) y
  exact abs_le.2 ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

/-- `etaRef μ₀` is continuous for any atomless finite measure `μ₀` on `ℝ`. -/
theorem etaRef_continuous {μ₀ : Measure ℝ} [IsFiniteMeasure μ₀] [NullSingletonClass μ₀] :
    Continuous (etaRef μ₀) := by
  rw [Metric.continuous_iff]; intro x ε hε
  have hlim : ∀ (s : ℕ → Set ℝ), (∀ n, MeasurableSet (s n)) → Antitone s →
      μ₀ (⋂ n, s n) = 0 → ∃ n : ℕ, μ₀.real (s n) < ε / 2 := fun s hm ha h0 ↦ by
    have hl := tendsto_measure_iInter_atTop (μ := μ₀) (s := s)
      (fun n ↦ (hm n).nullMeasurableSet) ha ⟨0, measure_ne_top μ₀ _⟩
    rw [h0] at hl
    have ht : Tendsto (fun n ↦ μ₀.real (s n)) atTop (𝓝 0) := by
      simp_rw [measureReal_def]
      simpa [Function.comp_def] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hl
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop.1 ht (ε / 2) (half_pos hε)
    exact ⟨n, by
      have := hn n le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at this⟩
  obtain ⟨n₁, hn₁⟩ := hlim (fun n ↦ Set.Ioc x (x + 1 / (n + 1 : ℝ)))
    (fun _ ↦ measurableSet_Ioc) (fun _ _ h ↦ Set.Ioc_subset_Ioc_right (by gcongr)) (by
      have hI : (⋂ n : ℕ, Set.Ioc x (x + 1 / (n + 1 : ℝ))) = ∅ := by
        ext z
        simp only [Set.mem_iInter, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false, not_forall]
        by_cases hxz : x < z
        · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hxz)
          exact ⟨n, fun h ↦ by linarith [h.2]⟩
        · exact ⟨0, fun h ↦ hxz h.1⟩
      rw [hI, measure_empty])
  obtain ⟨n₂, hn₂⟩ := hlim (fun n ↦ Set.Ioc (x - 1 / (n + 1 : ℝ)) x)
    (fun _ ↦ measurableSet_Ioc) (fun _ _ h ↦ Set.Ioc_subset_Ioc_left (by gcongr)) (by
      have hI : (⋂ n : ℕ, Set.Ioc (x - 1 / (n + 1 : ℝ)) x) = {x} := by
        ext z; simp only [Set.mem_iInter, Set.mem_Ioc, Set.mem_singleton_iff]
        refine ⟨fun h ↦ le_antisymm (h 0).2 (le_of_not_gt fun hlt ↦ ?_),
          fun hz n ↦ hz ▸ ⟨by linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity], le_rfl⟩⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt); linarith [(h n).1]
      rw [hI, measure_singleton])
  refine ⟨min (1 / (n₁ + 1 : ℝ)) (1 / (n₂ + 1 : ℝ)), lt_min (by positivity) (by positivity),
    fun y hy ↦ ?_⟩
  rw [Real.dist_eq] at hy ⊢
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonneg (sub_nonneg.2 (etaRef_mono hxy)), etaRef_sub_eq hxy]
    have hle : y ≤ x + 1 / (n₁ + 1 : ℝ) := by
      linarith [(abs_lt.1 hy).2, min_le_left (1 / (n₁ + 1 : ℝ)) (1 / (n₂ + 1 : ℝ))]
    have : μ₀.real (Set.Ioc x y) ≤ μ₀.real (Set.Ioc x (x + 1 / (n₁ + 1 : ℝ))) :=
      measureReal_mono (Set.Ioc_subset_Ioc_right hle) (measure_ne_top μ₀ _)
    linarith
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (etaRef_mono hyx)), etaRef_sub_eq hyx]
    have hle : x - 1 / (n₂ + 1 : ℝ) ≤ y := by
      linarith [(abs_lt.1 hy).1, min_le_right (1 / (n₁ + 1 : ℝ)) (1 / (n₂ + 1 : ℝ))]
    have : μ₀.real (Set.Ioc y x) ≤ μ₀.real (Set.Ioc (x - 1 / (n₂ + 1 : ℝ)) x) :=
      measureReal_mono (Set.Ioc_subset_Ioc_left hle) (measure_ne_top μ₀ _)
    linarith

private theorem tendsto_etaRef_atBot {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] :
    Tendsto (etaRef μ₀) atBot (𝓝 (-1)) := by
  rw [show etaRef μ₀ = fun x ↦ 2 * ProbabilityTheory.cdf μ₀ x - 1 from
    funext fun _ ↦ by rw [etaRef_apply, ProbabilityTheory.cdf_eq_real]]
  simpa using
    (tendsto_const_nhds.mul (ProbabilityTheory.tendsto_cdf_atBot μ₀)).sub tendsto_const_nhds

private theorem tendsto_etaRef_atTop {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] :
    Tendsto (etaRef μ₀) atTop (𝓝 1) := by
  rw [show etaRef μ₀ = fun x ↦ 2 * ProbabilityTheory.cdf μ₀ x - 1 from
    funext fun _ ↦ by rw [etaRef_apply, ProbabilityTheory.cdf_eq_real]]
  have hl := ((tendsto_const_nhds (x := (2 : ℝ))).mul
    (ProbabilityTheory.tendsto_cdf_atTop μ₀)).sub (tendsto_const_nhds (x := (1 : ℝ)))
  norm_num at hl; exact hl

/-- For an atomless probability measure with compact support, `etaRef μ₀ x = -1` for all
`x ≤ sInf μ₀.support`. -/
theorem etaRef_eq_neg_one_of_le {μ₀ : Measure ℝ} [NullSingletonClass μ₀]
    (hsupp : IsCompact μ₀.support) {x : ℝ} (hx : x ≤ sInf μ₀.support) : etaRef μ₀ x = -1 := by
  have hio : μ₀ (Set.Iio x) = 0 :=
    measure_mono_null (show Set.Iio x ⊆ μ₀.supportᶜ from fun y hy hmem ↦ by
      linarith [csInf_le hsupp.bddBelow hmem, show y < x from hy])
      (Measure.measure_compl_support (μ := μ₀))
  have hic : μ₀ (Set.Iic x) = 0 := by
    rw [← Set.Iio_union_right]; exact measure_union_null hio (measure_singleton x)
  simp [etaRef_apply, measureReal_def, hic]

/-- For a probability measure with compact support, `etaRef μ₀ x = 1` for all
`sSup μ₀.support ≤ x`. -/
theorem etaRef_eq_one_of_ge {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (hsupp : IsCompact μ₀.support) {x : ℝ} (hx : sSup μ₀.support ≤ x) : etaRef μ₀ x = 1 := by
  have hcompl : μ₀ (Set.Iic x)ᶜ = 0 := by
    rw [Set.compl_Iic]
    exact measure_mono_null (show Set.Ioi x ⊆ μ₀.supportᶜ from fun y hy hmem ↦ by
      linarith [le_csSup hsupp.bddAbove hmem, show x < y from hy])
      (Measure.measure_compl_support (μ := μ₀))
  have hic : μ₀ (Set.Iic x) = 1 := by
    have h := measure_add_measure_compl (μ := μ₀) (s := Set.Iic x) measurableSet_Iic
    rwa [hcompl, add_zero, measure_univ] at h
  simp only [etaRef_apply, measureReal_def, hic, ENNReal.toReal_one]; norm_num

/-- For an atomless probability measure `μ₀`, `∫ y, sgn(x - y) dμ₀(y) = etaRef μ₀ x`. -/
theorem integral_sign_sub_eq_etaRef {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    [NullSingletonClass μ₀] (x : ℝ) : ∫ y, Real.sign (x - y) ∂μ₀ = etaRef μ₀ x := by
  have hae : (fun y ↦ Real.sign (x - y)) =ᵐ[μ₀]
      fun y ↦ Set.indicator (Set.Iic x) (fun _ ↦ (1 : ℝ)) y -
        Set.indicator (Set.Ioi x) (fun _ ↦ (1 : ℝ)) y := by
    filter_upwards [show ∀ᵐ y ∂μ₀, y ≠ x by rw [ae_iff]; simp] with y hy
    rcases lt_or_gt_of_ne hy with hlt | hgt
    · rw [Real.sign_of_pos (sub_pos.2 hlt), Set.indicator_of_mem hlt.le,
        Set.indicator_of_notMem (not_lt.2 hlt.le), sub_zero]
    · rw [Real.sign_of_neg (sub_neg.2 hgt), Set.indicator_of_notMem (not_le.2 hgt),
        Set.indicator_of_mem hgt, zero_sub]
  rw [integral_congr_ae hae,
    integral_sub ((integrable_const _).indicator measurableSet_Iic)
      ((integrable_const _).indicator measurableSet_Ioi),
    integral_indicator_const _ measurableSet_Iic, integral_indicator_const _ measurableSet_Ioi,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← Set.compl_Iic,
    probReal_compl_eq_one_sub measurableSet_Iic, etaRef_apply]
  ring

/-- Lemma 5.4 (centered): the reference map `etaRef μ₀` pushes any atomless probability measure
`μ₀` forward to the uniform probability measure `measureAsympCoulomb 0` on `[-1, 1]`. -/
theorem map_etaRef_eq_measureAsympCoulomb {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    [NullSingletonClass μ₀] : μ₀.map (etaRef μ₀) = measureAsympCoulomb 0 := by
  have hcont : Continuous (etaRef μ₀) := etaRef_continuous
  have := isProbabilityMeasure_measureAsympCoulomb 0
  refine Measure.ext_of_Iic (μ₀.map (etaRef μ₀)) (measureAsympCoulomb 0) fun s ↦ ?_
  rw [Measure.map_apply hcont.measurable measurableSet_Iic, measureAsympCoulomb_eq,
    smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Iic]
  by_cases hs1 : s < -1
  · have hpre : etaRef μ₀ ⁻¹' Set.Iic s = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦
      not_le_of_gt (hs1.trans_le (etaRef_mem_Icc x).1) hx
    have hinter : Set.Iic s ∩ Set.Icc (0 - 1 : ℝ) (0 + 1) = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ ⟨h1, h2, _⟩ ↦ by simp only [Set.mem_Iic] at h1; linarith
    rw [hpre, hinter, measure_empty, measure_empty, mul_zero]
  push Not at hs1
  by_cases hs2 : 1 ≤ s
  · have hpre : etaRef μ₀ ⁻¹' Set.Iic s = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ (etaRef_mem_Icc x).2.trans hs2
    have hinter : Set.Iic s ∩ Set.Icc (0 - 1 : ℝ) (0 + 1) = Set.Icc (-1 : ℝ) 1 := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, zero_sub, zero_add,
        and_iff_right_iff_imp]; exact fun h ↦ h.2.trans hs2
    rw [hpre, hinter, measure_univ, Real.volume_Icc, show (1 : ℝ) - -1 = 2 by ring,
      ENNReal.ofReal_ofNat, one_div, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  push Not at hs2
  have hinter : Set.Iic s ∩ Set.Icc (0 - 1 : ℝ) (0 + 1) = Set.Icc (-1 : ℝ) s := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, zero_sub, zero_add]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hs2.le⟩⟩
  rw [hinter, Real.volume_Icc, show s - -1 = s + 1 by ring,
    show (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (s + 1) = ENNReal.ofReal ((s + 1) / 2) by
      rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by simp,
        ← ENNReal.ofReal_mul (by positivity), one_div_mul_eq_div]]
  set A : Set ℝ := etaRef μ₀ ⁻¹' Set.Iic s
  by_cases hA : A.Nonempty
  · obtain ⟨M, hM⟩ := ((tendsto_etaRef_atTop (μ₀ := μ₀)).eventually
      (Ioi_mem_nhds hs2)).exists_forall_of_atTop
    have hAbdd : BddAbove A := ⟨M, fun x hx ↦ le_of_not_gt fun hlt ↦ not_lt_of_ge hx (hM x hlt.le)⟩
    set x₀ : ℝ := sSup A
    have hx₀_mem : x₀ ∈ A := (isClosed_Iic.preimage hcont).csSup_mem hA hAbdd
    have hA_eq : A = Set.Iic x₀ :=
      Set.ext fun x ↦ ⟨fun hx ↦ le_csSup hAbdd hx, fun hx ↦ (etaRef_mono hx).trans hx₀_mem⟩
    have hval : etaRef μ₀ x₀ = s := by
      refine le_antisymm hx₀_mem (ge_of_tendsto (hcont.continuousAt.tendsto.comp (by
        simpa using (tendsto_const_nhds (x := x₀)).add tendsto_one_div_add_atTop_nhds_zero_nat))
        (.of_forall fun n ↦ le_of_not_gt fun hlt ↦ ?_))
      have hmem : x₀ + (n + 1 : ℝ)⁻¹ ∈ A := Set.mem_preimage.2 (Set.mem_Iic.2 hlt.le)
      linarith [le_csSup hAbdd hmem, show (0 : ℝ) < (n + 1 : ℝ)⁻¹ by positivity]
    rw [hA_eq, ← ENNReal.ofReal_toReal (measure_ne_top μ₀ _), ← measureReal_def]
    congr 1; simp only [etaRef_apply] at hval; linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hA
    have hs_eq : s = -1 := le_antisymm (le_of_not_gt fun hgt ↦ by
      obtain ⟨M, hM⟩ := ((tendsto_etaRef_atBot (μ₀ := μ₀)).eventually
        (Iio_mem_nhds hgt)).exists_forall_of_atBot
      exact Set.notMem_empty M (hA ▸ show M ∈ A from (hM M le_rfl).le)) hs1
    rw [hA, measure_empty, hs_eq]; simp

/-- Lemma 5.4: for an atomless probability measure `μ₀`, the asymptotic
Lagrangian map `etaAsympCoulomb μ₀ u₀ t` pushes `μ₀` forward to the uniform probability profile
centered at `centerOfMass μ₀ + t * asympVelocity μ₀ u₀`. -/
theorem lem_rin_chr {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀] [NullSingletonClass μ₀]
    (u₀ : ℝ → ℝ) (t : ℝ) :
    μ₀.map (etaAsympCoulomb μ₀ u₀ t) =
      measureAsympCoulomb (centerOfMass μ₀ + t * asympVelocity μ₀ u₀) := by
  set c : ℝ := centerOfMass μ₀ + t * asympVelocity μ₀ u₀
  have hcomp : etaAsympCoulomb μ₀ u₀ t = (fun y ↦ c + y) ∘ etaRef μ₀ := funext fun _ ↦ by simp [c]
  rw [hcomp, ← Measure.map_map (measurable_const_add c) etaRef_continuous.measurable,
    map_etaRef_eq_measureAsympCoulomb, measureAsympCoulomb_eq, measureAsympCoulomb_eq,
    Measure.map_smul _ (measurable_const_add c).aemeasurable]
  congr 1
  rw [show (0 - 1 : ℝ) = -1 by ring, show (0 + 1 : ℝ) = 1 by ring]
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply (measurable_const_add c) hs, Measure.restrict_apply hs,
    Measure.restrict_apply ((measurable_const_add c) hs)]
  have hpre : (fun y : ℝ ↦ c + y) ⁻¹' (s ∩ Set.Icc (c - 1) (c + 1)) =
      ((fun y ↦ c + y) ⁻¹' s) ∩ Set.Icc (-1 : ℝ) 1 := by
    ext y; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Icc]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩
  rw [← hpre, ← Measure.map_apply (measurable_const_add c) (hs.inter measurableSet_Icc),
    map_add_left_eq_self volume c]

/-- The reference map `etaRef μ₀` has mean zero wrt any atomless probability measure `μ₀`. -/
theorem integral_etaRef_eq_zero {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    [NullSingletonClass μ₀] : ∫ x, etaRef μ₀ x ∂μ₀ = 0 := by
  have hmap := integral_map (μ := μ₀) (etaRef_continuous (μ₀ := μ₀)).measurable.aemeasurable
    (f := fun y : ℝ ↦ y) aestronglyMeasurable_id
  rw [← hmap, map_etaRef_eq_measureAsympCoulomb, measureAsympCoulomb_eq, integral_smul_measure,
    ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul,
    show (0 - 1 : ℝ) = -1 by ring, show (0 + 1 : ℝ) = 1 by ring, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_id]
  norm_num

end Papers.arxiv_2510_14123

end
