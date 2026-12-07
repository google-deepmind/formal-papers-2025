module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yufeng Yang, Yi Zhou, Zhaosong Lu, "Nested
   Stochastic Algorithm for Generalized Sinkhorn distance-Regularized Distributionally Robust
   Optimization", arXiv:2503.22923v2, https://arxiv.org/abs/2503.22923v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_22923.Defs

import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Function.ConditionalExpectation.RadonNikodym
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.RadonNikodym
import TauCeti.MeasureTheory.OptimalTransport.Disintegration

/-!
# Kernel Disintegration and Weak Duality for Generalized Sinkhorn DRO

Measure disintegration tools for `InformationTheory.fDiv`, Radon–Nikodym density calculus,
Fenchel–Young bounds, and inner and outer weak duality (`arXiv:2503.22923v2`, Theorem
`\ref{thm: dual formulation}`, Eq. `\eqref{dual2}`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_22923.fDiv_compProd_right_eq_lintegral`: disintegration of
  `fDiv f (P ⊗ₘ κ) (P.prod ν)`.
* `Papers.arxiv_2503_22923.fDiv_of_rnDeriv_ae`,
  `Papers.arxiv_2503_22923.withDensity_ofReal_fDiv`,
  `Papers.arxiv_2503_22923.withDensity_bdd_props`: `f`-divergence finiteness and evaluation
  for `withDensity` and bounded densities.
* `Papers.arxiv_2503_22923.fenchelYoung_of_conj`,
  `Papers.arxiv_2503_22923.fenchelYoung_scaled`,
  `Papers.arxiv_2503_22923.continuous_fStar_of_conj`: scaled Fenchel–Young inequalities and
  continuity of `f*`.
* `Papers.arxiv_2503_22923.innerPrimalSup`: inner conditional DRO supremum.
* `Papers.arxiv_2503_22923.dualInnerObj_bddBelow`,
  `Papers.arxiv_2503_22923.innerPrimalSup_le_dualPsi`: inner weak duality.
* `Papers.arxiv_2503_22923.sinkhornPrimalValue_le_dualOuterObj`,
  `Papers.arxiv_2503_22923.sinkhornPrimalObj_ge_of_compProd`: outer weak duality and
  semidirect-product lower bound.

## Source correspondence

From `main.tex` (`arXiv:2503.22923v2`):

* Theorem `\ref{thm: dual formulation}`, Eq. `\eqref{dual2}` (weak duality direction):
  `innerPrimalSup_le_dualPsi`, `sinkhornPrimalValue_le_dualOuterObj`.

## Formalization Notes

None in this module.
-/

public section
noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti
open scoped ENNReal Topology

namespace Papers.arxiv_2503_22923

section Disintegration

/-- Kernel disintegration of `fDiv`:
`fDiv f (P ⊗ₘ κ) (P.prod ν) = ∫⁻ ζ, fDiv f (κ ζ) ν ∂P`. -/
theorem fDiv_compProd_right_eq_lintegral {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] (P ν : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    (κ : Kernel Ω Ω) [IsMarkovKernel κ] {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) :
    fDiv f (P ⊗ₘ κ) (P.prod ν) = ∫⁻ ζ, fDiv f (κ ζ) ν ∂P := by
  let η := Kernel.const Ω ν
  have hprod : P.prod ν = P ⊗ₘ η := (Measure.compProd_const (μ := P) (ν := ν)).symm
  by_cases h_ac : P ⊗ₘ κ ≪ P.prod ν
  · have h_ae : ∀ᵐ ζ ∂P, κ ζ ≪ ν := (Measure.absolutelyContinuous_compProd_right_iff.mp
      (hprod ▸ h_ac)).mono fun ζ hζ ↦ by simpa only [η, Kernel.const_apply] using hζ
    have hrn := ProbabilityTheory.rnDeriv_measure_compProd_right P κ η
    rw [← hprod] at hrn
    rw [fDiv_of_ac f h_ac, lintegral_congr_ae (hrn.mono fun p hp ↦ by rw [hp]), hprod]
    change ∫⁻ p : Ω × Ω, (fDivIntegrand f ∘ fun p ↦ (κ.rnDeriv η p.1 p.2).toReal) p
      ∂P ⊗ₘ η = _
    rw [Measure.lintegral_compProd ((measurable_fDivIntegrand hf).comp
      (Kernel.measurable_rnDeriv κ η).ennreal_toReal)]
    refine lintegral_congr_ae (h_ae.mono fun ζ hζ ↦ ?_)
    dsimp only [η]
    rw [Kernel.const_apply, fDiv_of_ac f hζ]
    refine lintegral_congr_ae ?_
    filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := ζ)] with ξ hξ
    dsimp only [η] at hξ
    rw [Kernel.const_apply] at hξ
    exact congrArg (fun z : ℝ≥0∞ ↦ fDivIntegrand f z.toReal) hξ
  · rw [fDiv_of_not_ac f h_ac]
    let S : Set Ω := {ζ | ¬ κ ζ ≪ ν}
    have hS_m : MeasurableSet S := (show S = {a | κ a ≪ η a}ᶜ from by
      ext ζ; simp [S, η, Kernel.const_apply]) ▸
        (Kernel.measurableSet_absolutelyContinuous κ η).compl
    have hP_pos : 0 < P S := by_contra fun h0 ↦ h_ac (hprod.symm ▸
      Measure.absolutelyContinuous_compProd_right_iff.mpr
        (ae_iff.mpr (nonpos_iff_eq_zero.mp (not_lt.mp h0))))
    exact le_antisymm ((ENNReal.top_mul hP_pos.ne').symm.trans_le (by
      rw [← setLIntegral_const (μ := P) S ⊤, ← lintegral_indicator hS_m]
      exact lintegral_mono fun ζ ↦ by
        by_cases hζ : ζ ∈ S
        · simp [hζ, fDiv_of_not_ac f hζ]
        · simp [hζ])) le_top

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A convex function on `[0, ∞)` that is right-continuous at `0` is continuous on `[0, ∞)`. -/
theorem continuousOn_Ici_of_convexOn {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f)
    (hf0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) : ContinuousOn f (Set.Ici 0) := fun t ht ↦ by
  rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | hpos
  · change Tendsto f (𝓝[Set.Ici 0] 0) (𝓝 (f 0))
    rw [show 𝓝[Set.Ici (0 : ℝ)] 0 = pure 0 ⊔ 𝓝[>] 0 by rw [← insert_Ioi, nhdsWithin_insert],
      tendsto_sup]
    exact ⟨tendsto_pure_nhds _ _, hf0⟩
  · exact ((by simpa using hf.continuousOn_interior : ContinuousOn f (Ioi 0)).continuousAt
      (Ioi_mem_nhds hpos)).continuousWithinAt

private lemma fDivIntegrand_eq_ofReal_subgrad {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f)
    (hf1 : f 1 = 0) (hf0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) {t : ℝ} (ht : 0 ≤ t) :
    fDivIntegrand f t = ENNReal.ofReal (f t - fDivSubgrad f * (t - 1)) ∧
      0 ≤ f t - fDivSubgrad f * (t - 1) := by
  have hf_Ioi := hf.subset (Ioi_subset_Ici le_rfl) (convex_Ioi 0)
  have ha : ∀ s > 0, fDivSubgrad f * (s - 1) ≤ f s := fun s hs ↦ fDivSubgrad_spec hf_Ioi hf1 hs
  have hc : Continuous fun s : ℝ ↦ fDivSubgrad f * (s - 1) := by fun_prop
  have ha0 := le_of_tendsto_of_tendsto (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hf0
    (eventually_nhdsWithin_of_forall ha)
  rw [fDivIntegrand_def]
  rcases eq_or_lt_of_le ht with rfl | hpos
  · refine ⟨tendsto_nhds_unique (((continuousOn_fDivShifted hf_Ioi hf1 ha 0
      (mem_Ici.mpr le_rfl)).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)).congr'
      (eventually_nhdsWithin_of_forall fun _ hs ↦ fDivShifted_of_pos f _ hs))
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (hf0.sub (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))), sub_nonneg.mpr ha0⟩
  · exact ⟨fDivShifted_of_pos f (fDivSubgrad f) hpos, sub_nonneg.mpr (ha t hpos)⟩

private lemma measurable_comp_nonneg {r : Ω → ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ici 0))
    (hr_m : Measurable r) (hr_nn : ∀ ξ, 0 ≤ r ξ) : Measurable (fun ξ ↦ g (r ξ)) :=
  (continuousOn_iff_continuous_domRestrict.mp hg).measurable.comp (hr_m.subtype_mk (h := hr_nn))

private lemma integrable_comp_bdd_nonneg (ν : Measure Ω) [IsFiniteMeasure ν] {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Ici 0)) {r : Ω → ℝ} (hr_m : Measurable r)
    (hr_nn : ∀ ξ, 0 ≤ r ξ) {C : ℝ} (hrC : ∀ ξ, r ξ ≤ C) : Integrable (fun ξ ↦ g (r ξ)) ν :=
  let ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.mono (Icc_subset_Ici_self : Set.Icc (0 : ℝ) C ⊆ Set.Ici 0))
  (integrable_const B).mono' (measurable_comp_nonneg hg hr_m hr_nn).aestronglyMeasurable
    (ae_of_all _ fun ξ ↦ hB (r ξ) ⟨hr_nn ξ, hrC ξ⟩)

private lemma integrable_mul_bdd_nonneg {ν : Measure Ω} {h r : Ω → ℝ} (hh : Integrable h ν)
    (hr_m : Measurable r) (hr_nn : ∀ ξ, 0 ≤ r ξ) {C : ℝ} (hrC : ∀ ξ, r ξ ≤ C) :
    Integrable (fun ξ ↦ r ξ * h ξ) ν ∧ Integrable (fun ξ ↦ h ξ * r ξ) ν :=
  have h1 := hh.bdd_mul hr_m.aestronglyMeasurable
    (ae_of_all _ fun ξ ↦ by rw [Real.norm_of_nonneg (hr_nn ξ)]; exact hrC ξ)
  ⟨h1, h1.congr (ae_of_all _ fun _ ↦ mul_comm _ _)⟩

/-- Integrability and integral formula for `ν.withDensity (fun ξ ↦ ENNReal.ofReal (r ξ))`
with a measurable nonnegative density `r`. -/
theorem withDensity_ofReal_integrable_iff {ν : Measure Ω} {r g : Ω → ℝ}
    (hr_m : Measurable r) (hr_nn : ∀ ξ, 0 ≤ r ξ) :
    (Integrable g (ν.withDensity fun ξ ↦ ENNReal.ofReal (r ξ)) ↔
      Integrable (fun ξ ↦ r ξ * g ξ) ν) ∧
    ∫ ξ, g ξ ∂(ν.withDensity fun ξ ↦ ENNReal.ofReal (r ξ)) = ∫ ξ, r ξ * g ξ ∂ν := by
  have hq : (ν.withDensity fun ξ ↦ ENNReal.ofReal (r ξ)) =
      ν.withDensity fun ξ ↦ (Real.toNNReal (r ξ) : ℝ≥0∞) := withDensity_congr_ae
    (ae_of_all _ fun ξ ↦ by
      dsimp only
      conv_lhs => rw [← Real.coe_toNNReal (r ξ) (hr_nn ξ), ENNReal.ofReal_coe_nnreal])
  have hsm : (fun ξ ↦ Real.toNNReal (r ξ) • g ξ) = fun ξ ↦ r ξ * g ξ :=
    funext fun ξ ↦ by rw [NNReal.smul_def, Real.coe_toNNReal _ (hr_nn ξ), smul_eq_mul]
  rw [hq]
  exact ⟨by rw [integrable_withDensity_iff_integrable_smul hr_m.real_toNNReal, hsm],
    by rw [integral_withDensity_eq_integral_smul hr_m.real_toNNReal, hsm]⟩

/-- Characterization of `fDiv f q ν < ⊤` and its `toReal` value via an a.e. Radon–Nikodym
density `r` of `q ≪ ν`. -/
theorem fDiv_of_rnDeriv_ae {ν q : Measure Ω} [IsProbabilityMeasure ν] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0) (hf0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (hqν : q ≪ ν) {r : Ω → ℝ} (hr_m : Measurable r) (hr_nn : ∀ ξ, 0 ≤ r ξ)
    (hr_L1 : Integrable r ν) (hr_int : ∫ ξ, r ξ ∂ν = 1)
    (h_ae : (fun ξ ↦ (q.rnDeriv ν ξ).toReal) =ᵐ[ν] r) :
    (fDiv f q ν < ⊤ ↔ Integrable (fun ξ ↦ f (r ξ)) ν) ∧
      (Integrable (fun ξ ↦ f (r ξ)) ν → (fDiv f q ν).toReal = ∫ ξ, f (r ξ) ∂ν) := by
  set a := fDivSubgrad f
  set g : Ω → ℝ := fun ξ ↦ f (r ξ) - a * (r ξ - 1)
  have hg_m : Measurable g := (measurable_comp_nonneg (continuousOn_Ici_of_convexOn hf hf0) hr_m
    hr_nn).sub (measurable_const.mul (hr_m.sub measurable_const))
  have hg_nn : ∀ ξ, 0 ≤ g ξ := fun ξ ↦ (fDivIntegrand_eq_ofReal_subgrad hf hf1 hf0 (hr_nn ξ)).2
  have hlin : Integrable (fun ξ ↦ a * (r ξ - 1)) ν := (hr_L1.sub (integrable_const 1)).const_mul a
  have hlin0 : ∫ ξ, a * (r ξ - 1) ∂ν = 0 := by
    rw [integral_const_mul, integral_sub hr_L1 (integrable_const 1), hr_int]
    simp [probReal_univ]
  have hdiv : fDiv f q ν = ∫⁻ ξ, ENNReal.ofReal (g ξ) ∂ν := (fDiv_of_ac f hqν).trans
    (lintegral_congr_ae (h_ae.mono fun ξ hξ ↦ by
      dsimp only at hξ ⊢
      rw [hξ]
      exact (fDivIntegrand_eq_ofReal_subgrad hf hf1 hf0 (hr_nn ξ)).1))
  have hiff : Integrable g ν ↔ Integrable (fun ξ ↦ f (r ξ)) ν :=
    ⟨fun hg ↦ (hg.add hlin).congr (ae_of_all _ fun _ ↦ by simp only [Pi.add_apply, g]; ring),
      fun hfr ↦ hfr.sub hlin⟩
  refine ⟨by rw [hdiv, lt_top_iff_ne_top, lintegral_ofReal_ne_top_iff_integrable
    hg_m.aestronglyMeasurable (ae_of_all _ hg_nn), hiff], fun hfr ↦ ?_⟩
  have heq := congrArg ENNReal.toReal
    ((ofReal_integral_eq_lintegral_ofReal (hiff.mpr hfr) (ae_of_all _ hg_nn)).trans hdiv.symm)
  rw [ENNReal.toReal_ofReal (integral_nonneg hg_nn), integral_sub hfr hlin, hlin0,
    sub_zero] at heq
  exact heq.symm

/-- For a normalized nonnegative density `r` with `ν`-integrable `f ∘ r`, `ν.withDensity`
defines an absolutely continuous probability measure with finite `f`-divergence
`∫ ξ, f (r ξ) ∂ν`. -/
theorem withDensity_ofReal_fDiv {ν : Measure Ω} [IsProbabilityMeasure ν] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0) (hf0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {r : Ω → ℝ} (hr_m : Measurable r) (hr_nn : ∀ ξ, 0 ≤ r ξ) (hr_L1 : Integrable r ν)
    (hr_int : ∫ ξ, r ξ ∂ν = 1) (hfr_int : Integrable (fun ξ ↦ f (r ξ)) ν) :
    let q := ν.withDensity (fun ξ ↦ ENNReal.ofReal (r ξ))
    IsProbabilityMeasure q ∧ q ≪ ν ∧ fDiv f q ν < ⊤ ∧ (fDiv f q ν).toReal = ∫ ξ, f (r ξ) ∂ν := by
  intro q
  have hq_p : IsProbabilityMeasure q := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hr_L1 (ae_of_all _ hr_nn), hr_int,
      ENNReal.ofReal_one]⟩
  have h := fDiv_of_rnDeriv_ae hf hf1 hf0 (withDensity_absolutelyContinuous _ _) hr_m hr_nn
    hr_L1 hr_int ((Measure.rnDeriv_withDensity ν (ENNReal.measurable_ofReal.comp hr_m)).mono
      fun ξ hξ ↦ by
        dsimp only [q, Function.comp_def] at hξ ⊢
        rw [hξ, ENNReal.toReal_ofReal (hr_nn ξ)])
  exact ⟨hq_p, withDensity_absolutelyContinuous _ _, h.1.mpr hfr_int, h.2 hfr_int⟩

/-- For a bounded normalized nonnegative density `r`, `ν.withDensity` yields an absolutely
continuous probability measure with finite `f`-divergence and preserves integrability of
`ν`-integrable functions. -/
theorem withDensity_bdd_props {ν : Measure Ω} [IsProbabilityMeasure ν] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0) (hf0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {r : Ω → ℝ} (hr_m : Measurable r) (hr_nn : ∀ ξ, 0 ≤ r ξ) {C : ℝ} (hrC : ∀ ξ, r ξ ≤ C)
    (hr_int : ∫ ξ, r ξ ∂ν = 1) :
    let q := ν.withDensity (fun ξ ↦ ENNReal.ofReal (r ξ))
    IsProbabilityMeasure q ∧ q ≪ ν ∧ fDiv f q ν < ⊤ ∧ (fDiv f q ν).toReal = ∫ ξ, f (r ξ) ∂ν ∧
      (∀ {g : Ω → ℝ}, Integrable g ν → Integrable g q ∧ ∫ ξ, g ξ ∂q = ∫ ξ, r ξ * g ξ ∂ν) := by
  intro q
  obtain ⟨h1, h2, h3, h4⟩ := withDensity_ofReal_fDiv hf hf1 hf0 hr_m hr_nn
    (Integrable.of_mem_Icc (μ := ν) 0 C hr_m.aemeasurable (ae_of_all _ fun ξ ↦ ⟨hr_nn ξ, hrC ξ⟩))
    hr_int (integrable_comp_bdd_nonneg ν (continuousOn_Ici_of_convexOn hf hf0) hr_m hr_nn hrC)
  have hiff := fun g ↦ withDensity_ofReal_integrable_iff (ν := ν) (g := g) hr_m hr_nn
  exact ⟨h1, h2, h3, h4, fun {g} hg ↦
    ⟨(hiff g).1.mpr (integrable_mul_bdd_nonneg hg hr_m hr_nn hrC).1, (hiff g).2⟩⟩

/-- Fenchel–Young inequality `v * r - f r ≤ f*(v)` for `r ≥ 0` from the restricted conjugate
representation `fenchelConjNonneg f v = (fStar v : EReal)`. -/
theorem fenchelYoung_of_conj {f fStar : ℝ → ℝ}
    (hconj : ∀ v, fenchelConjNonneg f v = (fStar v : EReal)) {v r : ℝ} (hr : 0 ≤ r) :
    v * r - f r ≤ fStar v := by
  have h := le_iSup (fun s : Set.Ici (0 : ℝ) ↦ ((v * s.1 - f s.1 : ℝ) : EReal)) ⟨r, hr⟩
  rwa [← fenchelConjNonneg_eq_iSup, hconj v, EReal.coe_le_coe_iff] at h

/-- Scaled Fenchel–Young inequality `u * r - λ β f(r) ≤ λ β f*(u / (λ β))` for `r ≥ 0` and
`λ β > 0`. -/
theorem fenchelYoung_scaled {f fStar : ℝ → ℝ}
    (hconj : ∀ v, fenchelConjNonneg f v = (fStar v : EReal)) {lam beta : ℝ}
    (hlb : 0 < lam * beta) (u r : ℝ) (hr : 0 ≤ r) :
    u * r - lam * beta * f r ≤ lam * beta * fStar (u / (lam * beta)) := by
  have hm := mul_le_mul_of_nonneg_left
    (fenchelYoung_of_conj hconj (v := u / (lam * beta)) hr) hlb.le
  rwa [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hlb.ne'] at hm

/-- Continuity on `ℝ` of a real-valued conjugate `f*` representing `fenchelConjNonneg f`. -/
theorem continuous_fStar_of_conj {f fStar : ℝ → ℝ}
    (hconj : ∀ v, fenchelConjNonneg f v = (fStar v : EReal)) : Continuous fStar := by
  have hconv : Convex ℝ {p : ℝ × ℝ | fStar p.1 ≤ p.2} := by
    convert TauCeti.convex_epigraph_fenchelConjugate (innerₗ ℝ) (nonnegExt f) using 1
    ext p
    have h1 := hconj p.1
    rw [fenchelConjNonneg_def] at h1
    simp [h1]
  have hcvx : ConvexOn ℝ Set.univ fStar := ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ by
    simpa [smul_eq_mul] using hconv (x := (u, fStar u)) (by simp) (y := (v, fStar v))
      (by simp) ha hb hab⟩
  simpa using hcvx.continuousOn_interior

/-- Disintegration of `E_{ζ ~ P} E_{ξ ~ κ ζ}[ℓ(x; ξ) - λ c(ζ, ξ)]` as
`E_{κ ∘ₘ P}[ℓ(x; ·)] - λ E_{P ⊗ₘ κ}[c]`. -/
theorem integral_compProd_ell_sub_cost {E : Type*} {P : Measure Ω} [IsProbabilityMeasure P]
    (κ : Kernel Ω Ω) [IsMarkovKernel κ] (lam : ℝ) {ell : E → Ω → ℝ} {c : Ω → Ω → ℝ} {x : E}
    (hell_Q : Integrable (ell x) (κ ∘ₘ P)) (hc_γ : Integrable (Function.uncurry c) (P ⊗ₘ κ)) :
    (∫ ζ, (∫ ξ, ell x ξ - lam * c ζ ξ ∂(κ ζ)) ∂P) =
      (∫ ξ, ell x ξ ∂(κ ∘ₘ P)) - lam * ∫ p, c p.1 p.2 ∂(P ⊗ₘ κ) := by
  have hγ_coup := isCoupling_compProd P κ
  have hell_γ : Integrable (fun p : Ω × Ω ↦ ell x p.2) (P ⊗ₘ κ) :=
    hγ_coup.integrable_comp_snd hell_Q
  have hc_γ' : Integrable (fun p : Ω × Ω ↦ c p.1 p.2) (P ⊗ₘ κ) := hc_γ
  have hh_γ : Integrable (fun p : Ω × Ω ↦ ell x p.2 - lam * c p.1 p.2) (P ⊗ₘ κ) :=
    hell_γ.sub (hc_γ'.const_mul lam)
  rw [← Measure.integral_compProd hh_γ, integral_sub hell_γ (hc_γ'.const_mul lam),
    hγ_coup.integral_comp_snd hell_Q.1, integral_const_mul]

/-- If `fDiv f (κ ζ) ν = ENNReal.ofReal (g ζ)` `P`-a.e. for a nonnegative `P`-integrable
function `g`, then `fDiv f (P ⊗ₘ κ) (P.prod ν)` is finite and equals `∫ ζ, g ζ ∂P`. -/
theorem fDiv_compProd_of_ae_ofReal [StandardBorelSpace Ω] {P ν : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν] (κ : Kernel Ω Ω) [IsMarkovKernel κ]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) {g : Ω → ℝ} (hg_int : Integrable g P)
    (hg_nn : ∀ᵐ ζ ∂P, 0 ≤ g ζ)
    (h_ae : (fun ζ ↦ fDiv f (κ ζ) ν) =ᵐ[P] fun ζ ↦ ENNReal.ofReal (g ζ)) :
    fDiv f (P ⊗ₘ κ) (P.prod ν) < ⊤ ∧ (fDiv f (P ⊗ₘ κ) (P.prod ν)).toReal = ∫ ζ, g ζ ∂P := by
  have heq : fDiv f (P ⊗ₘ κ) (P.prod ν) = ENNReal.ofReal (∫ ζ, g ζ ∂P) := by
    rw [fDiv_compProd_right_eq_lintegral P ν κ hf, lintegral_congr_ae h_ae,
      ofReal_integral_eq_lintegral_ofReal hg_int hg_nn]
  exact ⟨heq ▸ ENNReal.ofReal_lt_top,
    by rw [heq, ENNReal.toReal_ofReal (integral_nonneg_of_ae hg_nn)]⟩

end Disintegration

section WeakDuality

/-- Inner conditional DRO supremum `sup_{q ≪ ν} (E_q[ℓ(x; ·) - λ c(ζ, ·)] - λ β D_f(q ‖ ν))`. -/
def innerPrimalSup {E Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (lam beta : ℝ)
    (ell : E → Ω → ℝ) (c : Ω → Ω → ℝ) (f : ℝ → ℝ) (ζ : Ω) (x : E) : ℝ :=
  sSup { r : ℝ | ∃ q : Measure Ω, IsProbabilityMeasure q ∧ q ≪ ν ∧
    Integrable (fun ξ ↦ ell x ξ - lam * c ζ ξ) q ∧ fDiv f q ν < ⊤ ∧
    r = (∫ ξ, (ell x ξ - lam * c ζ ξ) ∂q) - lam * beta * (fDiv f q ν).toReal }

/-- Definitional unfolding of `innerPrimalSup`. -/
theorem innerPrimalSup_def {E Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (lam beta : ℝ)
    (ell : E → Ω → ℝ) (c : Ω → Ω → ℝ) (f : ℝ → ℝ) (ζ : Ω) (x : E) :
    innerPrimalSup ν lam beta ell c f ζ x =
      sSup { r : ℝ | ∃ q : Measure Ω, IsProbabilityMeasure q ∧ q ≪ ν ∧
        Integrable (fun ξ ↦ ell x ξ - lam * c ζ ξ) q ∧ fDiv f q ν < ⊤ ∧
        r = (∫ ξ, (ell x ξ - lam * c ζ ξ) ∂q) - lam * beta * (fDiv f q ν).toReal } := by rfl

variable {E Ω : Type*} [MeasurableSpace Ω] {P ν : Measure Ω} {lam beta : ℝ}
  {ell : E → Ω → ℝ} {c : Ω → Ω → ℝ} {f fStar : ℝ → ℝ}

/-- Pointwise Fenchel–Young upper bound for the inner conditional DRO objective against any
dual multiplier `η`. -/
theorem inner_fenchel_bound [IsProbabilityMeasure ν] {q : Measure Ω}
    [IsProbabilityMeasure q] (hlam : 0 < lam) (hbeta : 0 < beta) {h : Ω → ℝ}
    (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0) (hf0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (hconj : ∀ v, fenchelConjNonneg f v = (fStar v : EReal))
    (hqν : q ≪ ν) (hhq : Integrable h q) (hfDiv : fDiv f q ν < ⊤) (η : ℝ)
    (hfStar : Integrable (fun ξ ↦ lam * beta * fStar ((h ξ - η) / (lam * beta))) ν) :
    (∫ ξ, h ξ ∂q) - lam * beta * (fDiv f q ν).toReal ≤
      (∫ ξ, lam * beta * fStar ((h ξ - η) / (lam * beta)) ∂ν) + η := by
  have hlb := mul_pos hlam hbeta
  set R : Ω → ℝ := fun ξ ↦ (q.rnDeriv ν ξ).toReal
  have hR_m : Measurable R := (q.measurable_rnDeriv ν).ennreal_toReal
  have hR_val : ∫ ξ, R ξ ∂ν = 1 := by simpa [R] using Measure.integral_toReal_rnDeriv hqν
  have hdiv := fDiv_of_rnDeriv_ae hf hf1 hf0 hqν hR_m (fun _ ↦ ENNReal.toReal_nonneg)
    Measure.integrable_toReal_rnDeriv hR_val EventuallyEq.rfl
  have hfR_int := hdiv.1.mp hfDiv
  have hfR_val := (hdiv.2 hfR_int).symm
  have hq_eq : q = ν.withDensity (fun ξ ↦ ENNReal.ofReal (R ξ)) :=
    (Measure.withDensity_rnDeriv_eq q ν hqν).symm.trans (withDensity_congr_ae
      ((q.rnDeriv_ne_top ν).mono fun ξ hξ ↦ (ENNReal.ofReal_toReal hξ).symm))
  have hiff := withDensity_ofReal_integrable_iff (ν := ν) (g := h) hR_m
    fun _ ↦ ENNReal.toReal_nonneg
  have hhR_int : Integrable (fun ξ ↦ R ξ * h ξ) ν := hiff.1.mp (hq_eq ▸ hhq)
  have hhR_val : ∫ ξ, R ξ * h ξ ∂ν = ∫ ξ, h ξ ∂q := hiff.2.symm.trans (by rw [← hq_eq])
  have hsub_int : Integrable (fun ξ ↦ R ξ * h ξ - η * R ξ) ν :=
    hhR_int.sub (Measure.integrable_toReal_rnDeriv.const_mul η)
  have hint := integral_mono ((hsub_int.sub (hfR_int.const_mul (lam * beta))).congr
    (ae_of_all _ fun ξ ↦ by simp only [Pi.sub_apply]; ring)) hfStar fun ξ ↦
    fenchelYoung_scaled hconj hlb (h ξ - η) (R ξ) ENNReal.toReal_nonneg
  have hlin : (∫ ξ, (h ξ - η) * R ξ - lam * beta * f (R ξ) ∂ν) =
      (∫ ξ, R ξ * h ξ - η * R ξ ∂ν) - ∫ ξ, lam * beta * f (R ξ) ∂ν := by
    rw [← integral_sub hsub_int (hfR_int.const_mul _)]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  rw [hlin, integral_sub hhR_int (Measure.integrable_toReal_rnDeriv.const_mul η), hhR_val,
    integral_const_mul, hR_val, mul_one, integral_const_mul, hfR_val] at hint
  linarith

/-- Lower boundedness of `dualInnerObj` at a fixed nominal point `ζ`. -/
theorem dualInnerObj_bddBelow [IsProbabilityMeasure ν] (hlam : 0 < lam) (hbeta : 0 < beta)
    {ζ : Ω} {x : E} (hf1 : f 1 = 0) (hconj : ∀ v, fenchelConjNonneg f v = (fStar v : EReal))
    (hell : Integrable (fun ξ ↦ ell x ξ) ν) (hc : Integrable (fun ξ ↦ c ζ ξ) ν)
    (hfStar : ∀ η, Integrable (fun ξ ↦
      lam * beta * fStar ((ell x ξ - lam * c ζ ξ - η) / (lam * beta))) ν) :
    BddBelow (Set.range (dualInnerObj ν lam beta ell c fStar ζ x)) := by
  have hlb := mul_pos hlam hbeta
  have hh : Integrable (fun ξ ↦ ell x ξ - lam * c ζ ξ) ν := hell.sub (hc.const_mul lam)
  refine ⟨∫ ξ, (ell x ξ - lam * c ζ ξ) ∂ν, ?_⟩
  rintro _ ⟨η, rfl⟩
  rw [dualInnerObj_def]
  have hh' : Integrable (fun ξ ↦ ell x ξ - lam * c ζ ξ - η) ν := hh.sub (integrable_const η)
  have hint := integral_mono hh' (hfStar η) fun ξ ↦ by
    have h := fenchelYoung_scaled hconj hlb (ell x ξ - lam * c ζ ξ - η) 1 zero_le_one
    rwa [mul_one, hf1, mul_zero, sub_zero] at h
  rw [integral_sub hh (integrable_const η), integral_const, probReal_univ, smul_eq_mul,
    one_mul] at hint
  linarith

/-- Inner weak duality: `innerPrimalSup ≤ dualPsi`. -/
theorem innerPrimalSup_le_dualPsi [IsProbabilityMeasure ν] (hlam : 0 < lam) (hbeta : 0 < beta)
    {ζ : Ω} {x : E} (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hf0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (hconj : ∀ v, fenchelConjNonneg f v = (fStar v : EReal))
    (hell : Integrable (fun ξ ↦ ell x ξ) ν) (hc : Integrable (fun ξ ↦ c ζ ξ) ν)
    (hfStar : ∀ η, Integrable (fun ξ ↦
      lam * beta * fStar ((ell x ξ - lam * c ζ ξ - η) / (lam * beta))) ν) :
    innerPrimalSup ν lam beta ell c f ζ x ≤ dualPsi ν lam beta ell c fStar ζ x := by
  have hne : { r : ℝ | ∃ q : Measure Ω, IsProbabilityMeasure q ∧ q ≪ ν ∧
      Integrable (fun ξ ↦ ell x ξ - lam * c ζ ξ) q ∧ fDiv f q ν < ⊤ ∧
      r = (∫ ξ, (ell x ξ - lam * c ζ ξ) ∂q) - lam * beta * (fDiv f q ν).toReal }.Nonempty :=
    ⟨∫ ξ, (ell x ξ - lam * c ζ ξ) ∂ν, ν, inferInstance, Measure.AbsolutelyContinuous.rfl,
      hell.sub (hc.const_mul lam), by simp [fDiv_self hf1 ν], by simp [fDiv_self hf1 ν]⟩
  rw [innerPrimalSup_def, dualPsi_def]
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨η, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨q, _, hqν, hhq, hfDiv, rfl⟩
  rw [dualInnerObj_def]
  exact inner_fenchel_bound hlam hbeta hf hf1 hf0 hconj hqν hhq hfDiv η (hfStar η)

/-- Weak duality: `sinkhornPrimalValue ≤ dualOuterObj`. -/
theorem sinkhornPrimalValue_le_dualOuterObj [StandardBorelSpace Ω] [Nonempty Ω]
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν] (hlam : 0 < lam) (hbeta : 0 < beta)
    {x : E} (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0)
    (hf0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (hconj : ∀ v, fenchelConjNonneg f v = (fStar v : EReal))
    (hfStar : ∀ ζ η, Integrable (fun ξ ↦
      lam * beta * fStar ((ell x ξ - lam * c ζ ξ - η) / (lam * beta))) ν)
    (hdualInt : Integrable (fun ζ ↦ dualPsi ν lam beta ell c fStar ζ x) P) :
    sinkhornPrimalValue P ν lam beta ell c f x ≤
      (dualOuterObj P ν lam beta ell c fStar x : EReal) := by
  rw [sinkhornPrimalValue_def]
  refine sSup_le ?_
  rintro _ ⟨Q, hQprob, _, h_ell_Q, _, rfl⟩
  rw [sinkhornPrimalObj_def]
  set A : ℝ := ∫ ξ, ell x ξ ∂Q
  set D : ℝ := dualOuterObj P ν lam beta ell c fStar x
  suffices h_inf : (((A - D) / lam : ℝ) : EReal) ≤ generalizedSinkhornDist P Q ν beta c f by
    induction hW : generalizedSinkhornDist P Q ν beta c f using EReal.rec with
    | bot => exact absurd (hW ▸ h_inf) (by simp)
    | top => rw [EReal.coe_mul_top_of_pos hlam, EReal.sub_top]; exact bot_le
    | coe w =>
      rw [hW] at h_inf
      rw [← EReal.coe_mul, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      have hw := EReal.coe_le_coe_iff.mp h_inf
      rw [div_le_iff₀ hlam] at hw
      linarith
  rw [generalizedSinkhornDist_def]
  refine le_sInf ?_
  rintro _ ⟨γ, hγ, hc_γ, rfl⟩
  rw [couplingSinkhornObj_def]
  by_cases hfDiv_top : fDiv f γ (P.prod ν) = ⊤
  · rw [hfDiv_top, show (⊤ : ℝ≥0∞).toEReal = ⊤ from rfl, EReal.coe_mul_top_of_pos hbeta]
    simp
  have hfDiv_lt : fDiv f γ (P.prod ν) < ⊤ := lt_top_iff_ne_top.mpr hfDiv_top
  have hγ_prob : IsProbabilityMeasure γ := ⟨by rw [← Measure.fst_univ, hγ.fst_eq, measure_univ]⟩
  let κ := γ.condKernel
  have hγ_eq : P ⊗ₘ κ = γ := hγ.compProd_condKernel
  have hf_Ioi := hf.subset (Ioi_subset_Ici le_rfl) (convex_Ioi 0)
  have hκ_ac : ∀ᵐ ζ ∂P, κ ζ ≪ ν := by
    have hγ_ac : γ ≪ P.prod ν := by by_contra hnot; exact hfDiv_top (fDiv_of_not_ac f hnot)
    simpa only [Kernel.const_apply] using Measure.absolutelyContinuous_compProd_right_iff.mp
      (by rwa [Measure.compProd_const, hγ_eq] : P ⊗ₘ κ ≪ P ⊗ₘ Kernel.const Ω ν)
  let ηK := Kernel.const Ω ν
  let gDiv : Ω → ℝ≥0∞ := fun ζ ↦ ∫⁻ ξ, fDivIntegrand f (κ.rnDeriv ηK ζ ξ).toReal ∂ν
  have hgDiv_m : Measurable gDiv := ((measurable_fDivIntegrand hf_Ioi).comp
    (Kernel.measurable_rnDeriv κ ηK).ennreal_toReal).lintegral_prod_right'
  have hgDiv_ae : gDiv =ᵐ[P] fun ζ ↦ fDiv f (κ ζ) ν := by
    filter_upwards [hκ_ac] with ζ hζ
    rw [fDiv_of_ac f hζ]
    refine lintegral_congr_ae ?_
    filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := ηK) (a := ζ)] with ξ hξ
    dsimp only [ηK] at hξ
    rw [Kernel.const_apply] at hξ
    exact congrArg (fun z : ℝ≥0∞ ↦ fDivIntegrand f z.toReal) hξ
  have hF_m : AEMeasurable (fun ζ ↦ fDiv f (κ ζ) ν) P := hgDiv_m.aemeasurable.congr hgDiv_ae
  have hF_eq : ∫⁻ ζ, fDiv f (κ ζ) ν ∂P = fDiv f γ (P.prod ν) :=
    (hγ_eq ▸ fDiv_compProd_right_eq_lintegral P ν κ hf_Ioi).symm
  have hF_lt : ∀ᵐ ζ ∂P, fDiv f (κ ζ) ν < ⊤ := ae_lt_top' hF_m (hF_eq ▸ hfDiv_lt).ne
  have hF_int : Integrable (fun ζ ↦ (fDiv f (κ ζ) ν).toReal) P :=
    integrable_toReal_of_lintegral_ne_top hF_m (hF_eq ▸ hfDiv_lt).ne
  have hF_val : ∫ ζ, (fDiv f (κ ζ) ν).toReal ∂P = (fDiv f γ (P.prod ν)).toReal := by
    rw [integral_toReal hF_m hF_lt, hF_eq]
  have hh_γ : Integrable (fun p : Ω × Ω ↦ ell x p.2 - lam * c p.1 p.2) γ :=
    (hγ.integrable_comp_snd h_ell_Q).sub (hc_γ.const_mul lam)
  have hh_κ_val := integral_compProd_ell_sub_cost κ lam (hγ.condKernel_comp ▸ h_ell_Q)
    (hγ_eq.symm ▸ hc_γ)
  rw [hγ.condKernel_comp, hγ_eq] at hh_κ_val
  have hL_le : (fun ζ ↦ (∫ ξ, (ell x ξ - lam * c ζ ξ) ∂(κ ζ)) -
      lam * beta * (fDiv f (κ ζ) ν).toReal) ≤ᵐ[P] fun ζ ↦ dualPsi ν lam beta ell c fStar ζ x := by
    filter_upwards [hκ_ac, hF_lt, (hγ_eq ▸ hh_γ).ae_of_compProd] with ζ hζ_ac hζ_lt hhζ
    rw [dualPsi_def]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨η, rfl⟩
    rw [dualInnerObj_def]
    exact inner_fenchel_bound hlam hbeta hf hf1 hf0 hconj hζ_ac hhζ hζ_lt η (hfStar ζ η)
  have houter := integral_mono_ae
    ((hγ_eq ▸ hh_γ).integral_compProd.sub (hF_int.const_mul (lam * beta))) hdualInt hL_le
  rw [integral_sub (hγ_eq ▸ hh_γ).integral_compProd (hF_int.const_mul (lam * beta)),
    hh_κ_val, integral_const_mul, hF_val, ← dualOuterObj_def] at houter
  rw [← EReal.coe_ennreal_toReal hfDiv_lt.ne, ← EReal.coe_mul, ← EReal.coe_add,
    EReal.coe_le_coe_iff, div_le_iff₀ hlam]
  linarith

/-- Lower bound on `sinkhornPrimalObj` (and finiteness of `generalizedSinkhornDist`) at the
marginal `κ ∘ₘ P` of a Markov kernel `κ` with finite `f`-divergence and `c`-integrable
semidirect product `P ⊗ₘ κ`. -/
theorem sinkhornPrimalObj_ge_of_compProd [IsProbabilityMeasure P] (hlam : 0 < lam)
    {x : E} (κ : Kernel Ω Ω) [IsMarkovKernel κ]
    (hc_γ : Integrable (Function.uncurry c) (P ⊗ₘ κ))
    (hfDiv_lt : fDiv f (P ⊗ₘ κ) (P.prod ν) < ⊤) {v : ℝ}
    (hv : v ≤ (∫ ξ, ell x ξ ∂(κ ∘ₘ P)) - lam * (∫ p, c p.1 p.2 ∂(P ⊗ₘ κ)) -
      lam * beta * (fDiv f (P ⊗ₘ κ) (P.prod ν)).toReal) :
    generalizedSinkhornDist P (κ ∘ₘ P) ν beta c f < ⊤ ∧
      (v : EReal) ≤ sinkhornPrimalObj P ν lam beta ell c f x (κ ∘ₘ P) := by
  set γ := P ⊗ₘ κ
  set Q := κ ∘ₘ P
  have hγ_coup := isCoupling_compProd P κ
  have hcoup : couplingSinkhornObj P ν beta c f γ =
      (((∫ p, c p.1 p.2 ∂γ) + beta * (fDiv f γ (P.prod ν)).toReal : ℝ) : EReal) := by
    rw [couplingSinkhornObj_def, ← EReal.coe_ennreal_toReal hfDiv_lt.ne, ← EReal.coe_mul,
      ← EReal.coe_add]
  refine ⟨lt_of_le_of_lt (generalizedSinkhornDist_le hγ_coup hc_γ)
    (hcoup ▸ EReal.coe_lt_top _), ?_⟩
  rw [sinkhornPrimalObj_def]
  have hmul : (lam : EReal) * generalizedSinkhornDist P Q ν beta c f ≤
      ((lam * ((∫ p, c p.1 p.2 ∂γ) + beta * (fDiv f γ (P.prod ν)).toReal) : ℝ) : EReal) := by
    rw [EReal.coe_mul]
    exact mul_le_mul_of_nonneg_left
      ((generalizedSinkhornDist_le hγ_coup hc_γ).trans_eq hcoup) (by simp [hlam.le])
  have hsub := EReal.sub_le_sub (le_refl ((∫ ξ, ell x ξ ∂Q : ℝ) : EReal)) hmul
  rw [← EReal.coe_sub] at hsub
  exact (EReal.coe_le_coe_iff.mpr (by linarith)).trans hsub

end WeakDuality

end Papers.arxiv_2503_22923
