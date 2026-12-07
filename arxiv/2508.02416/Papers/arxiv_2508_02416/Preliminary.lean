module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Guyon, Thibault Jeannin, Benjamin
   Jourdain, "On the surjectivity of the conditional expectation given a real random variable",
   arXiv:2508.02416 (v2), https://arxiv.org/abs/2508.02416v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02416.Defs
public import Papers.arxiv_2508_02416.Operators
import Mathlib.MeasureTheory.Function.SimpleFunc
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Preliminary Results on Representation with Sign Constraint

Formalizes the finite-support equivalence, general sufficiency of condition `(D)`, atom and
small-support necessary conditions, the key necessary condition on `Dᶜ`, countable-partition
obstructions, and reduction of `(R_+)` to Borel indicators.

## Main declarations

* `Papers.arxiv_2508_02416.hasDiracCond_imp_snd_diracSet_pos`: `(D)` implies `ν(D) > 0`.
* `Papers.arxiv_2508_02416.finite_support_hasRepPlus_iff_inj`,
  `Papers.arxiv_2508_02416.finite_support_hasRepPlus_iff_hasDiracCond`: finite-support
  characterizations of `(R_+)`.
* `Papers.arxiv_2508_02416.ae_condX_diracSet_sdiff_preimage_eq_zero`,
  `Papers.arxiv_2508_02416.ae_condX_diracSet_inter_preimage`: disintegration identities on `D`.
* `Papers.arxiv_2508_02416.integral_condX_diracRep_ae`,
  `Papers.arxiv_2508_02416.hasRepPlus_of_hasDiracCond`,
  `Papers.arxiv_2508_02416.remark_snd_diracSet_eq_one`,
  `Papers.arxiv_2508_02416.remark_nonuniqueness_subset_diracSet`: sufficiency of `(D)` and
  related remarks.
* `Papers.arxiv_2508_02416.condX_diracSet_pos_of_atom`,
  `Papers.arxiv_2508_02416.hasDiracCond_iff_hasRepPlus_of_fst_nonAtomicZeroDiracSet_eq_zero`,
  `Papers.arxiv_2508_02416.hasDiracCond_iff_hasRepPlus_of_discrete_fst`: atomic necessary
  condition and discrete-marginal equivalence.
* `Papers.arxiv_2508_02416.snd_condY_eq_one_pos_of_hasRepPlus`,
  `Papers.arxiv_2508_02416.snd_condY_eq_one_pos_of_hasRepPlus_all`: necessary condition on `Dᶜ`.
* `Papers.arxiv_2508_02416.not_hasRepPlus_of_fst_nonAtomicZeroSmallSupport_pos`,
  `Papers.arxiv_2508_02416.hasDiracCond_iff_hasRepPlus_of_smallSupport`, and
  `Papers.arxiv_2508_02416.hasDiracCond_iff_hasRepPlus_of_snd_smallSupport_sdiff_diracSet_eq_zero`
  (small-support obstruction and equivalence).
* `Papers.arxiv_2508_02416.not_hasRepPlus_of_countable_partition`,
  `Papers.arxiv_2508_02416.hasDiracCond_iff_hasRepPlus_of_countable_partition`: countable
  partition obstruction.
* `Papers.arxiv_2508_02416.hasRepPlus_of_forall_indicator`: reduction of `(R_+)` to indicators.

## Source correspondence

Corresponds to Section 1 (eq. `\label{cnssupfin}` and `(D)`), Section 2.1 (Propositions
`\label{propcs}`, Corollaries `\label{defC}`, Remarks `\label{remnud1}` and non-uniqueness),
Section 2.3 (Propositions
`\label{propcn}`), Section 2.5 (Proposition `\label{inidcatrice}`), and Section 3
(Remark following Proposition `\label{propcn}`) of `arXiv:2508.02416v2`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2508_02416

variable {𝒴 : Type*} [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]

/-! ### Sufficiency of Condition `(D)` and Disintegration on `D` -/

private lemma eq_dirac_of_measure_singleton_one {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {a : ℝ}
    (ha : ρ {a} = 1) : ρ = Measure.dirac a := by
  ext s hs
  rw [Measure.dirac_apply' _ hs]
  have hcompl : ρ {a}ᶜ = 0 := by
    rw [prob_compl_eq_one_sub (measurableSet_singleton a), ha, tsub_self]
  by_cases has : a ∈ s
  · simp only [indicator_of_mem has, Pi.one_apply]
    exact le_antisymm prob_le_one (ha ▸ measure_mono (singleton_subset_iff.mpr has))
  · simp only [indicator_of_notMem has]
    exact measure_mono_null (subset_compl_singleton_iff.mpr has) hcompl

/-- Condition `(D)` implies `ν(D) > 0`. -/
theorem hasDiracCond_imp_snd_diracSet_pos (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    (hD : HasDiracCond π) : 0 < π.snd (diracSet π) := by
  rw [snd_eq_lintegral_condX π (measurableSet_diracSet π), pos_iff_ne_zero]
  intro h0
  have hmeas : Measurable (fun x ↦ condX π x (diracSet π)) :=
    Kernel.measurable_coe (condX π) (measurableSet_diracSet π)
  have hae0 : ∀ᵐ x ∂π.fst, condX π x (diracSet π) = 0 :=
    (lintegral_eq_zero_iff hmeas).mp h0
  have hfalse : ∀ᵐ x ∂π.fst, False := by
    filter_upwards [(hasDiracCond_def π).mp hD, hae0] with x hx1 hx2
    exact hx1.ne' hx2
  rw [ae_iff] at hfalse
  simp at hfalse

/-- Equation `\label{intcal}`: `μ`-a.e., `π_{X=x}(D \ φ⁻¹({x})) = 0`. -/
theorem ae_condX_diracSet_sdiff_preimage_eq_zero (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π] :
    ∀ᵐ x ∂π.fst, condX π x (diracSet π \ diracCenter π ⁻¹' {x}) = 0 := by
  set S : Set (ℝ × 𝒴) := {p | p.2 ∈ diracSet π ∧ diracCenter π p.2 ≠ p.1}
  have hS_meas : MeasurableSet S :=
    (measurable_snd (measurableSet_diracSet π)).inter
      (measurableSet_eq_fun ((measurable_diracCenter π).comp measurable_snd) measurable_fst).compl
  have hF_meas : Measurable (S.indicator (1 : ℝ × 𝒴 → ℝ≥0∞)) :=
    measurable_const.indicator hS_meas
  have hslice_x : ∀ x : ℝ,
      ∫⁻ y, S.indicator (1 : ℝ × 𝒴 → ℝ≥0∞) (x, y) ∂condX π x =
        condX π x (diracSet π \ diracCenter π ⁻¹' {x}) := by
    intro x
    have hset : MeasurableSet (diracSet π \ diracCenter π ⁻¹' {x}) :=
      (measurableSet_diracSet π).diff ((measurable_diracCenter π) (measurableSet_singleton x))
    have hfun : (fun y ↦ S.indicator (1 : ℝ × 𝒴 → ℝ≥0∞) (x, y)) =
        (diracSet π \ diracCenter π ⁻¹' {x}).indicator 1 := by
      ext y
      by_cases hy : y ∈ diracSet π \ diracCenter π ⁻¹' {x}
      · have hy' : (x, y) ∈ S := ⟨hy.1, hy.2⟩
        simp [hy, hy']
      · have hy' : (x, y) ∉ S := fun h ↦ hy ⟨h.1, h.2⟩
        simp [hy, hy']
    rw [hfun, lintegral_indicator_one hset]
  have hslice_y : ∀ y : 𝒴,
      ∫⁻ x, S.indicator (1 : ℝ × 𝒴 → ℝ≥0∞) (x, y) ∂condY π y = 0 := by
    intro y
    by_cases hy : y ∈ diracSet π
    · have hfun : (fun x ↦ S.indicator (1 : ℝ × 𝒴 → ℝ≥0∞) (x, y)) =
          ({diracCenter π y}ᶜ : Set ℝ).indicator 1 := by
        ext x
        by_cases hx : x = diracCenter π y
        · simp [S, hx]
        · have hx' : (x, y) ∈ S := ⟨hy, Ne.symm hx⟩
          simp [hx, hx']
      rw [hfun, lintegral_indicator_one (measurableSet_singleton _).compl,
        condY_eq_dirac_diracCenter π hy,
        Measure.dirac_apply' _ (measurableSet_singleton _).compl]
      simp
    · have hfun : (fun x ↦ S.indicator (1 : ℝ × 𝒴 → ℝ≥0∞) (x, y)) = fun _ ↦ 0 := by
        ext x; exact indicator_of_notMem (fun h : (x, y) ∈ S ↦ hy h.1) _
      rw [hfun, lintegral_zero]
  have hlint_eq := lintegral_condX_eq_lintegral_condY π hF_meas
  simp_rw [hslice_x, hslice_y, lintegral_zero] at hlint_eq
  have hmeas_g : Measurable (fun x ↦ condX π x (diracSet π \ diracCenter π ⁻¹' {x})) := by
    have hm := Measurable.lintegral_kernel_prod_right (κ := condX π)
      (f := fun x y ↦ S.indicator (1 : ℝ × 𝒴 → ℝ≥0∞) (x, y)) hF_meas
    convert hm using 1
    ext x
    exact (hslice_x x).symm
  exact (lintegral_eq_zero_iff hmeas_g).mp hlint_eq

/-- Companion identity to `\label{intcal}`: `μ`-a.e.,
`π_{X=x}(D ∩ φ⁻¹({x})) = π_{X=x}(D)`. -/
theorem ae_condX_diracSet_inter_preimage (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π] :
    ∀ᵐ x ∂π.fst, condX π x (diracSet π ∩ diracCenter π ⁻¹' {x}) = condX π x (diracSet π) := by
  filter_upwards [ae_condX_diracSet_sdiff_preimage_eq_zero π] with x hx
  have hmeas : MeasurableSet (diracCenter π ⁻¹' {x}) :=
    (measurable_diracCenter π) (measurableSet_singleton x)
  have hsplit := measure_inter_add_sdiff (diracSet π) hmeas (μ := condX π x)
  rw [hx, add_zero] at hsplit
  exact hsplit

private lemma measurable_condX_inter_preimage (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    {D' : Set 𝒴} (hD' : MeasurableSet D') :
    Measurable (fun x : ℝ ↦ condX π x (D' ∩ diracCenter π ⁻¹' {x})) := by
  set E : Set (ℝ × 𝒴) := {p | p.2 ∈ D' ∧ diracCenter π p.2 = p.1}
  have hE : MeasurableSet E :=
    (measurable_snd hD').inter
      (measurableSet_eq_fun ((measurable_diracCenter π).comp measurable_snd) measurable_fst)
  have hF : Measurable (E.indicator (1 : ℝ × 𝒴 → ℝ≥0∞)) := measurable_const.indicator hE
  have hm := Measurable.lintegral_kernel_prod_right (κ := condX π)
    (f := fun x y ↦ E.indicator (1 : ℝ × 𝒴 → ℝ≥0∞) (x, y)) hF
  convert hm using 1
  ext x
  have hset : MeasurableSet (D' ∩ diracCenter π ⁻¹' {x}) :=
    hD'.inter ((measurable_diracCenter π) (measurableSet_singleton x))
  have hfun : (fun y ↦ E.indicator (1 : ℝ × 𝒴 → ℝ≥0∞) (x, y)) =
      (D' ∩ diracCenter π ⁻¹' {x}).indicator 1 := by
    ext y
    by_cases hy : y ∈ D' ∩ diracCenter π ⁻¹' {x}
    · have hy' : (x, y) ∈ E := ⟨hy.1, hy.2⟩
      simp [hy, hy']
    · have hy' : (x, y) ∉ E := fun h ↦ hy ⟨h.1, h.2⟩
      simp [hy, hy']
  rw [hfun, lintegral_indicator_one hset]

private lemma diracRep_subset_properties (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    {D' : Set 𝒴} (hD'_meas : MeasurableSet D') (hD'_sub : D' ⊆ diracSet π)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hf_int : Integrable f π.fst) :
    let g : 𝒴 → ℝ := D'.indicator (fun y ↦ f (diracCenter π y) /
      (condX π (diracCenter π y)).real (D' ∩ diracCenter π ⁻¹' {diracCenter π y}))
    Measurable g ∧ (∀ y, 0 ≤ g y) ∧ Integrable g π.snd ∧
      ∀ᵐ x ∂π.fst, ∫ y, g y ∂condX π x = {x | 0 < condX π x D'}.indicator f x := by
  intro g
  have hden_meas : Measurable (fun x : ℝ ↦ (condX π x).real (D' ∩ diracCenter π ⁻¹' {x})) :=
    (measurable_condX_inter_preimage π hD'_meas).ennreal_toReal
  have hg_meas : Measurable g :=
    ((hf_meas.comp (measurable_diracCenter π)).div
      (hden_meas.comp (measurable_diracCenter π))).indicator hD'_meas
  have hg_nn : ∀ y, 0 ≤ g y := fun y ↦ by
    by_cases hy : y ∈ D'
    · simp only [g, indicator_of_mem hy]
      exact div_nonneg (hf0 _) ENNReal.toReal_nonneg
    · simp [g, hy]
  have hae_rep : ∀ᵐ x ∂π.fst,
      ∫ y, g y ∂condX π x = {x | 0 < condX π x D'}.indicator f x ∧
      ∫⁻ y, ENNReal.ofReal (g y) ∂condX π x =
        ENNReal.ofReal ({x | 0 < condX π x D'}.indicator f x) := by
    filter_upwards [ae_condX_diracSet_sdiff_preimage_eq_zero π] with x hx
    have hdiff0 : condX π x (D' \ diracCenter π ⁻¹' {x}) = 0 :=
      measure_mono_null (sdiff_subset_sdiff_left hD'_sub) hx
    have hpre_meas : MeasurableSet (diracCenter π ⁻¹' {x}) :=
      (measurable_diracCenter π) (measurableSet_singleton x)
    have hinter_eq : condX π x (D' ∩ diracCenter π ⁻¹' {x}) = condX π x D' := by
      have hsplit := measure_inter_add_sdiff D' hpre_meas (μ := condX π x)
      rw [hdiff0, add_zero] at hsplit
      exact hsplit
    set A := D' ∩ diracCenter π ⁻¹' {x}
    have hA_meas : MeasurableSet A := hD'_meas.inter hpre_meas
    set c : ℝ := f x / (condX π x).real A
    have hg_ae : g =ᵐ[condX π x] A.indicator (fun _ ↦ c) := by
      have hmem : ∀ᵐ y ∂condX π x, y ∉ D' \ diracCenter π ⁻¹' {x} :=
        compl_mem_ae_iff.mpr hdiff0
      filter_upwards [hmem] with y hy
      by_cases hyD : y ∈ D'
      · have hyx : diracCenter π y = x := by
          by_contra hne
          exact hy ⟨hyD, hne⟩
        have hyA : y ∈ A := ⟨hyD, hyx⟩
        simp only [g, indicator_of_mem hyD, indicator_of_mem hyA, hyx, c, A]
      · have hyA : y ∉ A := fun h ↦ hyD h.1
        simp only [g, indicator_of_notMem hyD, indicator_of_notMem hyA]
    have hbochner : ∫ y, g y ∂condX π x = {x | 0 < condX π x D'}.indicator f x := by
      rw [integral_congr_ae hg_ae, integral_indicator_const c hA_meas, smul_eq_mul]
      by_cases hpos : 0 < condX π x D'
      · have hA_pos : 0 < condX π x A := by rwa [hinter_eq]
        have hreal_pos : 0 < (condX π x).real A :=
          ENNReal.toReal_pos hA_pos.ne' (measure_ne_top _ _)
        rw [indicator_of_mem (show x ∈ {x | 0 < condX π x D'} from hpos)]
        exact mul_div_cancel₀ (f x) hreal_pos.ne'
      · have hA0 : condX π x A = 0 := by
          rw [hinter_eq]; exact le_antisymm (not_lt.mp hpos) zero_le
        rw [indicator_of_notMem (show x ∉ {x | 0 < condX π x D'} from hpos),
          Measure.real, hA0, ENNReal.toReal_zero, zero_mul]
    have hlint : ∫⁻ y, ENNReal.ofReal (g y) ∂condX π x =
        ENNReal.ofReal ({x | 0 < condX π x D'}.indicator f x) := by
      have hg_int_x : Integrable g (condX π x) := by
        refine (integrable_const c).indicator hA_meas |>.congr hg_ae.symm
      rw [← ofReal_integral_eq_lintegral_ofReal hg_int_x (ae_of_all _ hg_nn), hbochner]
    exact ⟨hbochner, hlint⟩
  have hg_int : Integrable g π.snd := by
    refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun y ↦ ‖g y‖ₑ) = fun y ↦ ENNReal.ofReal (g y) := by
      ext y; exact Real.eNorm_eq_ofReal (hg_nn y)
    rw [heq]
    have h1 : ∫⁻ y, ENNReal.ofReal (g y) ∂π.snd =
        ∫⁻ x, ∫⁻ y, ENNReal.ofReal (g y) ∂condX π x ∂π.fst := by
      rw [Measure.snd, lintegral_map (f := fun y ↦ ENNReal.ofReal (g y))
        (ENNReal.measurable_ofReal.comp hg_meas) measurable_snd]
      exact lintegral_condX π (f := fun p : ℝ × 𝒴 ↦ ENNReal.ofReal (g p.2))
        (ENNReal.measurable_ofReal.comp (hg_meas.comp measurable_snd))
    rw [h1, lintegral_congr_ae (hae_rep.mono fun x hx ↦ hx.2)]
    have hle : ∫⁻ x, ENNReal.ofReal ({x | 0 < condX π x D'}.indicator f x) ∂π.fst ≤
        ∫⁻ x, ‖f x‖ₑ ∂π.fst := by
      refine lintegral_mono fun x ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hx : 0 < condX π x D'
      · rw [indicator_of_mem (show x ∈ {x | 0 < condX π x D'} from hx)]; exact le_abs_self (f x)
      · rw [indicator_of_notMem (show x ∉ {x | 0 < condX π x D'} from hx)]; exact abs_nonneg (f x)
    exact lt_of_le_of_lt hle hf_int.2
  exact ⟨hg_meas, hg_nn, hg_int, hae_rep.mono fun x hx ↦ hx.1⟩

/-- Intermediate representation formula (proof of Proposition `\label{propcs}`): for any measurable
non-negative `f ∈ L¹(μ)`, the canonical Dirac inverse `g` satisfies
`∫ g dπ_{X=x} = 1_{π_{X=x}(D) > 0} f(x)` `μ`-a.e. -/
theorem integral_condX_diracRep_ae (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hf_int : Integrable f π.fst) :
    let g : 𝒴 → ℝ := (diracSet π).indicator (fun y ↦ f (diracCenter π y) /
      (condX π (diracCenter π y)).real (diracSet π ∩ diracCenter π ⁻¹' {diracCenter π y}))
    Measurable g ∧ (∀ y, 0 ≤ g y) ∧ Integrable g π.snd ∧
      ∀ᵐ x ∂π.fst, ∫ y, g y ∂condX π x = {x | 0 < condX π x (diracSet π)}.indicator f x :=
  diracRep_subset_properties π (measurableSet_diracSet π) Subset.rfl hf_meas hf0 hf_int

/-- Proposition `\label{propcs}`: condition `(D)` implies the representation property `(R_+)`. -/
theorem hasRepPlus_of_hasDiracCond (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    (hD : HasDiracCond π) : HasRepPlus π := by
  rw [hasRepPlus_iff_measurable_nonneg]
  intro f hf_meas hf0 hf_int
  obtain ⟨hg_meas, hg0, hg_int, hrep⟩ := integral_condX_diracRep_ae π hf_meas hf0 hf_int
  refine ⟨_, hg_meas, hg0, hg_int, ?_⟩
  filter_upwards [hrep, (hasDiracCond_def π).mp hD] with x hx hpos
  rw [hx, indicator_of_mem (show x ∈ {x | 0 < condX π x (diracSet π)} from hpos)]

/-- Remark `\label{remnud1}`: if `ν(D) = 1`, then `μ({x | π_{X=x}(D) = 1}) = 1`, condition `(D)`
holds, and `π` is concentrated on the graph `{(φ(y), y) : y ∈ D}`. -/
theorem remark_snd_diracSet_eq_one (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    (h : π.snd (diracSet π) = 1) :
    π.fst {x | condX π x (diracSet π) = 1} = 1 ∧
      HasDiracCond π ∧
      π {p : ℝ × 𝒴 | p.2 ∈ diracSet π ∧ p.1 = diracCenter π p.2} = 1 := by
  have hcompl0 : π.snd (diracSet π)ᶜ = 0 := by
    rw [prob_compl_eq_one_sub (measurableSet_diracSet π), h, tsub_self]
  rw [snd_eq_lintegral_condX π (measurableSet_diracSet π).compl] at hcompl0
  have hmeas_c : Measurable (fun x ↦ condX π x (diracSet π)ᶜ) :=
    Kernel.measurable_coe (condX π) (measurableSet_diracSet π).compl
  have hae_c0 : ∀ᵐ x ∂π.fst, condX π x (diracSet π)ᶜ = 0 :=
    (lintegral_eq_zero_iff hmeas_c).mp hcompl0
  have hae_one : ∀ᵐ x ∂π.fst, condX π x (diracSet π) = 1 := by
    filter_upwards [hae_c0] with x hx
    have hadd := measure_add_measure_compl (μ := condX π x) (measurableSet_diracSet π)
    rw [hx, add_zero, measure_univ] at hadd
    exact hadd
  have hfst_one : π.fst {x | condX π x (diracSet π) = 1} = 1 := by
    have hset_meas : MeasurableSet {x | condX π x (diracSet π) = 1} :=
      (Kernel.measurable_coe (condX π) (measurableSet_diracSet π)) (measurableSet_singleton 1)
    have hnull : π.fst {x | condX π x (diracSet π) = 1}ᶜ = 0 := ae_iff.mp hae_one
    have hadd := measure_add_measure_compl (μ := π.fst) hset_meas
    rw [hnull, add_zero, measure_univ] at hadd
    exact hadd
  have hD : HasDiracCond π := by
    rw [hasDiracCond_def]
    filter_upwards [hae_one] with x hx
    rw [hx]; exact zero_lt_one
  have hgraph : π {p : ℝ × 𝒴 | p.2 ∈ diracSet π ∧ p.1 = diracCenter π p.2} = 1 := by
    set G : Set (ℝ × 𝒴) := {p : ℝ × 𝒴 | p.2 ∈ diracSet π ∧ p.1 = diracCenter π p.2}
    have hG_meas : MeasurableSet G :=
      (measurable_snd (measurableSet_diracSet π)).inter
        (measurableSet_eq_fun measurable_fst ((measurable_diracCenter π).comp measurable_snd))
    have hF : Measurable (G.indicator (1 : ℝ × 𝒴 → ℝ≥0∞)) := measurable_const.indicator hG_meas
    rw [← lintegral_indicator_one hG_meas, lintegral_condY π hF]
    have hinner : ∀ y : 𝒴,
        ∫⁻ x, G.indicator (1 : ℝ × 𝒴 → ℝ≥0∞) (x, y) ∂condY π y =
          (diracSet π).indicator (1 : 𝒴 → ℝ≥0∞) y := by
      intro y
      by_cases hy : y ∈ diracSet π
      · have hfun : (fun x ↦ G.indicator (1 : ℝ × 𝒴 → ℝ≥0∞) (x, y)) =
            ({diracCenter π y} : Set ℝ).indicator 1 := by
          ext x
          by_cases hx : x = diracCenter π y
          · have hmem : (x, y) ∈ G := ⟨hy, hx⟩
            rw [indicator_of_mem hmem, indicator_of_mem (mem_singleton_iff.mpr hx)]; rfl
          · have hnot : (x, y) ∉ G := fun h ↦ hx h.2
            rw [indicator_of_notMem hnot, indicator_of_notMem (mt mem_singleton_iff.mp hx)]
        rw [hfun, lintegral_indicator_one (measurableSet_singleton _),
          condY_eq_dirac_diracCenter π hy,
          Measure.dirac_apply' _ (measurableSet_singleton _)]
        simp [hy]
      · have hfun : (fun x ↦ G.indicator (1 : ℝ × 𝒴 → ℝ≥0∞) (x, y)) = fun _ ↦ 0 := by
          ext x; exact indicator_of_notMem (fun h : (x, y) ∈ G ↦ hy h.1) _
        rw [hfun, lintegral_zero, indicator_of_notMem hy]
    simp_rw [hinner]
    rw [lintegral_indicator_one (measurableSet_diracSet π), h]
  exact ⟨hfst_one, hD, hgraph⟩

/-- Remark following Proposition `\label{propcs}`: any measurable subset `D' ⊆ D` satisfying
`π_{X=x}(D') > 0` `μ`-a.e. also yields a valid non-negative representing function `g`. -/
theorem remark_nonuniqueness_subset_diracSet (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    {D' : Set 𝒴} (hD'_meas : MeasurableSet D') (hD'_sub : D' ⊆ diracSet π)
    (hD'_pos : ∀ᵐ x ∂π.fst, 0 < condX π x D')
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hf_int : Integrable f π.fst) :
    let g : 𝒴 → ℝ := D'.indicator (fun y ↦ f (diracCenter π y) /
      (condX π (diracCenter π y)).real (D' ∩ diracCenter π ⁻¹' {diracCenter π y}))
    Measurable g ∧ (∀ y, 0 ≤ g y) ∧ Integrable g π.snd ∧
      ∀ᵐ x ∂π.fst, f x = ∫ y, g y ∂condX π x := by
  intro g
  obtain ⟨hg_meas, hg0, hg_int, hrep⟩ :=
    diracRep_subset_properties π hD'_meas hD'_sub hf_meas hf0 hf_int
  refine ⟨hg_meas, hg0, hg_int, ?_⟩
  filter_upwards [hrep, hD'_pos] with x hx hpos
  rw [hx, indicator_of_mem (show x ∈ {x | 0 < condX π x D'} from hpos)]

/-! ### Finite-Support Characterization (Section 1) -/

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ k ∈ s, μ k) A = ∑ k ∈ s, μ k A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private lemma measure_sum_dirac_singleton {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {n : ℕ} {z : Fin n → α} (hz : Function.Injective z)
    (w : Fin n → ℝ≥0∞) (i : Fin n) :
    (∑ k, w k • Measure.dirac (z k)) {z i} = w i := by
  rw [finset_sum_measure_apply]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _)]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki
    have hne : z k ≠ z i := fun h ↦ hki (hz h)
    simp [hne]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma measure_sum_dirac_compl_range {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {n : ℕ} (z : Fin n → α) (w : Fin n → ℝ≥0∞) :
    (∑ k, w k • Measure.dirac (z k)) (range z)ᶜ = 0 := by
  have hmeas : MeasurableSet (range z)ᶜ := (finite_range z).measurableSet.compl
  rw [finset_sum_measure_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hmeas,
    indicator_of_notMem (by simp), mul_zero]

private lemma ae_of_finite_support {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {μ : Measure α} {n : ℕ} {z : Fin n → α} (hz : Function.Injective z)
    {w : Fin n → ℝ≥0∞} (hw : ∀ k, 0 < w k) (hμ : μ = ∑ k, w k • Measure.dirac (z k))
    {P : α → Prop} :
    (∀ᵐ a ∂μ, P a) ↔ ∀ k, P (z k) := by
  constructor
  · intro hae k
    by_contra hnk
    have hsub : {z k} ⊆ {a | ¬ P a} := singleton_subset_iff.mpr hnk
    have h0 : μ {z k} = 0 := measure_mono_null hsub (ae_iff.mp hae)
    rw [hμ, measure_sum_dirac_singleton hz w k] at h0
    exact (hw k).ne' h0
  · intro hall
    have hsub : {a | ¬ P a} ⊆ (range z)ᶜ := by
      intro a ha hmem
      obtain ⟨k, rfl⟩ := hmem
      exact ha (hall k)
    rw [ae_iff]
    exact measure_mono_null hsub (hμ ▸ measure_sum_dirac_compl_range z w)

omit [Nonempty 𝒴] in
private lemma integral_eq_sum_of_compl_range_zero {n : ℕ} {y : Fin n → 𝒴}
    (hy : Function.Injective y) {ρ : Measure 𝒴} [IsProbabilityMeasure ρ]
    (hsupp : ρ (range y)ᶜ = 0) {g : 𝒴 → ℝ} (hg : Measurable g) :
    ∫ z, g z ∂ρ = ∑ j, g (y j) * ρ.real {y j} := by
  have hrange : range y = ⋃ j : Fin n, {y j} := by
    ext z; simp [eq_comm]
  have hcompl : ρ (⋃ j : Fin n, {y j})ᶜ = 0 := by rwa [← hrange]
  have hint : Integrable g ρ := by
    have hbd : ∀ᵐ z ∂ρ, ‖g z‖ ≤ ∑ j : Fin n, ‖g (y j)‖ := by
      filter_upwards [mem_ae_iff.mpr hsupp] with z hz
      obtain ⟨j, rfl⟩ := hz
      exact Finset.single_le_sum (fun k _ ↦ norm_nonneg (g (y k))) (Finset.mem_univ j)
    exact Integrable.of_bound hg.aestronglyMeasurable (∑ j : Fin n, ‖g (y j)‖) hbd
  have h1 : ∫ z, g z ∂ρ = ∫ z in ⋃ j ∈ (Finset.univ : Finset (Fin n)), {y j}, g z ∂ρ := by
    have hbiU : (⋃ j : Fin n, {y j}) = ⋃ j ∈ (Finset.univ : Finset (Fin n)), {y j} := by
      ext z; simp
    rw [← hbiU, ← integral_add_compl (MeasurableSet.iUnion fun j ↦ measurableSet_singleton (y j))
      hint, setIntegral_measure_zero _ hcompl, add_zero]
  rw [h1]
  have hfin_sum : ∀ s : Finset (Fin n),
      ∫ z in ⋃ j ∈ s, {y j}, g z ∂ρ = ∑ j ∈ s, g (y j) * ρ.real {y j} := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hdisj : Disjoint ({y a} : Set 𝒴) (⋃ j ∈ s, {y j}) := by
        rw [disjoint_singleton_left, mem_iUnion]
        rintro ⟨j, hj⟩
        rw [mem_iUnion] at hj
        obtain ⟨hjs, heq⟩ := hj
        exact ha ((hy heq.symm) ▸ hjs)
      have hmeas_s : MeasurableSet (⋃ j ∈ s, {y j}) :=
        MeasurableSet.biUnion s.countable_toSet fun j _ ↦ measurableSet_singleton (y j)
      rw [Finset.set_biUnion_insert, setIntegral_union hdisj hmeas_s hint.integrableOn
        hint.integrableOn, ih, integral_singleton, smul_eq_mul, mul_comm, Finset.sum_insert ha]
  exact hfin_sum Finset.univ

private lemma finite_support_hasDiracCond_of_inj (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    {I J : ℕ} {x : Fin I → ℝ} {y : Fin J → 𝒴}
    (hx : Function.Injective x) (hy : Function.Injective y)
    {p : Fin I → ℝ≥0∞} (hp : ∀ i, 0 < p i)
    {q : Fin J → ℝ≥0∞} (hq : ∀ j, 0 < q j)
    (hfst : π.fst = ∑ i, p i • Measure.dirac (x i))
    (hsnd : π.snd = ∑ j, q j • Measure.dirac (y j))
    (τ : Fin I ↪ Fin J)
    (hτ : ∀ i, 0 < condX π (x i) {y (τ i)} ∧ ∀ i', i' ≠ i → condX π (x i') {y (τ i)} = 0) :
    HasDiracCond π := by
  have hpi_eq : ∀ i, π.fst {x i} = p i := fun i ↦ by
    rw [hfst, measure_sum_dirac_singleton hx p i]
  have hqj_eq : ∀ j, π.snd {y j} = q j := fun j ↦ by
    rw [hsnd, measure_sum_dirac_singleton hy q j]
  have hpi_ne_top : ∀ i, p i ≠ ⊤ := fun i ↦ hpi_eq i ▸ measure_ne_top π.fst {x i}
  rw [hasDiracCond_def, ae_of_finite_support hx hp hfst]
  intro i
  have hdirac : y (τ i) ∈ diracSet π := by
    rw [mem_diracSet_iff]
    refine ⟨x i, eq_dirac_of_measure_singleton_one ?_⟩
    have hcompl0 : condY π (y (τ i)) {x i}ᶜ = 0 := by
      have hsub : ({x i}ᶜ : Set ℝ) ⊆ (range x)ᶜ ∪ ⋃ (i' : Fin I) (_ : i' ≠ i), {x i'} := by
        intro a ha
        by_cases har : a ∈ range x
        · right
          obtain ⟨i', rfl⟩ := har
          refine mem_iUnion.mpr ⟨i', mem_iUnion.mpr ⟨?_, rfl⟩⟩
          intro heq; exact ha (heq ▸ rfl)
        · exact Or.inl har
      refine measure_mono_null hsub (measure_union_null ?_ ?_)
      · rw [condY_apply_of_atom π (hqj_eq (τ i) ▸ (hq (τ i)).ne')
          (finite_range x).measurableSet.compl]
        have hle : π ((range x)ᶜ ×ˢ {y (τ i)}) ≤ π.fst (range x)ᶜ := by
          rw [Measure.fst_apply (finite_range x).measurableSet.compl, ← prod_univ]
          exact measure_mono (prod_mono Subset.rfl (subset_univ _))
        have h0 : π ((range x)ᶜ ×ˢ {y (τ i)}) = 0 :=
          le_antisymm (hle.trans (hfst ▸ (measure_sum_dirac_compl_range x p).le)) zero_le
        rw [h0, mul_zero]
      · refine measure_iUnion_null fun i' ↦ measure_iUnion_null fun hi' ↦ ?_
        rw [condY_apply_of_atom π (hqj_eq (τ i) ▸ (hq (τ i)).ne') (measurableSet_singleton _)]
        have hprod0 : π ({x i'} ×ˢ {y (τ i)}) = 0 := by
          have hcx := condX_apply_of_atom π (hpi_eq i' ▸ (hp i').ne') {y (τ i)}
          rw [(hτ i).2 i' hi', hpi_eq i'] at hcx
          have hinv_ne : (p i')⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (hpi_ne_top i')
          exact (mul_eq_zero.mp hcx.symm).resolve_left hinv_ne
        rw [hprod0, mul_zero]
    have hadd := measure_add_measure_compl (μ := condY π (y (τ i))) (measurableSet_singleton (x i))
    rw [hcompl0, add_zero, measure_univ] at hadd
    exact hadd
  exact lt_of_lt_of_le (hτ i).1 (measure_mono (singleton_subset_iff.mpr hdirac))

/-- Section 1, equation `\label{cnssupfin}`: for finitely supported marginals `μ` and `ν`,
`(R_+)` holds if and only if there exists an injection `τ : Fin I ↪ Fin J` such that each
`y_{τ(i)}` has positive weight under `π_{X=x_i}` and zero weight under `π_{X=x_{i'}}` for
`i' ≠ i`. -/
theorem finite_support_hasRepPlus_iff_inj (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    {I J : ℕ} {x : Fin I → ℝ} {y : Fin J → 𝒴}
    (hx : Function.Injective x) (hy : Function.Injective y)
    {p : Fin I → ℝ≥0∞} (hp : ∀ i, 0 < p i)
    {q : Fin J → ℝ≥0∞} (hq : ∀ j, 0 < q j)
    (hfst : π.fst = ∑ i, p i • Measure.dirac (x i))
    (hsnd : π.snd = ∑ j, q j • Measure.dirac (y j)) :
    HasRepPlus π ↔
      ∃ τ : Fin I ↪ Fin J, ∀ i,
        0 < condX π (x i) {y (τ i)} ∧ ∀ i', i' ≠ i → condX π (x i') {y (τ i)} = 0 := by
  have hpi_eq : ∀ i, π.fst {x i} = p i := fun i ↦ by
    rw [hfst, measure_sum_dirac_singleton hx p i]
  have hcondX_supp : ∀ i, condX π (x i) (range y)ᶜ = 0 := fun i ↦ by
    rw [condX_apply_of_atom π (hpi_eq i ▸ (hp i).ne')]
    have hle : π ({x i} ×ˢ (range y)ᶜ) ≤ π.snd (range y)ᶜ := by
      rw [Measure.snd_apply (finite_range y).measurableSet.compl, ← univ_prod]
      exact measure_mono (prod_mono (subset_univ _) Subset.rfl)
    have h0 : π ({x i} ×ˢ (range y)ᶜ) = 0 :=
      le_antisymm (hle.trans (hsnd ▸ (measure_sum_dirac_compl_range y q).le)) zero_le
    rw [h0, mul_zero]
  constructor
  · intro hR
    have hex : ∀ i : Fin I, ∃ j : Fin J,
        0 < condX π (x i) {y j} ∧ ∀ i', i' ≠ i → condX π (x i') {y j} = 0 := by
      intro i
      have hf_int : Integrable (({x i} : Set ℝ).indicator (1 : ℝ → ℝ)) π.fst :=
        (integrable_const (1 : ℝ)).indicator (measurableSet_singleton (x i))
      have hf_nn : ∀ᵐ a ∂π.fst, 0 ≤ ({x i} : Set ℝ).indicator (1 : ℝ → ℝ) a :=
        ae_of_all _ fun a ↦ by by_cases ha : a ∈ ({x i} : Set ℝ) <;> simp [ha]
      obtain ⟨g, hg_meas, hg0, _, hrep⟩ := (hasRepPlus_def π).mp hR _ hf_int hf_nn
      have hrep_all := (ae_of_finite_support hx hp hfst).mp hrep
      have hi_eq : (1 : ℝ) = ∑ j, g (y j) * (condX π (x i)).real {y j} := by
        have h1 := hrep_all i
        rw [indicator_of_mem rfl, Pi.one_apply,
          integral_eq_sum_of_compl_range_zero hy (hcondX_supp i) hg_meas] at h1
        exact h1
      have hne_all0 : ¬ ∀ j, g (y j) * (condX π (x i)).real {y j} = 0 := by
        intro hall
        rw [Finset.sum_eq_zero (fun j _ ↦ hall j)] at hi_eq
        norm_num at hi_eq
      push Not at hne_all0
      obtain ⟨j, hj_ne⟩ := hne_all0
      have hj_pos : 0 < g (y j) * (condX π (x i)).real {y j} :=
        lt_of_le_of_ne (mul_nonneg (hg0 (y j)) ENNReal.toReal_nonneg) (Ne.symm hj_ne)
      have hgy_pos : 0 < g (y j) := by
        by_contra hle; push Not at hle
        have hg0' : g (y j) = 0 := le_antisymm hle (hg0 (y j))
        simp [hg0'] at hj_pos
      have hm_pos : 0 < (condX π (x i)).real {y j} := by
        by_contra hle; push Not at hle
        have hm0 : (condX π (x i)).real {y j} = 0 := le_antisymm hle ENNReal.toReal_nonneg
        simp [hm0] at hj_pos
      refine ⟨j, ?_, ?_⟩
      · rw [pos_iff_ne_zero]
        intro h0
        simp [Measure.real, h0] at hm_pos
      · intro i' hi'
        have hi'_eq : (0 : ℝ) = ∑ m, g (y m) * (condX π (x i')).real {y m} := by
          have h2 := hrep_all i'
          have hne : x i' ∉ ({x i} : Set ℝ) := fun h ↦ hi' (hx h)
          rw [indicator_of_notMem hne,
            integral_eq_sum_of_compl_range_zero hy (hcondX_supp i') hg_meas] at h2
          exact h2
        have hterm0 : g (y j) * (condX π (x i')).real {y j} = 0 := by
          have hle : g (y j) * (condX π (x i')).real {y j} ≤
              ∑ m, g (y m) * (condX π (x i')).real {y m} :=
            Finset.single_le_sum (f := fun m ↦ g (y m) * (condX π (x i')).real {y m})
              (fun m _ ↦ mul_nonneg (hg0 (y m)) ENNReal.toReal_nonneg) (Finset.mem_univ j)
          have hnn : 0 ≤ g (y j) * (condX π (x i')).real {y j} :=
            mul_nonneg (hg0 (y j)) ENNReal.toReal_nonneg
          linarith
        have hreal0 : (condX π (x i')).real {y j} = 0 :=
          (mul_eq_zero.mp hterm0).resolve_left hgy_pos.ne'
        exact (ENNReal.toReal_eq_zero_iff _).mp hreal0 |>.resolve_right (measure_ne_top _ _)
    classical
    set τ_fun : Fin I → Fin J := fun i ↦ (hex i).choose
    have hτ_spec : ∀ i, 0 < condX π (x i) {y (τ_fun i)} ∧
        ∀ i', i' ≠ i → condX π (x i') {y (τ_fun i)} = 0 := fun i ↦ (hex i).choose_spec
    have hτ_inj : Function.Injective τ_fun := by
      intro i₁ i₂ heq
      by_contra hne
      have hpos := (hτ_spec i₁).1
      have h0 := (hτ_spec i₂).2 i₁ hne
      rw [heq] at hpos
      exact hpos.ne' h0
    exact ⟨⟨τ_fun, hτ_inj⟩, hτ_spec⟩
  · rintro ⟨τ, hτ⟩
    exact hasRepPlus_of_hasDiracCond π
      (finite_support_hasDiracCond_of_inj π hx hy hp hq hfst hsnd τ hτ)

/-- Section 1: for finitely supported marginals `μ` and `ν`, `(R_+)` is equivalent to `(D)`. -/
theorem finite_support_hasRepPlus_iff_hasDiracCond (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    {I J : ℕ} {x : Fin I → ℝ} {y : Fin J → 𝒴}
    (hx : Function.Injective x) (hy : Function.Injective y)
    {p : Fin I → ℝ≥0∞} (hp : ∀ i, 0 < p i)
    {q : Fin J → ℝ≥0∞} (hq : ∀ j, 0 < q j)
    (hfst : π.fst = ∑ i, p i • Measure.dirac (x i))
    (hsnd : π.snd = ∑ j, q j • Measure.dirac (y j)) :
    HasRepPlus π ↔ HasDiracCond π := by
  constructor
  · intro hR
    obtain ⟨τ, hτ⟩ :=
      (finite_support_hasRepPlus_iff_inj π hx hy hp hq hfst hsnd).mp hR
    exact finite_support_hasDiracCond_of_inj π hx hy hp hq hfst hsnd τ hτ
  · exact hasRepPlus_of_hasDiracCond π

/-! ### Atomic Necessary Condition and Necessary Condition on `Dᶜ` -/

omit [StandardBorelSpace 𝒴] [Nonempty 𝒴] in
private lemma measure_pos_set_eq_zero_of_integral_zero {ρ : Measure 𝒴} {g : 𝒴 → ℝ}
    (hg0 : ∀ y, 0 ≤ g y) (hg_int : Integrable g ρ)
    (h0 : ∫ y, g y ∂ρ = 0) : ρ {y | 0 < g y} = 0 := by
  have hae0 : g =ᵐ[ρ] 0 :=
    (integral_eq_zero_iff_of_nonneg hg0 hg_int).mp h0
  have hsub : {y | 0 < g y} ⊆ {y | g y ≠ 0} := fun y hy ↦ ne_of_gt hy
  exact measure_mono_null hsub (ae_iff.mp hae0)

omit [StandardBorelSpace 𝒴] [Nonempty 𝒴] in
private lemma measure_pos_set_pos_of_integral_pos {ρ : Measure 𝒴} {g : 𝒴 → ℝ}
    (hg0 : ∀ y, 0 ≤ g y) (hpos : 0 < ∫ y, g y ∂ρ) : 0 < ρ {y | 0 < g y} := by
  rw [pos_iff_ne_zero]
  intro h0
  have hae0 : ∀ᵐ y ∂ρ, g y = 0 := by
    rw [ae_iff]
    refine measure_mono_null (fun y hy ↦ ?_) h0
    exact lt_of_le_of_ne (hg0 y) (Ne.symm hy)
  rw [integral_congr_ae hae0, integral_zero] at hpos
  exact lt_irrefl 0 hpos

omit [StandardBorelSpace 𝒴] [Nonempty 𝒴] in
private lemma measure_inter_ne_zero_of_restrict_ae_zero {ρ : Measure 𝒴} {B : Set 𝒴}
    {f : 𝒴 → ℝ≥0∞} (hf : Measurable f) (hae : ∀ᵐ y ∂ρ.restrict B, f y = 0) :
    ρ (B ∩ {y | f y ≠ 0}) = 0 := by
  have hmeas_ne : MeasurableSet {y | f y ≠ 0} := (hf (measurableSet_singleton 0)).compl
  have h1 : (ρ.restrict B) {y | f y ≠ 0} = 0 := ae_iff.mp hae
  rw [Measure.restrict_apply hmeas_ne, inter_comm] at h1
  exact h1

/-- Proposition `\label{propcndisc}`: under `(R_+)`, every atom `x` of `μ` satisfies
`π_{X=x}(D) > 0`. -/
theorem condX_diracSet_pos_of_atom (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    (hR : HasRepPlus π) (x : ℝ) (hx : 0 < π.fst {x}) :
    0 < condX π x (diracSet π) := by
  have hf_int : Integrable (({x} : Set ℝ).indicator (1 : ℝ → ℝ)) π.fst :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_singleton x)
  have hf_nn : ∀ᵐ z ∂π.fst, 0 ≤ ({x} : Set ℝ).indicator (1 : ℝ → ℝ) z :=
    ae_of_all _ fun z ↦ by by_cases hz : z ∈ ({x} : Set ℝ) <;> simp [hz]
  obtain ⟨g, hg_meas, hg0, hg_int, hrep⟩ := (hasRepPlus_def π).mp hR _ hf_int hf_nn
  set B : Set 𝒴 := {y | 0 < g y}
  have hB_meas : MeasurableSet B := measurableSet_lt measurable_const hg_meas
  have hrep_x : (1 : ℝ) = ∫ y, g y ∂condX π x := by
    by_contra hne
    have hsub : {x} ⊆ {z | ({x} : Set ℝ).indicator (1 : ℝ → ℝ) z ≠ ∫ y, g y ∂condX π z} :=
      singleton_subset_iff.mpr (by simpa using hne)
    exact hx.ne' (measure_mono_null hsub (ae_iff.mp hrep))
  have hB_pos : 0 < condX π x B :=
    measure_pos_set_pos_of_integral_pos hg0 (hrep_x ▸ zero_lt_one)
  have hae_B0 : ∀ᵐ z ∂π.fst.restrict {x}ᶜ, condX π z B = 0 := by
    rw [ae_restrict_iff' (measurableSet_singleton x).compl]
    filter_upwards [hrep, ae_integrable_condX π hg_int] with z hz hz_int hne
    have hne' : z ∉ ({x} : Set ℝ) := hne
    rw [indicator_of_notMem hne'] at hz
    exact measure_pos_set_eq_zero_of_integral_zero hg0 hz_int hz.symm
  have hprod0 : π ({x}ᶜ ×ˢ B) = 0 := by
    rw [measure_prod_eq_lintegral_condX π (measurableSet_singleton x).compl hB_meas,
      lintegral_congr_ae hae_B0, lintegral_zero]
  rw [measure_prod_eq_lintegral_condY π (measurableSet_singleton x).compl hB_meas] at hprod0
  have hmeas_y : Measurable (fun y ↦ condY π y {x}ᶜ) :=
    Kernel.measurable_coe (condY π) (measurableSet_singleton x).compl
  have hae_y0 : ∀ᵐ y ∂π.snd.restrict B, condY π y {x}ᶜ = 0 :=
    (lintegral_eq_zero_iff hmeas_y).mp hprod0
  set N : Set 𝒴 := B ∩ {y | condY π y {x}ᶜ ≠ 0}
  have hN_meas : MeasurableSet N :=
    hB_meas.inter (hmeas_y (measurableSet_singleton 0)).compl
  have hN_snd0 : π.snd N = 0 :=
    measure_inter_ne_zero_of_restrict_ae_zero hmeas_y hae_y0
  have hN_x0 : condX π x N = 0 := by
    rw [condX_apply_of_atom π hx.ne' N]
    have hle : π ({x} ×ˢ N) ≤ π.snd N := by
      rw [Measure.snd_apply hN_meas, ← univ_prod]
      exact measure_mono (prod_mono (subset_univ _) Subset.rfl)
    rw [le_antisymm (hle.trans hN_snd0.le) zero_le, mul_zero]
  have hsubD : B \ N ⊆ diracSet π := by
    rintro y ⟨hyB, hyN⟩
    have hy0 : condY π y {x}ᶜ = 0 := by
      by_contra hne
      exact hyN ⟨hyB, hne⟩
    have hy1 : condY π y {x} = 1 := by
      have hadd := measure_add_measure_compl (μ := condY π y) (measurableSet_singleton x)
      rw [hy0, add_zero, measure_univ] at hadd
      exact hadd
    exact (mem_diracSet_iff π).mpr ⟨x, eq_dirac_of_measure_singleton_one hy1⟩
  have hBN_eq : condX π x (B \ N) = condX π x B := by
    rw [measure_sdiff inter_subset_left hN_meas.nullMeasurableSet (measure_ne_top _ _),
      hN_x0, tsub_zero]
  exact lt_of_lt_of_le (hBN_eq ▸ hB_pos) (measure_mono hsubD)

/-- Corollary `\label{defC}` (general form): if `μ(C) = 0`, then `(D) ↔ (R_+)`. -/
theorem hasDiracCond_iff_hasRepPlus_of_fst_nonAtomicZeroDiracSet_eq_zero
    (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    (hC : π.fst (nonAtomicZeroDiracSet π) = 0) :
    HasDiracCond π ↔ HasRepPlus π := by
  constructor
  · exact hasRepPlus_of_hasDiracCond π
  · intro hR
    rw [hasDiracCond_def, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hC
    have h0 : condX π x (diracSet π) = 0 := le_antisymm (not_lt.mp hx) zero_le
    rw [mem_nonAtomicZeroDiracSet_iff]
    refine ⟨?_, h0⟩
    by_contra hne
    have hpos : 0 < π.fst {x} := pos_iff_ne_zero.mpr hne
    exact (condX_diracSet_pos_of_atom π hR x hpos).ne' h0

/-- Corollary `\label{defC}` (discrete case): if `μ` is discrete, then `(D) ↔ (R_+)`. -/
theorem hasDiracCond_iff_hasRepPlus_of_discrete_fst
    (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    (hdisc : IsDiscreteMeasure π.fst) :
    HasDiracCond π ↔ HasRepPlus π := by
  apply hasDiracCond_iff_hasRepPlus_of_fst_nonAtomicZeroDiracSet_eq_zero
  obtain ⟨S, hS_cnt, hS_compl⟩ := (isDiscreteMeasure_def π.fst).mp hdisc
  have hsub : nonAtomicZeroDiracSet π ⊆ (nonAtomicZeroDiracSet π ∩ S) ∪ Sᶜ := fun x hx ↦ by
    by_cases hxS : x ∈ S
    · exact Or.inl ⟨hx, hxS⟩
    · exact Or.inr hxS
  refine measure_mono_null hsub (measure_union_null ?_ hS_compl)
  have hcnt : (nonAtomicZeroDiracSet π ∩ S).Countable := hS_cnt.mono inter_subset_right
  rw [← biUnion_of_singleton (nonAtomicZeroDiracSet π ∩ S), measure_biUnion_null_iff hcnt]
  exact fun x hx ↦ ((mem_nonAtomicZeroDiracSet_iff π).mp hx.1).1

private lemma snd_condY_eq_one_pos_aux (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    (hR : HasRepPlus π) {A : Set ℝ} (hA : MeasurableSet A) (hA_pos : 0 < π.fst A)
    {T : Set 𝒴} (hT : MeasurableSet T)
    (hTc : ∀ᵐ x ∂π.fst.restrict A, condX π x Tᶜ = 0) :
    0 < π.snd {y ∈ T | condY π y A = 1} := by
  have hf_int : Integrable (A.indicator (1 : ℝ → ℝ)) π.fst :=
    (integrable_const (1 : ℝ)).indicator hA
  have hf_nn : ∀ᵐ x ∂π.fst, 0 ≤ A.indicator (1 : ℝ → ℝ) x :=
    ae_of_all _ fun x ↦ by by_cases hx : x ∈ A <;> simp [hx]
  obtain ⟨g, hg_meas, hg0, hg_int, hrep⟩ := (hasRepPlus_def π).mp hR _ hf_int hf_nn
  set B : Set 𝒴 := {y | 0 < g y} ∩ T
  have hB_meas : MeasurableSet B := (measurableSet_lt measurable_const hg_meas).inter hT
  have hB_pos : 0 < π.snd B := by
    rw [snd_eq_lintegral_condX π hB_meas]
    have hle : ∫⁻ x in A, condX π x B ∂π.fst ≤ ∫⁻ x, condX π x B ∂π.fst :=
      setLIntegral_le_lintegral A _
    refine lt_of_lt_of_le ?_ hle
    rw [pos_iff_ne_zero]
    intro h0
    have hmeas_x : Measurable (fun x ↦ condX π x B) := Kernel.measurable_coe (condX π) hB_meas
    have hae_B0 : ∀ᵐ x ∂π.fst.restrict A, condX π x B = 0 :=
      (lintegral_eq_zero_iff hmeas_x).mp h0
    have hrepA : ∀ᵐ x ∂π.fst.restrict A, A.indicator (1 : ℝ → ℝ) x = ∫ y, g y ∂condX π x :=
      ae_restrict_of_ae hrep
    have hmemA : ∀ᵐ x ∂π.fst.restrict A, x ∈ A := ae_restrict_mem hA
    have hfalse : ∀ᵐ x ∂π.fst.restrict A, False := by
      filter_upwards [hae_B0, hTc, hrepA, hmemA] with x hB0 hTc0 hx hxA
      rw [indicator_of_mem hxA, Pi.one_apply] at hx
      have hpos_g : 0 < condX π x {y | 0 < g y} :=
        measure_pos_set_pos_of_integral_pos hg0 (hx ▸ zero_lt_one)
      have hsub : {y | 0 < g y} ⊆ B ∪ Tᶜ := fun y hy ↦ by
        by_cases hyT : y ∈ T
        · exact Or.inl ⟨hy, hyT⟩
        · exact Or.inr hyT
      have h0' : condX π x {y | 0 < g y} = 0 :=
        measure_mono_null hsub (measure_union_null hB0 hTc0)
      exact hpos_g.ne' h0'
    rw [ae_iff] at hfalse
    simp only [not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] at hfalse
    exact hA_pos.ne' hfalse
  have hae_Bc0 : ∀ᵐ x ∂π.fst.restrict Aᶜ, condX π x B = 0 := by
    rw [ae_restrict_iff' hA.compl]
    filter_upwards [hrep, ae_integrable_condX π hg_int] with x hx hx_int hxAc
    rw [indicator_of_notMem hxAc] at hx
    exact measure_mono_null inter_subset_left
      (measure_pos_set_eq_zero_of_integral_zero hg0 hx_int hx.symm)
  have hprod0 : π (Aᶜ ×ˢ B) = 0 := by
    rw [measure_prod_eq_lintegral_condX π hA.compl hB_meas,
      lintegral_congr_ae hae_Bc0, lintegral_zero]
  rw [measure_prod_eq_lintegral_condY π hA.compl hB_meas] at hprod0
  have hmeas_y : Measurable (fun y ↦ condY π y Aᶜ) := Kernel.measurable_coe (condY π) hA.compl
  have hae_y0 : ∀ᵐ y ∂π.snd.restrict B, condY π y Aᶜ = 0 :=
    (lintegral_eq_zero_iff hmeas_y).mp hprod0
  set N : Set 𝒴 := B ∩ {y | condY π y Aᶜ ≠ 0}
  have hN_meas : MeasurableSet N := hB_meas.inter (hmeas_y (measurableSet_singleton 0)).compl
  have hN0 : π.snd N = 0 := measure_inter_ne_zero_of_restrict_ae_zero hmeas_y hae_y0
  have hsub : B \ N ⊆ {y ∈ T | condY π y A = 1} := by
    rintro y ⟨hyB, hyN⟩
    have hy0 : condY π y Aᶜ = 0 := by
      by_contra hne; exact hyN ⟨hyB, hne⟩
    have hy1 : condY π y A = 1 := by
      have hadd := measure_add_measure_compl (μ := condY π y) hA
      rw [hy0, add_zero, measure_univ] at hadd
      exact hadd
    exact ⟨hyB.2, hy1⟩
  have hBN : π.snd (B \ N) = π.snd B := by
    rw [measure_sdiff inter_subset_left hN_meas.nullMeasurableSet (measure_ne_top _ _),
      hN0, tsub_zero]
  exact lt_of_lt_of_le (hBN ▸ hB_pos) (measure_mono hsub)

/-- Proposition `\label{propcn}`: under `(R_+)`, every Borel subset `A ⊆ {x | π_{X=x}(D) = 0}`
with `μ(A) > 0` satisfies `ν({y ∈ Dᶜ | π_{Y=y}(A) = 1}) > 0`. -/
theorem snd_condY_eq_one_pos_of_hasRepPlus (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    (hR : HasRepPlus π) {A : Set ℝ} (hA : MeasurableSet A)
    (hA_sub : A ⊆ {x | condX π x (diracSet π) = 0}) (hA_pos : 0 < π.fst A) :
    0 < π.snd {y ∈ (diracSet π)ᶜ | condY π y A = 1} := by
  refine snd_condY_eq_one_pos_aux π hR hA hA_pos (measurableSet_diracSet π).compl ?_
  filter_upwards [ae_restrict_mem hA] with x hx
  rw [compl_compl]
  exact hA_sub hx

/-- Remark (Section 3, following Proposition `\label{propcn}`): under `(R_+)`, every Borel set
`A` with `μ(A) > 0` satisfies `ν({y | π_{Y=y}(A) = 1}) > 0`. -/
theorem snd_condY_eq_one_pos_of_hasRepPlus_all (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    (hR : HasRepPlus π) {A : Set ℝ} (hA : MeasurableSet A) (hA_pos : 0 < π.fst A) :
    0 < π.snd {y | condY π y A = 1} := by
  have h := snd_condY_eq_one_pos_aux π hR hA hA_pos MeasurableSet.univ (by simp)
  simpa using h

/-! ### Small-Support and Countable-Partition Obstructions -/

/-- Proposition `\label{propcneps}`: if for some `ε > 0`,
`μ({x | μ({x}) + π_{X=x}(D_ε) = 0}) > 0`, then `(R_+)` does not hold. -/
theorem not_hasRepPlus_of_fst_nonAtomicZeroSmallSupport_pos
    (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π] {ε : ℝ} (hε : 0 < ε)
    (hpos : 0 < π.fst {x | π.fst {x} + condX π x (smallSupportSet π ε) = 0}) :
    ¬ HasRepPlus π := by
  intro hR
  set S : Set ℝ := {x | π.fst {x} + condX π x (smallSupportSet π ε) = 0}
  have hS_meas : MeasurableSet S := by
    have heq : S = {x | π.fst {x} = 0} ∩ {x | condX π x (smallSupportSet π ε) = 0} := by
      ext x; simp [S]
    rw [heq]
    have hcnt : {x : ℝ | 0 < π.fst {x}}.Countable := by
      have h := Measure.countable_meas_level_set_pos (μ := π.fst) (g := id) measurable_id
      convert h using 1
      ext x
      have hs : ({x} : Set ℝ) = {a : ℝ | id a = x} := by ext a; simp
      simp only [mem_ofPred_eq, hs]
    have h1 : MeasurableSet {x : ℝ | π.fst {x} = 0} := by
      have : {x : ℝ | π.fst {x} = 0} = {x : ℝ | 0 < π.fst {x}}ᶜ := by
        ext x; simp [pos_iff_ne_zero]
      rw [this]; exact hcnt.measurableSet.compl
    have h2 : MeasurableSet {x | condX π x (smallSupportSet π ε) = 0} :=
      (Kernel.measurable_coe (condX π) (measurableSet_smallSupportSet π hε))
        (measurableSet_singleton 0)
    exact h1.inter h2
  have hcover : S ⊆ ⋃ k : ℤ, (Ioc ((k : ℝ) * ε) (((k : ℝ) + 1) * ε) ∩ S) := by
    intro x hx
    refine mem_iUnion.mpr ⟨⌈x / ε⌉ - 1, ⟨?_, hx⟩⟩
    have hle : x / ε ≤ (⌈x / ε⌉ : ℝ) := Int.le_ceil (x / ε)
    have hlt : ((⌈x / ε⌉ : ℝ) - 1) < x / ε := by linarith [Int.ceil_lt_add_one (x / ε)]
    constructor
    · push_cast
      exact (lt_div_iff₀ hε).mp hlt
    · push_cast
      have h1 : (((⌈x / ε⌉ : ℝ) - 1) + 1) * ε = (⌈x / ε⌉ : ℝ) * ε := by ring
      rw [h1]
      exact (div_le_iff₀ hε).mp hle
  have hex_k : ∃ k : ℤ, 0 < π.fst (Ioc ((k : ℝ) * ε) (((k : ℝ) + 1) * ε) ∩ S) := by
    by_contra hall
    push Not at hall
    have h0 : π.fst S = 0 := measure_mono_null hcover <| measure_iUnion_null fun k ↦
      le_antisymm (hall k) zero_le
    exact hpos.ne' h0
  obtain ⟨k, hk_pos⟩ := hex_k
  set A : Set ℝ := Ioc ((k : ℝ) * ε) (((k : ℝ) + 1) * ε) ∩ S
  have hA_meas : MeasurableSet A := measurableSet_Ioc.inter hS_meas
  have hA_sub : A ⊆ {x | condX π x (diracSet π) = 0} := fun x hx ↦ by
    have hxS : condX π x (smallSupportSet π ε) = 0 := (add_eq_zero.mp hx.2).2
    exact measure_mono_null (diracSet_subset_smallSupportSet π hε) hxS
  have hcn := snd_condY_eq_one_pos_of_hasRepPlus π hR hA_meas hA_sub hk_pos
  have hprod0 : π (A ×ˢ smallSupportSet π ε) = 0 := by
    rw [measure_prod_eq_lintegral_condX π hA_meas (measurableSet_smallSupportSet π hε)]
    have hae : ∀ᵐ x ∂π.fst.restrict A, condX π x (smallSupportSet π ε) = 0 := by
      filter_upwards [ae_restrict_mem hA_meas] with x hx
      exact (add_eq_zero.mp hx.2).2
    rw [lintegral_congr_ae hae, lintegral_zero]
  rw [measure_prod_eq_lintegral_condY π hA_meas (measurableSet_smallSupportSet π hε)] at hprod0
  have hmeas_y : Measurable (fun y ↦ condY π y A) := Kernel.measurable_coe (condY π) hA_meas
  have hae_y0 : ∀ᵐ y ∂π.snd.restrict (smallSupportSet π ε), condY π y A = 0 :=
    (lintegral_eq_zero_iff hmeas_y).mp hprod0
  have hsub_Dε : {y ∈ (diracSet π)ᶜ | condY π y A = 1} ⊆
      smallSupportSet π ε ∩ {y | condY π y A ≠ 0} := by
    rintro y ⟨_, hy1⟩
    refine ⟨?_, by simp only [mem_ofPred_eq, hy1, ne_eq, one_ne_zero, not_false_eq_true]⟩
    rw [mem_smallSupportSet_iff]
    refine ⟨(k : ℝ) * ε, le_antisymm prob_le_one ?_⟩
    have hIoc_eq : Ioc ((k : ℝ) * ε) ((k : ℝ) * ε + ε) = Ioc ((k : ℝ) * ε) (((k : ℝ) + 1) * ε) := by
      congr 1; ring
    rw [hIoc_eq]
    exact hy1 ▸ measure_mono inter_subset_left
  have hnull : π.snd (smallSupportSet π ε ∩ {y | condY π y A ≠ 0}) = 0 :=
    measure_inter_ne_zero_of_restrict_ae_zero hmeas_y hae_y0
  exact hcn.ne' (measure_mono_null hsub_Dε hnull)

/-- Corollary `\label{Depsilon}` (general form): if there exists `ε > 0` such that
`1_{π_{X=x}(D) = 0} μ(dx)`-a.e., `π_{X=x}(D_ε) = 0`, then `(D) ↔ (R_+)`. -/
theorem hasDiracCond_iff_hasRepPlus_of_smallSupport (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    (h : ∃ ε > 0, ∀ᵐ x ∂π.fst,
      condX π x (diracSet π) = 0 → condX π x (smallSupportSet π ε) = 0) :
    HasDiracCond π ↔ HasRepPlus π := by
  constructor
  · exact hasRepPlus_of_hasDiracCond π
  · intro hR
    obtain ⟨ε, hε, hae⟩ := h
    have hS0 : π.fst {x | π.fst {x} + condX π x (smallSupportSet π ε) = 0} = 0 := by
      by_contra hne
      exact not_hasRepPlus_of_fst_nonAtomicZeroSmallSupport_pos π hε (pos_iff_ne_zero.mpr hne) hR
    have hC0 : π.fst (nonAtomicZeroDiracSet π) = 0 := by
      have hsub : nonAtomicZeroDiracSet π ⊆
          {x | π.fst {x} + condX π x (smallSupportSet π ε) = 0} ∪
            {x | ¬ (condX π x (diracSet π) = 0 → condX π x (smallSupportSet π ε) = 0)} := by
        intro x hx
        by_cases hcond : condX π x (diracSet π) = 0 → condX π x (smallSupportSet π ε) = 0
        · left
          obtain ⟨hx1, hx2⟩ := (mem_nonAtomicZeroDiracSet_iff π).mp hx
          simp [hx1, hcond hx2]
        · exact Or.inr hcond
      exact measure_mono_null hsub (measure_union_null hS0 (ae_iff.mp hae))
    exact (hasDiracCond_iff_hasRepPlus_of_fst_nonAtomicZeroDiracSet_eq_zero π hC0).mpr hR

/-- Corollary `\label{Depsilon}` (particular case): if `ν(D_ε \ D) = 0` for some `ε > 0`, then
`(D) ↔ (R_+)`. -/
theorem hasDiracCond_iff_hasRepPlus_of_snd_smallSupport_sdiff_diracSet_eq_zero
    (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    (h : ∃ ε > 0, π.snd (smallSupportSet π ε \ diracSet π) = 0) :
    HasDiracCond π ↔ HasRepPlus π := by
  obtain ⟨ε, hε, h0⟩ := h
  refine hasDiracCond_iff_hasRepPlus_of_smallSupport π ⟨ε, hε, ?_⟩
  have hdiff_meas : MeasurableSet (smallSupportSet π ε \ diracSet π) :=
    (measurableSet_smallSupportSet π hε).diff (measurableSet_diracSet π)
  rw [snd_eq_lintegral_condX π hdiff_meas] at h0
  have hae := (lintegral_eq_zero_iff (Kernel.measurable_coe (condX π) hdiff_meas)).mp h0
  filter_upwards [hae] with x hx hD0
  have hsub : smallSupportSet π ε ⊆ diracSet π ∪ (smallSupportSet π ε \ diracSet π) :=
    fun y hy ↦ by
      by_cases hyD : y ∈ diracSet π
      · exact Or.inl hyD
      · exact Or.inr ⟨hy, hyD⟩
  exact measure_mono_null hsub (measure_union_null hD0 hx)

/-- Proposition `\label{dec}` (obstruction): given a countable Borel partition `(A_n)` of
`{x | π_{X=x}(D) = 0}` up to a `μ`-null set such that `π_{Y=y}(A_n) < 1` `ν`-a.e. on
`{y ∈ Dᶜ | π_{Y=y}(C) = 1}`, if `μ(C) > 0` then `(R_+)` fails. -/
theorem not_hasRepPlus_of_countable_partition (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    {A : ℕ → Set ℝ} (hA_meas : ∀ n, MeasurableSet (A n))
    (hA_disj : Pairwise (Function.onFun Disjoint A))
    (hA_sub : ∀ n, A n ⊆ {x | condX π x (diracSet π) = 0})
    (hA_sum : (∑' n, π.fst (A n)) = π.fst {x | condX π x (diracSet π) = 0})
    (hA_lt : ∀ n, ∀ᵐ y ∂π.snd,
      y ∈ (diracSet π)ᶜ → condY π y (nonAtomicZeroDiracSet π) = 1 → condY π y (A n) < 1)
    (hC_pos : 0 < π.fst (nonAtomicZeroDiracSet π)) :
    ¬ HasRepPlus π := by
  intro hR
  set Z : Set ℝ := {x | condX π x (diracSet π) = 0}
  have hU_meas : MeasurableSet (⋃ n, A n) := MeasurableSet.iUnion hA_meas
  have hU_sub : (⋃ n, A n) ⊆ Z := iUnion_subset hA_sub
  have hU_eq : π.fst (⋃ n, A n) = π.fst Z := by
    rw [measure_iUnion hA_disj hA_meas, hA_sum]
  have hdiff0 : π.fst (Z \ ⋃ n, A n) = 0 := by
    rw [measure_sdiff hU_sub hU_meas.nullMeasurableSet (measure_ne_top _ _), hU_eq, tsub_self]
  have hC_sub_Z : nonAtomicZeroDiracSet π ⊆ Z := fun x hx ↦
    ((mem_nonAtomicZeroDiracSet_iff π).mp hx).2
  have hC_cover : nonAtomicZeroDiracSet π ⊆
      (⋃ n, A n ∩ nonAtomicZeroDiracSet π) ∪ (Z \ ⋃ n, A n) := by
    intro x hx
    by_cases hxU : x ∈ ⋃ n, A n
    · left
      obtain ⟨n, hn⟩ := mem_iUnion.mp hxU
      exact mem_iUnion.mpr ⟨n, hn, hx⟩
    · exact Or.inr ⟨hC_sub_Z hx, hxU⟩
  have hex_n : ∃ n, 0 < π.fst (A n ∩ nonAtomicZeroDiracSet π) := by
    by_contra hall
    push Not at hall
    have h0 : π.fst (nonAtomicZeroDiracSet π) = 0 :=
      measure_mono_null hC_cover (measure_union_null
        (measure_iUnion_null fun n ↦ le_antisymm (hall n) zero_le) hdiff0)
    exact hC_pos.ne' h0
  obtain ⟨n, hn_pos⟩ := hex_n
  have hAnC_meas : MeasurableSet (A n ∩ nonAtomicZeroDiracSet π) :=
    (hA_meas n).inter (measurableSet_nonAtomicZeroDiracSet π)
  have hAnC_sub : A n ∩ nonAtomicZeroDiracSet π ⊆ Z :=
    inter_subset_left.trans (hA_sub n)
  have hcn := snd_condY_eq_one_pos_of_hasRepPlus π hR hAnC_meas hAnC_sub hn_pos
  have hae_lt : ∀ᵐ y ∂π.snd,
      y ∈ (diracSet π)ᶜ → condY π y (A n ∩ nonAtomicZeroDiracSet π) < 1 := by
    filter_upwards [hA_lt n] with y hy hyDc
    by_cases hC1 : condY π y (nonAtomicZeroDiracSet π) = 1
    · exact (measure_mono inter_subset_left).trans_lt (hy hyDc hC1)
    · have hClt : condY π y (nonAtomicZeroDiracSet π) < 1 :=
        lt_of_le_of_ne prob_le_one hC1
      exact (measure_mono inter_subset_right).trans_lt hClt
  have hnull : π.snd {y ∈ (diracSet π)ᶜ | condY π y (A n ∩ nonAtomicZeroDiracSet π) = 1} = 0 := by
    have hsub : {y ∈ (diracSet π)ᶜ | condY π y (A n ∩ nonAtomicZeroDiracSet π) = 1} ⊆
        {y | ¬ (y ∈ (diracSet π)ᶜ → condY π y (A n ∩ nonAtomicZeroDiracSet π) < 1)} := by
      intro y hy hcond
      exact (hcond hy.1).ne hy.2
    exact measure_mono_null hsub (ae_iff.mp hae_lt)
  exact hcn.ne' hnull

/-- Proposition `\label{dec}` (equivalence): under the same countable-partition hypothesis,
`(D) ↔ (R_+)`. -/
theorem hasDiracCond_iff_hasRepPlus_of_countable_partition
    (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    {A : ℕ → Set ℝ} (hA_meas : ∀ n, MeasurableSet (A n))
    (hA_disj : Pairwise (Function.onFun Disjoint A))
    (hA_sub : ∀ n, A n ⊆ {x | condX π x (diracSet π) = 0})
    (hA_sum : (∑' n, π.fst (A n)) = π.fst {x | condX π x (diracSet π) = 0})
    (hA_lt : ∀ n, ∀ᵐ y ∂π.snd,
      y ∈ (diracSet π)ᶜ → condY π y (nonAtomicZeroDiracSet π) = 1 → condY π y (A n) < 1) :
    HasDiracCond π ↔ HasRepPlus π := by
  constructor
  · exact hasRepPlus_of_hasDiracCond π
  · intro hR
    have hC0 : π.fst (nonAtomicZeroDiracSet π) = 0 := by
      by_contra hne
      exact not_hasRepPlus_of_countable_partition π hA_meas hA_disj hA_sub hA_sum hA_lt
        (pos_iff_ne_zero.mpr hne) hR
    exact (hasDiracCond_iff_hasRepPlus_of_fst_nonAtomicZeroDiracSet_eq_zero π hC0).mpr hR

/-! ### Reduction of `(R_+)` to Borel Indicators (Proposition `\label{inidcatrice}`) -/

private lemma simpleFunc_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (s : SimpleFunc ℝ ℝ) :
    Integrable s μ := by
  refine Integrable.of_bound s.measurable.aestronglyMeasurable (∑ c ∈ s.range, ‖c‖) ?_
  refine ae_of_all _ fun x ↦ ?_
  exact Finset.single_le_sum (fun c _ ↦ norm_nonneg c) (SimpleFunc.mem_range_self s x)

private lemma exists_condExpOp_of_nonneg_simpleFunc (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    (hind : ∀ A : Set ℝ, MeasurableSet A →
      ∃ g : 𝒴 → ℝ, Measurable g ∧ (∀ y, 0 ≤ g y) ∧ Integrable g π.snd ∧
        ∀ᵐ x ∂π.fst, A.indicator (1 : ℝ → ℝ) x = ∫ y, g y ∂condX π x)
    (s : SimpleFunc ℝ ℝ) (hs0 : ∀ x, 0 ≤ s x) :
    ∃ G : Lp ℝ 1 π.snd, 0 ≤ G ∧ condExpOp π G = (simpleFunc_integrable π.fst s).toL1 s := by
  classical
  have hrep_ind : ∀ (A : Set ℝ) (hA : MeasurableSet A),
      ∃ G : Lp ℝ 1 π.snd, 0 ≤ G ∧
        condExpOp π G = indicatorConstLp 1 hA (measure_ne_top π.fst A) (1 : ℝ) := by
    intro A hA
    obtain ⟨g, _, hg0, hg_int, hrep⟩ := hind A hA
    refine ⟨hg_int.toL1 g, ?_, ?_⟩
    · rw [← Lp.coeFn_le]
      filter_upwards [Integrable.coeFn_toL1 hg_int, Lp.coeFn_zero ℝ 1 π.snd] with y hy h0
      rw [h0, hy]; exact hg0 y
    · apply Lp.ext
      filter_upwards [condExpOp_ae_apply π (hg_int.toL1 g),
        ae_condX_ae_of_ae_snd π (Integrable.coeFn_toL1 hg_int),
        hrep, indicatorConstLp_coeFn (p := 1) (μ := π.fst) (hs := hA)
          (hμs := measure_ne_top π.fst A) (c := (1 : ℝ))] with x hT hgx hf hindx
      rw [hT, integral_congr_ae hgx, ← hf, hindx]
      rfl
  set G_of : ℝ → Lp ℝ 1 π.snd := fun c ↦
    (hrep_ind (s ⁻¹' {c}) (s.measurableSet_fiber c)).choose
  have hG_spec : ∀ c, 0 ≤ G_of c ∧
      condExpOp π (G_of c) =
        indicatorConstLp 1 (s.measurableSet_fiber c) (measure_ne_top π.fst _) (1 : ℝ) :=
    fun c ↦ (hrep_ind (s ⁻¹' {c}) (s.measurableSet_fiber c)).choose_spec
  refine ⟨∑ c ∈ s.range, c • G_of c, ?_, ?_⟩
  · refine Finset.sum_nonneg fun c hc ↦ ?_
    obtain ⟨x, hx⟩ := SimpleFunc.mem_range.mp hc
    rw [← Lp.coeFn_le]
    filter_upwards [Lp.coeFn_zero ℝ 1 π.snd, Lp.coeFn_smul c (G_of c),
      (Lp.coeFn_le 0 (G_of c)).mpr (hG_spec c).1] with y h0 hsm hG
    rw [h0, Pi.zero_apply] at hG ⊢
    rw [hsm, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg (hx ▸ hs0 x) hG
  · rw [map_sum]
    apply Lp.ext
    have hsum_coe : ((∑ c ∈ s.range, condExpOp π (c • G_of c) : Lp ℝ 1 π.fst) : ℝ → ℝ) =ᵐ[π.fst]
        fun x ↦ ∑ c ∈ s.range, c * (s ⁻¹' {c}).indicator (1 : ℝ → ℝ) x := by
      have h1 : ∀ t : Finset ℝ,
          ((∑ c ∈ t, condExpOp π (c • G_of c) : Lp ℝ 1 π.fst) : ℝ → ℝ) =ᵐ[π.fst]
            fun x ↦ ∑ c ∈ t, (condExpOp π (c • G_of c) : ℝ → ℝ) x := by
        intro t
        induction t using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          filter_upwards [Lp.coeFn_zero ℝ 1 π.fst] with x hx
          exact hx
        | insert a t ha ih =>
          rw [Finset.sum_insert ha]
          filter_upwards [Lp.coeFn_add (condExpOp π (a • G_of a))
            (∑ c ∈ t, condExpOp π (c • G_of c)), ih] with x hadd hih
          rw [hadd, Pi.add_apply, hih, Finset.sum_insert ha]
      have h2 : ∀ c ∈ s.range,
          ((condExpOp π (c • G_of c) : Lp ℝ 1 π.fst) : ℝ → ℝ) =ᵐ[π.fst]
            fun x ↦ c * (s ⁻¹' {c}).indicator (1 : ℝ → ℝ) x := by
        intro c _
        rw [map_smul, (hG_spec c).2]
        filter_upwards [Lp.coeFn_smul c (indicatorConstLp 1 (s.measurableSet_fiber c)
            (measure_ne_top π.fst _) (1 : ℝ)),
          indicatorConstLp_coeFn (p := 1) (μ := π.fst) (hs := s.measurableSet_fiber c)
            (hμs := measure_ne_top π.fst _) (c := (1 : ℝ))] with x hsm hindx
        rw [hsm, Pi.smul_apply, smul_eq_mul, hindx]
        rfl
      have hall : ∀ᵐ x ∂π.fst, ∀ c ∈ s.range,
          (condExpOp π (c • G_of c) : ℝ → ℝ) x = c * (s ⁻¹' {c}).indicator (1 : ℝ → ℝ) x :=
        ae_ball_iff (Finset.countable_toSet s.range) |>.mpr h2
      filter_upwards [h1 s.range, hall] with x hx1 hx2
      rw [hx1]
      exact Finset.sum_congr rfl fun c hc ↦ hx2 c hc
    filter_upwards [hsum_coe, Integrable.coeFn_toL1 (simpleFunc_integrable π.fst s)] with x hx1 hx2
    rw [hx1, hx2, Finset.sum_eq_single (s x)]
    · simp
    · intro c _ hne
      have hnot : x ∉ s ⁻¹' {c} := fun h ↦ hne h.symm
      simp [hnot]
    · intro hnot
      exact absurd (SimpleFunc.mem_range_self s x) hnot

omit [StandardBorelSpace 𝒴] [Nonempty 𝒴] in
private lemma nonneg_of_tendsto_Lp {ρ : Measure 𝒴} {G : ℕ → Lp ℝ 1 ρ} {g : Lp ℝ 1 ρ}
    (hG0 : ∀ n, 0 ≤ G n) (hlim : Tendsto G atTop (𝓝 g)) : 0 ≤ g := by
  rw [← Lp.coeFn_le]
  have hneg_le : ∀ n, ∫ y, max (-(g y)) 0 ∂ρ ≤ ‖g - G n‖ := by
    intro n
    have hint_neg : Integrable (fun y ↦ max (-(g y)) 0) ρ :=
      ((L1.integrable_coeFn g).neg).sup (integrable_zero _ _ _)
    have hint_diff : Integrable (fun y ↦ ‖(g - G n : Lp ℝ 1 ρ) y‖) ρ :=
      (L1.integrable_coeFn (g - G n)).norm
    rw [L1.norm_eq_integral_norm]
    refine integral_mono_ae hint_neg hint_diff ?_
    filter_upwards [Lp.coeFn_sub g (G n), (Lp.coeFn_le 0 (G n)).mpr (hG0 n),
      Lp.coeFn_zero ℝ 1 ρ] with y hsub hGn h0
    rw [h0, Pi.zero_apply] at hGn
    rw [hsub, Pi.sub_apply, Real.norm_eq_abs]
    refine max_le ?_ (abs_nonneg _)
    have : -(g y) ≤ G n y - g y := by linarith
    exact this.trans (by rw [← abs_neg, neg_sub]; exact le_abs_self _)
  have hnorm_lim : Tendsto (fun n ↦ ‖g - G n‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ g - G n) atTop (𝓝 (g - g)) := tendsto_const_nhds.sub hlim
    rw [sub_self] at h1
    simpa using h1.norm
  have hint_le0 : ∫ y, max (-(g y)) 0 ∂ρ ≤ 0 :=
    ge_of_tendsto' hnorm_lim hneg_le
  have hint_nn : 0 ≤ ∫ y, max (-(g y)) 0 ∂ρ := integral_nonneg fun y ↦ le_max_right _ _
  have hint_eq0 : ∫ y, max (-(g y)) 0 ∂ρ = 0 := le_antisymm hint_le0 hint_nn
  have hae0 : (fun y ↦ max (-(g y)) 0) =ᵐ[ρ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun y ↦ le_max_right _ _)
      (((L1.integrable_coeFn g).neg).sup (integrable_zero _ _ _))).mp hint_eq0
  filter_upwards [hae0, Lp.coeFn_zero ℝ 1 ρ] with y hy h0
  rw [h0, Pi.zero_apply]
  have hle : -(g y) ≤ 0 := le_trans (le_max_left _ _) (le_of_eq hy)
  linarith

/-- Proposition `\label{inidcatrice}`: to prove `(R_+)`, it suffices to represent every Borel
indicator `1_A` by a measurable non-negative `g ∈ L¹(ν)`. -/
theorem hasRepPlus_of_forall_indicator (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    (hind : ∀ A : Set ℝ, MeasurableSet A →
      ∃ g : 𝒴 → ℝ, Measurable g ∧ (∀ y, 0 ≤ g y) ∧ Integrable g π.snd ∧
        ∀ᵐ x ∂π.fst, A.indicator (1 : ℝ → ℝ) x = ∫ y, g y ∂condX π x) :
    HasRepPlus π := by
  classical
  rw [hasRepPlus_iff_condExpOp]
  intro F_lim hF_nn
  set f : ℝ → ℝ := fun x ↦ max ((L1.integrable_coeFn F_lim).aestronglyMeasurable.mk F_lim x) 0
  have hf_meas : Measurable f :=
    ((L1.integrable_coeFn F_lim).aestronglyMeasurable.stronglyMeasurable_mk.measurable).max
      measurable_const
  have hf0 : ∀ x, 0 ≤ f x := fun x ↦ le_max_right _ _
  have hFf : (F_lim : ℝ → ℝ) =ᵐ[π.fst] f := by
    filter_upwards [(L1.integrable_coeFn F_lim).aestronglyMeasurable.ae_eq_mk,
      (Lp.coeFn_le 0 F_lim).mpr hF_nn, Lp.coeFn_zero ℝ 1 π.fst] with x hx h0 hz
    rw [hz, Pi.zero_apply] at h0
    simp only [f, ← hx]
    exact (max_eq_left h0).symm
  have hf_int : Integrable f π.fst := (L1.integrable_coeFn F_lim).congr hFf
  set e : ℕ → SimpleFunc ℝ ℝ≥0∞ := SimpleFunc.eapprox (fun x ↦ ENNReal.ofReal (f x))
  set s : ℕ → SimpleFunc ℝ ℝ := fun n ↦ (e n).map ENNReal.toReal
  have he_le : ∀ n x, e n x ≤ ENNReal.ofReal (f x) := fun n x ↦
    (le_iSup (fun m ↦ e m x) n).trans_eq
      (SimpleFunc.iSup_eapprox_apply (ENNReal.measurable_ofReal.comp hf_meas) x)
  have he_ne_top : ∀ n x, e n x ≠ ⊤ := fun n x ↦
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (he_le n x)
  have hs_nn : ∀ n x, 0 ≤ s n x := fun n x ↦ ENNReal.toReal_nonneg
  have hs_le_f : ∀ n x, s n x ≤ f x := fun n x ↦ by
    change (e n x).toReal ≤ f x
    calc (e n x).toReal ≤ (ENNReal.ofReal (f x)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top (he_le n x)
      _ = f x := ENNReal.toReal_ofReal (hf0 x)
  have hs_mono : ∀ n x, s n x ≤ s (n + 1) x := fun n x ↦
    ENNReal.toReal_mono (he_ne_top (n + 1) x) (SimpleFunc.monotone_eapprox _ (Nat.le_succ n) x)
  have hs_tendsto : ∀ x, Tendsto (fun n ↦ s n x) atTop (𝓝 (f x)) := fun x ↦ by
    have hsup : ⨆ n, e n x = ENNReal.ofReal (f x) :=
      SimpleFunc.iSup_eapprox_apply (ENNReal.measurable_ofReal.comp hf_meas) x
    have hlim_enn : Tendsto (fun n ↦ e n x) atTop (𝓝 (ENNReal.ofReal (f x))) :=
      hsup ▸ tendsto_atTop_iSup fun m n hmn ↦ SimpleFunc.monotone_eapprox _ hmn x
    have hlim_real : Tendsto (fun n ↦ (e n x).toReal) atTop (𝓝 (ENNReal.ofReal (f x)).toReal) :=
      (ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top).tendsto.comp hlim_enn
    rwa [ENNReal.toReal_ofReal (hf0 x)] at hlim_real
  set F : ℕ → Lp ℝ 1 π.fst := fun n ↦ (simpleFunc_integrable π.fst (s n)).toL1 (s n)
  have hF_tendsto : Tendsto F atTop (𝓝 F_lim) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm : ∀ n, ‖F n - F_lim‖ = ∫ x, ‖s n x - f x‖ ∂π.fst := fun n ↦ by
      rw [L1.norm_eq_integral_norm]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (F n) F_lim,
        Integrable.coeFn_toL1 (simpleFunc_integrable π.fst (s n)), hFf] with x hsub hsn hf'
      rw [hsub, Pi.sub_apply, hsn, hf']
    simp_rw [hnorm]
    have hdom : Tendsto (fun n ↦ ∫ x, ‖s n x - f x‖ ∂π.fst) atTop (𝓝 (∫ _x, (0 : ℝ) ∂π.fst)) := by
      refine tendsto_integral_of_dominated_convergence (fun x ↦ f x) ?_ hf_int ?_ ?_
      · intro n
        exact (((s n).measurable.sub hf_meas).norm).aestronglyMeasurable
      · intro n
        refine ae_of_all _ fun x ↦ ?_
        rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs,
          abs_of_nonpos (sub_nonpos.mpr (hs_le_f n x))]
        linarith [hs_nn n x]
      · refine ae_of_all _ fun x ↦ ?_
        have h1 : Tendsto (fun n ↦ s n x - f x) atTop (𝓝 (f x - f x)) :=
          (hs_tendsto x).sub tendsto_const_nhds
        rw [sub_self] at h1
        simpa using h1.norm
    simpa using hdom
  have hstep : ∀ n, ∃ Δ : Lp ℝ 1 π.snd, 0 ≤ Δ ∧ condExpOp π Δ = F (n + 1) - F n := by
    intro n
    set d : SimpleFunc ℝ ℝ := s (n + 1) - s n
    have hd0 : ∀ x, 0 ≤ d x := fun x ↦ sub_nonneg.mpr (hs_mono n x)
    obtain ⟨Δ, hΔ0, hΔ_eq⟩ := exists_condExpOp_of_nonneg_simpleFunc π hind d hd0
    refine ⟨Δ, hΔ0, ?_⟩
    rw [hΔ_eq]
    apply Lp.ext
    filter_upwards [Integrable.coeFn_toL1 (simpleFunc_integrable π.fst d),
      Lp.coeFn_sub (F (n + 1)) (F n),
      Integrable.coeFn_toL1 (simpleFunc_integrable π.fst (s (n + 1))),
      Integrable.coeFn_toL1 (simpleFunc_integrable π.fst (s n))] with x hd hsub h1 h0
    rw [hd, hsub, Pi.sub_apply, h1, h0]
    rfl
  obtain ⟨G₀, hG₀_nn, hG₀_eq⟩ := exists_condExpOp_of_nonneg_simpleFunc π hind (s 0) (hs_nn 0)
  set Δ : ℕ → Lp ℝ 1 π.snd := fun n ↦ (hstep n).choose
  have hΔ_nn : ∀ n, 0 ≤ Δ n := fun n ↦ (hstep n).choose_spec.1
  have hΔ_eq : ∀ n, condExpOp π (Δ n) = F (n + 1) - F n := fun n ↦ (hstep n).choose_spec.2
  let G : ℕ → Lp ℝ 1 π.snd := fun n ↦ Nat.rec G₀ (fun k acc ↦ acc + Δ k) n
  have hG_nn : ∀ n, 0 ≤ G n := by
    intro n; induction n with
    | zero => exact hG₀_nn
    | succ k ih => exact add_nonneg ih (hΔ_nn k)
  have hG_mono : Monotone G := by
    refine monotone_nat_of_le_succ fun k ↦ ?_
    change G k ≤ G k + Δ k
    exact le_add_of_nonneg_right (hΔ_nn k)
  have hG_rep : ∀ n, condExpOp π (G n) = F n := by
    intro n; induction n with
    | zero => exact hG₀_eq
    | succ k ih =>
      change condExpOp π (G k + Δ k) = F (k + 1)
      rw [map_add, ih, hΔ_eq k, add_sub_cancel]
  have hG_cauchy : CauchySeq G := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hF_tendsto.cauchySeq) ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdist_eq : dist (G m) (G n) = dist (F m) (F n) := by
      rcases le_total n m with hnm | hmn
      · rw [dist_eq_norm, dist_eq_norm, ← hG_rep m, ← hG_rep n, ← map_sub]
        exact (norm_condExpOp_eq_of_nonneg π (sub_nonneg.mpr (hG_mono hnm))).symm
      · rw [dist_comm, dist_comm (F m), dist_eq_norm, dist_eq_norm,
          ← hG_rep n, ← hG_rep m, ← map_sub]
        exact (norm_condExpOp_eq_of_nonneg π (sub_nonneg.mpr (hG_mono hmn))).symm
    rw [hdist_eq]
    exact hN m hm n hn
  obtain ⟨g_lp, hg_lim⟩ := cauchySeq_tendsto_of_complete hG_cauchy
  refine ⟨g_lp, nonneg_of_tendsto_Lp hG_nn hg_lim, ?_⟩
  have hT_lim : Tendsto (fun n ↦ condExpOp π (G n)) atTop (𝓝 (condExpOp π g_lp)) :=
    (condExpOp π).continuous.tendsto g_lp |>.comp hg_lim
  simp_rw [hG_rep] at hT_lim
  exact tendsto_nhds_unique hT_lim hF_tendsto

end Papers.arxiv_2508_02416
