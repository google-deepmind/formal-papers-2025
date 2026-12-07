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
public import Papers.arxiv_2508_02416.Preliminary
public import Papers.arxiv_2508_02416.Mixing
public import Papers.arxiv_2508_02416.MainTheorem
public import Papers.arxiv_2508_02416.FunctionalAnalysis
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Surjectivity Examples, Sharpness Remarks, and Ball-Image Separation

Constructs the Bernoulli mixture example demonstrating `(R)` without `(R_+)` and showing that the
`ξ > 1/2` criterion is not necessary for `(R)`, the shrinking-interval conditional law proving
Corollary `\label{cor2}` (both the Lebesgue-density and discrete-second-marginal parts), and the
separation between open-ball and closed-ball images of the conditional expectation operator `T`.

## Main declarations

* `Papers.arxiv_2508_02416.bernoulliMixKernel`,
  `Papers.arxiv_2508_02416.bernoulliMixLaw`: the symmetric mixture kernel
  `x ↦ p δ_x + (1 - p) μ` and joint law `μ ⊗ₘ bernoulliMixKernel μ p`.
* `Papers.arxiv_2508_02416.bernoulliMixLaw_hasRep`,
  `Papers.arxiv_2508_02416.bernoulliMixLaw_not_hasRepPlus_of_not_dirac`,
  `Papers.arxiv_2508_02416.bernoulliMixLaw_example_abs_cont`: Example `\label{remark24}`.
* `Papers.arxiv_2508_02416.bernoulliMixLaw_essSup_eq`,
  `Papers.arxiv_2508_02416.bernoulliMixLaw_condYEssSupInf_lt_half`: Remark showing `ξ > 1/2`
  in Proposition `\label{kkk}` is not necessary for `(R)`.
* `Papers.arxiv_2508_02416.cor2Interval`, `Papers.arxiv_2508_02416.cor2KernelY`,
  `Papers.arxiv_2508_02416.cor2Law`, `Papers.arxiv_2508_02416.cor2Law_essSup_eq_one`,
  `Papers.arxiv_2508_02416.cor2_part_i`, `Papers.arxiv_2508_02416.cor2_part_ii`:
  Corollary `\label{cor2}` parts (i) and (ii).
* `Papers.arxiv_2508_02416.cor2_printed_weights_sum_eq_two`: errata lemma recording that
  `∑' m : ℕ, (2 : ℝ≥0∞)⁻¹ ^ m = 2` (normalization factor of `2` in the printed proof of
  Corollary `\label{cor2}` (ii)).
* `Papers.arxiv_2508_02416.exists_measure_openBall_eq_not_closedBall_eq`: Remark separating
  assertion (i) from (ii)/(iii) in Proposition `\label{corball}` and separating `T(B°) = B°` from
  `T(B̄) = B̄`.

## Source correspondence

Corresponds to Section 3 (Remark after Proposition `\label{corball}`, Example `\label{remark24}`,
Remark after Proposition `\label{kkk}`, and Corollary `\label{cor2}`) of `arXiv:2508.02416v2`.

## Formalization Notes

In the proof of Corollary `\label{cor2}` (ii) in `arXiv:2508.02416v2`, the discrete probability
measure is printed as `ν = ∑_{m ∈ ℕ} 2^{-m} δ_{q_m}`, whose weights sum to `2` when `0 ∈ ℕ`
(`cor2_printed_weights_sum_eq_two`); `cor2_part_ii` uses the normalized weights `2^{-(m + 1)}`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace Papers.arxiv_2508_02416

section BernoulliMixtureExample

/-- The Bernoulli mixture Markov kernel `x ↦ p δ_x + (1 - p) μ` from Example `\label{remark24}`. -/
noncomputable def bernoulliMixKernel (μ : Measure ℝ) (p : ℝ) : Kernel ℝ ℝ :=
  Kernel.mk (fun x ↦ ENNReal.ofReal p • Measure.dirac x + ENNReal.ofReal (1 - p) • μ) <| by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
    exact ((measurable_const.indicator hs).const_mul _).add measurable_const

@[simp]
lemma bernoulliMixKernel_apply (μ : Measure ℝ) (p : ℝ) (x : ℝ) :
    bernoulliMixKernel μ p x =
      ENNReal.ofReal p • Measure.dirac x + ENNReal.ofReal (1 - p) • μ := by
  rw [bernoulliMixKernel]; rfl

/-- For a probability measure `μ` and `p ∈ [0, 1]`, `bernoulliMixKernel μ p` is a Markov kernel. -/
theorem isMarkovKernel_bernoulliMixKernel (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsMarkovKernel (bernoulliMixKernel μ p) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  simp only [bernoulliMixKernel_apply, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]

/-- The symmetric joint law `π = μ ⊗ₘ bernoulliMixKernel μ p` of `(X, I X + (1 - I) X')`. -/
noncomputable def bernoulliMixLaw (μ : Measure ℝ) (p : ℝ) : Measure (ℝ × ℝ) :=
  μ ⊗ₘ bernoulliMixKernel μ p

lemma bernoulliMixLaw_def (μ : Measure ℝ) (p : ℝ) :
    bernoulliMixLaw μ p = μ ⊗ₘ bernoulliMixKernel μ p := by
  rw [bernoulliMixLaw]

/-- `bernoulliMixLaw μ p` is a probability measure whenever `μ` is and `p ∈ [0, 1]`. -/
theorem isProbabilityMeasure_bernoulliMixLaw (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernoulliMixLaw μ p) := by
  have : IsMarkovKernel (bernoulliMixKernel μ p) := isMarkovKernel_bernoulliMixKernel μ hp0 hp1
  rw [bernoulliMixLaw_def]; infer_instance

/-- First marginal of `bernoulliMixLaw μ p` equals `μ`. -/
theorem bernoulliMixLaw_fst (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliMixLaw μ p).fst = μ := by
  have : IsMarkovKernel (bernoulliMixKernel μ p) := isMarkovKernel_bernoulliMixKernel μ hp0 hp1
  rw [bernoulliMixLaw_def, Measure.fst_compProd]

private lemma bernoulliMixLaw_apply_prod (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {s t : Set ℝ} (hs : MeasurableSet s)
    (ht : MeasurableSet t) :
    bernoulliMixLaw μ p (s ×ˢ t) =
      ENNReal.ofReal p * μ (s ∩ t) + ENNReal.ofReal (1 - p) * μ s * μ t := by
  have : IsMarkovKernel (bernoulliMixKernel μ p) := isMarkovKernel_bernoulliMixKernel μ hp0 hp1
  rw [bernoulliMixLaw_def, Measure.compProd_apply_prod hs ht]
  simp only [bernoulliMixKernel_apply, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ ht]
  rw [lintegral_add_right _ measurable_const,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_indicator_one ht, Measure.restrict_apply ht, inter_comm t s, setLIntegral_const]
  ring

private lemma bernoulliMixLaw_map_swap (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliMixLaw μ p).map Prod.swap = bernoulliMixLaw μ p := by
  have : IsProbabilityMeasure (bernoulliMixLaw μ p) :=
    isProbabilityMeasure_bernoulliMixLaw μ hp0 hp1
  have : IsProbabilityMeasure ((bernoulliMixLaw μ p).map Prod.swap) :=
    ⟨by rw [Measure.map_apply measurable_swap MeasurableSet.univ]; simp⟩
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  rw [Measure.map_apply measurable_swap (hs.prod ht),
    show Prod.swap ⁻¹' (s ×ˢ t) = t ×ˢ s by ext ⟨a, b⟩; simp,
    bernoulliMixLaw_apply_prod μ hp0 hp1 ht hs,
    bernoulliMixLaw_apply_prod μ hp0 hp1 hs ht, inter_comm t s]
  ring

/-- Second marginal of `bernoulliMixLaw μ p` equals `μ`. -/
theorem bernoulliMixLaw_snd (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliMixLaw μ p).snd = μ := by
  have h1 : ((bernoulliMixLaw μ p).map Prod.swap).fst = (bernoulliMixLaw μ p).snd := by
    rw [Measure.fst, Measure.snd, Measure.map_map measurable_fst measurable_swap]; rfl
  rw [← h1, bernoulliMixLaw_map_swap μ hp0 hp1, bernoulliMixLaw_fst μ hp0 hp1]

/-- `μ`-a.e. identification of `condX (bernoulliMixLaw μ p)`. -/
theorem bernoulliMixLaw_condX_ae (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    have : IsProbabilityMeasure (bernoulliMixLaw μ p) :=
      isProbabilityMeasure_bernoulliMixLaw μ hp0 hp1
    ∀ᵐ x ∂μ, condX (bernoulliMixLaw μ p) x = bernoulliMixKernel μ p x := by
  dsimp only
  have : IsMarkovKernel (bernoulliMixKernel μ p) := isMarkovKernel_bernoulliMixKernel μ hp0 hp1
  have : IsProbabilityMeasure (bernoulliMixLaw μ p) :=
    isProbabilityMeasure_bernoulliMixLaw μ hp0 hp1
  have h := condX_ae_eq_of_compProd (bernoulliMixLaw μ p) (κ := bernoulliMixKernel μ p)
    (by rw [bernoulliMixLaw_fst μ hp0 hp1, bernoulliMixLaw_def])
  rwa [bernoulliMixLaw_fst μ hp0 hp1] at h

/-- `μ`-a.e. identification of `condY (bernoulliMixLaw μ p)`. -/
theorem bernoulliMixLaw_condY_ae (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    have : IsProbabilityMeasure (bernoulliMixLaw μ p) :=
      isProbabilityMeasure_bernoulliMixLaw μ hp0 hp1
    ∀ᵐ y ∂μ, condY (bernoulliMixLaw μ p) y = bernoulliMixKernel μ p y := by
  dsimp only
  have : IsMarkovKernel (bernoulliMixKernel μ p) := isMarkovKernel_bernoulliMixKernel μ hp0 hp1
  have : IsProbabilityMeasure (bernoulliMixLaw μ p) :=
    isProbabilityMeasure_bernoulliMixLaw μ hp0 hp1
  have h := condY_ae_eq_of_compProd (bernoulliMixLaw μ p) (κ := bernoulliMixKernel μ p)
    (by rw [bernoulliMixLaw_snd μ hp0 hp1, bernoulliMixLaw_map_swap μ hp0 hp1, bernoulliMixLaw_def])
  rwa [bernoulliMixLaw_snd μ hp0 hp1] at h

/-- Example `\label{remark24}` (part 1): for every `μ` and `p ∈ (0, 1)`, `bernoulliMixLaw μ p`
satisfies `(R)` via `g(y) = (f(y) - ∫ f dμ) / p + ∫ f dμ`. -/
theorem bernoulliMixLaw_hasRep (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    have : IsProbabilityMeasure (bernoulliMixLaw μ p) :=
      isProbabilityMeasure_bernoulliMixLaw μ hp0.le hp1.le
    HasRep (bernoulliMixLaw μ p) := by
  dsimp only
  have : IsProbabilityMeasure (bernoulliMixLaw μ p) :=
    isProbabilityMeasure_bernoulliMixLaw μ hp0.le hp1.le
  rw [hasRep_def]
  intro f hf_int
  rw [bernoulliMixLaw_fst μ hp0.le hp1.le] at hf_int
  set f' : ℝ → ℝ := hf_int.aestronglyMeasurable.mk f
  have hf'_meas : Measurable f' := hf_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hff' : f =ᵐ[μ] f' := hf_int.aestronglyMeasurable.ae_eq_mk
  have hf'_int : Integrable f' μ := hf_int.congr hff'
  set m : ℝ := ∫ z, f' z ∂μ
  set g : ℝ → ℝ := fun y ↦ (f' y - m) / p + m
  have hg_meas : Measurable g := ((hf'_meas.sub measurable_const).div_const p).add measurable_const
  have hg_int_μ : Integrable g μ :=
    ((hf'_int.sub (integrable_const m)).div_const p).add (integrable_const m)
  have hg_int : Integrable g (bernoulliMixLaw μ p).snd := by
    rwa [bernoulliMixLaw_snd μ hp0.le hp1.le]
  have hint_g : ∫ y, g y ∂μ = m := by
    have h1 : ∫ y, (f' y - m) / p ∂μ = 0 := by
      rw [integral_div, integral_sub hf'_int (integrable_const m), integral_const]; simp [m]
    have hsub_int : Integrable (fun y ↦ (f' y - m) / p) μ :=
      (hf'_int.sub (integrable_const m)).div_const p
    dsimp only [g]
    rw [integral_add hsub_int (integrable_const m), h1, zero_add, integral_const]
    simp
  refine ⟨g, hg_meas, hg_int, ?_⟩
  rw [bernoulliMixLaw_fst μ hp0.le hp1.le]
  filter_upwards [bernoulliMixLaw_condX_ae μ hp0.le hp1.le, hff'] with x hx hfx
  rw [hx, bernoulliMixKernel_apply]
  have hdir_int : Integrable g (ENNReal.ofReal p • Measure.dirac x) :=
    (integrable_dirac (a := x) (f := g) (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hμ_int : Integrable g (ENNReal.ofReal (1 - p) • μ) :=
    hg_int_μ.smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure hdir_int hμ_int, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1.le),
    integral_dirac' g x hg_meas.stronglyMeasurable, hint_g, smul_eq_mul, smul_eq_mul]
  simp only [g, hfx]
  field_simp [hp0.ne']
  ring

private lemma eq_dirac_of_singleton_one {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {a : ℝ}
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

/-- Example `\label{remark24}` (part 2): if `μ` is not a Dirac mass and `p ∈ (0, 1)`, then
`ν(D) = 0`, `μ ≪ π_{Y=y}` `ν`-a.e., and `(R_+)` fails for `bernoulliMixLaw μ p`. -/
theorem bernoulliMixLaw_not_hasRepPlus_of_not_dirac (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hμ : ∀ x : ℝ, μ ≠ Measure.dirac x) :
    have : IsProbabilityMeasure (bernoulliMixLaw μ p) :=
      isProbabilityMeasure_bernoulliMixLaw μ hp0.le hp1.le
    (bernoulliMixLaw μ p).snd (diracSet (bernoulliMixLaw μ p)) = 0 ∧
      (∀ᵐ y ∂(bernoulliMixLaw μ p).snd, μ ≪ condY (bernoulliMixLaw μ p) y) ∧
      ¬ HasRepPlus (bernoulliMixLaw μ p) := by
  dsimp only
  have : IsProbabilityMeasure (bernoulliMixLaw μ p) :=
    isProbabilityMeasure_bernoulliMixLaw μ hp0.le hp1.le
  set π := bernoulliMixLaw μ p
  have hfst : π.fst = μ := bernoulliMixLaw_fst μ hp0.le hp1.le
  have hsnd : π.snd = μ := bernoulliMixLaw_snd μ hp0.le hp1.le
  have h1p_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 - p) := ENNReal.ofReal_pos.mpr (sub_pos.mpr hp1)
  have hae_ac : ∀ᵐ y ∂π.snd, μ ≪ condY π y := by
    rw [hsnd]
    filter_upwards [bernoulliMixLaw_condY_ae μ hp0.le hp1.le] with y hy
    refine Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦ ?_
    rw [hy, bernoulliMixKernel_apply, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      add_eq_zero] at hs0
    exact (mul_eq_zero.mp hs0.2).resolve_left h1p_pos.ne'
  have hD0 : π.snd (diracSet π) = 0 := by
    have hae_notD : ∀ᵐ y ∂π.snd, y ∉ diracSet π := by
      filter_upwards [hae_ac] with y hy_ac hyD
      obtain ⟨z, hz⟩ := (mem_diracSet_iff π).mp hyD
      have hzc0 : condY π y {z}ᶜ = 0 := by
        rw [hz, Measure.dirac_apply' _ (measurableSet_singleton z).compl]; simp
      have hμzc0 : μ {z}ᶜ = 0 := hy_ac hzc0
      have hμz1 : μ {z} = 1 := by
        have hadd := measure_add_measure_compl (μ := μ) (measurableSet_singleton z)
        rwa [hμzc0, add_zero, measure_univ] at hadd
      exact hμ z (eq_dirac_of_singleton_one hμz1)
    exact measure_mono_null (t := {y | ¬ y ∉ diracSet π}) (fun _ hy h ↦ h hy) (ae_iff.mp hae_notD)
  refine ⟨hD0, hae_ac, ?_⟩
  set S : Set ℝ := {x : ℝ | 0 < μ {x}}
  have hS_cnt : S.Countable := by
    have hcnt := Measure.countable_meas_level_set_pos (μ := μ) (g := id) measurable_id
    convert hcnt using 1; ext x
    have hs : ({x} : Set ℝ) = {a : ℝ | id a = x} := by ext a; simp
    simp only [S, mem_ofPred_eq, hs]
  by_cases hSc0 : μ Sᶜ = 0
  · intro hR
    have hdisc : IsDiscreteMeasure π.fst := by
      rw [isDiscreteMeasure_def, hfst]; exact ⟨S, hS_cnt, hSc0⟩
    have hD : HasDiracCond π := (hasDiracCond_iff_hasRepPlus_of_discrete_fst π hdisc).mpr hR
    exact (hasDiracCond_imp_snd_diracSet_pos π hD).ne' hD0
  · set η : Measure ℝ := (μ Sᶜ)⁻¹ • μ.restrict Sᶜ
    have hη_prob : IsProbabilityMeasure η := ⟨by
      simp only [η, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
      exact ENNReal.inv_mul_cancel hSc0 (measure_ne_top _ _)⟩
    have hη_noAtoms : NullSingletonClass η := ⟨fun x ↦ by
      simp only [η, smul_apply, smul_eq_mul, Measure.restrict_apply (measurableSet_singleton x)]
      by_cases hx : x ∈ Sᶜ
      · have hx0 : μ {x} = 0 := by
          simp only [S, mem_compl_iff, mem_ofPred_eq, not_lt] at hx; exact le_antisymm hx zero_le
        rw [le_antisymm ((measure_mono inter_subset_left).trans hx0.le) zero_le, mul_zero]
      · rw [singleton_inter_eq_empty.mpr hx, measure_empty, mul_zero]⟩
    have hη_ac_μ : η ≪ μ := Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ by
      simp only [η, smul_apply, smul_eq_mul, Measure.restrict_apply hs]
      rw [le_antisymm ((measure_mono inter_subset_left).trans hs0.le) zero_le, mul_zero]
    have hcondX_D0 : ∀ᵐ x ∂π.fst, condX π x (diracSet π) = 0 := by
      rw [snd_eq_lintegral_condX π (measurableSet_diracSet π)] at hD0
      exact (lintegral_eq_zero_iff (Kernel.measurable_coe (condX π) (measurableSet_diracSet π))).mp
        hD0
    have hC_pos : 0 < π.fst (nonAtomicZeroDiracSet π) := by
      have hsub : Sᶜ ⊆ nonAtomicZeroDiracSet π ∪ {x : ℝ | condX π x (diracSet π) ≠ 0} := by
        intro x hx
        by_cases hD : condX π x (diracSet π) = 0
        · left; rw [mem_nonAtomicZeroDiracSet_iff, hfst]
          simp only [S, mem_compl_iff, mem_ofPred_eq, not_lt] at hx
          exact ⟨le_antisymm hx zero_le, hD⟩
        · exact Or.inr hD
      rw [pos_iff_ne_zero]; intro hC0
      have hzero : π.fst Sᶜ = 0 :=
        measure_mono_null hsub (measure_union_null hC0 (ae_iff.mp hcondX_D0))
      rw [hfst] at hzero; exact hSc0 hzero
    refine not_hasRepPlus_of_mainsuffisant π zero_lt_one η ∅ (by simp) ?_ hC_pos
    filter_upwards [hae_ac] with y hy_ac _ _
    exact Or.inr (Or.inl ⟨η, hη_prob, hη_ac_μ.trans hy_ac, Measure.AbsolutelyContinuous.rfl⟩)

/-- Example `\label{remark24}` (Lebesgue-absolutely-continuous instantiation): taking
`μ = volume.restrict [0, 1]` and `p = 1/2` gives a probability measure `π` on `ℝ × ℝ` with
`ν(D) = 0`, `μ ≪ volume`, `ν ≪ volume`, `(R)`, and `¬ (R_+)`. -/
theorem bernoulliMixLaw_example_abs_cont :
    ∃ π : Measure (ℝ × ℝ), ∃ _ : IsProbabilityMeasure π,
      π.snd (diracSet π) = 0 ∧ π.fst ≪ volume ∧ π.snd ≪ volume ∧ HasRep π ∧ ¬ HasRepPlus π := by
  set μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  have hμ_ac : μ ≪ volume := Measure.restrict_le_self.absolutelyContinuous
  have hμ_not_dirac : ∀ x : ℝ, μ ≠ Measure.dirac x := fun x h ↦ by
    have h0 : μ {x} = 0 := hμ_ac (by simp)
    rw [h, Measure.dirac_apply' _ (measurableSet_singleton x)] at h0; simp at h0
  have hp0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hprob : IsProbabilityMeasure (bernoulliMixLaw μ (1 / 2)) :=
    isProbabilityMeasure_bernoulliMixLaw μ hp0.le hp1.le
  obtain ⟨hD0, _, hnotR⟩ := bernoulliMixLaw_not_hasRepPlus_of_not_dirac μ hp0 hp1 hμ_not_dirac
  refine ⟨bernoulliMixLaw μ (1 / 2), hprob, hD0, ?_, ?_,
    bernoulliMixLaw_hasRep μ hp0 hp1, hnotR⟩
  · rwa [bernoulliMixLaw_fst μ hp0.le hp1.le]
  · rwa [bernoulliMixLaw_snd μ hp0.le hp1.le]

end BernoulliMixtureExample

section EssSupRemark

/-- Remark after Proposition `\label{kkk}` (part 1): for `bernoulliMixLaw μ p` and any measurable
`A` with `μ(A) > 0`, `essSup_ν π_{Y=y}(A) = p + (1 - p) μ(A)`. -/
theorem bernoulliMixLaw_essSup_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {A : Set ℝ} (hA : MeasurableSet A) (hA_pos : 0 < μ A) :
    have : IsProbabilityMeasure (bernoulliMixLaw μ p) :=
      isProbabilityMeasure_bernoulliMixLaw μ hp0.le hp1.le
    (essSup (fun y ↦ condY (bernoulliMixLaw μ p) y A) (bernoulliMixLaw μ p).snd).toReal =
      p + (1 - p) * μ.real A := by
  dsimp only
  have : IsProbabilityMeasure (bernoulliMixLaw μ p) :=
    isProbabilityMeasure_bernoulliMixLaw μ hp0.le hp1.le
  set val : ℝ := p + (1 - p) * μ.real A
  have hval_nn : 0 ≤ val := by
    have : 0 ≤ (1 - p) * μ.real A := mul_nonneg (sub_nonneg.mpr hp1.le) measureReal_nonneg
    linarith
  have hval_eq : ENNReal.ofReal val = ENNReal.ofReal p + ENNReal.ofReal (1 - p) * μ A := by
    rw [ENNReal.ofReal_add hp0.le (mul_nonneg (sub_nonneg.mpr hp1.le) measureReal_nonneg),
      ENNReal.ofReal_mul (sub_nonneg.mpr hp1.le), Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top μ A)]
  have hess : essSup (fun y ↦ condY (bernoulliMixLaw μ p) y A) (bernoulliMixLaw μ p).snd =
      ENNReal.ofReal val := by
    rw [bernoulliMixLaw_snd μ hp0.le hp1.le]
    refine le_antisymm ?_ ?_
    · refine essSup_le_of_ae_le _ ?_
      filter_upwards [bernoulliMixLaw_condY_ae μ hp0.le hp1.le] with y hy
      rw [hy, bernoulliMixKernel_apply, add_apply, smul_apply, smul_apply, smul_eq_mul,
        smul_eq_mul, hval_eq]
      have hdir_le : Measure.dirac y A ≤ 1 := prob_le_one
      calc ENNReal.ofReal p * Measure.dirac y A + ENNReal.ofReal (1 - p) * μ A
          ≤ ENNReal.ofReal p * 1 + ENNReal.ofReal (1 - p) * μ A := by gcongr
        _ = ENNReal.ofReal p + ENNReal.ofReal (1 - p) * μ A := by rw [mul_one]
    · by_contra hlt; push Not at hlt
      have hae_lt : ∀ᵐ y ∂μ, condY (bernoulliMixLaw μ p) y A < ENNReal.ofReal val :=
        (ENNReal.ae_le_essSup _).mono fun _ hy ↦ hy.trans_lt hlt
      have hnull : μ A = 0 := by
        refine measure_mono_null
          (t := {y | ¬ (condY (bernoulliMixLaw μ p) y = bernoulliMixKernel μ p y ∧
            condY (bernoulliMixLaw μ p) y A < ENNReal.ofReal val)}) ?_
          ((bernoulliMixLaw_condY_ae μ hp0.le hp1.le).and hae_lt)
        intro y hyA; simp only [mem_ofPred_eq, not_and, not_lt]; intro hy_eq
        rw [hy_eq, bernoulliMixKernel_apply, add_apply, smul_apply, smul_apply, smul_eq_mul,
          smul_eq_mul, Measure.dirac_apply' _ hA, indicator_of_mem hyA, Pi.one_apply, mul_one,
          hval_eq]
      exact hA_pos.ne' hnull
  rw [hess, ENNReal.toReal_ofReal hval_nn]

private lemma measureReal_Iic_sub_Iio (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℝ) :
    μ.real {a} = ProbabilityTheory.cdf μ a - μ.real (Iio a) := by
  have hdiff : Iic a \ Iio a = {a} := by ext z; simp [le_antisymm_iff]
  rw [← hdiff, Measure.real, measure_sdiff Iio_subset_Iic_self measurableSet_Iio.nullMeasurableSet
    (measure_ne_top μ _), ENNReal.toReal_sub_of_le (measure_mono Iio_subset_Iic_self)
    (measure_ne_top μ _), ProbabilityTheory.cdf_eq_real, Measure.real, Measure.real]

private lemma exists_subset_pos_lt_half_of_not_half_dirac (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ x₁ x₂ : ℝ, μ ≠ (1 / 2 : ℝ≥0∞) • Measure.dirac x₁ + (1 / 2 : ℝ≥0∞) • Measure.dirac x₂) :
    ∃ A₀ : Set ℝ, MeasurableSet A₀ ∧ 0 < μ.real A₀ ∧ μ.real A₀ < 1 / 2 := by
  by_contra hall; push Not at hall
  have hval : ∀ A : Set ℝ, MeasurableSet A → μ.real A = 0 ∨ μ.real A = 1 / 2 ∨ μ.real A = 1 := by
    intro A hA
    rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := A)) with h0 | hpos
    · exact Or.inl h0.symm
    · have hge : 1 / 2 ≤ μ.real A := hall A hA hpos
      have hcompl : μ.real Aᶜ = 1 - μ.real A := by
        rw [Measure.real, Measure.real, prob_compl_eq_one_sub hA,
          ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
      rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := Aᶜ)) with hc0 | hcpos
      · right; right; linarith
      · right; left; have := hall Aᶜ hA.compl hcpos; linarith
  have h_bdd_ge : ∀ c : ℝ, 0 < c → BddBelow {r : ℝ | c ≤ ProbabilityTheory.cdf μ r} := by
    intro c hc
    obtain ⟨r₀, hr₀⟩ := ((ProbabilityTheory.tendsto_cdf_atBot (μ := μ)).eventually
      (gt_mem_nhds hc)).exists
    refine ⟨r₀, fun s hs ↦ ?_⟩
    by_contra hlt; push Not at hlt
    linarith [ProbabilityTheory.monotone_cdf μ hlt.le, show c ≤ ProbabilityTheory.cdf μ s from hs]
  have h_ne_one : {r : ℝ | ProbabilityTheory.cdf μ r = 1}.Nonempty := by
    obtain ⟨r₀, hr₀⟩ := ((ProbabilityTheory.tendsto_cdf_atTop (μ := μ)).eventually
      (lt_mem_nhds (show (3 / 4 : ℝ) < 1 by norm_num))).exists
    refine ⟨r₀, ?_⟩
    change ProbabilityTheory.cdf μ r₀ = 1
    rw [ProbabilityTheory.cdf_eq_real] at hr₀ ⊢
    rcases hval (Iic r₀) measurableSet_Iic with h | h | h
    · linarith
    · linarith
    · exact h
  have h_rc : ∀ (c : ℝ) (S : Set ℝ), S.Nonempty → BddBelow S →
      (∀ r ∈ S, c ≤ ProbabilityTheory.cdf μ r) → c ≤ ProbabilityTheory.cdf μ (sInf S) := by
    intro c S hne hbdd hS
    set a := sInf S
    have hseq : Tendsto (fun n : ℕ ↦ a + 1 / ((n : ℝ) + 1)) atTop (𝓝[≥] a) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n ↦ le_add_of_nonneg_right (by positivity)⟩
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hlim := (StieltjesFunction.right_continuous (ProbabilityTheory.cdf μ) a).tendsto.comp hseq
    refine ge_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
    obtain ⟨s, hsS, hsa⟩ := exists_lt_of_csInf_lt hne
      (lt_add_of_pos_right a (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity))
    exact (hS s hsS).trans (ProbabilityTheory.monotone_cdf μ hsa.le)
  have h_Iio : ∀ (a c : ℝ), (∀ r < a, ProbabilityTheory.cdf μ r ≤ c) → μ.real (Iio a) ≤ c := by
    intro a c hlt
    have hIio_eq : Iio a = ⋃ n : ℕ, Iic (a - 1 / ((n : ℝ) + 1)) := by
      ext z; simp only [mem_Iio, mem_iUnion, mem_Iic]
      exact ⟨fun hz ↦ let ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hz); ⟨n, by linarith⟩,
        fun ⟨n, hn⟩ ↦ by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]⟩
    have hmono : Monotone (fun n : ℕ ↦ Iic (a - 1 / ((n : ℝ) + 1))) := fun m n hmn x hx ↦ by
      simp only [mem_Iic] at hx ⊢
      have : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by gcongr
      linarith
    have hlim := MeasureTheory.tendsto_measure_iUnion_atTop (μ := μ) hmono
    rw [← hIio_eq] at hlim
    refine le_of_tendsto ((ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp hlim)
      (Eventually.of_forall fun n ↦ ?_)
    change μ.real (Iic (a - 1 / ((n : ℝ) + 1))) ≤ c
    rw [← ProbabilityTheory.cdf_eq_real]
    exact hlt _ (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
  set x₂ : ℝ := sInf {r : ℝ | ProbabilityTheory.cdf μ r = 1}
  have hx₂_bdd : BddBelow {r : ℝ | ProbabilityTheory.cdf μ r = 1} :=
    (h_bdd_ge 1 one_pos).mono fun _ hr ↦ le_of_eq hr.symm
  have hx₂_one : ProbabilityTheory.cdf μ x₂ = 1 :=
    le_antisymm (ProbabilityTheory.cdf_le_one μ x₂)
      (h_rc 1 _ h_ne_one hx₂_bdd fun _ hr ↦ le_of_eq hr.symm)
  by_cases hex_half : ∃ t : ℝ, ProbabilityTheory.cdf μ t = 1 / 2
  · obtain ⟨t, ht⟩ := hex_half
    set S₁ : Set ℝ := {r : ℝ | 1 / 2 ≤ ProbabilityTheory.cdf μ r}
    set x₁ : ℝ := sInf S₁
    have hS₁_bdd : BddBelow S₁ := h_bdd_ge (1 / 2) (by norm_num)
    have hx₁_eq : ProbabilityTheory.cdf μ x₁ = 1 / 2 :=
      le_antisymm ((ProbabilityTheory.monotone_cdf μ
        (csInf_le hS₁_bdd (show t ∈ S₁ by simp [S₁, ht]))).trans_eq ht)
        (h_rc (1 / 2) S₁ ⟨t, by simp [S₁, ht]⟩ hS₁_bdd fun _ h ↦ h)
    have hx₁_Iio : μ.real (Iio x₁) = 0 := by
      refine le_antisymm (h_Iio x₁ 0 fun r hr ↦ ?_) measureReal_nonneg
      have hnot : r ∉ S₁ := fun hmem ↦ (not_lt_of_ge (csInf_le hS₁_bdd hmem)) hr
      simp only [S₁, mem_ofPred_eq, not_le] at hnot
      rw [ProbabilityTheory.cdf_eq_real] at hnot ⊢
      rcases hval (Iic r) measurableSet_Iic with h | h | h <;> linarith
    have hx₂_Iio : μ.real (Iio x₂) ≤ 1 / 2 := by
      refine h_Iio x₂ (1 / 2) fun r hr ↦ ?_
      have hnot : ProbabilityTheory.cdf μ r ≠ 1 :=
        fun h1 ↦ (not_lt_of_ge (csInf_le hx₂_bdd h1)) hr
      rw [ProbabilityTheory.cdf_eq_real] at hnot ⊢
      rcases hval (Iic r) measurableSet_Iic with h | h | h
      · linarith
      · linarith
      · exact absurd h hnot
    have hx₁_lt_x₂ : x₁ < x₂ := by
      by_contra hle; push Not at hle; linarith [ProbabilityTheory.monotone_cdf μ hle]
    have hsing1 : μ {x₁} = (1 / 2 : ℝ≥0∞) := by
      have hreal : μ.real {x₁} = 1 / 2 := by
        rw [measureReal_Iic_sub_Iio, hx₁_eq, hx₁_Iio, sub_zero]
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), show (μ {x₁}).toReal = μ.real {x₁} from rfl,
        hreal, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      simp
    have hsing2 : μ {x₂} = (1 / 2 : ℝ≥0∞) := by
      have hreal_ge : 1 / 2 ≤ μ.real {x₂} := by
        rw [measureReal_Iic_sub_Iio, hx₂_one]; linarith
      have hreal_le : μ.real {x₂} ≤ 1 / 2 := by
        have hun : μ.real ({x₁} ∪ {x₂}) = μ.real {x₁} + μ.real {x₂} :=
          measureReal_union (disjoint_singleton.mpr hx₁_lt_x₂.ne) (measurableSet_singleton x₂)
        have hle1 : μ.real ({x₁} ∪ {x₂}) ≤ 1 := by
          rw [Measure.real, ← ENNReal.toReal_one]
          exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
        have h1 : μ.real {x₁} = 1 / 2 := by rw [Measure.real, hsing1]; norm_num
        linarith
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), show (μ {x₂}).toReal = μ.real {x₂} from rfl,
        le_antisymm hreal_le hreal_ge, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      simp
    have hpair_eq : ({x₁, x₂} : Set ℝ) = {x₁} ∪ {x₂} := rfl
    have hpair_meas : MeasurableSet ({x₁, x₂} : Set ℝ) :=
      (measurableSet_singleton x₁).union (measurableSet_singleton x₂)
    have hcompl0 : μ ({x₁, x₂} : Set ℝ)ᶜ = 0 := by
      have hpair : μ ({x₁, x₂} : Set ℝ) = 1 := by
        rw [hpair_eq, measure_union (disjoint_singleton.mpr hx₁_lt_x₂.ne)
          (measurableSet_singleton x₂), hsing1, hsing2, ENNReal.add_halves]
      rw [prob_compl_eq_one_sub hpair_meas, hpair, tsub_self]
    refine hμ x₁ x₂ ?_
    ext s hs
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
    have hsplit : μ s = μ (s ∩ {x₁, x₂}) := by
      have h := measure_inter_add_sdiff s hpair_meas (μ := μ)
      have h0 : μ (s \ {x₁, x₂}) = 0 := measure_mono_null (fun _ hz ↦ hz.2) hcompl0
      rw [h0, add_zero] at h; exact h.symm
    have hdisj : Disjoint (s ∩ {x₁}) (s ∩ {x₂}) :=
      Disjoint.mono inter_subset_right inter_subset_right (disjoint_singleton.mpr hx₁_lt_x₂.ne)
    rw [hsplit, hpair_eq, inter_union_distrib_left,
      measure_union hdisj (hs.inter (measurableSet_singleton x₂))]
    have hpart : ∀ x : ℝ, μ (s ∩ {x}) = μ {x} * s.indicator (1 : ℝ → ℝ≥0∞) x := fun x ↦ by
      by_cases hx : x ∈ s
      · rw [inter_eq_right.mpr (singleton_subset_iff.mpr hx), indicator_of_mem hx, Pi.one_apply,
          mul_one]
      · rw [inter_singleton_eq_empty.mpr hx, measure_empty, indicator_of_notMem hx, mul_zero]
    rw [hpart x₁, hpart x₂, hsing1, hsing2]
  · push Not at hex_half
    have hx₂_Iio : μ.real (Iio x₂) = 0 := by
      refine le_antisymm (h_Iio x₂ 0 fun r hr ↦ ?_) measureReal_nonneg
      have hnot1 : ProbabilityTheory.cdf μ r ≠ 1 :=
        fun h1 ↦ (not_lt_of_ge (csInf_le hx₂_bdd h1)) hr
      have hnot2 : ProbabilityTheory.cdf μ r ≠ 1 / 2 := hex_half r
      rw [ProbabilityTheory.cdf_eq_real] at hnot1 hnot2 ⊢
      rcases hval (Iic r) measurableSet_Iic with h | h | h
      · linarith
      · exact absurd h hnot2
      · exact absurd h hnot1
    have hsing : μ {x₂} = 1 := by
      have hreal : μ.real {x₂} = 1 := by
        rw [measureReal_Iic_sub_Iio, hx₂_one, hx₂_Iio, sub_zero]
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _), show (μ {x₂}).toReal = μ.real {x₂} from rfl,
        hreal, ENNReal.ofReal_one]
    refine hμ x₂ x₂ ?_
    rw [eq_dirac_of_singleton_one hsing, ← add_smul, ENNReal.add_halves, one_smul]

/-- Remark after Proposition `\label{kkk}` (part 2): if `μ` is not of the form
`(1/2) δ_{x₁} + (1/2) δ_{x₂}`, there exists a Borel set `A₀` with `0 < μ(A₀) < 1/2`, and for
every `0 < p < (1/2 - μ(A₀)) / (1 - μ(A₀))`, `condYEssSupInf (bernoulliMixLaw μ p) < 1/2` while
`HasRep (bernoulliMixLaw μ p)` holds. -/
theorem bernoulliMixLaw_condYEssSupInf_lt_half (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ x₁ x₂ : ℝ, μ ≠ (1 / 2 : ℝ≥0∞) • Measure.dirac x₁ + (1 / 2 : ℝ≥0∞) • Measure.dirac x₂) :
    ∃ A₀ : Set ℝ, MeasurableSet A₀ ∧ 0 < μ.real A₀ ∧ μ.real A₀ < 1 / 2 ∧
      ∀ {p : ℝ}, 0 < p → p < (1 / 2 - μ.real A₀) / (1 - μ.real A₀) →
        ∃ _ : IsProbabilityMeasure (bernoulliMixLaw μ p),
          condYEssSupInf (bernoulliMixLaw μ p) < 1 / 2 ∧ HasRep (bernoulliMixLaw μ p) := by
  obtain ⟨A₀, hA₀_meas, hA₀_pos, hA₀_lt⟩ := exists_subset_pos_lt_half_of_not_half_dirac μ hμ
  refine ⟨A₀, hA₀_meas, hA₀_pos, hA₀_lt, fun {p} hp0 hp1 ↦ ?_⟩
  have hp_lt1 : p < 1 := hp1.trans ((div_lt_one (by linarith)).mpr (by linarith))
  have hprob : IsProbabilityMeasure (bernoulliMixLaw μ p) :=
    isProbabilityMeasure_bernoulliMixLaw μ hp0.le hp_lt1.le
  have hA₀_pos_enn : 0 < μ A₀ := by
    by_contra h0; push Not at h0
    rw [Measure.real, nonpos_iff_eq_zero.mp h0, ENNReal.toReal_zero] at hA₀_pos
    exact lt_irrefl 0 hA₀_pos
  have hξ_le : condYEssSupInf (bernoulliMixLaw μ p) ≤
      (essSup (fun y ↦ condY (bernoulliMixLaw μ p) y A₀) (bernoulliMixLaw μ p).snd).toReal := by
    rw [condYEssSupInf_def]
    refine csInf_le ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact ENNReal.toReal_nonneg⟩
      ⟨A₀, hA₀_meas, ?_, rfl⟩
    rwa [bernoulliMixLaw_fst μ hp0.le hp_lt1.le]
  rw [bernoulliMixLaw_essSup_eq μ hp0 hp_lt1 hA₀_meas hA₀_pos_enn] at hξ_le
  have hmul : p * (1 - μ.real A₀) < 1 / 2 - μ.real A₀ := (lt_div_iff₀ (by linarith)).mp hp1
  have halg : p + (1 - p) * μ.real A₀ = μ.real A₀ + p * (1 - μ.real A₀) := by ring
  exact ⟨hprob, by linarith, bernoulliMixLaw_hasRep μ hp0 hp_lt1⟩

end EssSupRemark

section Corollary2Construction

/-- The interval `A_y = [{y} - 2^{-⌊y⌋}, {y} + 2^{-⌊y⌋}] ∩ [0, 1]` in the proof of
Corollary `\label{cor2}`. -/
noncomputable def cor2Interval (y : ℝ) : Set ℝ :=
  Icc (Int.fract y - (2 : ℝ)⁻¹ ^ Int.toNat ⌊y⌋) (Int.fract y + (2 : ℝ)⁻¹ ^ Int.toNat ⌊y⌋) ∩
    Icc 0 1

lemma cor2Interval_def (y : ℝ) :
    cor2Interval y =
      Icc (Int.fract y - (2 : ℝ)⁻¹ ^ Int.toNat ⌊y⌋) (Int.fract y + (2 : ℝ)⁻¹ ^ Int.toNat ⌊y⌋) ∩
        Icc 0 1 := by
  rw [cor2Interval]

private noncomputable def cor2Left (y : ℝ) : ℝ := max (Int.fract y - (2 : ℝ)⁻¹ ^ Int.toNat ⌊y⌋) 0
private noncomputable def cor2Right (y : ℝ) : ℝ := min (Int.fract y + (2 : ℝ)⁻¹ ^ Int.toNat ⌊y⌋) 1

private lemma cor2Interval_eq_Icc (y : ℝ) : cor2Interval y = Icc (cor2Left y) (cor2Right y) := by
  ext x
  simp only [cor2Interval_def, cor2Left, cor2Right, mem_inter_iff, mem_Icc, max_le_iff, le_min_iff]
  tauto

private lemma cor2Left_lt_cor2Right (y : ℝ) : cor2Left y < cor2Right y := by
  have h0 : 0 ≤ Int.fract y := Int.fract_nonneg y
  have h1 : Int.fract y < 1 := Int.fract_lt_one y
  have hr : (0 : ℝ) < (2 : ℝ)⁻¹ ^ Int.toNat ⌊y⌋ := by positivity
  simp only [cor2Left, cor2Right, max_lt_iff, lt_min_iff]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by norm_num⟩⟩

private lemma volume_cor2Interval_pos (y : ℝ) : 0 < volume (cor2Interval y) := by
  rw [cor2Interval_eq_Icc, Real.volume_Icc]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (cor2Left_lt_cor2Right y))

private lemma volume_cor2Interval_ne_top (y : ℝ) : volume (cor2Interval y) ≠ ⊤ := by
  rw [cor2Interval_eq_Icc, Real.volume_Icc]
  exact ENNReal.ofReal_ne_top

private lemma measurable_cor2Radius : Measurable (fun y : ℝ ↦ (2 : ℝ)⁻¹ ^ Int.toNat ⌊y⌋) :=
  (measurable_from_top (f := fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n)).comp
    ((measurable_from_top (f := Int.toNat)).comp Int.measurable_floor)

private lemma measurable_cor2Fract : Measurable (Int.fract : ℝ → ℝ) := by
  have h : (Int.fract : ℝ → ℝ) = fun y ↦ y - (⌊y⌋ : ℝ) := funext fun _ ↦ rfl
  rw [h]
  exact measurable_id.sub
    ((measurable_from_top (f := (Int.cast : ℤ → ℝ))).comp Int.measurable_floor)

private lemma measurable_cor2Left : Measurable cor2Left :=
  (measurable_cor2Fract.sub measurable_cor2Radius).max measurable_const

private lemma measurable_cor2Right : Measurable cor2Right :=
  (measurable_cor2Fract.add measurable_cor2Radius).min measurable_const

private lemma measurable_volume_inter_cor2Interval {s : Set ℝ} (hs : MeasurableSet s) :
    Measurable (fun y : ℝ ↦ volume (s ∩ cor2Interval y)) := by
  set E : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ∈ s ∧ cor2Left p.1 ≤ p.2 ∧ p.2 ≤ cor2Right p.1}
  have hE_meas : MeasurableSet E :=
    (measurable_snd hs).inter
      ((measurableSet_le (measurable_cor2Left.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_cor2Right.comp measurable_fst)))
  have hF_meas : Measurable (E.indicator (1 : ℝ × ℝ → ℝ≥0∞)) :=
    measurable_const.indicator hE_meas
  have hlint := Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ)) hF_meas
  convert hlint using 1; ext y
  have hslice : (fun x : ℝ ↦ E.indicator (1 : ℝ × ℝ → ℝ≥0∞) (y, x)) =
      (s ∩ cor2Interval y).indicator 1 := by
    ext x; rw [cor2Interval_eq_Icc]
    by_cases hx : x ∈ s ∧ cor2Left y ≤ x ∧ x ≤ cor2Right y
    · have h1 : (y, x) ∈ E := hx
      have h2 : x ∈ s ∩ Icc (cor2Left y) (cor2Right y) := ⟨hx.1, hx.2.1, hx.2.2⟩
      simp [h1, h2]
    · have h1 : (y, x) ∉ E := hx
      have h2 : x ∉ s ∩ Icc (cor2Left y) (cor2Right y) := fun h ↦ hx ⟨h.1, h.2.1, h.2.2⟩
      simp [h1, h2]
  rw [hslice, lintegral_indicator_one
    (hs.inter (by rw [cor2Interval_eq_Icc]; exact measurableSet_Icc))]

/-- The uniform-on-`A_y` Markov kernel `y ↦ λ(A_y)⁻¹ • volume.restrict A_y` from
Corollary `\label{cor2}`. -/
noncomputable def cor2KernelY : Kernel ℝ ℝ :=
  Kernel.mk (fun y ↦ (volume (cor2Interval y))⁻¹ • volume.restrict (cor2Interval y)) <| by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    simp only [smul_apply, smul_eq_mul, Measure.restrict_apply hs]
    have hvol : Measurable (fun y : ℝ ↦ volume (cor2Interval y)) := by
      simpa [univ_inter] using measurable_volume_inter_cor2Interval MeasurableSet.univ
    exact hvol.inv.mul (measurable_volume_inter_cor2Interval hs)

@[simp]
lemma cor2KernelY_apply (y : ℝ) :
    cor2KernelY y = (volume (cor2Interval y))⁻¹ • volume.restrict (cor2Interval y) := by
  rw [cor2KernelY]; rfl

/-- `cor2KernelY` is a Markov kernel. -/
instance instIsMarkovKernelCor2KernelY : IsMarkovKernel cor2KernelY := by
  refine ⟨fun y ↦ ⟨?_⟩⟩
  simp only [cor2KernelY_apply, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  exact ENNReal.inv_mul_cancel (volume_cor2Interval_pos y).ne' (volume_cor2Interval_ne_top y)

/-- The joint law `π = (ν ⊗ₘ cor2KernelY).map Prod.swap` from Corollary `\label{cor2}`. -/
noncomputable def cor2Law (ν : Measure ℝ) : Measure (ℝ × ℝ) :=
  (ν ⊗ₘ cor2KernelY).map Prod.swap

lemma cor2Law_def (ν : Measure ℝ) :
    cor2Law ν = (ν ⊗ₘ cor2KernelY).map Prod.swap := by
  rw [cor2Law]

/-- `cor2Law ν` is a probability measure. -/
instance instIsProbabilityMeasureCor2Law (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (cor2Law ν) := by
  rw [cor2Law_def]
  exact ⟨by rw [Measure.map_apply measurable_swap MeasurableSet.univ]; simp⟩

/-- Second marginal of `cor2Law ν` equals `ν`. -/
theorem cor2Law_snd (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (cor2Law ν).snd = ν := by
  rw [cor2Law_def, Measure.snd, Measure.map_map measurable_snd measurable_swap]
  change (ν ⊗ₘ cor2KernelY).fst = ν
  exact Measure.fst_compProd ν cor2KernelY

/-- `ν`-a.e. identification of `condY (cor2Law ν)` with `cor2KernelY`. -/
theorem cor2Law_condY_ae (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ∀ᵐ y ∂ν, condY (cor2Law ν) y = cor2KernelY y := by
  have hswap : (cor2Law ν).map Prod.swap = ν ⊗ₘ cor2KernelY := by
    rw [cor2Law_def, Measure.map_map measurable_swap measurable_swap]; simp
  have h := condY_ae_eq_of_compProd (cor2Law ν) (κ := cor2KernelY)
    (by rw [cor2Law_snd ν, hswap])
  rwa [cor2Law_snd ν] at h

/-- Key proposition in the proof of Corollary `\label{cor2}`: if `ν` assigns positive mass to
every non-degenerate closed interval in `[0, ∞)`, then `(cor2Law ν).fst ≪ volume.restrict [0, 1]`,
`essSup_ν π_{Y=y}(A) = 1` for every positive-`μ` Borel set `A`, and `HasRep (cor2Law ν)` holds. -/
theorem cor2Law_essSup_eq_one (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν_pos : ∀ a b : ℝ, 0 ≤ a → a < b → 0 < ν (Icc a b)) :
    (cor2Law ν).fst ≪ volume.restrict (Icc 0 1) ∧
      (∀ A : Set ℝ, MeasurableSet A → 0 < (cor2Law ν).fst A →
        ∀ δ ∈ Ioo (1 / 2 : ℝ) 1,
          0 < (cor2Law ν).snd {y | ENNReal.ofReal δ < condY (cor2Law ν) y A}) ∧
      (∀ A : Set ℝ, MeasurableSet A → 0 < (cor2Law ν).fst A →
        essSup (fun y ↦ condY (cor2Law ν) y A) (cor2Law ν).snd = 1) ∧
      HasRep (cor2Law ν) := by
  have hac : (cor2Law ν).fst ≪ volume.restrict (Icc 0 1) := by
    refine Measure.AbsolutelyContinuous.mk fun A hA hA0 ↦ ?_
    rw [Measure.restrict_apply hA] at hA0
    rw [fst_eq_lintegral_condY (cor2Law ν) hA, cor2Law_snd ν]
    have hae0 : ∀ᵐ y ∂ν, condY (cor2Law ν) y A = 0 := by
      filter_upwards [cor2Law_condY_ae ν] with y hy
      rw [hy, cor2KernelY_apply, smul_apply, smul_eq_mul, Measure.restrict_apply hA]
      have hsub : A ∩ cor2Interval y ⊆ A ∩ Icc 0 1 :=
        inter_subset_inter_right A (by rw [cor2Interval_def]; exact inter_subset_right)
      rw [measure_mono_null hsub hA0, mul_zero]
    rw [lintegral_congr_ae hae0, lintegral_zero]
  have hgt : ∀ A : Set ℝ, MeasurableSet A → 0 < (cor2Law ν).fst A →
      ∀ δ ∈ Ioo (1 / 2 : ℝ) 1,
        0 < (cor2Law ν).snd {y | ENNReal.ofReal δ < condY (cor2Law ν) y A} := by
    intro A hA hA_pos δ ⟨hδ0, hδ1⟩
    have hvol_pos : 0 < volume (A ∩ Ioo (0 : ℝ) 1) := by
      have hvol_Icc : 0 < volume (A ∩ Icc (0 : ℝ) 1) := by
        rw [pos_iff_ne_zero]; intro h0
        exact hA_pos.ne' (hac (by rwa [Measure.restrict_apply hA]))
      have hsub : A ∩ Icc (0 : ℝ) 1 ⊆ (A ∩ Ioo (0 : ℝ) 1) ∪ ({0} ∪ {1}) := by
        rintro x ⟨hxA, hx0, hx1⟩
        by_cases h0 : x = 0
        · exact Or.inr (Or.inl h0)
        · by_cases h1 : x = 1
          · exact Or.inr (Or.inr h1)
          · exact Or.inl ⟨hxA, lt_of_le_of_ne hx0 (Ne.symm h0), lt_of_le_of_ne hx1 h1⟩
      rw [pos_iff_ne_zero]; intro h0
      exact hvol_Icc.ne' (measure_mono_null hsub
        (measure_union_null h0 (measure_union_null (by simp) (by simp))))
    have hdens_sub : ∀ᵐ x ∂volume.restrict (A ∩ Ioo (0 : ℝ) 1),
        Tendsto (fun r ↦ volume (A ∩ closedBall x r) / volume (closedBall x r)) (𝓝[>] 0) (𝓝 1) :=
      ae_mono (Measure.restrict_mono inter_subset_left le_rfl)
        (Besicovitch.ae_tendsto_measure_inter_div (volume : Measure ℝ) A)
    have hex_x : ∃ x ∈ A ∩ Ioo (0 : ℝ) 1,
        Tendsto (fun r ↦ volume (A ∩ closedBall x r) / volume (closedBall x r)) (𝓝[>] 0) (𝓝 1) := by
      by_contra hnone; push Not at hnone
      have hfalse : ∀ᵐ x ∂volume.restrict (A ∩ Ioo (0 : ℝ) 1), False := by
        filter_upwards [ae_restrict_mem (hA.inter measurableSet_Ioo), hdens_sub] with x hx ht
        exact hnone x hx ht
      rw [ae_iff] at hfalse
      simp only [not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] at hfalse
      exact hvol_pos.ne' hfalse
    obtain ⟨x, ⟨_, hx0, hx1⟩, hdens⟩ := hex_x
    have hthr_lt : ENNReal.ofReal ((1 + δ) / 2) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)
    have hev := hdens.eventually (lt_mem_nhds hthr_lt)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨r₁, hr₁_pos, hr₁⟩ := hev
    set ε : ℝ := min (r₁ / 2) (min x (1 - x))
    have hε_pos : 0 < ε := lt_min (half_pos hr₁_pos) (lt_min hx0 (sub_pos.mpr hx1))
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos hε_pos) (show (2 : ℝ)⁻¹ < 1 by norm_num)
    set r : ℝ := (2 : ℝ)⁻¹ ^ n
    have hr_pos : 0 < r := by positivity
    have hrx : r < x := lt_of_lt_of_le hn
      ((half_le_self hε_pos.le).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hr1x : r < 1 - x := lt_of_lt_of_le hn
      ((half_le_self hε_pos.le).trans ((min_le_right _ _).trans (min_le_right _ _)))
    set J : Set ℝ := Icc ((n : ℝ) + x - r) ((n : ℝ) + x + r)
    have hJ_pos : 0 < ν J := hν_pos _ _ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
    have hJ_good : ∀ y ∈ J, ENNReal.ofReal δ < cor2KernelY y A := by
      intro y ⟨hy_lo, hy_hi⟩
      have hfloor : ⌊y⌋ = (n : ℤ) := by
        rw [Int.floor_eq_iff]; push_cast; exact ⟨by linarith, by linarith⟩
      have hfract : Int.fract y = y - (n : ℝ) := by rw [Int.fract, hfloor]; push_cast; rfl
      have hpow_eq : (2 : ℝ)⁻¹ ^ Int.toNat ⌊y⌋ = r := by rw [hfloor, Int.toNat_natCast]
      set u := cor2Left y
      set v := cor2Right y
      have huv : u < v := cor2Left_lt_cor2Right y
      have hux : u ≤ x := by
        simp only [u, cor2Left, hfract, hpow_eq, max_le_iff]; exact ⟨by linarith, hx0.le⟩
      have hxv : x ≤ v := by
        simp only [v, cor2Right, hfract, hpow_eq, le_min_iff]; exact ⟨by linarith, hx1.le⟩
      have hxu_le : x - u ≤ ε := by
        have : Int.fract y - r ≤ u := by simp only [u, cor2Left, hpow_eq]; exact le_max_left _ _
        rw [hfract] at this; linarith
      have hvx_le : v - x ≤ ε := by
        have : v ≤ Int.fract y + r := by simp only [v, cor2Right, hpow_eq]; exact min_le_left _ _
        rw [hfract] at this; linarith
      set rad : ℝ := max (x - u) (v - x)
      have hrad_pos : 0 < rad := by
        by_contra hle; push Not at hle
        linarith [(le_max_left _ _).trans hle, (le_max_right _ _).trans hle]
      have hrad_le_len : rad ≤ v - u := max_le (by linarith) (by linarith)
      have hrad_lt_r1 : dist rad 0 < r₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hrad_pos]
        exact lt_of_le_of_lt ((max_le hxu_le hvx_le).trans (min_le_left _ _)) (half_lt_self hr₁_pos)
      have hball_vol : volume (closedBall x rad) = ENNReal.ofReal (2 * rad) :=
        Real.volume_closedBall x rad
      have hball_ne0 : volume (closedBall x rad) ≠ 0 := by
        rw [hball_vol]; exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
      have hball_ne_top : volume (closedBall x rad) ≠ ⊤ := by
        rw [hball_vol]; exact ENNReal.ofReal_ne_top
      have hmul := (ENNReal.lt_div_iff_mul_lt (Or.inl hball_ne0) (Or.inl hball_ne_top)).mp
        (hr₁ hrad_lt_r1 hrad_pos)
      have hAc_ball_lt : volume (Aᶜ ∩ closedBall x rad) < ENNReal.ofReal ((1 - δ) * rad) := by
        have hsum : volume (A ∩ closedBall x rad) + volume (Aᶜ ∩ closedBall x rad) =
            volume (closedBall x rad) := by
          rw [← measure_union (Disjoint.mono inter_subset_left inter_subset_left
            disjoint_compl_right) (hA.compl.inter measurableSet_closedBall),
            ← union_inter_distrib_right, union_compl_self, univ_inter]
        by_contra hge; push Not at hge
        have hlt_tot := ENNReal.add_lt_add_of_lt_of_le ENNReal.ofReal_ne_top hmul hge
        rw [hsum, hball_vol, ← ENNReal.ofReal_mul (by linarith),
          ← ENNReal.ofReal_add (by nlinarith) (by nlinarith)] at hlt_tot
        have halg : (1 + δ) / 2 * (2 * rad) + (1 - δ) * rad = 2 * rad := by ring
        rw [halg] at hlt_tot
        exact lt_irrefl _ hlt_tot
      have hIcc_sub_ball : Icc u v ⊆ closedBall x rad := fun z ⟨huz, hzv⟩ ↦ by
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        exact ⟨by linarith [le_max_left (x - u) (v - x)],
          by linarith [le_max_right (x - u) (v - x)]⟩
      have hAc_Icc_lt : volume (Aᶜ ∩ Icc u v) < ENNReal.ofReal ((1 - δ) * (v - u)) :=
        (lt_of_le_of_lt (measure_mono (inter_subset_inter_right Aᶜ hIcc_sub_ball))
          hAc_ball_lt).trans_le (ENNReal.ofReal_le_ofReal (by nlinarith))
      have hA_Icc_gt : ENNReal.ofReal δ * volume (Icc u v) < volume (A ∩ Icc u v) := by
        have hsum : volume (A ∩ Icc u v) + volume (Aᶜ ∩ Icc u v) = volume (Icc u v) := by
          rw [← measure_union (Disjoint.mono inter_subset_left inter_subset_left
            disjoint_compl_right) (hA.compl.inter measurableSet_Icc),
            ← union_inter_distrib_right, union_compl_self, univ_inter]
        have hvol_Icc : volume (Icc u v) = ENNReal.ofReal (v - u) := Real.volume_Icc
        by_contra hle; push Not at hle
        have hlt_tot := ENNReal.add_lt_add_of_le_of_lt
          (ne_top_of_le_ne_top (hvol_Icc ▸ ENNReal.ofReal_ne_top) (measure_mono inter_subset_right))
          hle hAc_Icc_lt
        rw [hsum, hvol_Icc, ← ENNReal.ofReal_mul (by linarith),
          ← ENNReal.ofReal_add (by nlinarith) (by nlinarith)] at hlt_tot
        have halg : δ * (v - u) + (1 - δ) * (v - u) = v - u := by ring
        rw [halg] at hlt_tot
        exact lt_irrefl _ hlt_tot
      rw [cor2KernelY_apply, smul_apply, smul_eq_mul, Measure.restrict_apply hA,
        cor2Interval_eq_Icc, mul_comm, ← div_eq_mul_inv]
      have hv_ne0 : volume (Icc u v) ≠ 0 := by
        rw [← cor2Interval_eq_Icc]; exact (volume_cor2Interval_pos y).ne'
      have hv_ne_top : volume (Icc u v) ≠ ⊤ := by
        rw [← cor2Interval_eq_Icc]; exact volume_cor2Interval_ne_top y
      exact (ENNReal.lt_div_iff_mul_lt (Or.inl hv_ne0) (Or.inl hv_ne_top)).mpr hA_Icc_gt
    rw [cor2Law_snd ν]
    have hsub : J \ {y | condY (cor2Law ν) y ≠ cor2KernelY y} ⊆
        {y | ENNReal.ofReal δ < condY (cor2Law ν) y A} := by
      rintro y ⟨hyJ, hyeq⟩
      have heq : condY (cor2Law ν) y = cor2KernelY y := by by_contra hne; exact hyeq hne
      rw [mem_ofPred_eq, heq]; exact hJ_good y hyJ
    have hnull : ν {y | condY (cor2Law ν) y ≠ cor2KernelY y} = 0 := ae_iff.mp (cor2Law_condY_ae ν)
    have hpos_diff : 0 < ν (J \ {y | condY (cor2Law ν) y ≠ cor2KernelY y}) := by
      rw [pos_iff_ne_zero]; intro h0
      have hJsub : J ⊆ (J \ {y | condY (cor2Law ν) y ≠ cor2KernelY y}) ∪
          {y | condY (cor2Law ν) y ≠ cor2KernelY y} := fun y hy ↦ by
        by_cases h : y ∈ {y | condY (cor2Law ν) y ≠ cor2KernelY y}
        · exact Or.inr h
        · exact Or.inl ⟨hy, h⟩
      exact hJ_pos.ne' (measure_mono_null hJsub (measure_union_null h0 hnull))
    exact lt_of_lt_of_le hpos_diff (measure_mono hsub)
  have hess : ∀ A : Set ℝ, MeasurableSet A → 0 < (cor2Law ν).fst A →
      essSup (fun y ↦ condY (cor2Law ν) y A) (cor2Law ν).snd = 1 := by
    intro A hA hA_pos
    refine le_antisymm (essSup_le_of_ae_le _ (ae_of_all _ fun _ ↦ prob_le_one)) ?_
    by_contra hlt; push Not at hlt
    set e := essSup (fun y ↦ condY (cor2Law ν) y A) (cor2Law ν).snd
    have he_ne_top : e ≠ ⊤ := (hlt.trans ENNReal.one_lt_top).ne
    have hr_lt : e.toReal < 1 := by
      rw [← ENNReal.toReal_one]
      exact (ENNReal.toReal_lt_toReal he_ne_top ENNReal.one_ne_top).mpr hlt
    set m : ℝ := max (1 / 2) e.toReal
    have hm_lt : m < 1 := max_lt (by norm_num) hr_lt
    set δ : ℝ := (m + 1) / 2
    have hδ_mem : δ ∈ Ioo (1 / 2 : ℝ) 1 :=
      ⟨by dsimp only [δ]; linarith [le_max_left (1 / 2 : ℝ) e.toReal], by dsimp only [δ]; linarith⟩
    have hess_lt_δ : e < ENNReal.ofReal δ := by
      rw [← ENNReal.ofReal_toReal he_ne_top]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [hδ_mem.1])).mpr
        (by dsimp only [δ]; linarith [le_max_right (1 / 2 : ℝ) e.toReal])
    have hae_le : ∀ᵐ y ∂(cor2Law ν).snd, condY (cor2Law ν) y A ≤ ENNReal.ofReal δ :=
      (ENNReal.ae_le_essSup _).mono fun _ hy ↦ hy.trans hess_lt_δ.le
    have hnull : (cor2Law ν).snd {y | ENNReal.ofReal δ < condY (cor2Law ν) y A} = 0 := by
      rw [ae_iff] at hae_le; simpa only [not_le] using hae_le
    exact (hgt A hA hA_pos δ hδ_mem).ne' hnull
  have hRep : HasRep (cor2Law ν) := by
    refine hasRep_of_condYEssSupInf_gt_half (cor2Law ν) ?_
    have hset : {r : ℝ | ∃ A : Set ℝ, MeasurableSet A ∧ 0 < (cor2Law ν).fst A ∧
        r = (essSup (fun y ↦ condY (cor2Law ν) y A) (cor2Law ν).snd).toReal} = {1} := by
      ext r; simp only [mem_ofPred_eq, mem_singleton_iff]
      exact ⟨fun ⟨A, hA, hpos, hr⟩ ↦ by rw [hr, hess A hA hpos, ENNReal.toReal_one],
        fun hr ↦ ⟨univ, MeasurableSet.univ, by simp,
          by rw [hr, hess univ MeasurableSet.univ (by simp), ENNReal.toReal_one]⟩⟩
    rw [condYEssSupInf_def, hset, csInf_singleton]; norm_num
  exact ⟨hac, hgt, hess, hRep⟩

private noncomputable def expOneMeasure : Measure ℝ :=
  volume.withDensity (fun y ↦ (Ici (0 : ℝ)).indicator (fun y ↦ ENNReal.ofReal (Real.exp (-y))) y)

private lemma isProbabilityMeasure_expOneMeasure : IsProbabilityMeasure expOneMeasure := by
  refine ⟨?_⟩
  rw [expOneMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_indicator measurableSet_Ici, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
      (ae_of_all _ fun y ↦ (Real.exp_pos (-y)).le),
    integral_exp_neg_Ioi_zero, ENNReal.ofReal_one]

private lemma expOneMeasure_Icc_pos : ∀ a b : ℝ, 0 ≤ a → a < b → 0 < expOneMeasure (Icc a b) := by
  intro a b ha hab
  rw [expOneMeasure, withDensity_apply _ measurableSet_Icc]
  have hle : ENNReal.ofReal (Real.exp (-b)) * volume (Icc a b) ≤
      ∫⁻ y in Icc a b,
        (Ici (0 : ℝ)).indicator (fun y ↦ ENNReal.ofReal (Real.exp (-y))) y ∂volume := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono' measurableSet_Icc fun y ⟨hya, hyb⟩ ↦ ?_
    rw [indicator_of_mem (ha.trans hya)]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
  refine lt_of_lt_of_le ?_ hle
  rw [Real.volume_Icc]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'

/-- Corollary `\label{cor2}` (i): there exists a probability measure `π` on `ℝ × ℝ` that is
absolutely continuous with respect to Lebesgue measure on `ℝ × ℝ` and satisfies `(R)`. -/
theorem cor2_part_i :
    ∃ π : Measure (ℝ × ℝ), ∃ _ : IsProbabilityMeasure π, π ≪ volume ∧ HasRep π := by
  have : IsProbabilityMeasure expOneMeasure := isProbabilityMeasure_expOneMeasure
  obtain ⟨_, _, _, hRep⟩ := cor2Law_essSup_eq_one expOneMeasure expOneMeasure_Icc_pos
  have hν_ac : expOneMeasure ≪ (volume : Measure ℝ) := withDensity_absolutelyContinuous volume _
  have hπ_ac : cor2Law expOneMeasure ≪ (volume : Measure (ℝ × ℝ)) := by
    refine Measure.AbsolutelyContinuous.mk fun E hE hE0 ↦ ?_
    change ((volume : Measure ℝ).prod (volume : Measure ℝ)) E = 0 at hE0
    rw [Measure.prod_apply_symm hE] at hE0
    have hmeas_slice : Measurable (fun y : ℝ ↦ (volume : Measure ℝ) ((fun x ↦ (x, y)) ⁻¹' E)) :=
      measurable_measure_prodMk_right hE
    have hae_vol : ∀ᵐ y ∂(volume : Measure ℝ),
        (volume : Measure ℝ) ((fun x ↦ (x, y)) ⁻¹' E) = 0 :=
      (lintegral_eq_zero_iff hmeas_slice).mp hE0
    have hae_ν : ∀ᵐ y ∂expOneMeasure, (volume : Measure ℝ) ((fun x ↦ (x, y)) ⁻¹' E) = 0 :=
      hν_ac.ae_eq hae_vol
    rw [cor2Law_def, Measure.map_apply measurable_swap hE,
      Measure.compProd_apply (measurable_swap hE)]
    have hae_ker : ∀ᵐ y ∂expOneMeasure, cor2KernelY y (Prod.mk y ⁻¹' (Prod.swap ⁻¹' E)) = 0 := by
      filter_upwards [hae_ν] with y hy
      have hset : Prod.mk y ⁻¹' (Prod.swap ⁻¹' E) = (fun x ↦ (x, y)) ⁻¹' E := rfl
      rw [hset, cor2KernelY_apply, smul_apply, smul_eq_mul]
      have hle : volume.restrict (cor2Interval y) ((fun x ↦ (x, y)) ⁻¹' E) ≤
          volume ((fun x ↦ (x, y)) ⁻¹' E) := Measure.restrict_apply_le _ _
      rw [le_antisymm (hle.trans hy.le) zero_le, mul_zero]
    rw [lintegral_congr_ae hae_ker, lintegral_zero]
  exact ⟨cor2Law expOneMeasure, inferInstance, hπ_ac, hRep⟩

/-- Errata lemma for the proof of Corollary `\label{cor2}` (ii): the printed weights `2^{-m}`
indexed by `m ∈ ℕ` (with `0 ∈ ℕ`) sum to `2` rather than `1`. -/
theorem cor2_printed_weights_sum_eq_two : (∑' m : ℕ, ((2 : ℝ≥0∞)⁻¹ ^ m)) = 2 := by
  rw [ENNReal.tsum_geometric]
  have hsub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
      ← ENNReal.ofReal_sub _ (by positivity)]
    norm_num
  rw [hsub, inv_inv]

/-- Corollary `\label{cor2}` (ii): there exists a probability measure `π` on `ℝ × ℝ` whose first
marginal is absolutely continuous with respect to Lebesgue measure, whose second marginal is
discrete, and which satisfies `(R)`. -/
theorem cor2_part_ii :
    ∃ π : Measure (ℝ × ℝ), ∃ _ : IsProbabilityMeasure π,
      π.fst ≪ volume ∧ IsDiscreteMeasure π.snd ∧ HasRep π := by
  have : Nonempty {r : ℚ // (0 : ℚ) ≤ r} := ⟨⟨0, le_rfl⟩⟩
  obtain ⟨e, he_surj⟩ := exists_surjective_nat {r : ℚ // (0 : ℚ) ≤ r}
  set q : ℕ → ℝ := fun m ↦ ((e m : ℚ) : ℝ)
  set ν : Measure ℝ := Measure.sum fun m : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ (m + 1)) • Measure.dirac (q m)
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
    have hpow : (fun m : ℕ ↦ (2 : ℝ≥0∞)⁻¹ ^ (m + 1)) = fun m ↦ (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ ^ m := by
      ext m; rw [pow_succ, mul_comm]
    rw [hpow, ENNReal.tsum_mul_left, cor2_printed_weights_sum_eq_two,
      ENNReal.inv_mul_cancel (by simp) (by simp)]
  have hν_pos : ∀ a b : ℝ, 0 ≤ a → a < b → 0 < ν (Icc a b) := by
    intro a b ha hab
    obtain ⟨r, har, hrb⟩ := exists_rat_btwn hab
    have hr_nn : (0 : ℚ) ≤ r := by exact_mod_cast (ha.trans har.le)
    obtain ⟨m, hm⟩ := he_surj ⟨r, hr_nn⟩
    have hqm : q m = (r : ℝ) := by simp [q, hm]
    rw [Measure.sum_apply _ measurableSet_Icc]
    refine lt_of_lt_of_le ?_ (le_tsum (f := fun k ↦
      (((2 : ℝ≥0∞)⁻¹ ^ (k + 1)) • Measure.dirac (q k)) (Icc a b)) m)
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Icc,
      indicator_of_mem (show q m ∈ Icc a b from ⟨hqm ▸ har.le, hqm ▸ hrb.le⟩),
      Pi.one_apply, mul_one]
    exact ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) _
  obtain ⟨hfst_ac, _, _, hRep⟩ := cor2Law_essSup_eq_one ν hν_pos
  have hdisc : IsDiscreteMeasure (cor2Law ν).snd := by
    rw [isDiscreteMeasure_def, cor2Law_snd ν]
    refine ⟨range q, countable_range q, ?_⟩
    rw [Measure.sum_apply _ (countable_range q).measurableSet.compl]
    refine tsum_eq_zero_iff.mpr fun m ↦ ?_
    rw [smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (countable_range q).measurableSet.compl,
      indicator_of_notMem (by simp), mul_zero]
  exact ⟨cor2Law ν, inferInstance, hfst_ac.trans Measure.restrict_le_self.absolutelyContinuous,
    hdisc, hRep⟩

end Corollary2Construction

section BallImageSeparationRemark

/-- Remark following Proposition `\label{corball}`: assertion (i) of Proposition `\label{corball}`
is not equivalent to (ii) or (iii), and `T(ball 0 1) = ball 0 1` is not equivalent to
`T(closedBall 0 1) = closedBall 0 1`. -/
theorem exists_measure_openBall_eq_not_closedBall_eq :
    ∃ π : Measure (ℝ × ℝ), ∃ _ : IsProbabilityMeasure π,
      (∀ A : Set ℝ, MeasurableSet A → 0 < π.fst A →
        essSup (fun y ↦ condY π y A) π.snd = 1) ∧
      condExpOp π '' Metric.ball 0 1 = Metric.ball 0 1 ∧
      ¬ (∀ A : Set ℝ, MeasurableSet A → 0 < π.fst A →
        0 < π.snd {y | condY π y A = 1}) ∧
      ¬ HasRepPlus π ∧
      condExpOp π '' Metric.closedBall 0 1 ≠ Metric.closedBall 0 1 := by
  have : IsProbabilityMeasure expOneMeasure := isProbabilityMeasure_expOneMeasure
  set π : Measure (ℝ × ℝ) := cor2Law expOneMeasure
  obtain ⟨hfst_ac, _, hess, _⟩ := cor2Law_essSup_eq_one expOneMeasure expOneMeasure_Icc_pos
  have hopen : condExpOp π '' Metric.ball 0 1 = Metric.ball 0 1 := (corball_ii_iff_iii π).mp hess
  have hD0 : π.snd (diracSet π) = 0 := by
    have hae_notD : ∀ᵐ y ∂π.snd, y ∉ diracSet π := by
      rw [cor2Law_snd expOneMeasure]
      filter_upwards [cor2Law_condY_ae expOneMeasure] with y hy hyD
      obtain ⟨z, hz⟩ := (mem_diracSet_iff π).mp hyD
      have h0 : cor2KernelY y {z} = 0 := by
        rw [cor2KernelY_apply, smul_apply, smul_eq_mul]
        have hle : volume.restrict (cor2Interval y) {z} ≤ volume {z} :=
          Measure.restrict_apply_le _ _
        rw [le_antisymm (hle.trans (by simp)) zero_le, mul_zero]
      rw [← hy, hz, Measure.dirac_apply' _ (measurableSet_singleton z)] at h0; simp at h0
    exact measure_mono_null (t := {y | ¬ y ∉ diracSet π}) (fun _ hy h ↦ h hy) (ae_iff.mp hae_notD)
  have hcondX_D0 : ∀ᵐ x ∂π.fst, condX π x (diracSet π) = 0 := by
    rw [snd_eq_lintegral_condX π (measurableSet_diracSet π)] at hD0
    exact (lintegral_eq_zero_iff
      (Kernel.measurable_coe (condX π) (measurableSet_diracSet π))).mp hD0
  have hC_pos : 0 < π.fst (nonAtomicZeroDiracSet π) := by
    have hae_C : ∀ᵐ x ∂π.fst, x ∈ nonAtomicZeroDiracSet π := by
      filter_upwards [hcondX_D0] with x hx
      rw [mem_nonAtomicZeroDiracSet_iff]
      exact ⟨(hfst_ac.trans Measure.restrict_le_self.absolutelyContinuous) (by simp), hx⟩
    have hC1 : π.fst (nonAtomicZeroDiracSet π) = 1 := by
      have hadd := measure_add_measure_compl (μ := π.fst) (measurableSet_nonAtomicZeroDiracSet π)
      rwa [show π.fst (nonAtomicZeroDiracSet π)ᶜ = 0 from ae_iff.mp hae_C,
        add_zero, measure_univ] at hadd
    rw [hC1]; exact zero_lt_one
  set B : Set ℝ := {y ∈ (diracSet π)ᶜ | condY π y (nonAtomicZeroDiracSet π) = 1}
  have hB_mono : ∀ᵐ y ∂π.snd, y ∈ B →
      ∃ a b : ℝ, a < b ∧ StrictMonoOn (ProbabilityTheory.cdf (condY π y)) (Icc a b) := by
    rw [cor2Law_snd expOneMeasure]
    filter_upwards [cor2Law_condY_ae expOneMeasure] with y hy _
    refine ⟨cor2Left y, cor2Right y, cor2Left_lt_cor2Right y, fun u hu v hv huv ↦ ?_⟩
    rw [hy, ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real]
    have hdiff : Iic v \ Iic u = Ioc u v := by ext z; simp
    have hIoc_pos : 0 < (cor2KernelY y).real (Ioc u v) := by
      rw [Measure.real, cor2KernelY_apply, smul_apply, smul_eq_mul,
        Measure.restrict_apply measurableSet_Ioc, cor2Interval_eq_Icc,
        inter_eq_left.mpr (Ioc_subset_Icc_self.trans (Icc_subset_Icc hu.1 hv.2))]
      refine ENNReal.toReal_pos ?_ (ENNReal.mul_ne_top
        (ENNReal.inv_ne_top.mpr (cor2Interval_eq_Icc y ▸ (volume_cor2Interval_pos y).ne'))
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
      rw [Real.volume_Ioc]
      exact (ENNReal.mul_pos
        (ENNReal.inv_ne_zero.mpr (cor2Interval_eq_Icc y ▸ volume_cor2Interval_ne_top y))
        (ENNReal.ofReal_pos.mpr (sub_pos.mpr huv)).ne').ne'
    have hsub_eq : (cor2KernelY y).real (Iic v) - (cor2KernelY y).real (Iic u) =
        (cor2KernelY y).real (Ioc u v) := by
      rw [← hdiff, Measure.real, Measure.real, Measure.real,
        measure_sdiff (Iic_subset_Iic.mpr huv.le) measurableSet_Iic.nullMeasurableSet
          (measure_ne_top _ _),
        ENNReal.toReal_sub_of_le (measure_mono (Iic_subset_Iic.mpr huv.le)) (measure_ne_top _ _)]
    linarith
  obtain ⟨A, hA_sub, hA_meas, hA_pos, hA_lt⟩ :=
    exists_subset_condY_lt_one_of_strictMonoOn_cdf π Subset.rfl
      (measurableSet_nonAtomicZeroDiracSet π) hC_pos (B := B) hB_mono
  have hnot_i : ¬ (∀ A : Set ℝ, MeasurableSet A → 0 < π.fst A →
      0 < π.snd {y | condY π y A = 1}) := by
    intro hall
    have hae_lt : ∀ᵐ y ∂π.snd, condY π y A < 1 := by
      filter_upwards [compl_mem_ae_iff.mpr hD0, hA_lt] with y hyDc hyB
      by_cases hC1 : condY π y (nonAtomicZeroDiracSet π) = 1
      · exact hyB ⟨hyDc, hC1⟩
      · exact (measure_mono hA_sub).trans_lt (lt_of_le_of_ne prob_le_one hC1)
    have hnull : π.snd {y | condY π y A = 1} = 0 :=
      measure_mono_null (t := {y | ¬ condY π y A < 1}) (fun y hy hlt ↦ hlt.ne hy) (ae_iff.mp hae_lt)
    exact (hall A hA_meas hA_pos).ne' hnull
  have hnotR : ¬ HasRepPlus π := fun hR ↦
    hnot_i fun A hA hA_pos ↦ snd_condY_eq_one_pos_of_hasRepPlus_all π hR hA hA_pos
  have hnotClosed : condExpOp π '' Metric.closedBall 0 1 ≠ Metric.closedBall 0 1 := fun hcl ↦
    hnotR (((hasRepPlus_tfae_closedBall π).out 1 3).mpr hcl)
  exact ⟨π, inferInstance, hess, hopen, hnot_i, hnotR, hnotClosed⟩

end BallImageSeparationRemark

end Papers.arxiv_2508_02416
