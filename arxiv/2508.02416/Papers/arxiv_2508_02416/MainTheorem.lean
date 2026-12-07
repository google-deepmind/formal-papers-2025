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
public import Papers.arxiv_2508_02416.Preliminary
public import Papers.arxiv_2508_02416.Mixing
public import Papers.arxiv_2508_02416.Accumulation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.RadonNikodym

/-!
# Main Sufficient Condition for Non-Representability and Its Corollaries

Combines the three conditional mass reduction mechanisms (strictly increasing CDF on an interval,
common absolutely continuous component with a fixed diffuse probability measure, and interior CDF
values in a set with countable closure) into the main theorem characterizing failure of `(R_+)` on
the non-atomic zero-Dirac set `C`, together with its Lebesgue-density, equivalence, discrete
marginal, and diffuse absolutely continuous restriction corollaries.

## Main declarations

* `Papers.arxiv_2508_02416.not_hasRepPlus_of_mainsuffisant`: main sufficient condition ensuring
  `μ(C) > 0 → ¬ HasRepPlus π`.
* `Papers.arxiv_2508_02416.not_hasRepPlus_of_ae_not_mutuallySingular_volume`: failure of `(R_+)`
  when `condY π y` has a non-zero Lebesgue-absolutely-continuous component `π.snd`-a.e.
* `Papers.arxiv_2508_02416.not_hasRepPlus_of_ac_volume_prod`,
  `Papers.arxiv_2508_02416.not_hasRepPlus_of_density_euclidean`: failure of `(R_+)` when `π` is
  absolutely continuous with respect to Lebesgue measure on `ℝ × (Fin d → ℝ)` or
  `ℝ × EuclideanSpace ℝ (Fin d)`.
* `Papers.arxiv_2508_02416.hasDiracCond_iff_hasRepPlus_of_mainsuffisant`: equivalence
  `(D) ↔ (R_+)` under the hypotheses of the main sufficient condition.
* `Papers.arxiv_2508_02416.hasDiracCond_iff_hasRepPlus_of_discrete_snd`: equivalence
  `(D) ↔ (R_+)` when the second marginal `ν` is discrete.
* `Papers.arxiv_2508_02416.fst_equiv_map_diracCenter_restrict_diracSet`,
  `Papers.arxiv_2508_02416.isDiscreteMeasure_fst_of_discrete_snd_of_hasRepPlus`: mutual absolute
  continuity of `μ` and `φ_#(1_D ν)` under `(D)` and discreteness of `μ` when `ν` is discrete and
  `(R_+)` holds.
* `Papers.arxiv_2508_02416.not_hasRepPlus_of_ac_fst_on_diffuse_subset`: failure of `(R_+)` when
  `condY π y` restricted to a positive-measure diffuse Borel set `Ã` is `π.snd`-a.e. absolutely
  continuous with respect to `μ`.

## Source correspondence

Corresponds to Theorem `\label{mainsuffisant}`, Corollaries `\label{Lebesguedensity}`, Remark
`\label{munudiscrete}`, the proof of Theorem
`\label{mainsuffisant}` in Section 2.3, and the remark preceding the uniform-integrability
proposition in Section 3 of `arXiv:2508.02416v2`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2508_02416

section MainSufficientCondition

variable {𝒴 : Type*} [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]

private lemma exists_prob_ac_iff_not_mutuallySingular (ρ η : Measure ℝ)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure η] :
    (∃ γ : Measure ℝ, IsProbabilityMeasure γ ∧ γ ≪ ρ ∧ γ ≪ η) ↔ ¬ (ρ ⟂ₘ η) := by
  constructor
  · rintro ⟨γ, _, hγρ, hγη⟩ hsing
    obtain ⟨S, hS_meas, hρ0, hη0⟩ := hsing
    have h1 : γ S = 0 := hγρ hρ0
    have h2 : γ Sᶜ = 0 := hγη hη0
    have htot : γ univ = 0 := by
      rw [← union_compl_self S, measure_union disjoint_compl_right hS_meas.compl, h1, h2,
        add_zero]
    simp at htot
  · intro hns
    set μac : Measure ℝ := η.withDensity (ρ.rnDeriv η)
    have hμac_le : μac ≤ ρ := by
      rw [← Measure.rnDeriv_add_singularPart ρ η]
      exact Measure.le_add_right le_rfl
    have hμac_ne0 : μac ≠ 0 := by
      intro h0
      apply hns
      have hsing_eq : ρ.singularPart η = ρ := by
        have h := Measure.rnDeriv_add_singularPart ρ η
        change μac + ρ.singularPart η = ρ at h
        rwa [h0, zero_add] at h
      rw [← hsing_eq]
      exact Measure.mutuallySingular_singularPart ρ η
    have huniv_ne0 : μac univ ≠ 0 := fun h0 ↦ hμac_ne0 (Measure.measure_univ_eq_zero.mp h0)
    have huniv_ne_top : μac univ ≠ ⊤ :=
      ne_top_of_le_ne_top (measure_ne_top ρ univ) (hμac_le univ)
    set γ : Measure ℝ := (μac univ)⁻¹ • μac
    have hγ_prob : IsProbabilityMeasure γ := by
      refine ⟨?_⟩
      simp only [γ, smul_apply, smul_eq_mul]
      exact ENNReal.inv_mul_cancel huniv_ne0 huniv_ne_top
    have hγρ : γ ≪ ρ := by
      refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
      have h0 : μac s = 0 := le_antisymm ((hμac_le s).trans hs.le) zero_le
      simp [γ, h0]
    have hγη : γ ≪ η := by
      refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
      have h0 : μac s = 0 := withDensity_absolutelyContinuous η (ρ.rnDeriv η) hs
      simp [γ, h0]
    exact ⟨γ, hγ_prob, hγρ, hγη⟩

omit [StandardBorelSpace 𝒴] [Nonempty 𝒴] in
private lemma exists_int_Ioc_inter_pos (π : Measure (ℝ × 𝒴))
    {ε : ℝ} (hε : 0 < ε) {S : Set ℝ} (hS_pos : 0 < π.fst S) :
    ∃ k : ℤ, 0 < π.fst (Ioc ((k : ℝ) * ε) (((k : ℝ) + 1) * ε) ∩ S) := by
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
  by_contra hall
  push Not at hall
  have h0 : π.fst S = 0 := measure_mono_null hcover <| measure_iUnion_null fun k ↦
    le_antisymm (hall k) zero_le
  exact hS_pos.ne' h0

/-- Main sufficient condition for non-representability: if there exist `ε > 0`, a diffuse
probability measure `η` on `ℝ`, and a set `X ⊆ ℝ` with countable closure such that `π.snd`-a.e. on
`{y ∈ D_ε ∩ Dᶜ | π_{Y=y}(C) = 1}` either `cdf (condY π y)` is strictly increasing on a
non-degenerate interval, `condY π y` shares an absolutely continuous probability measure with `η`,
or `cdf (condY π y)` takes an interior value in `(0, 1)` at some point of `X`, then `μ(C) > 0`
implies `¬ HasRepPlus π`. -/
theorem not_hasRepPlus_of_mainsuffisant
    (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    {ε : ℝ} (hε : 0 < ε)
    (η : Measure ℝ) [IsProbabilityMeasure η] [NullSingletonClass η]
    (X : Set ℝ) (hX : (closure X).Countable)
    (hcond : ∀ᵐ y ∂π.snd, y ∈ smallSupportSet π ε ∩ (diracSet π)ᶜ →
      condY π y (nonAtomicZeroDiracSet π) = 1 →
        (∃ a b : ℝ, a < b ∧ StrictMonoOn (ProbabilityTheory.cdf (condY π y)) (Icc a b)) ∨
        (∃ γ : Measure ℝ, IsProbabilityMeasure γ ∧ γ ≪ condY π y ∧ γ ≪ η) ∨
        (∃ x ∈ X, 0 < ProbabilityTheory.cdf (condY π y) x ∧
          ProbabilityTheory.cdf (condY π y) x < 1))
    (hC_pos : 0 < π.fst (nonAtomicZeroDiracSet π)) :
    ¬ HasRepPlus π := by
  classical
  intro hR
  set C : Set ℝ := nonAtomicZeroDiracSet π
  have hC_meas : MeasurableSet C := measurableSet_nonAtomicZeroDiracSet π
  have hDε_meas : MeasurableSet (smallSupportSet π ε) := measurableSet_smallSupportSet π hε
  have hDc_meas : MeasurableSet (diracSet π)ᶜ := (measurableSet_diracSet π).compl
  have hC1_meas : MeasurableSet {y : 𝒴 | condY π y C = 1} :=
    (Kernel.measurable_coe (condY π) hC_meas) (measurableSet_singleton 1)
  -- Step 0: localize `C` to an interval `(kε, (k+1)ε]` of positive `μ`-measure.
  obtain ⟨k, hk_pos⟩ := exists_int_Ioc_inter_pos π hε hC_pos
  set A₀ : Set ℝ := Ioc ((k : ℝ) * ε) (((k : ℝ) + 1) * ε) ∩ C
  have hA₀_sub : A₀ ⊆ C := inter_subset_right
  have hA₀_meas : MeasurableSet A₀ := measurableSet_Ioc.inter hC_meas
  have hA₀_lt_outside_Dε : ∀ y, y ∉ smallSupportSet π ε → condY π y A₀ < 1 := by
    intro y hy
    refine lt_of_le_of_ne prob_le_one fun h1 ↦ hy ?_
    rw [mem_smallSupportSet_iff]
    refine ⟨(k : ℝ) * ε, le_antisymm prob_le_one ?_⟩
    have hIoc : Ioc ((k : ℝ) * ε) ((k : ℝ) * ε + ε) = Ioc ((k : ℝ) * ε) (((k : ℝ) + 1) * ε) := by
      congr 1; ring
    rw [hIoc]
    exact h1 ▸ measure_mono inter_subset_left
  -- Step 1: reduce mass on the strictly-increasing-CDF locus `B₁`.
  set P₁ : Set 𝒴 := {y : 𝒴 |
    ∃ a b : ℝ, a < b ∧ StrictMonoOn (ProbabilityTheory.cdf (condY π y)) (Icc a b)}
  set B₁ : Set 𝒴 := (smallSupportSet π ε ∩ (diracSet π)ᶜ) ∩ {y : 𝒴 | condY π y C = 1} ∩ P₁
  set B₁' : Set 𝒴 := B₁ ∩ {y : 𝒴 | condY π y A₀ = 1}
  obtain ⟨A₁, hA₁_sub, hA₁_meas, hA₁_pos, hA₁_lt'⟩ :=
    exists_subset_condY_lt_one_of_strictMonoOn_cdf π hA₀_sub hA₀_meas hk_pos
      (B := B₁') (Filter.Eventually.of_forall fun y hy ↦ hy.1.2)
  have hA₁_lt : ∀ᵐ y ∂π.snd, y ∈ B₁ → condY π y A₁ < 1 := by
    filter_upwards [hA₁_lt'] with y hy hyB₁
    by_cases h1 : condY π y A₀ = 1
    · exact hy ⟨hyB₁, h1⟩
    · exact (measure_mono hA₁_sub).trans_lt (lt_of_le_of_ne prob_le_one h1)
  -- Step 2: reduce mass on the common-a.c.-component locus `B₂`.
  set P₂ : Set 𝒴 := {y : 𝒴 | ∃ γ : Measure ℝ, IsProbabilityMeasure γ ∧ γ ≪ condY π y ∧ γ ≪ η}
  have hP₂_meas : MeasurableSet P₂ := by
    have heq : P₂ = {y : 𝒴 | condY π y ⟂ₘ Kernel.const 𝒴 η y}ᶜ := by
      ext y
      simp only [P₂, mem_ofPred_eq, mem_compl_iff, Kernel.const_apply]
      exact exists_prob_ac_iff_not_mutuallySingular (condY π y) η
    rw [heq]
    exact (Kernel.measurableSet_mutuallySingular (condY π) (Kernel.const 𝒴 η)).compl
  set B₂ : Set 𝒴 := (smallSupportSet π ε ∩ (diracSet π)ᶜ) ∩ {y : 𝒴 | condY π y C = 1} ∩ P₂
  have hB₂_meas : MeasurableSet B₂ := ((hDε_meas.inter hDc_meas).inter hC1_meas).inter hP₂_meas
  set B₂' : Set 𝒴 := B₂ ∩ {y : 𝒴 | condY π y A₁ = 1}
  have hB₂'_meas : MeasurableSet B₂' :=
    hB₂_meas.inter ((Kernel.measurable_coe (condY π) hA₁_meas) (measurableSet_singleton 1))
  let γ : 𝒴 → Measure ℝ := fun y ↦
    if h : ∃ γ' : Measure ℝ, IsProbabilityMeasure γ' ∧ γ' ≪ condY π y ∧ γ' ≪ η then
      h.choose
    else η
  have hγ_prob : ∀ y, IsProbabilityMeasure (γ y) := fun y ↦ by
    dsimp only [γ]
    split_ifs with h
    · exact h.choose_spec.1
    · infer_instance
  have hB₂'_ac : ∀ᵐ y ∂π.snd, y ∈ B₂' → γ y ≪ condY π y ∧ γ y ≪ η :=
    Filter.Eventually.of_forall fun y hy ↦ by
      have h : ∃ γ' : Measure ℝ, IsProbabilityMeasure γ' ∧ γ' ≪ condY π y ∧ γ' ≪ η := hy.1.2
      dsimp only [γ]
      split_ifs
      exact h.choose_spec.2
  obtain ⟨A₂, hA₂_sub, hA₂_meas, hA₂_pos, hA₂_lt'⟩ :=
    exists_subset_condY_lt_one_of_ac π η γ (hA₁_sub.trans hA₀_sub) hA₁_meas hA₁_pos hB₂'_meas
      hB₂'_ac
  have hA₂_lt : ∀ᵐ y ∂π.snd, y ∈ B₂ → condY π y A₂ < 1 := by
    filter_upwards [hA₂_lt'] with y hy hyB₂
    by_cases h1 : condY π y A₁ = 1
    · exact hy ⟨hyB₂, h1⟩
    · exact (measure_mono hA₂_sub).trans_lt (lt_of_le_of_ne prob_le_one h1)
  -- Step 3: reduce mass on the interior-CDF-in-`X` locus `B₃`.
  set P₃ : Set 𝒴 := {y : 𝒴 | ∃ x ∈ X, 0 < ProbabilityTheory.cdf (condY π y) x ∧
    ProbabilityTheory.cdf (condY π y) x < 1}
  set B₃ : Set 𝒴 := (smallSupportSet π ε ∩ (diracSet π)ᶜ) ∩ {y : 𝒴 | condY π y C = 1} ∩ P₃
  set B₃' : Set 𝒴 := B₃ ∩ {y : 𝒴 | condY π y A₂ = 1}
  obtain ⟨A, hA_sub, hA_meas, hA_pos, hA_lt'⟩ :=
    exists_subset_condY_lt_one_of_countable_closure π hX
      hA₂_meas hA₂_pos (B := B₃') (Filter.Eventually.of_forall fun y hy ↦ hy.1.2)
  have hA_lt : ∀ᵐ y ∂π.snd, y ∈ B₃ → condY π y A < 1 := by
    filter_upwards [hA_lt'] with y hy hyB₃
    by_cases h1 : condY π y A₂ = 1
    · exact hy ⟨hyB₃, h1⟩
    · exact (measure_mono hA_sub).trans_lt (lt_of_le_of_ne prob_le_one h1)
  -- Combine Steps 0–3 to contradict the necessary condition on `Dᶜ`.
  have hA_sub_A₁ : A ⊆ A₁ := hA_sub.trans hA₂_sub
  have hA_sub_A₀ : A ⊆ A₀ := hA_sub_A₁.trans hA₁_sub
  have hA_sub_C : A ⊆ C := hA_sub_A₀.trans hA₀_sub
  have hA_sub_Z : A ⊆ {x | condX π x (diracSet π) = 0} := fun x hx ↦
    ((mem_nonAtomicZeroDiracSet_iff π).mp (hA_sub_C hx)).2
  have hcn := snd_condY_eq_one_pos_of_hasRepPlus π hR hA_meas hA_sub_Z hA_pos
  have hae_lt : ∀ᵐ y ∂π.snd, y ∈ (diracSet π)ᶜ → condY π y A < 1 := by
    filter_upwards [hcond, hA₁_lt, hA₂_lt, hA_lt] with y hyc hy1 hy2 hy3 hyDc
    by_cases hyDε : y ∈ smallSupportSet π ε
    · by_cases hyC : condY π y C = 1
      · rcases hyc ⟨hyDε, hyDc⟩ hyC with h1 | h2 | h3
        · exact (measure_mono hA_sub_A₁).trans_lt (hy1 ⟨⟨⟨hyDε, hyDc⟩, hyC⟩, h1⟩)
        · exact (measure_mono hA_sub).trans_lt (hy2 ⟨⟨⟨hyDε, hyDc⟩, hyC⟩, h2⟩)
        · exact hy3 ⟨⟨⟨hyDε, hyDc⟩, hyC⟩, h3⟩
      · exact (measure_mono hA_sub_C).trans_lt (lt_of_le_of_ne prob_le_one hyC)
    · exact (measure_mono hA_sub_A₀).trans_lt (hA₀_lt_outside_Dε y hyDε)
  have hnull : π.snd {y ∈ (diracSet π)ᶜ | condY π y A = 1} = 0 := by
    have hsub : {y ∈ (diracSet π)ᶜ | condY π y A = 1} ⊆
        {y | ¬ (y ∈ (diracSet π)ᶜ → condY π y A < 1)} := fun y hy h ↦ (h hy.1).ne hy.2
    exact measure_mono_null hsub (ae_iff.mp hae_lt)
  exact hcn.ne' hnull

/-- Under the hypotheses of the main sufficient condition, `(D)` is equivalent to `(R_+)`. -/
theorem hasDiracCond_iff_hasRepPlus_of_mainsuffisant
    (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    {ε : ℝ} (hε : 0 < ε)
    (η : Measure ℝ) [IsProbabilityMeasure η] [NullSingletonClass η]
    (X : Set ℝ) (hX : (closure X).Countable)
    (hcond : ∀ᵐ y ∂π.snd, y ∈ smallSupportSet π ε ∩ (diracSet π)ᶜ →
      condY π y (nonAtomicZeroDiracSet π) = 1 →
        (∃ a b : ℝ, a < b ∧ StrictMonoOn (ProbabilityTheory.cdf (condY π y)) (Icc a b)) ∨
        (∃ γ : Measure ℝ, IsProbabilityMeasure γ ∧ γ ≪ condY π y ∧ γ ≪ η) ∨
        (∃ x ∈ X, 0 < ProbabilityTheory.cdf (condY π y) x ∧
          ProbabilityTheory.cdf (condY π y) x < 1)) :
    HasDiracCond π ↔ HasRepPlus π := by
  constructor
  · exact hasRepPlus_of_hasDiracCond π
  · intro hR
    have hC0 : π.fst (nonAtomicZeroDiracSet π) = 0 := by
      by_contra hne
      exact not_hasRepPlus_of_mainsuffisant π hε η X hX hcond (pos_iff_ne_zero.mpr hne) hR
    exact (hasDiracCond_iff_hasRepPlus_of_fst_nonAtomicZeroDiracSet_eq_zero π hC0).mpr hR

end MainSufficientCondition

section LebesgueDensityCorollaries

variable {𝒴 : Type*} [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]

/-- If `π.snd`-a.e. the conditional law `condY π y` is not mutually singular with Lebesgue measure
on `ℝ` (equivalently, its Lebesgue-absolutely-continuous component is non-zero), then `(R_+)` does
not hold. -/
theorem not_hasRepPlus_of_ae_not_mutuallySingular_volume
    (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    (h : ∀ᵐ y ∂π.snd, ¬ (condY π y ⟂ₘ (volume : Measure ℝ))) :
    ¬ HasRepPlus π := by
  set η : Measure ℝ := gaussianReal 0 1
  have hη_noAtoms : NullSingletonClass η := nullSingletonClass_gaussianReal one_ne_zero
  have hη_ac_vol : η ≪ (volume : Measure ℝ) := gaussianReal_absolutelyContinuous 0 one_ne_zero
  have hvol_ac_η : (volume : Measure ℝ) ≪ η := gaussianReal_absolutelyContinuous' 0 one_ne_zero
  -- First show `ν(D) = 0` since every Dirac measure is mutually singular with `volume`.
  have hD0 : π.snd (diracSet π) = 0 := by
    have hsub : diracSet π ⊆ {y : 𝒴 | condY π y ⟂ₘ (volume : Measure ℝ)} := by
      intro y hy
      obtain ⟨x, hx⟩ := (mem_diracSet_iff π).mp hy
      rw [mem_ofPred_eq, hx]
      exact mutuallySingular_dirac x volume
    have hnull : π.snd {y : 𝒴 | condY π y ⟂ₘ (volume : Measure ℝ)} = 0 := by
      simpa [ae_iff] using h
    exact measure_mono_null hsub hnull
  have hcondX_D0 : ∀ᵐ x ∂π.fst, condX π x (diracSet π) = 0 := by
    rw [snd_eq_lintegral_condX π (measurableSet_diracSet π)] at hD0
    exact (lintegral_eq_zero_iff (Kernel.measurable_coe (condX π) (measurableSet_diracSet π))).mp
      hD0
  -- Next show `μ` is not discrete, hence `μ(C) > 0`.
  set S : Set ℝ := {x : ℝ | 0 < π.fst {x}}
  have hS_cnt : S.Countable := by
    have hcnt := Measure.countable_meas_level_set_pos (μ := π.fst) (g := id) measurable_id
    convert hcnt using 1
    ext x
    have hs : ({x} : Set ℝ) = {a : ℝ | id a = x} := by ext a; simp
    simp only [S, mem_ofPred_eq, hs]
  have hS_meas : MeasurableSet S := hS_cnt.measurableSet
  have hSc_pos : 0 < π.fst Sᶜ := by
    rw [pos_iff_ne_zero]
    intro hSc0
    rw [fst_eq_lintegral_condY π hS_meas.compl] at hSc0
    have hae_Sc0 : ∀ᵐ y ∂π.snd, condY π y Sᶜ = 0 :=
      (lintegral_eq_zero_iff (Kernel.measurable_coe (condY π) hS_meas.compl)).mp hSc0
    have hvol_S0 : (volume : Measure ℝ) S = 0 := hS_cnt.measure_zero volume
    have hfalse : ∀ᵐ y ∂π.snd, False := by
      filter_upwards [h, hae_Sc0] with y hns hySc
      exact hns ⟨Sᶜ, hS_meas.compl, hySc, by simpa using hvol_S0⟩
    rw [ae_iff] at hfalse
    simp at hfalse
  have hC_pos : 0 < π.fst (nonAtomicZeroDiracSet π) := by
    have hsub : Sᶜ ⊆ nonAtomicZeroDiracSet π ∪ {x : ℝ | condX π x (diracSet π) ≠ 0} := by
      intro x hx
      by_cases hD : condX π x (diracSet π) = 0
      · left
        rw [mem_nonAtomicZeroDiracSet_iff]
        refine ⟨?_, hD⟩
        simp only [S, mem_compl_iff, mem_ofPred_eq, not_lt] at hx
        exact le_antisymm hx zero_le
      · exact Or.inr hD
    rw [pos_iff_ne_zero]
    intro hC0
    have hzero : π.fst Sᶜ = 0 :=
      measure_mono_null hsub (measure_union_null hC0 (ae_iff.mp hcondX_D0))
    exact hSc_pos.ne' hzero
  -- Apply the main sufficient condition with `ε = 1`, `η = gaussianReal 0 1`, and `X = ∅`.
  refine not_hasRepPlus_of_mainsuffisant π zero_lt_one η ∅ (by simp) ?_ hC_pos
  filter_upwards [h] with y hns _ _
  refine Or.inr (Or.inl ?_)
  rw [exists_prob_ac_iff_not_mutuallySingular]
  intro hsing_η
  obtain ⟨E, hE_meas, hE_ρ, hE_η⟩ := hsing_η
  exact hns ⟨E, hE_meas, hE_ρ, hvol_ac_η hE_η⟩

private lemma not_hasRepPlus_of_ac_volume_prod_measure
    (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    (μY : Measure 𝒴) [SigmaFinite μY]
    (hac : π ≪ (volume : Measure ℝ).prod μY) :
    ¬ HasRepPlus π := by
  set η : Measure ℝ := gaussianReal 0 1
  have hη_ac_vol : η ≪ (volume : Measure ℝ) := gaussianReal_absolutelyContinuous 0 one_ne_zero
  have hvol_ac_η : (volume : Measure ℝ) ≪ η := gaussianReal_absolutelyContinuous' 0 one_ne_zero
  set κ : Kernel 𝒴 ℝ := condY π
  set κ' : Kernel 𝒴 ℝ := Kernel.const 𝒴 η
  set S : Set (𝒴 × ℝ) := Kernel.mutuallySingularSet κ κ'
  have hS_meas : MeasurableSet S := Kernel.measurableSet_mutuallySingularSet κ κ'
  have hslice_eq : ∀ y : 𝒴, Prod.mk y ⁻¹' S = Kernel.mutuallySingularSetSlice κ κ' y := by
    intro y
    ext x
    simp only [S, mem_preimage, ← Kernel.rnDeriv_eq_top_iff, Kernel.rnDeriv_eq_top_iff']
  have hprod0 : ((volume : Measure ℝ).prod μY) (Prod.swap ⁻¹' S) = 0 := by
    rw [Measure.prod_apply_symm (measurable_swap hS_meas)]
    have hinner : ∀ y : 𝒴, (volume : Measure ℝ) (Prod.mk y ⁻¹' S) = 0 := fun y ↦ by
      rw [hslice_eq y]
      exact hvol_ac_η (Kernel.measure_mutuallySingularSetSlice κ κ' y)
    change ∫⁻ y, (volume : Measure ℝ) (Prod.mk y ⁻¹' S) ∂μY = 0
    simp_rw [hinner, lintegral_zero]
  have hπ0 : π (Prod.swap ⁻¹' S) = 0 := hac hprod0
  have hcomp0 : (π.snd ⊗ₘ κ) S = 0 := by
    rw [condY_compProd π, Measure.map_apply measurable_swap hS_meas]
    exact hπ0
  rw [Measure.compProd_apply hS_meas] at hcomp0
  have hmeas_y : Measurable (fun y : 𝒴 ↦ κ y (Prod.mk y ⁻¹' S)) :=
    Kernel.measurable_kernel_prodMk_left hS_meas
  have hae0 : ∀ᵐ y ∂π.snd, κ y (Prod.mk y ⁻¹' S) = 0 :=
    (lintegral_eq_zero_iff hmeas_y).mp hcomp0
  refine not_hasRepPlus_of_ae_not_mutuallySingular_volume π ?_
  filter_upwards [hae0] with y hy
  rw [hslice_eq y, ← Kernel.singularPart_eq_zero_iff_measure_eq_zero κ κ' y,
    Kernel.singularPart_eq_zero_iff_absolutelyContinuous κ κ' y, Kernel.const_apply] at hy
  have hac_vol : condY π y ≪ (volume : Measure ℝ) := hy.trans hη_ac_vol
  intro hsing
  obtain ⟨E, hE_meas, hE1, hE2⟩ := hsing
  have hcompl : condY π y Eᶜ = 0 := hac_vol hE2
  have htot : condY π y univ = 0 := by
    rw [← union_compl_self E, measure_union disjoint_compl_right hE_meas.compl, hE1, hcompl,
      add_zero]
  simp at htot

/-- If `π` is a probability measure on `ℝ × (Fin d → ℝ)` that is absolutely continuous with
respect to Lebesgue measure, then `(R_+)` does not hold. -/
theorem not_hasRepPlus_of_ac_volume_prod {d : ℕ}
    (π : Measure (ℝ × (Fin d → ℝ))) [IsProbabilityMeasure π]
    (hac : π ≪ (volume : Measure (ℝ × (Fin d → ℝ)))) :
    ¬ HasRepPlus π :=
  not_hasRepPlus_of_ac_volume_prod_measure π (volume : Measure (Fin d → ℝ)) hac

/-- If `π` is a probability measure on `ℝ × EuclideanSpace ℝ (Fin d)` that is absolutely
continuous with respect to Lebesgue measure, then `(R_+)` does not hold. -/
theorem not_hasRepPlus_of_density_euclidean {d : ℕ}
    (π : Measure (ℝ × EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure π]
    (hac : π ≪ (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d)))) :
    ¬ HasRepPlus π :=
  not_hasRepPlus_of_ac_volume_prod_measure π (volume : Measure (EuclideanSpace ℝ (Fin d))) hac

end LebesgueDensityCorollaries

section DiscreteAndEquivalenceCorollaries

variable {𝒴 : Type*} [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]

/-- If the second marginal `π.snd` is discrete, then `(D)` is equivalent to `(R_+)`. -/
theorem hasDiracCond_iff_hasRepPlus_of_discrete_snd
    (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    (hdisc : IsDiscreteMeasure π.snd) :
    HasDiracCond π ↔ HasRepPlus π := by
  set N : Set ℝ := {x : ℝ | π.fst {x} = 0}
  have hS_cnt : {x : ℝ | 0 < π.fst {x}}.Countable := by
    have hcnt := Measure.countable_meas_level_set_pos (μ := π.fst) (g := id) measurable_id
    convert hcnt using 1
    ext x
    have hs : ({x} : Set ℝ) = {a : ℝ | id a = x} := by ext a; simp
    simp only [mem_ofPred_eq, hs]
  have hN_eq : N = {x : ℝ | 0 < π.fst {x}}ᶜ := by
    ext x; simp [N, pos_iff_ne_zero]
  have hN_meas : MeasurableSet N := by
    rw [hN_eq]; exact hS_cnt.measurableSet.compl
  by_cases hN0 : π.fst N = 0
  · refine hasDiracCond_iff_hasRepPlus_of_discrete_fst π ?_
    rw [isDiscreteMeasure_def]
    exact ⟨{x : ℝ | 0 < π.fst {x}}, hS_cnt, hN_eq ▸ hN0⟩
  · have hN_pos : 0 < π.fst N := pos_iff_ne_zero.mpr hN0
    set η : Measure ℝ := (π.fst N)⁻¹ • π.fst.restrict N
    have hη_prob : IsProbabilityMeasure η := by
      refine ⟨?_⟩
      simp only [η, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
      exact ENNReal.inv_mul_cancel hN0 (measure_ne_top _ _)
    have hη_noAtoms : NullSingletonClass η := by
      refine ⟨fun x ↦ ?_⟩
      simp only [η, smul_apply, smul_eq_mul,
        Measure.restrict_apply (measurableSet_singleton x)]
      by_cases hx : x ∈ N
      · have h0 : π.fst ({x} ∩ N) = 0 :=
          le_antisymm ((measure_mono inter_subset_left).trans hx.le) zero_le
        rw [h0, mul_zero]
      · have hemp : ({x} : Set ℝ) ∩ N = ∅ := by
          ext z; simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false,
            not_and]
          rintro rfl; exact hx
        rw [hemp, measure_empty, mul_zero]
    -- Show `π.snd`-a.e., `condY π y ≪ π.fst` using the discreteness of `π.snd`.
    obtain ⟨S, hS_cnt_Y, hS_compl⟩ := (isDiscreteMeasure_def π.snd).mp hdisc
    have hae_atom : ∀ᵐ y ∂π.snd, 0 < π.snd {y} := by
      rw [ae_iff]
      have hsub : {y : 𝒴 | ¬ 0 < π.snd {y}} ⊆ (S ∩ {y : 𝒴 | π.snd {y} = 0}) ∪ Sᶜ := by
        intro y hy
        by_cases hyS : y ∈ S
        · exact Or.inl ⟨hyS, le_antisymm (not_lt.mp hy) zero_le⟩
        · exact Or.inr hyS
      refine measure_mono_null hsub (measure_union_null ?_ hS_compl)
      have hcnt' : (S ∩ {y : 𝒴 | π.snd {y} = 0}).Countable := hS_cnt_Y.mono inter_subset_left
      rw [← biUnion_of_singleton (S ∩ {y : 𝒴 | π.snd {y} = 0}), measure_biUnion_null_iff hcnt']
      exact fun y hy ↦ hy.2
    have hae_ac_fst : ∀ᵐ y ∂π.snd, condY π y ≪ π.fst := by
      filter_upwards [hae_atom] with y hy
      refine Measure.AbsolutelyContinuous.mk fun A hA hA0 ↦ ?_
      rw [condY_apply_of_atom π hy.ne' hA]
      have hle : π (A ×ˢ {y}) ≤ π.fst A := by
        rw [Measure.fst_apply hA, ← prod_univ]
        exact measure_mono (prod_mono Subset.rfl (subset_univ _))
      rw [le_antisymm (hle.trans hA0.le) zero_le, mul_zero]
    -- Apply `hasDiracCond_iff_hasRepPlus_of_mainsuffisant` with `γ_y = condY π y`.
    refine hasDiracCond_iff_hasRepPlus_of_mainsuffisant π zero_lt_one η ∅ (by simp) ?_
    filter_upwards [hae_ac_fst] with y hac _ hyC
    refine Or.inr (Or.inl ⟨condY π y, inferInstance, Measure.AbsolutelyContinuous.rfl, ?_⟩)
    refine Measure.AbsolutelyContinuous.mk fun A hA hAη ↦ ?_
    have hC_sub_N : nonAtomicZeroDiracSet π ⊆ N := fun x hx ↦
      ((mem_nonAtomicZeroDiracSet_iff π).mp hx).1
    have hyN1 : condY π y N = 1 := le_antisymm prob_le_one (hyC ▸ measure_mono hC_sub_N)
    have hyNc0 : condY π y Nᶜ = 0 := by
      rw [prob_compl_eq_one_sub hN_meas, hyN1, tsub_self]
    have hinv_ne : (π.fst N)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)
    simp only [η, smul_apply, smul_eq_mul, Measure.restrict_apply hA, mul_eq_zero,
      hinv_ne, false_or] at hAη
    have h1 : condY π y (A ∩ N) = 0 := hac hAη
    have h2 : condY π y (A ∩ Nᶜ) = 0 :=
      le_antisymm ((measure_mono inter_subset_right).trans hyNc0.le) zero_le
    rw [← inter_union_compl A N,
      measure_union (Disjoint.mono inter_subset_right inter_subset_right disjoint_compl_right)
        (hA.inter hN_meas.compl), h1, h2, add_zero]

/-- Density identity and mutual absolute continuity under `(D)`: the pushforward of `1_D ν` under
`diracCenter π` has density `x ↦ π_{X=x}(D)` with respect to `μ`, and under `(D)` it is mutually
absolutely continuous with `μ`. -/
theorem fst_equiv_map_diracCenter_restrict_diracSet
    (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π] (hD : HasDiracCond π) :
    π.fst ≪ (π.snd.restrict (diracSet π)).map (diracCenter π) ∧
      (π.snd.restrict (diracSet π)).map (diracCenter π) ≪ π.fst ∧
      ∀ A : Set ℝ, MeasurableSet A →
        (π.snd.restrict (diracSet π)).map (diracCenter π) A =
          ∫⁻ x in A, condX π x (diracSet π) ∂π.fst := by
  have hdens : ∀ A : Set ℝ, MeasurableSet A →
      (π.snd.restrict (diracSet π)).map (diracCenter π) A =
        ∫⁻ x in A, condX π x (diracSet π) ∂π.fst := by
    intro A hA
    have hpre_meas : MeasurableSet (diracCenter π ⁻¹' A) := (measurable_diracCenter π) hA
    rw [Measure.map_apply (measurable_diracCenter π) hA, Measure.restrict_apply hpre_meas,
      snd_eq_lintegral_condX π (hpre_meas.inter (measurableSet_diracSet π)),
      ← lintegral_indicator hA]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_condX_diracSet_sdiff_preimage_eq_zero π,
      ae_condX_diracSet_inter_preimage π] with x hx_diff hx_inter
    by_cases hxA : x ∈ A
    · rw [indicator_of_mem hxA]
      have hsub1 : diracSet π ∩ diracCenter π ⁻¹' {x} ⊆ diracCenter π ⁻¹' A ∩ diracSet π := by
        intro y ⟨hyD, hyx⟩
        exact ⟨by simpa [mem_preimage, mem_singleton_iff.mp hyx] using hxA, hyD⟩
      exact le_antisymm (measure_mono inter_subset_right) (hx_inter ▸ measure_mono hsub1)
    · rw [indicator_of_notMem hxA]
      have hsub : diracCenter π ⁻¹' A ∩ diracSet π ⊆ diracSet π \ diracCenter π ⁻¹' {x} := by
        intro y ⟨hyA, hyD⟩
        refine ⟨hyD, fun hyx ↦ hxA ?_⟩
        rw [mem_preimage, mem_singleton_iff] at hyx
        rwa [← hyx]
      exact measure_mono_null hsub hx_diff
  refine ⟨?_, ?_, hdens⟩
  · refine Measure.AbsolutelyContinuous.mk fun A hA hmap0 ↦ ?_
    rw [hdens A hA] at hmap0
    have hae0 : ∀ᵐ x ∂π.fst.restrict A, condX π x (diracSet π) = 0 :=
      (lintegral_eq_zero_iff
        (Kernel.measurable_coe (condX π) (measurableSet_diracSet π))).mp hmap0
    have hfalse : ∀ᵐ x ∂π.fst.restrict A, False := by
      filter_upwards [ae_restrict_of_ae ((hasDiracCond_def π).mp hD), hae0] with x hx1 hx2
      exact hx1.ne' hx2
    rw [ae_iff] at hfalse
    simpa [Measure.restrict_apply_univ] using hfalse
  · refine Measure.AbsolutelyContinuous.mk fun A hA hA0 ↦ ?_
    rw [hdens A hA]
    exact setLIntegral_measure_zero A _ hA0

/-- If `π.snd` is discrete and `(R_+)` holds, then `π.fst` is discrete. -/
theorem isDiscreteMeasure_fst_of_discrete_snd_of_hasRepPlus
    (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    (hdisc : IsDiscreteMeasure π.snd) (hR : HasRepPlus π) :
    IsDiscreteMeasure π.fst := by
  have hD : HasDiracCond π := (hasDiracCond_iff_hasRepPlus_of_discrete_snd π hdisc).mpr hR
  have hac : π.fst ≪ (π.snd.restrict (diracSet π)).map (diracCenter π) :=
    (fst_equiv_map_diracCenter_restrict_diracSet π hD).1
  obtain ⟨S, hS_cnt, hS_compl⟩ := (isDiscreteMeasure_def π.snd).mp hdisc
  set T : Set ℝ := diracCenter π '' S
  have hT_cnt : T.Countable := hS_cnt.image (diracCenter π)
  have hT_meas : MeasurableSet T := hT_cnt.measurableSet
  rw [isDiscreteMeasure_def]
  refine ⟨T, hT_cnt, hac ?_⟩
  rw [Measure.map_apply (measurable_diracCenter π) hT_meas.compl]
  have hsub : diracCenter π ⁻¹' Tᶜ ⊆ Sᶜ := fun y hy hyS ↦ hy (mem_image_of_mem _ hyS)
  exact le_antisymm ((Measure.restrict_apply_le _ _).trans
    ((measure_mono hsub).trans hS_compl.le)) zero_le

end DiscreteAndEquivalenceCorollaries

section DiffuseSubsetObstruction

variable {𝒴 : Type*} [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]

/-- If there exists a Borel subset `Atilde ⊆ {x | π.fst {x} = 0}` with `π.fst Atilde > 0` such
that `π.snd`-a.e., `(condY π y).restrict Atilde ≪ π.fst`, then `(R_+)` does not hold. -/
theorem not_hasRepPlus_of_ac_fst_on_diffuse_subset
    (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    {Atilde : Set ℝ} (hAtilde_meas : MeasurableSet Atilde)
    (hAtilde_diff : Atilde ⊆ {x : ℝ | π.fst {x} = 0})
    (hAtilde_pos : 0 < π.fst Atilde)
    (hac : ∀ᵐ y ∂π.snd, (condY π y).restrict Atilde ≪ π.fst) :
    ¬ HasRepPlus π := by
  intro hR
  -- First show `π (Atilde × D) = 0`, hence `π.fst (Atilde ∩ C) = π.fst Atilde > 0`.
  have hprod0 : π (Atilde ×ˢ diracSet π) = 0 := by
    rw [measure_prod_eq_lintegral_condY π hAtilde_meas (measurableSet_diracSet π)]
    have hae0 : ∀ᵐ y ∂π.snd.restrict (diracSet π), condY π y Atilde = 0 := by
      filter_upwards [ae_restrict_of_ae hac, ae_restrict_mem (measurableSet_diracSet π)] with
        y hy_ac hyD
      have hdirac : condY π y = Measure.dirac (diracCenter π y) :=
        condY_eq_dirac_diracCenter π hyD
      have hnot_mem : diracCenter π y ∉ Atilde := by
        intro hmem
        have hfst0 : π.fst {diracCenter π y} = 0 := hAtilde_diff hmem
        have hres0 : ((condY π y).restrict Atilde) {diracCenter π y} = 0 := hy_ac hfst0
        rw [Measure.restrict_apply (measurableSet_singleton _),
          inter_eq_left.mpr (singleton_subset_iff.mpr hmem), hdirac,
          Measure.dirac_apply' _ (measurableSet_singleton _)] at hres0
        simp at hres0
      rw [hdirac, Measure.dirac_apply' _ hAtilde_meas, indicator_of_notMem hnot_mem]
    rw [lintegral_congr_ae hae0, lintegral_zero]
  rw [measure_prod_eq_lintegral_condX π hAtilde_meas (measurableSet_diracSet π)] at hprod0
  have hae_D0 : ∀ᵐ x ∂π.fst.restrict Atilde, condX π x (diracSet π) = 0 :=
    (lintegral_eq_zero_iff (Kernel.measurable_coe (condX π) (measurableSet_diracSet π))).mp hprod0
  set A₀ : Set ℝ := Atilde ∩ nonAtomicZeroDiracSet π
  have hA₀_meas : MeasurableSet A₀ := hAtilde_meas.inter (measurableSet_nonAtomicZeroDiracSet π)
  have hA₀_sub_C : A₀ ⊆ nonAtomicZeroDiracSet π := inter_subset_right
  have hA₀_pos : 0 < π.fst A₀ := by
    have hdiff0 : π.fst (Atilde \ A₀) = 0 := by
      have hsub : Atilde \ A₀ ⊆ {x : ℝ | condX π x (diracSet π) ≠ 0} ∩ Atilde := by
        intro x ⟨hxA, hxnot⟩
        refine ⟨fun hD0 ↦ hxnot ⟨hxA, (mem_nonAtomicZeroDiracSet_iff π).mpr
          ⟨hAtilde_diff hxA, hD0⟩⟩, hxA⟩
      have hnull : (π.fst.restrict Atilde) {x : ℝ | condX π x (diracSet π) ≠ 0} = 0 :=
        ae_iff.mp hae_D0
      have hmeas_ne : MeasurableSet {x : ℝ | condX π x (diracSet π) ≠ 0} :=
        ((Kernel.measurable_coe (condX π) (measurableSet_diracSet π))
          (measurableSet_singleton 0)).compl
      rw [Measure.restrict_apply hmeas_ne] at hnull
      exact measure_mono_null hsub hnull
    have heq : π.fst A₀ = π.fst Atilde := by
      have hsplit := measure_inter_add_sdiff Atilde (measurableSet_nonAtomicZeroDiracSet π)
        (μ := π.fst)
      have hdiff_eq : Atilde \ nonAtomicZeroDiracSet π = Atilde \ A₀ := by
        ext x; simp [A₀]
      rw [hdiff_eq, hdiff0, add_zero] at hsplit
      exact hsplit
    exact heq ▸ hAtilde_pos
  -- Define the diffuse probability measure `η = (π.fst Atilde)⁻¹ • π.fst.restrict Atilde`.
  set η : Measure ℝ := (π.fst Atilde)⁻¹ • π.fst.restrict Atilde
  have hη_prob : IsProbabilityMeasure η := by
    refine ⟨?_⟩
    simp only [η, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hAtilde_pos.ne' (measure_ne_top _ _)
  have hη_noAtoms : NullSingletonClass η := by
    refine ⟨fun x ↦ ?_⟩
    simp only [η, smul_apply, smul_eq_mul,
      Measure.restrict_apply (measurableSet_singleton x)]
    by_cases hx : x ∈ Atilde
    · have h0 : π.fst ({x} ∩ Atilde) = 0 :=
        le_antisymm ((measure_mono inter_subset_left).trans (hAtilde_diff hx).le) zero_le
      rw [h0, mul_zero]
    · have hemp : ({x} : Set ℝ) ∩ Atilde = ∅ := by
        ext z
        simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
        rintro rfl; exact hx
      rw [hemp, measure_empty, mul_zero]
  set B : Set 𝒴 := {y ∈ (diracSet π)ᶜ | condY π y A₀ = 1}
  have hB_meas : MeasurableSet B :=
    (measurableSet_diracSet π).compl.inter
      ((Kernel.measurable_coe (condY π) hA₀_meas) (measurableSet_singleton 1))
  have hB_ac : ∀ᵐ y ∂π.snd, y ∈ B → condY π y ≪ condY π y ∧ condY π y ≪ η := by
    filter_upwards [hac] with y hy_ac hyB
    refine ⟨Measure.AbsolutelyContinuous.rfl, Measure.AbsolutelyContinuous.mk fun s hs hsη ↦ ?_⟩
    have hinv_ne : (π.fst Atilde)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)
    simp only [η, smul_apply, smul_eq_mul, Measure.restrict_apply hs, mul_eq_zero,
      hinv_ne, false_or] at hsη
    have h1 : condY π y (s ∩ Atilde) = 0 := by
      have hres := hy_ac hsη
      rwa [Measure.restrict_apply (hs.inter hAtilde_meas), inter_assoc, inter_self] at hres
    have hyAtilde1 : condY π y Atilde = 1 :=
      le_antisymm prob_le_one (hyB.2 ▸ measure_mono inter_subset_left)
    have hyAtildec0 : condY π y Atildeᶜ = 0 := by
      rw [prob_compl_eq_one_sub hAtilde_meas, hyAtilde1, tsub_self]
    have h2 : condY π y (s ∩ Atildeᶜ) = 0 :=
      le_antisymm ((measure_mono inter_subset_right).trans hyAtildec0.le) zero_le
    rw [← inter_union_compl s Atilde,
      measure_union (Disjoint.mono inter_subset_right inter_subset_right disjoint_compl_right)
        (hs.inter hAtilde_meas.compl), h1, h2, add_zero]
  obtain ⟨A, hA_sub, hA_meas, hA_pos, hA_lt⟩ :=
    exists_subset_condY_lt_one_of_ac π η (condY π) hA₀_sub_C hA₀_meas hA₀_pos hB_meas hB_ac
  have hA_sub_Z : A ⊆ {x : ℝ | condX π x (diracSet π) = 0} := fun x hx ↦
    ((mem_nonAtomicZeroDiracSet_iff π).mp (hA₀_sub_C (hA_sub hx))).2
  have hcn := snd_condY_eq_one_pos_of_hasRepPlus π hR hA_meas hA_sub_Z hA_pos
  have hae_lt : ∀ᵐ y ∂π.snd, y ∈ (diracSet π)ᶜ → condY π y A < 1 := by
    filter_upwards [hA_lt] with y hy hyDc
    by_cases h1 : condY π y A₀ = 1
    · exact hy ⟨hyDc, h1⟩
    · exact (measure_mono hA_sub).trans_lt (lt_of_le_of_ne prob_le_one h1)
  have hnull : π.snd {y ∈ (diracSet π)ᶜ | condY π y A = 1} = 0 := by
    have hsub : {y ∈ (diracSet π)ᶜ | condY π y A = 1} ⊆
        {y | ¬ (y ∈ (diracSet π)ᶜ → condY π y A < 1)} := fun y hy h ↦ (h hy.1).ne hy.2
    exact measure_mono_null hsub (ae_iff.mp hae_lt)
  exact hcn.ne' hnull

end DiffuseSubsetObstruction

end Papers.arxiv_2508_02416
