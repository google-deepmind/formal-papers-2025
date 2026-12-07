module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Rotnitzky, Ezequiel Smucler, James
   M. Robins, "A note on the relation between one-step, outcome regression and IPW-type
   estimators of parameters with the mixed bias property", arXiv:2509.22452,
   https://arxiv.org/abs/2509.22452v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_22452.CounterfactualMean

/-!
# Discrete Atom Support and Strict-Overlap Model Infrastructure

This module defines the discrete 12-atom support `cfRefAtoms`, counting reference measure
`cfRefMeasure`, and strict-overlap probability model `cfStrictOverlapModel` over `Bool × Bool × ℝ`,
and establishes finite atom-sum and atom-ratio formulas for integration, conditional expectations,
`cfPropensity`, `cfOutcomeReg`, `counterfactualMeanParam`, and atom-level differentiability along
DQM paths.

## Main declarations

- `Papers.arxiv_2509_22452.cfRefAtoms`, `Papers.arxiv_2509_22452.cfRefMeasure`,
  `Papers.arxiv_2509_22452.cfStrictOverlapModel`: discrete reference atoms, reference counting
  measure, and strict-overlap probability model on `Bool × Bool × ℝ`.
- `Papers.arxiv_2509_22452.integral_eq_sum_cfRefAtoms`,
  `Papers.arxiv_2509_22452.cfPropensity_eq_atom_ratio`,
  `Papers.arxiv_2509_22452.cfOutcomeReg_eq_atom_ratio`,
  `Papers.arxiv_2509_22452.counterfactualMeanParam_eq_atom_sum`: discrete atom-sum and
  atom-ratio identities on `cfStrictOverlapModel`.

## Source correspondence

Source: `augmented_note_v6.tex`, Sections 2--3 (lines 102--158
and 212--221).
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2509_22452

section StrictOverlapAtoms

/-- The 12 support atoms `(l, a, y)` with `l, a ∈ Bool` and `y ∈ {0, 1, 2}` for the discrete
counterfactual reference measure on `Bool × Bool × ℝ`. -/
noncomputable def cfRefAtoms : Finset (Bool × Bool × ℝ) :=
  ({true, false} : Finset Bool) ×ˢ (({true, false} : Finset Bool) ×ˢ ({0, 1, 2} : Finset ℝ))

/-- Definitional equation for `cfRefAtoms`. -/
lemma cfRefAtoms_def :
    cfRefAtoms =
      ({true, false} : Finset Bool) ×ˢ
        (({true, false} : Finset Bool) ×ˢ ({0, 1, 2} : Finset ℝ)) := rfl

/-- Reference counting measure on `cfRefAtoms` over `Bool × Bool × ℝ`. -/
noncomputable def cfRefMeasure : Measure (Bool × Bool × ℝ) :=
  ∑ x ∈ cfRefAtoms, Measure.dirac x

/-- Definitional equation for `cfRefMeasure`. -/
lemma cfRefMeasure_def : cfRefMeasure = ∑ x ∈ cfRefAtoms, Measure.dirac x := rfl

/-- `cfRefMeasure` is a finite measure. -/
theorem isFiniteMeasure_cfRefMeasure : IsFiniteMeasure cfRefMeasure := by
  unfold cfRefMeasure
  infer_instance

private instance instIsFiniteMeasureCfRefMeasure : IsFiniteMeasure cfRefMeasure :=
  isFiniteMeasure_cfRefMeasure

/-- Evaluation of a finite sum of measures at a measurable or arbitrary set. -/
theorem finset_sum_measure_apply {α : Type*} [MeasurableSpace α] {ι : Type*}
    (s : Finset ι) (μ : ι → Measure α) (E : Set α) :
    (∑ i ∈ s, μ i) E = ∑ i ∈ s, μ i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- Each atom in `cfRefAtoms` has unit mass under `cfRefMeasure`. -/
theorem cfRefMeasure_singleton_of_mem {x : Bool × Bool × ℝ} (hx : x ∈ cfRefAtoms) :
    cfRefMeasure {x} = 1 := by
  classical
  rw [cfRefMeasure, finset_sum_measure_apply]
  have hsum : ∑ y ∈ cfRefAtoms, Measure.dirac y {x} =
      ∑ y ∈ cfRefAtoms, if y = x then (1 : ℝ≥0∞) else 0 := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Measure.dirac_apply' y (measurableSet_singleton x), Set.indicator_apply]
    by_cases hxy : y = x
    · subst hxy; simp
    · have hne : y ∉ ({x} : Set (Bool × Bool × ℝ)) := hxy
      simp [hne, hxy]
  rw [hsum, Finset.sum_ite_eq' cfRefAtoms x]
  simp [hx]

/-- The complement of `cfRefAtoms` has zero mass under `cfRefMeasure`. -/
theorem cfRefMeasure_compl_cfRefAtoms :
    cfRefMeasure (cfRefAtoms : Set (Bool × Bool × ℝ))ᶜ = 0 := by
  classical
  rw [cfRefMeasure, finset_sum_measure_apply]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [Measure.dirac_apply' x cfRefAtoms.measurableSet.compl,
    Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx)]

private lemma restrict_finset_eq_sum {P : Measure (Bool × Bool × ℝ)}
    (s : Finset (Bool × Bool × ℝ)) :
    P.restrict (s : Set (Bool × Bool × ℝ)) = ∑ x ∈ s, P {x} • Measure.dirac x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hunion : ((insert a s : Finset (Bool × Bool × ℝ)) : Set (Bool × Bool × ℝ)) =
        ({a} : Set (Bool × Bool × ℝ)) ∪ (s : Set (Bool × Bool × ℝ)) := by ext y; simp
    rw [Finset.sum_insert ha, hunion,
      Measure.restrict_union (Set.disjoint_singleton_left.mpr ha) s.measurableSet,
      Measure.restrict_singleton, ih]

private lemma integrable_finset_sum_dirac {P : Measure (Bool × Bool × ℝ)} [IsFiniteMeasure P]
    (s : Finset (Bool × Bool × ℝ)) (f : Bool × Bool × ℝ → ℝ) :
    Integrable f (∑ x ∈ s, P {x} • Measure.dirac x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ((integrable_dirac (by simp)).smul_measure (measure_ne_top P {a})).add_measure ih

private lemma integral_finset_sum_dirac {P : Measure (Bool × Bool × ℝ)} [IsFiniteMeasure P]
    (s : Finset (Bool × Bool × ℝ)) (f : Bool × Bool × ℝ → ℝ) :
    ∫ o, f o ∂(∑ x ∈ s, P {x} • Measure.dirac x) = ∑ x ∈ s, P.real {x} * f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      integral_add_measure ((integrable_dirac (by simp)).smul_measure (measure_ne_top P {a}))
        (integrable_finset_sum_dirac s f),
      integral_smul_measure, integral_dirac, smul_eq_mul, measureReal_def, ih]

/-- Any finite measure absolutely continuous with respect to `cfRefMeasure` integrates functions as
a finite weighted sum over `cfRefAtoms`. -/
theorem integral_eq_sum_cfRefAtoms {P : Measure (Bool × Bool × ℝ)} [IsFiniteMeasure P]
    (hP : P ≪ cfRefMeasure) (f : Bool × Bool × ℝ → ℝ) :
    ∫ o, f o ∂P = ∑ x ∈ cfRefAtoms, P.real {x} * f x := by
  have hrest : P.restrict (cfRefAtoms : Set (Bool × Bool × ℝ)) = P :=
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr (hP cfRefMeasure_compl_cfRefAtoms))
  conv_lhs => rw [← hrest, restrict_finset_eq_sum, integral_finset_sum_dirac]

/-- Any measurable real-valued function is integrable under a finite measure absolutely continuous
with respect to `cfRefMeasure`. -/
theorem integrable_of_ac_cfRefMeasure {P : Measure (Bool × Bool × ℝ)} [IsFiniteMeasure P]
    (hP : P ≪ cfRefMeasure) {f : Bool × Bool × ℝ → ℝ} (hf : Measurable f) :
    Integrable f P := by
  refine (integrable_const (∑ x ∈ cfRefAtoms, |f x|)).mono' hf.aestronglyMeasurable ?_
  filter_upwards [mem_ae_iff.mpr (hP cfRefMeasure_compl_cfRefAtoms)] with o ho
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun y _ ↦ abs_nonneg (f y)) ho

/-- The strict-overlap counterfactual probability model on `Bool × Bool × ℝ` consisting of all
probability laws mutually absolutely continuous with `cfRefMeasure` and bounded away from zero on
every `(l, a)` stratum. -/
def cfStrictOverlapModel : Set (Measure (Bool × Bool × ℝ)) :=
  {P : Measure (Bool × Bool × ℝ) |
    IsProbabilityMeasure P ∧ P ≪ cfRefMeasure ∧ cfRefMeasure ≪ P ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ (l a : Bool), δ ≤ P.real {o : Bool × Bool × ℝ | o.1 = l ∧ o.2.1 = a}}

/-- Definitional equality for `cfStrictOverlapModel`. -/
lemma cfStrictOverlapModel_def :
    cfStrictOverlapModel =
      {P : Measure (Bool × Bool × ℝ) |
        IsProbabilityMeasure P ∧ P ≪ cfRefMeasure ∧ cfRefMeasure ≪ P ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ (l a : Bool), δ ≤ P.real {o : Bool × Bool × ℝ | o.1 = l ∧ o.2.1 = a}} :=
  rfl

/-- Membership equivalence for `cfStrictOverlapModel`. -/
@[simp, grind =]
theorem mem_cfStrictOverlapModel_iff {P : Measure (Bool × Bool × ℝ)} :
    P ∈ cfStrictOverlapModel ↔
      IsProbabilityMeasure P ∧ P ≪ cfRefMeasure ∧ cfRefMeasure ≪ P ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ (l a : Bool), δ ≤ P.real {o : Bool × Bool × ℝ | o.1 = l ∧ o.2.1 = a} :=
  Iff.rfl

private lemma cfRef_atom_pos {P : Measure (Bool × Bool × ℝ)} [IsFiniteMeasure P]
    (href : cfRefMeasure ≪ P) {x : Bool × Bool × ℝ} (hx : x ∈ cfRefAtoms) :
    0 < P.real {x} := by
  have h1 : cfRefMeasure {x} ≠ 0 := by rw [cfRefMeasure_singleton_of_mem hx]; exact one_ne_zero
  have h2 : P {x} ≠ 0 := fun h0 ↦ h1 (href h0)
  rw [measureReal_def]
  exact ENNReal.toReal_pos h2 (measure_ne_top P {x})

private lemma atom_sum_if_mul (p : Bool × Bool × ℝ → Prop) [DecidablePred p]
    (f : Bool × Bool × ℝ → ℝ) (c : ℝ) :
    (∑ x ∈ cfRefAtoms, if p x then f x * c else 0) =
      (∑ x ∈ cfRefAtoms, if p x then f x else 0) * c := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs <;> ring

/-- Positivity of a predicate-restricted atom probability sum when `cfRefMeasure ≪ P` and at least
one atom in `cfRefAtoms` satisfies `p`. -/
theorem atom_sum_pos_of_mem {P : Measure (Bool × Bool × ℝ)} [IsFiniteMeasure P]
    (href : cfRefMeasure ≪ P) (p : Bool × Bool × ℝ → Prop) [DecidablePred p]
    {x₀ : Bool × Bool × ℝ} (hx₀ : x₀ ∈ cfRefAtoms) (hp₀ : p x₀) :
    0 < ∑ x ∈ cfRefAtoms, if p x then P.real {x} else 0 :=
  Finset.sum_pos' (fun x _ ↦ by split_ifs <;> simp [measureReal_nonneg])
    ⟨x₀, hx₀, by simp [hp₀, cfRef_atom_pos href hx₀]⟩

/-- Atom-ratio formula for conditional expectation given `MeasureTheory.covarSigma Bool`. -/
theorem condExp_covarSigma_eq_sum_ratio {P : Measure (Bool × Bool × ℝ)} [IsFiniteMeasure P]
    (hP : P ≪ cfRefMeasure) (href : cfRefMeasure ≪ P) (f : Bool × Bool × ℝ → ℝ)
    (hf : Integrable f P) (l : Bool) :
    P[f | MeasureTheory.covarSigma Bool] (l, true, 0) =
      (∑ x ∈ cfRefAtoms, if x.1 = l then P.real {x} * f x else 0) /
        (∑ x ∈ cfRefAtoms, if x.1 = l then P.real {x} else 0) := by
  classical
  let g : Bool → ℝ := fun l' ↦
    (∑ x ∈ cfRefAtoms, if x.1 = l' then P.real {x} * f x else 0) /
      (∑ x ∈ cfRefAtoms, if x.1 = l' then P.real {x} else 0)
  have hcov_le : MeasureTheory.covarSigma Bool ≤
      (inferInstance : MeasurableSpace (Bool × Bool × ℝ)) :=
    MeasureTheory.covarSigma_le_covarTrtSigma.trans MeasureTheory.covarTrtSigma_le
  have hce : P[f | MeasureTheory.covarSigma Bool] =ᵐ[P] g ∘ Prod.fst := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hcov_le hf
      (fun _ _ _ ↦ (integrable_of_ac_cfRefMeasure hP
        (Measurable.of_discrete.comp measurable_fst)).integrableOn)
      (fun t ht _ ↦ ?_)
      ((Measurable.of_discrete.comp
        (comap_measurable Prod.fst)).stronglyMeasurable.aestronglyMeasurable)).symm
    obtain ⟨S, _, rfl⟩ := ht
    have hE : MeasurableSet (Prod.fst ⁻¹' S : Set (Bool × Bool × ℝ)) :=
      measurable_fst MeasurableSet.of_discrete
    rw [← integral_indicator hE, ← integral_indicator hE,
      integral_eq_sum_cfRefAtoms hP, integral_eq_sum_cfRefAtoms hP]
    have h_lhs : ∀ x ∈ cfRefAtoms,
        P.real {x} * (Prod.fst ⁻¹' S).indicator (g ∘ Prod.fst) x =
        ∑ l' : Bool, if l' ∈ S then (if x.1 = l' then P.real {x} * g l' else 0) else 0 :=
      fun x _ ↦ by
        rw [Set.indicator_apply, Set.mem_preimage, Function.comp_apply, Fintype.sum_bool]
        cases hxl : x.1
        · by_cases hS : false ∈ S <;> simp [hS]
        · by_cases hS : true ∈ S <;> simp [hS]
    have h_rhs : ∀ x ∈ cfRefAtoms,
        P.real {x} * (Prod.fst ⁻¹' S).indicator f x =
        ∑ l' : Bool, if l' ∈ S then (if x.1 = l' then P.real {x} * f x else 0) else 0 :=
      fun x _ ↦ by
        rw [Set.indicator_apply, Set.mem_preimage, Fintype.sum_bool]
        cases hxl : x.1
        · by_cases hS : false ∈ S <;> simp [hS]
        · by_cases hS : true ∈ S <;> simp [hS]
    conv_lhs => rw [Finset.sum_congr rfl h_lhs, Finset.sum_comm]
    conv_rhs => rw [Finset.sum_congr rfl h_rhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l' _ ↦ ?_
    split_ifs with hlS
    · rw [atom_sum_if_mul]
      have hden_pos := atom_sum_pos_of_mem href (fun x ↦ x.1 = l')
        (x₀ := (l', true, 0)) (by simp [cfRefAtoms]) rfl
      dsimp [g]; rw [mul_div_cancel₀ _ hden_pos.ne']
    · rfl
  have hx_mem : (l, true, (0 : ℝ)) ∈ cfRefAtoms := by simp [cfRefAtoms]
  by_contra hne
  have h0 := measure_mono_null (fun y hy ↦ Set.mem_singleton_iff.mp hy ▸ hne) hce
  have hpos := cfRef_atom_pos href hx_mem
  simp [measureReal_def, h0] at hpos

/-- Atom-ratio formula for conditional expectation given `MeasureTheory.covarTrtSigma Bool`. -/
theorem condExp_covarTrtSigma_eq_sum_ratio {P : Measure (Bool × Bool × ℝ)} [IsFiniteMeasure P]
    (hP : P ≪ cfRefMeasure) (href : cfRefMeasure ≪ P) (f : Bool × Bool × ℝ → ℝ)
    (hf : Integrable f P) (l a : Bool) :
    P[f | MeasureTheory.covarTrtSigma Bool] (l, a, 0) =
      (∑ x ∈ cfRefAtoms, if x.1 = l ∧ x.2.1 = a then P.real {x} * f x else 0) /
        (∑ x ∈ cfRefAtoms, if x.1 = l ∧ x.2.1 = a then P.real {x} else 0) := by
  classical
  let g : Bool × Bool → ℝ := fun z ↦
    (∑ x ∈ cfRefAtoms, if x.1 = z.1 ∧ x.2.1 = z.2 then P.real {x} * f x else 0) /
      (∑ x ∈ cfRefAtoms, if x.1 = z.1 ∧ x.2.1 = z.2 then P.real {x} else 0)
  let Z : Bool × Bool × ℝ → Bool × Bool := fun o ↦ (o.1, o.2.1)
  have hZ_meas : Measurable Z := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hce : P[f | MeasureTheory.covarTrtSigma Bool] =ᵐ[P] g ∘ Z := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq MeasureTheory.covarTrtSigma_le hf
      (fun _ _ _ ↦
        (integrable_of_ac_cfRefMeasure hP (Measurable.of_discrete.comp hZ_meas)).integrableOn)
      (fun t ht _ ↦ ?_)
      ((Measurable.of_discrete.comp
        (comap_measurable Z)).stronglyMeasurable.aestronglyMeasurable)).symm
    obtain ⟨S, _, rfl⟩ := ht
    have hE : MeasurableSet (Z ⁻¹' S : Set (Bool × Bool × ℝ)) :=
      hZ_meas MeasurableSet.of_discrete
    rw [← integral_indicator hE, ← integral_indicator hE,
      integral_eq_sum_cfRefAtoms hP, integral_eq_sum_cfRefAtoms hP]
    have h_lhs : ∀ x ∈ cfRefAtoms,
        P.real {x} * (Z ⁻¹' S).indicator (g ∘ Z) x =
        ∑ z : Bool × Bool, if z ∈ S then
          (if x.1 = z.1 ∧ x.2.1 = z.2 then P.real {x} * g z else 0) else 0 := fun x _ ↦ by
      rw [Fintype.sum_prod_type, Set.indicator_apply, Set.mem_preimage, Function.comp_apply]
      simp only [Fintype.sum_bool]
      cases hxl : x.1 <;> cases hxa : x.2.1
      · by_cases hS : (false, false) ∈ S <;> simp [Z, hxl, hxa, hS]
      · by_cases hS : (false, true) ∈ S <;> simp [Z, hxl, hxa, hS]
      · by_cases hS : (true, false) ∈ S <;> simp [Z, hxl, hxa, hS]
      · by_cases hS : (true, true) ∈ S <;> simp [Z, hxl, hxa, hS]
    have h_rhs : ∀ x ∈ cfRefAtoms,
        P.real {x} * (Z ⁻¹' S).indicator f x =
        ∑ z : Bool × Bool, if z ∈ S then
          (if x.1 = z.1 ∧ x.2.1 = z.2 then P.real {x} * f x else 0) else 0 := fun x _ ↦ by
      rw [Fintype.sum_prod_type, Set.indicator_apply, Set.mem_preimage]
      simp only [Fintype.sum_bool]
      cases hxl : x.1 <;> cases hxa : x.2.1
      · by_cases hS : (false, false) ∈ S <;> simp [Z, hxl, hxa, hS]
      · by_cases hS : (false, true) ∈ S <;> simp [Z, hxl, hxa, hS]
      · by_cases hS : (true, false) ∈ S <;> simp [Z, hxl, hxa, hS]
      · by_cases hS : (true, true) ∈ S <;> simp [Z, hxl, hxa, hS]
    conv_lhs => rw [Finset.sum_congr rfl h_lhs, Finset.sum_comm]
    conv_rhs => rw [Finset.sum_congr rfl h_rhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    split_ifs with hzS
    · rw [atom_sum_if_mul]
      have hden_pos := atom_sum_pos_of_mem href (fun x ↦ x.1 = z.1 ∧ x.2.1 = z.2)
        (x₀ := (z.1, z.2, 0)) (by simp [cfRefAtoms]) ⟨rfl, rfl⟩
      dsimp [g]; rw [mul_div_cancel₀ _ hden_pos.ne']
    · rfl
  have hx_mem : (l, a, (0 : ℝ)) ∈ cfRefAtoms := by simp [cfRefAtoms]
  by_contra hne
  have h0 := measure_mono_null (fun y hy ↦ Set.mem_singleton_iff.mp hy ▸ hne) hce
  have hpos := cfRef_atom_pos href hx_mem
  simp [measureReal_def, h0] at hpos

/-- Discrete atom-ratio formula for `cfPropensity` on laws mutually absolutely continuous with
`cfRefMeasure`. -/
theorem cfPropensity_eq_atom_ratio {P : Measure (Bool × Bool × ℝ)} [IsFiniteMeasure P]
    (hP : P ≪ cfRefMeasure) (href : cfRefMeasure ≪ P) (l : Bool) :
    cfPropensity P l =
      (∑ x ∈ cfRefAtoms, if x.1 = l ∧ x.2.1 = true then P.real {x} else 0) /
        (∑ x ∈ cfRefAtoms, if x.1 = l then P.real {x} else 0) := by
  have htrt_int : Integrable (MeasureTheory.trtInd (𝒲 := Bool)) P :=
    integrable_of_ac_cfRefMeasure hP (by
      change Measurable fun o : Bool × Bool × ℝ ↦ if o.2.1 then (1 : ℝ) else 0
      exact Measurable.ite ((measurable_fst.comp measurable_snd) (measurableSet_singleton true))
        measurable_const measurable_const)
  rw [cfPropensity_apply, condExp_covarSigma_eq_sum_ratio hP href _ htrt_int l]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  cases hxa : x.2.1 <;> simp [MeasureTheory.trtInd_def, hxa]

/-- Strict positivity of `cfPropensity P l` on laws mutually absolutely continuous with
`cfRefMeasure`. -/
theorem cfPropensity_pos {P : Measure (Bool × Bool × ℝ)} [IsFiniteMeasure P]
    (hP : P ≪ cfRefMeasure) (href : cfRefMeasure ≪ P) (l : Bool) :
    0 < cfPropensity P l := by
  rw [cfPropensity_eq_atom_ratio hP href l]
  have hx0 : (l, true, (0 : ℝ)) ∈ cfRefAtoms := by simp [cfRefAtoms]
  exact div_pos
    (atom_sum_pos_of_mem href (fun x ↦ x.1 = l ∧ x.2.1 = true) hx0 ⟨rfl, rfl⟩)
    (atom_sum_pos_of_mem href (fun x ↦ x.1 = l) hx0 rfl)

/-- Discrete atom-ratio formula for `cfOutcomeReg` on laws mutually absolutely continuous with
`cfRefMeasure`. -/
theorem cfOutcomeReg_eq_atom_ratio {P : Measure (Bool × Bool × ℝ)} [IsFiniteMeasure P]
    (hP : P ≪ cfRefMeasure) (href : cfRefMeasure ≪ P) (l : Bool) :
    cfOutcomeReg P l =
      (∑ x ∈ cfRefAtoms, if x.1 = l ∧ x.2.1 = true then P.real {x} * x.2.2 else 0) /
        (∑ x ∈ cfRefAtoms, if x.1 = l ∧ x.2.1 = true then P.real {x} else 0) := by
  have hprod_int : Integrable (fun o : Bool × Bool × ℝ ↦ MeasureTheory.trtInd o * o.2.2) P :=
    integrable_of_ac_cfRefMeasure hP (by
      change Measurable fun o : Bool × Bool × ℝ ↦ (if o.2.1 then (1 : ℝ) else 0) * o.2.2
      exact (Measurable.ite ((measurable_fst.comp measurable_snd) (measurableSet_singleton true))
        measurable_const measurable_const).mul (measurable_snd.comp measurable_snd))
  rw [cfOutcomeReg_apply, condExp_covarSigma_eq_sum_ratio hP href _ hprod_int l,
    cfPropensity_eq_atom_ratio hP href l]
  have hnum : (∑ x ∈ cfRefAtoms, if x.1 = l then P.real {x} * (MeasureTheory.trtInd x * x.2.2)
        else 0) =
      ∑ x ∈ cfRefAtoms, if x.1 = l ∧ x.2.1 = true then P.real {x} * x.2.2 else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    cases hxa : x.2.1 <;> simp [MeasureTheory.trtInd_def, hxa]
  have hdenL := atom_sum_pos_of_mem href (fun x ↦ x.1 = l)
    (x₀ := (l, true, 0)) (by simp [cfRefAtoms]) rfl
  rw [hnum, div_div_div_cancel_right₀ hdenL.ne']

/-- Discrete atom-sum formula for `counterfactualMeanParam` on laws mutually absolutely
continuous with `cfRefMeasure`. -/
theorem counterfactualMeanParam_eq_atom_sum {P : Measure (Bool × Bool × ℝ)}
    [IsFiniteMeasure P] (hP : P ≪ cfRefMeasure) (href : cfRefMeasure ≪ P) :
    counterfactualMeanParam P =
      ∑ l : Bool,
        (∑ x ∈ cfRefAtoms, if x.1 = l then P.real {x} else 0) *
          ((∑ x ∈ cfRefAtoms, if x.1 = l ∧ x.2.1 = true then P.real {x} * x.2.2 else 0) /
            (∑ x ∈ cfRefAtoms, if x.1 = l ∧ x.2.1 = true then P.real {x} else 0)) := by
  rw [counterfactualMeanParam_def, integral_eq_sum_cfRefAtoms hP]
  have hpart : ∀ x ∈ cfRefAtoms, P.real {x} * cfOutcomeReg P x.1 =
      ∑ l : Bool, if x.1 = l then P.real {x} * cfOutcomeReg P l else 0 :=
    fun x _ ↦ by cases hxl : x.1 <;> simp
  rw [Finset.sum_congr rfl hpart, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [atom_sum_if_mul, cfOutcomeReg_eq_atom_ratio hP href l]

/-- Finite-sum filter convergence helper for real-valued functions. -/
theorem tendsto_finset_sum_real {ι α : Type*} (s : Finset ι) {f : ι → α → ℝ} {l : Filter α}
    {b : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_atom_real_deriv {P : Measure (Bool × Bool × ℝ)} [IsProbabilityMeasure P]
    (hP_ref : P ≪ cfRefMeasure) (_href_P : cfRefMeasure ≪ P)
    {P_path : ℝ → Measure (Bool × Bool × ℝ)} {g : Lp ℝ 2 P}
    (hpath : MeasureTheory.HasModelDQMScoreAt cfStrictOverlapModel P_path P g)
    {x : Bool × Bool × ℝ} (hx : x ∈ cfRefAtoms) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * ((P_path t).real {x} - P.real {x})) (𝓝[≠] 0)
      (𝓝 (g x * P.real {x})) := by
  obtain ⟨hmem, _, hprob, hdqm⟩ := hpath
  have h_rn : ∀ {Q : Measure (Bool × Bool × ℝ)}, [IsFiniteMeasure Q] → Q ≪ cfRefMeasure →
      (Q.rnDeriv cfRefMeasure x).toReal = Q.real {x} := by
    intro Q _ hQ
    have hset := Measure.setIntegral_toReal_rnDeriv hQ ({x} : Set (Bool × Bool × ℝ))
    rw [Measure.restrict_singleton, integral_smul_measure, integral_dirac, smul_eq_mul,
      cfRefMeasure_singleton_of_mem hx, ENNReal.toReal_one, one_mul, measureReal_def] at hset
    exact hset
  have hsq_le : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      (t⁻¹ * (√((P_path t).real {x}) - √(P.real {x}) - (t / 2) * g x * √(P.real {x}))) ^ 2 ≤
        t⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq P (P_path t) t g := by
    filter_upwards [nhdsWithin_le_nhds hmem, nhdsWithin_le_nhds hprob, self_mem_nhdsWithin] with
      t ht_mem ht_prob _
    have : IsProbabilityMeasure (P_path t) := ht_prob
    obtain ⟨_, ht_ref, _, _, _, _⟩ := ht_mem
    have hterm :
        (√((P_path t).real {x}) - √(P.real {x}) - (t / 2) * g x * √(P.real {x})) ^ 2 ≤
          ∑ y ∈ cfRefAtoms, cfRefMeasure.real {y} *
            (√(((P_path t).rnDeriv cfRefMeasure y).toReal) -
              √((P.rnDeriv cfRefMeasure y).toReal) -
              (t / 2) * g y * √((P.rnDeriv cfRefMeasure y).toReal)) ^ 2 := by
      have hle := Finset.single_le_sum
        (f := fun y ↦ cfRefMeasure.real {y} *
          (√(((P_path t).rnDeriv cfRefMeasure y).toReal) -
            √((P.rnDeriv cfRefMeasure y).toReal) -
            (t / 2) * g y * √((P.rnDeriv cfRefMeasure y).toReal)) ^ 2)
        (fun y _ ↦ mul_nonneg (measureReal_nonneg (μ := cfRefMeasure)) (sq_nonneg _)) hx
      rw [measureReal_def, cfRefMeasure_singleton_of_mem hx, ENNReal.toReal_one, one_mul,
        h_rn ht_ref, h_rn hP_ref] at hle
      exact hle
    calc (t⁻¹ * (√((P_path t).real {x}) - √(P.real {x}) - (t / 2) * g x * √(P.real {x}))) ^ 2
        = t⁻¹ ^ 2 *
            (√((P_path t).real {x}) - √(P.real {x}) - (t / 2) * g x * √(P.real {x})) ^ 2 := by ring
      _ ≤ t⁻¹ ^ 2 *
            (∑ y ∈ cfRefAtoms, cfRefMeasure.real {y} *
              (√(((P_path t).rnDeriv cfRefMeasure y).toReal) -
                √((P.rnDeriv cfRefMeasure y).toReal) -
                (t / 2) * g y * √((P.rnDeriv cfRefMeasure y).toReal)) ^ 2) :=
          mul_le_mul_of_nonneg_left hterm (sq_nonneg _)
      _ = t⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq P (P_path t) t g := by
          rw [MeasureTheory.dqmRemainderSq_eq_integral_of_ac hP_ref ht_ref t g,
            integral_eq_sum_cfRefAtoms Measure.AbsolutelyContinuous.rfl]
  have hsq_lim : Tendsto
      (fun t : ℝ ↦ (t⁻¹ * (√((P_path t).real {x}) - √(P.real {x}) -
        (t / 2) * g x * √(P.real {x}))) ^ 2) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdqm
      (Eventually.of_forall fun _ ↦ sq_nonneg _) hsq_le
  have habs_lim : Tendsto
      (fun t : ℝ ↦ |t⁻¹ * (√((P_path t).real {x}) - √(P.real {x}) -
        (t / 2) * g x * √(P.real {x}))|) (𝓝[≠] 0) (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun t ↦ Real.sqrt_sq_eq_abs _
  have hdiff_lim : Tendsto
      (fun t : ℝ ↦ t⁻¹ * (√((P_path t).real {x}) - √(P.real {x})) - (1 / 2) * g x * √(P.real {x}))
      (𝓝[≠] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine habs_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht_ne
    have ht0 : t ≠ 0 := ht_ne
    rw [Real.norm_eq_abs]; congr 1; field_simp [ht0]
  have hsqrt_deriv : Tendsto (fun t : ℝ ↦ t⁻¹ * (√((P_path t).real {x}) - √(P.real {x})))
      (𝓝[≠] 0) (𝓝 ((1 / 2) * g x * √(P.real {x}))) := by
    simpa using hdiff_lim.add (tendsto_const_nhds (x := (1 / 2) * g x * √(P.real {x})))
  have hsqrt_cont : Tendsto (fun t : ℝ ↦ √((P_path t).real {x})) (𝓝[≠] 0) (𝓝 (√(P.real {x}))) := by
    have hmul : Tendsto (fun t : ℝ ↦ t * (t⁻¹ * (√((P_path t).real {x}) - √(P.real {x}))))
        (𝓝[≠] 0) (𝓝 (0 * ((1 / 2) * g x * √(P.real {x})))) :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul hsqrt_deriv
    rw [zero_mul] at hmul
    have hadd := hmul.add (tendsto_const_nhds (x := √(P.real {x})))
    rw [zero_add] at hadd
    refine hadd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht_ne
    have ht0 : t ≠ 0 := ht_ne
    field_simp [ht0]; ring
  have hprod := hsqrt_deriv.mul (hsqrt_cont.add (tendsto_const_nhds (x := √(P.real {x}))))
  have hlim_eq : ((1 / 2) * g x * √(P.real {x})) * (√(P.real {x}) + √(P.real {x})) =
      g x * P.real {x} := by
    calc ((1 / 2) * g x * √(P.real {x})) * (√(P.real {x}) + √(P.real {x}))
        = g x * (√(P.real {x}) ^ 2) := by ring
      _ = g x * P.real {x} := by rw [Real.sq_sqrt (measureReal_nonneg (μ := P))]
  rw [hlim_eq] at hprod
  refine hprod.congr fun t ↦ ?_
  calc t⁻¹ * (√((P_path t).real {x}) - √(P.real {x})) * (√((P_path t).real {x}) + √(P.real {x}))
      = t⁻¹ * (√((P_path t).real {x}) ^ 2 - √(P.real {x}) ^ 2) := by ring
    _ = t⁻¹ * ((P_path t).real {x} - P.real {x}) := by
        rw [Real.sq_sqrt (measureReal_nonneg (μ := P_path t)),
          Real.sq_sqrt (measureReal_nonneg (μ := P))]

private lemma tendsto_atom_real_cont {P : Measure (Bool × Bool × ℝ)} [IsProbabilityMeasure P]
    (hP_ref : P ≪ cfRefMeasure) (href_P : cfRefMeasure ≪ P)
    {P_path : ℝ → Measure (Bool × Bool × ℝ)} {g : Lp ℝ 2 P}
    (hpath : MeasureTheory.HasModelDQMScoreAt cfStrictOverlapModel P_path P g)
    {x : Bool × Bool × ℝ} (hx : x ∈ cfRefAtoms) :
    Tendsto (fun t : ℝ ↦ (P_path t).real {x}) (𝓝[≠] 0) (𝓝 (P.real {x})) := by
  have hmul : Tendsto (fun t : ℝ ↦ t * (t⁻¹ * ((P_path t).real {x} - P.real {x})))
      (𝓝[≠] 0) (𝓝 (0 * (g x * P.real {x}))) :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul
      (tendsto_atom_real_deriv hP_ref href_P hpath hx)
  rw [zero_mul] at hmul
  have hadd := hmul.add (tendsto_const_nhds (x := P.real {x}))
  rw [zero_add] at hadd
  refine hadd.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht_ne
  have ht0 : t ≠ 0 := ht_ne
  field_simp [ht0]; ring

/-- Pathwise derivative of a predicate-restricted weighted atom sum along a DQM path in
`cfStrictOverlapModel`. -/
theorem tendsto_atom_if_deriv {P : Measure (Bool × Bool × ℝ)} [IsProbabilityMeasure P]
    (hP_ref : P ≪ cfRefMeasure) (href_P : cfRefMeasure ≪ P)
    {P_path : ℝ → Measure (Bool × Bool × ℝ)} {g : Lp ℝ 2 P}
    (hpath : MeasureTheory.HasModelDQMScoreAt cfStrictOverlapModel P_path P g)
    (p : Bool × Bool × ℝ → Prop) [DecidablePred p] (w : Bool × Bool × ℝ → ℝ) :
    Tendsto (fun t : ℝ ↦ t⁻¹ *
        ((∑ x ∈ cfRefAtoms, if p x then (P_path t).real {x} * w x else 0) -
         (∑ x ∈ cfRefAtoms, if p x then P.real {x} * w x else 0)))
      (𝓝[≠] 0) (𝓝 (∑ x ∈ cfRefAtoms, if p x then (g x * P.real {x}) * w x else 0)) := by
  have hsum : Tendsto
      (fun t : ℝ ↦ ∑ x ∈ cfRefAtoms,
        if p x then t⁻¹ * ((P_path t).real {x} - P.real {x}) * w x else 0)
      (𝓝[≠] 0) (𝓝 (∑ x ∈ cfRefAtoms, if p x then (g x * P.real {x}) * w x else 0)) := by
    refine tendsto_finset_sum_real cfRefAtoms fun x hx ↦ ?_
    by_cases hpx : p x
    · simpa [hpx] using (tendsto_atom_real_deriv hP_ref href_P hpath hx).mul_const (w x)
    · simp only [hpx, ↓reduceIte]; exact tendsto_const_nhds
  refine hsum.congr fun t ↦ ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs <;> ring

/-- Continuity at `0` of a predicate-restricted weighted atom sum along a DQM path in
`cfStrictOverlapModel`. -/
theorem tendsto_atom_if_cont {P : Measure (Bool × Bool × ℝ)} [IsProbabilityMeasure P]
    (hP_ref : P ≪ cfRefMeasure) (href_P : cfRefMeasure ≪ P)
    {P_path : ℝ → Measure (Bool × Bool × ℝ)} {g : Lp ℝ 2 P}
    (hpath : MeasureTheory.HasModelDQMScoreAt cfStrictOverlapModel P_path P g)
    (p : Bool × Bool × ℝ → Prop) [DecidablePred p] (w : Bool × Bool × ℝ → ℝ) :
    Tendsto (fun t : ℝ ↦ ∑ x ∈ cfRefAtoms, if p x then (P_path t).real {x} * w x else 0)
      (𝓝[≠] 0) (𝓝 (∑ x ∈ cfRefAtoms, if p x then P.real {x} * w x else 0)) := by
  refine tendsto_finset_sum_real cfRefAtoms fun x hx ↦ ?_
  by_cases hpx : p x
  · simpa [hpx] using (tendsto_atom_real_cont hP_ref href_P hpath hx).mul_const (w x)
  · simp only [hpx, ↓reduceIte]; exact tendsto_const_nhds

end StrictOverlapAtoms

end Papers.arxiv_2509_22452
