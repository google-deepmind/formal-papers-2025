module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saptarshi Saha, Dhruv Vansraj Rathore,
   Utpal Garain, "Cyclic Counterfactuals under Shift-Scale Interventions", arXiv:2510.25005
   (v2), https://arxiv.org/abs/2510.25005v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Causal.CyclicSCM
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# Shift-Scale Interventions, Twin Networks, and Composition Algebra

This module formalizes shift-scale interventions on real-valued cyclic structural causal models,
twin-network shift-scale interventions and counterfactual distributions, the finite composition
algebra reducing iterated shift-scale interventions to a single affine intervention, and shared
`PiLp` diagonal-scaling and Lipschitz bounds (Saha, Rathore, and Garain, Definition 8,
Definition 9, Proposition 1, and Remark 1). All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_25005.shiftScaleIntervene`: Definition 8 shift-scale intervention.
- `Papers.arxiv_2510_25005.shiftScaleTwin`, `shiftScaleTwinFirst`, `shiftScaleTwinSecond`,
  `shiftScaleCounterfactualLaw`: Definition 9 twin-network interventions and counterfactual law.
- `Papers.arxiv_2510_25005.compShiftScale`, `compScale`, `compShift`, `compTarget`,
  `compShiftScaleFin`, `compShiftScale_eq_shiftScaleIntervene`, `abs_compScale_le_one`:
  finite composition algebra for Proposition 1.
- `Papers.arxiv_2510_25005.piLp_norm_diagScale_le`, `piLp_norm_diagScale_le_self`,
  `lipschitzWith_shiftScaleIntervene_mech`, `lipschitzWith_twinConst_mech`: shared `PiLp` bounds.
-/

public section

namespace Papers.arxiv_2510_25005

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-! ### 1. Shift-Scale Interventions (Definition 8) -/

section ShiftScaleIntervention

variable {ι J : Type*} {Ex : J → Type*} [Fintype ι] [Fintype J] [∀ j, MeasurableSpace (Ex j)]

theorem measurable_shiftScaleMech (M : CyclicSCM ι J (fun _ ↦ ℝ) Ex) (A : Set ι) (a b : ι → ℝ) :
    Measurable (Function.uncurry fun x e i ↦
      @ite _ (i ∈ A) (Classical.propDecidable (i ∈ A))
        (a i * M.mech x e i + b i) (M.mech x e i)) := by
  classical rw [measurable_pi_iff]; intro i; dsimp only [Function.uncurry]
  have hi_mech : Measurable (fun p : (ι → ℝ) × (∀ j, Ex j) ↦ M.mech p.1 p.2 i) :=
    (measurable_pi_apply i).comp M.measurable_mech
  by_cases hi : i ∈ A
  · simp only [hi, ↓reduceIte]; exact (measurable_const.mul hi_mech).add measurable_const
  · simp only [hi, ↓reduceIte]; exact hi_mech

/-- The **shift-scale intervention** $\mathrm{ss}(A, a_A, b_A)$ on a real-valued cyclic SCM
`M` (Definition 8), replacing `M.mech x e i` by `a i * M.mech x e i + b i` for `i ∈ A`. -/
noncomputable def shiftScaleIntervene (M : CyclicSCM ι J (fun _ ↦ ℝ) Ex)
    (A : Set ι) (a b : ι → ℝ) : CyclicSCM ι J (fun _ ↦ ℝ) Ex where
  mech x e i := @ite _ (i ∈ A) (Classical.propDecidable (i ∈ A))
    (a i * M.mech x e i + b i) (M.mech x e i)
  measurable_mech := measurable_shiftScaleMech M A a b
  exMeasure := M.exMeasure

theorem shiftScaleIntervene_def (M : CyclicSCM ι J (fun _ ↦ ℝ) Ex) (A : Set ι) (a b : ι → ℝ) :
    shiftScaleIntervene M A a b =
      { mech := fun x e i ↦ @ite _ (i ∈ A) (Classical.propDecidable (i ∈ A))
          (a i * M.mech x e i + b i) (M.mech x e i)
        measurable_mech := measurable_shiftScaleMech M A a b
        exMeasure := M.exMeasure } := by rfl

/-- Pointwise evaluation of `(shiftScaleIntervene M A a b).mech`. -/
@[simp, grind =]
theorem shiftScaleIntervene_mech_apply (M : CyclicSCM ι J (fun _ ↦ ℝ) Ex)
    (A : Set ι) (a b : ι → ℝ) [DecidablePred (· ∈ A)] (x : ι → ℝ) (e : ∀ j, Ex j) (i : ι) :
    (shiftScaleIntervene M A a b).mech x e i =
      if i ∈ A then a i * M.mech x e i + b i else M.mech x e i := by
  dsimp only [shiftScaleIntervene]; by_cases hi : i ∈ A <;> simp [hi]
@[simp] theorem shiftScaleIntervene_exMeasure (M : CyclicSCM ι J (fun _ ↦ ℝ) Ex)
    (A : Set ι) (a b : ι → ℝ) : (shiftScaleIntervene M A a b).exMeasure = M.exMeasure := by rfl

/-- Setting scale factors to `0` recovers `M.doIntervene A ξ`. -/
theorem shiftScaleIntervene_zero_eq_doIntervene (M : CyclicSCM ι J (fun _ ↦ ℝ) Ex)
    (A : Set ι) (ξ : ι → ℝ) : shiftScaleIntervene M A 0 ξ = M.doIntervene A ξ := by
  classical
  refine CyclicSCM.ext (funext fun x ↦ funext fun e ↦ funext fun i ↦ ?_)
    (CyclicSCM.doIntervene_exMeasure M A ξ).symm
  by_cases hi : i ∈ A <;> simp [hi]

@[simp] theorem shiftScaleIntervene_empty (M : CyclicSCM ι J (fun _ ↦ ℝ) Ex) (a b : ι → ℝ) :
    shiftScaleIntervene M ∅ a b = M := by
  classical exact CyclicSCM.ext (funext fun x ↦ funext fun e ↦ funext fun i ↦ by simp) rfl

@[simp] theorem shiftScaleIntervene_one_zero (M : CyclicSCM ι J (fun _ ↦ ℝ) Ex) (A : Set ι) :
    shiftScaleIntervene M A 1 0 = M := by
  classical
  refine CyclicSCM.ext (funext fun x ↦ funext fun e ↦ funext fun i ↦ ?_) rfl
  by_cases hi : i ∈ A <;> simp [hi]

end ShiftScaleIntervention

/-! ### 2. Twin-Network Shift-Scale Interventions and Counterfactual Law (Definition 9) -/

section ShiftScaleTwin

variable {ι J : Type*} {Ex : J → Type*} [Fintype ι] [Fintype J] [∀ j, MeasurableSpace (Ex j)]

/-- General shift-scale intervention on the twin SCM `M.twinConst` over `ι ⊕ ι`. -/
noncomputable def shiftScaleTwin (M : CyclicSCM ι J (fun _ ↦ ℝ) Ex)
    (A : Set (ι ⊕ ι)) (a b : ι ⊕ ι → ℝ) : CyclicSCM (ι ⊕ ι) J (fun _ ↦ ℝ) Ex :=
  shiftScaleIntervene M.twinConst A a b
theorem shiftScaleTwin_def (M : CyclicSCM ι J (fun _ ↦ ℝ) Ex) (A : Set (ι ⊕ ι))
    (a b : ι ⊕ ι → ℝ) : shiftScaleTwin M A a b = shiftScaleIntervene M.twinConst A a b := by rfl
@[simp, grind =] theorem shiftScaleTwin_mech_inl (M : CyclicSCM ι J (fun _ ↦ ℝ) Ex)
    (A : Set (ι ⊕ ι)) (a b : ι ⊕ ι → ℝ) [DecidablePred (· ∈ A)]
    (u : ι ⊕ ι → ℝ) (e : ∀ j, Ex j) (i : ι) :
    (shiftScaleTwin M A a b).mech u e (.inl i) =
      if Sum.inl i ∈ A then a (.inl i) * M.mech (fun i' ↦ u (.inl i')) e i + b (.inl i)
      else M.mech (fun i' ↦ u (.inl i')) e i := by
  rw [shiftScaleTwin_def, shiftScaleIntervene_mech_apply, CyclicSCM.twinConst_mech_inl]
@[simp, grind =] theorem shiftScaleTwin_mech_inr (M : CyclicSCM ι J (fun _ ↦ ℝ) Ex)
    (A : Set (ι ⊕ ι)) (a b : ι ⊕ ι → ℝ) [DecidablePred (· ∈ A)]
    (u : ι ⊕ ι → ℝ) (e : ∀ j, Ex j) (i : ι) :
    (shiftScaleTwin M A a b).mech u e (.inr i) =
      if Sum.inr i ∈ A then a (.inr i) * M.mech (fun i' ↦ u (.inr i')) e i + b (.inr i)
      else M.mech (fun i' ↦ u (.inr i')) e i := by
  rw [shiftScaleTwin_def, shiftScaleIntervene_mech_apply, CyclicSCM.twinConst_mech_inr]
@[simp] theorem shiftScaleTwin_exMeasure (M : CyclicSCM ι J (fun _ ↦ ℝ) Ex) (A : Set (ι ⊕ ι))
    (a b : ι ⊕ ι → ℝ) : (shiftScaleTwin M A a b).exMeasure = M.exMeasure := by
  rw [shiftScaleTwin_def, shiftScaleIntervene_exMeasure, CyclicSCM.twinConst_exMeasure]

/-- Shift-scale intervention applied only to the first (unprimed) twin copy `Sum.inl '' A`. -/
noncomputable def shiftScaleTwinFirst (M : CyclicSCM ι J (fun _ ↦ ℝ) Ex)
    (A : Set ι) (a b : ι → ℝ) : CyclicSCM (ι ⊕ ι) J (fun _ ↦ ℝ) Ex :=
  shiftScaleTwin M (Sum.inl '' A) (Sum.elim a fun _ ↦ 1) (Sum.elim b fun _ ↦ 0)
theorem shiftScaleTwinFirst_def (M : CyclicSCM ι J (fun _ ↦ ℝ) Ex) (A : Set ι) (a b : ι → ℝ) :
    shiftScaleTwinFirst M A a b =
      shiftScaleTwin M (Sum.inl '' A) (Sum.elim a fun _ ↦ 1) (Sum.elim b fun _ ↦ 0) := by rfl
@[simp, grind =] theorem shiftScaleTwinFirst_mech_inl (M : CyclicSCM ι J (fun _ ↦ ℝ) Ex)
    (A : Set ι) (a b : ι → ℝ) [DecidablePred (· ∈ A)] (u : ι ⊕ ι → ℝ) (e : ∀ j, Ex j) (i : ι) :
    (shiftScaleTwinFirst M A a b).mech u e (.inl i) =
      if i ∈ A then a i * M.mech (fun i' ↦ u (.inl i')) e i + b i
      else M.mech (fun i' ↦ u (.inl i')) e i := by
  classical
  rw [shiftScaleTwinFirst_def, shiftScaleTwin_mech_inl]; by_cases hi : i ∈ A <;> simp [hi]
@[simp, grind =] theorem shiftScaleTwinFirst_mech_inr (M : CyclicSCM ι J (fun _ ↦ ℝ) Ex)
    (A : Set ι) (a b : ι → ℝ) (u : ι ⊕ ι → ℝ) (e : ∀ j, Ex j) (i : ι) :
    (shiftScaleTwinFirst M A a b).mech u e (.inr i) = M.mech (fun i' ↦ u (.inr i')) e i := by
  classical rw [shiftScaleTwinFirst_def, shiftScaleTwin_mech_inr]; simp
@[simp] theorem shiftScaleTwinFirst_exMeasure (M : CyclicSCM ι J (fun _ ↦ ℝ) Ex)
    (A : Set ι) (a b : ι → ℝ) : (shiftScaleTwinFirst M A a b).exMeasure = M.exMeasure := by
  rw [shiftScaleTwinFirst_def, shiftScaleTwin_exMeasure]

/-- Shift-scale intervention applied only to the second (primed) twin copy `Sum.inr '' A`. -/
noncomputable def shiftScaleTwinSecond (M : CyclicSCM ι J (fun _ ↦ ℝ) Ex)
    (A : Set ι) (a b : ι → ℝ) : CyclicSCM (ι ⊕ ι) J (fun _ ↦ ℝ) Ex :=
  shiftScaleTwin M (Sum.inr '' A) (Sum.elim (fun _ ↦ 1) a) (Sum.elim (fun _ ↦ 0) b)
theorem shiftScaleTwinSecond_def (M : CyclicSCM ι J (fun _ ↦ ℝ) Ex) (A : Set ι) (a b : ι → ℝ) :
    shiftScaleTwinSecond M A a b =
      shiftScaleTwin M (Sum.inr '' A) (Sum.elim (fun _ ↦ 1) a) (Sum.elim (fun _ ↦ 0) b) := by
  rfl
@[simp, grind =] theorem shiftScaleTwinSecond_mech_inl (M : CyclicSCM ι J (fun _ ↦ ℝ) Ex)
    (A : Set ι) (a b : ι → ℝ) (u : ι ⊕ ι → ℝ) (e : ∀ j, Ex j) (i : ι) :
    (shiftScaleTwinSecond M A a b).mech u e (.inl i) = M.mech (fun i' ↦ u (.inl i')) e i := by
  classical rw [shiftScaleTwinSecond_def, shiftScaleTwin_mech_inl]; simp
@[simp, grind =] theorem shiftScaleTwinSecond_mech_inr (M : CyclicSCM ι J (fun _ ↦ ℝ) Ex)
    (A : Set ι) (a b : ι → ℝ) [DecidablePred (· ∈ A)] (u : ι ⊕ ι → ℝ) (e : ∀ j, Ex j) (i : ι) :
    (shiftScaleTwinSecond M A a b).mech u e (.inr i) =
      if i ∈ A then a i * M.mech (fun i' ↦ u (.inr i')) e i + b i
      else M.mech (fun i' ↦ u (.inr i')) e i := by
  classical
  rw [shiftScaleTwinSecond_def, shiftScaleTwin_mech_inr]; by_cases hi : i ∈ A <;> simp [hi]
@[simp] theorem shiftScaleTwinSecond_exMeasure (M : CyclicSCM ι J (fun _ ↦ ℝ) Ex)
    (A : Set ι) (a b : ι → ℝ) : (shiftScaleTwinSecond M A a b).exMeasure = M.exMeasure := by
  rw [shiftScaleTwinSecond_def, shiftScaleTwin_exMeasure]

/-- The **shift-scale counterfactual distribution** (Definition 9): joint pushforward law on
`(ι → ℝ) × (ι → ℝ)` of a twin-network solution `X_twin : Ω → ι ⊕ ι → ℝ` under `P`. -/
noncomputable def shiftScaleCounterfactualLaw {ι : Type*} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X_twin : Ω → ι ⊕ ι → ℝ) : Measure ((ι → ℝ) × (ι → ℝ)) :=
  CyclicSCM.counterfactualLaw P
    (fun ω k ↦ match k with | .inl i => X_twin ω (.inl i) | .inr i => X_twin ω (.inr i))
theorem shiftScaleCounterfactualLaw_def {ι : Type*} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X_twin : Ω → ι ⊕ ι → ℝ) :
    shiftScaleCounterfactualLaw P X_twin = CyclicSCM.counterfactualLaw P
      (fun ω k ↦ match k with | .inl i => X_twin ω (.inl i) | .inr i => X_twin ω (.inr i)) := by
  rfl
/-- Explicit pushforward formula for `shiftScaleCounterfactualLaw` via `CyclicSCM.twinSplit`. -/
@[simp] theorem shiftScaleCounterfactualLaw_apply {ι : Type*} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X_twin : Ω → ι ⊕ ι → ℝ) :
    shiftScaleCounterfactualLaw P X_twin =
      P.map (fun ω ↦ (fun i ↦ X_twin ω (.inl i), fun i ↦ X_twin ω (.inr i))) := by
  rw [shiftScaleCounterfactualLaw_def, CyclicSCM.counterfactualLaw_def]
  simp only [CyclicSCM.twinSplit_apply]; rfl

end ShiftScaleTwin

/-! ### 3. Finite Composition Algebra (Proposition 1) -/

section CompositionAlgebra

variable {ι : Type*}

/-- Effective target coordinate set $\bigcup_r \tilde{\mathcal I}^{(r)}$ of `steps`. -/
def compTarget (steps : List (Set ι × (ι → ℝ) × (ι → ℝ))) : Set ι := ⋃ s ∈ steps, s.1
theorem compTarget_def (steps : List (Set ι × (ι → ℝ) × (ι → ℝ))) :
    compTarget steps = ⋃ s ∈ steps, s.1 := by rfl
@[simp] theorem compTarget_nil :
    compTarget ([] : List (Set ι × (ι → ℝ) × (ι → ℝ))) = ∅ := by simp [compTarget_def]
@[simp] theorem compTarget_cons (s : Set ι × (ι → ℝ) × (ι → ℝ))
    (steps : List (Set ι × (ι → ℝ) × (ι → ℝ))) :
    compTarget (s :: steps) = s.1 ∪ compTarget steps := by simp [compTarget_def]
@[simp] theorem compTarget_append (steps₁ steps₂ : List (Set ι × (ι → ℝ) × (ι → ℝ))) :
    compTarget (steps₁ ++ steps₂) = compTarget steps₁ ∪ compTarget steps₂ := by
  induction steps₁ with | nil => simp | cons s rest ih => simp [ih, Set.union_assoc]

/-- Effective multiplicative scale factor $a^{\mathrm{comp}}_i$ of a finite sequence `steps`. -/
noncomputable def compScale (steps : List (Set ι × (ι → ℝ) × (ι → ℝ))) (i : ι) : ℝ :=
  steps.foldl (fun c s ↦ @ite _ (i ∈ s.1) (Classical.propDecidable (i ∈ s.1)) (s.2.1 i * c) c) 1
theorem compScale_def (steps : List (Set ι × (ι → ℝ) × (ι → ℝ))) (i : ι) :
    compScale steps i = steps.foldl
      (fun c s ↦ @ite _ (i ∈ s.1) (Classical.propDecidable (i ∈ s.1)) (s.2.1 i * c) c) 1 := by
  rfl
private theorem foldl_compScale_eq (steps : List (Set ι × (ι → ℝ) × (ι → ℝ))) (i : ι) (c₀ : ℝ) :
    steps.foldl
        (fun c s ↦ @ite _ (i ∈ s.1) (Classical.propDecidable (i ∈ s.1)) (s.2.1 i * c) c) c₀ =
      compScale steps i * c₀ := by
  induction steps generalizing c₀ with
  | nil => simp [compScale_def]
  | cons s rest ih =>
    rw [List.foldl_cons]; by_cases hi : i ∈ s.1
    · simp only [hi, ↓reduceIte]; rw [ih (s.2.1 i * c₀)]
      conv_rhs => rw [compScale_def, List.foldl_cons]
      simp only [hi, ↓reduceIte]; rw [ih (s.2.1 i * 1)]; ring
    · simp only [hi, ↓reduceIte]; rw [ih c₀]
      conv_rhs => rw [compScale_def, List.foldl_cons]
      simp only [hi, ↓reduceIte]; rw [← compScale_def]
@[simp] theorem compScale_nil (i : ι) :
    compScale ([] : List (Set ι × (ι → ℝ) × (ι → ℝ))) i = 1 := by rfl
theorem compScale_cons (s : Set ι × (ι → ℝ) × (ι → ℝ))
    (steps : List (Set ι × (ι → ℝ) × (ι → ℝ))) (i : ι) [Decidable (i ∈ s.1)] :
    compScale (s :: steps) i = (if i ∈ s.1 then s.2.1 i else 1) * compScale steps i := by
  rw [compScale_def, List.foldl_cons]; by_cases hi : i ∈ s.1
  · simp only [hi, ↓reduceIte]; rw [foldl_compScale_eq, mul_one, mul_comm]
  · simp only [hi, ↓reduceIte, one_mul, ← compScale_def]
theorem compScale_append (steps₁ steps₂ : List (Set ι × (ι → ℝ) × (ι → ℝ))) (i : ι) :
    compScale (steps₁ ++ steps₂) i = compScale steps₁ i * compScale steps₂ i := by
  rw [compScale_def, List.foldl_append, foldl_compScale_eq, ← compScale_def, mul_comm]

/-- Product formula $a^{\mathrm{comp}}_i = \prod_{r : i \in \tilde{\mathcal I}^{(r)}} a^{(r)}_i$.
-/
theorem compScale_eq_prod (steps : List (Set ι × (ι → ℝ) × (ι → ℝ))) (i : ι) :
    compScale steps i = (steps.map fun s ↦
      @ite _ (i ∈ s.1) (Classical.propDecidable (i ∈ s.1)) (s.2.1 i) 1).prod := by
  classical induction steps with
  | nil => simp
  | cons s rest ih => rw [compScale_cons, List.map_cons, List.prod_cons, ih]

/-- Effective additive shift $b^{\mathrm{comp}}_i$ of a finite sequence `steps`. -/
noncomputable def compShift (steps : List (Set ι × (ι → ℝ) × (ι → ℝ))) (i : ι) : ℝ :=
  steps.foldl
    (fun d s ↦ @ite _ (i ∈ s.1) (Classical.propDecidable (i ∈ s.1)) (s.2.1 i * d + s.2.2 i) d) 0
theorem compShift_def (steps : List (Set ι × (ι → ℝ) × (ι → ℝ))) (i : ι) :
    compShift steps i = steps.foldl (fun d s ↦
      @ite _ (i ∈ s.1) (Classical.propDecidable (i ∈ s.1)) (s.2.1 i * d + s.2.2 i) d) 0 := by rfl
private theorem foldl_compShift_eq (steps : List (Set ι × (ι → ℝ) × (ι → ℝ))) (i : ι) (d₀ : ℝ) :
    steps.foldl
        (fun d s ↦
          @ite _ (i ∈ s.1) (Classical.propDecidable (i ∈ s.1)) (s.2.1 i * d + s.2.2 i) d) d₀ =
      compScale steps i * d₀ + compShift steps i := by
  classical induction steps generalizing d₀ with
  | nil => simp [compShift_def]
  | cons s rest ih =>
    rw [List.foldl_cons]; by_cases hi : i ∈ s.1
    · simp only [hi, ↓reduceIte]; rw [ih (s.2.1 i * d₀ + s.2.2 i), compScale_cons]
      conv_rhs => rw [compShift_def, List.foldl_cons]
      simp only [hi, ↓reduceIte]; rw [ih (s.2.1 i * 0 + s.2.2 i)]; ring
    · simp only [hi, ↓reduceIte]; rw [ih d₀, compScale_cons]
      conv_rhs => rw [compShift_def, List.foldl_cons]
      simp only [hi, ↓reduceIte]; rw [← compShift_def]; ring
@[simp] theorem compShift_nil (i : ι) :
    compShift ([] : List (Set ι × (ι → ℝ) × (ι → ℝ))) i = 0 := by rfl
theorem compShift_cons (s : Set ι × (ι → ℝ) × (ι → ℝ))
    (steps : List (Set ι × (ι → ℝ) × (ι → ℝ))) (i : ι) [Decidable (i ∈ s.1)] :
    compShift (s :: steps) i =
      compScale steps i * (if i ∈ s.1 then s.2.2 i else 0) + compShift steps i := by
  rw [compShift_def, List.foldl_cons]; by_cases hi : i ∈ s.1
  · simp only [hi, ↓reduceIte, mul_zero, zero_add]; exact foldl_compShift_eq steps i (s.2.2 i)
  · simp only [hi, ↓reduceIte, mul_zero, zero_add, ← compShift_def]
theorem compShift_append (steps₁ steps₂ : List (Set ι × (ι → ℝ) × (ι → ℝ))) (i : ι) :
    compShift (steps₁ ++ steps₂) i =
      compScale steps₂ i * compShift steps₁ i + compShift steps₂ i := by
  rw [compShift_def, List.foldl_append, ← compShift_def, foldl_compShift_eq]

/-- If `|a i| ≤ 1` on every intervened coordinate in `steps`, then `∀ i, |compScale steps i| ≤ 1`.
-/
theorem abs_compScale_le_one (steps : List (Set ι × (ι → ℝ) × (ι → ℝ)))
    (h : ∀ s ∈ steps, ∀ i ∈ s.1, |s.2.1 i| ≤ 1) (i : ι) : |compScale steps i| ≤ 1 := by
  classical induction steps with
  | nil => simp
  | cons s rest ih =>
    rw [compScale_cons, abs_mul]
    have hs : |if i ∈ s.1 then s.2.1 i else 1| ≤ 1 := by
      by_cases hi : i ∈ s.1
      · simp only [hi, ↓reduceIte]; exact h s List.mem_cons_self i hi
      · simp only [hi, ↓reduceIte, abs_one, le_refl]
    exact (mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans
      (by simpa using ih fun s' hs' ↦ h s' (List.mem_cons_of_mem s hs'))

theorem compTarget_ofFn {m : ℕ} (A : Fin m → Set ι) (a b : Fin m → ι → ℝ) :
    compTarget (List.ofFn fun r ↦ (A r, a r, b r)) = ⋃ r, A r := by
  ext i; simp [compTarget_def, List.mem_ofFn]

theorem compScale_ofFn {m : ℕ} (A : Fin m → Set ι) (a b : Fin m → ι → ℝ) (i : ι)
    [∀ r, Decidable (i ∈ A r)] :
    compScale (List.ofFn fun r ↦ (A r, a r, b r)) i =
      ∏ r : Fin m, if i ∈ A r then a r i else 1 := by
  rw [compScale_eq_prod, List.map_ofFn, List.prod_ofFn]
  refine Finset.prod_congr rfl fun r _ ↦ ?_; by_cases hi : i ∈ A r <;> simp [hi]

theorem abs_compScale_ofFn_le_one {m : ℕ} (A : Fin m → Set ι) (a b : Fin m → ι → ℝ)
    (h : ∀ r i, i ∈ A r → |a r i| ≤ 1) (i : ι) :
    |compScale (List.ofFn fun r ↦ (A r, a r, b r)) i| ≤ 1 :=
  abs_compScale_le_one _ (by
    rintro s hs j hj; rw [List.mem_ofFn] at hs; rcases hs with ⟨r, rfl⟩; exact h r j hj) i

section CompSCM

variable {J : Type*} {Ex : J → Type*} [Fintype ι] [Fintype J] [∀ j, MeasurableSpace (Ex j)]

/-- Successive application of a finite list of shift-scale interventions to `M`. -/
noncomputable def compShiftScale (steps : List (Set ι × (ι → ℝ) × (ι → ℝ)))
    (M : CyclicSCM ι J (fun _ ↦ ℝ) Ex) : CyclicSCM ι J (fun _ ↦ ℝ) Ex :=
  steps.foldl (fun acc s ↦ shiftScaleIntervene acc s.1 s.2.1 s.2.2) M
theorem compShiftScale_def (steps : List (Set ι × (ι → ℝ) × (ι → ℝ)))
    (M : CyclicSCM ι J (fun _ ↦ ℝ) Ex) : compShiftScale steps M =
      steps.foldl (fun acc s ↦ shiftScaleIntervene acc s.1 s.2.1 s.2.2) M := by rfl
@[simp] theorem compShiftScale_nil (M : CyclicSCM ι J (fun _ ↦ ℝ) Ex) :
    compShiftScale ([] : List (Set ι × (ι → ℝ) × (ι → ℝ))) M = M := by rfl
theorem compShiftScale_cons (s : Set ι × (ι → ℝ) × (ι → ℝ))
    (steps : List (Set ι × (ι → ℝ) × (ι → ℝ))) (M : CyclicSCM ι J (fun _ ↦ ℝ) Ex) :
    compShiftScale (s :: steps) M =
      compShiftScale steps (shiftScaleIntervene M s.1 s.2.1 s.2.2) := by rfl
theorem compShiftScale_append (steps₁ steps₂ : List (Set ι × (ι → ℝ) × (ι → ℝ)))
    (M : CyclicSCM ι J (fun _ ↦ ℝ) Ex) :
    compShiftScale (steps₁ ++ steps₂) M = compShiftScale steps₂ (compShiftScale steps₁ M) := by
  simp only [compShiftScale_def, List.foldl_append]

private theorem compShiftScale_foldl_invariant (M : CyclicSCM ι J (fun _ ↦ ℝ) Ex)
    (steps : List (Set ι × (ι → ℝ) × (ι → ℝ))) :
    ∀ (T : Set ι) (c d : ι → ℝ), (∀ i ∉ T, c i = 1 ∧ d i = 0) →
      steps.foldl (fun acc s ↦ shiftScaleIntervene acc s.1 s.2.1 s.2.2)
          (shiftScaleIntervene M T c d) =
        shiftScaleIntervene M (T ∪ compTarget steps)
          (fun i ↦ compScale steps i * c i)
          (fun i ↦ compScale steps i * d i + compShift steps i) := by
  classical induction steps with
  | nil => intro T c d _; simp
  | cons s rest ih =>
    intro T c d hcd; rw [List.foldl_cons]
    let c' : ι → ℝ := fun i ↦ if i ∈ s.1 then s.2.1 i * c i else c i
    let d' : ι → ℝ := fun i ↦ if i ∈ s.1 then s.2.1 i * d i + s.2.2 i else d i
    have hstep : shiftScaleIntervene (shiftScaleIntervene M T c d) s.1 s.2.1 s.2.2 =
        shiftScaleIntervene M (T ∪ s.1) c' d' := by
      refine CyclicSCM.ext (funext fun x ↦ funext fun e ↦ funext fun i ↦ ?_) rfl
      by_cases hiA : i ∈ s.1 <;> by_cases hiT : i ∈ T
      · simp [c', d', hiA, hiT]; ring
      · obtain ⟨hc1, hd0⟩ := hcd i hiT; simp [c', d', hiA, hiT, hc1, hd0]
      · simp [c', d', hiA, hiT]
      · simp [c', d', hiA, hiT]
    have hcd' : ∀ i ∉ T ∪ s.1, c' i = 1 ∧ d' i = 0 := fun i hi ↦ by
      rw [mem_union, not_or] at hi; obtain ⟨hc1, hd0⟩ := hcd i hi.1; simp [c', d', hi.2, hc1, hd0]
    rw [hstep, ih (T ∪ s.1) c' d' hcd']
    refine CyclicSCM.ext (funext fun x ↦ funext fun e ↦ funext fun i ↦ ?_) rfl
    have hmul : compScale rest i * c' i = compScale (s :: rest) i * c i := by
      rw [compScale_cons]; by_cases hi : i ∈ s.1 <;> simp [c', hi, mul_assoc, mul_left_comm]
    have hadd : compScale rest i * d' i + compShift rest i =
        compScale (s :: rest) i * d i + compShift (s :: rest) i := by
      rw [compScale_cons, compShift_cons]
      by_cases hi : i ∈ s.1
      · simp [d', hi]; ring
      · simp [d', hi]
    rw [show T ∪ s.1 ∪ compTarget rest = T ∪ compTarget (s :: rest) by
      rw [compTarget_cons, Set.union_assoc]]
    by_cases himem : i ∈ T ∪ compTarget (s :: rest)
    · simp only [shiftScaleIntervene_mech_apply, himem, ↓reduceIte, hmul, hadd]
    · simp only [shiftScaleIntervene_mech_apply, himem, ↓reduceIte]

/-- **Composition reduction**: any finite sequence of shift-scale interventions reduces to
`shiftScaleIntervene M (compTarget steps) (compScale steps) (compShift steps)`. -/
theorem compShiftScale_eq_shiftScaleIntervene (steps : List (Set ι × (ι → ℝ) × (ι → ℝ)))
    (M : CyclicSCM ι J (fun _ ↦ ℝ) Ex) :
    compShiftScale steps M =
      shiftScaleIntervene M (compTarget steps) (compScale steps) (compShift steps) := by
  have h0 : shiftScaleIntervene M ∅ (fun _ ↦ 1) (fun _ ↦ 0) = M := shiftScaleIntervene_empty M _ _
  have hinv := compShiftScale_foldl_invariant M steps ∅ (fun _ ↦ 1) (fun _ ↦ 0)
    fun _ _ ↦ ⟨rfl, rfl⟩
  rw [h0, empty_union] at hinv; simpa [compShiftScale_def] using hinv

@[simp] theorem compShiftScale_exMeasure (steps : List (Set ι × (ι → ℝ) × (ι → ℝ)))
    (M : CyclicSCM ι J (fun _ ↦ ℝ) Ex) : (compShiftScale steps M).exMeasure = M.exMeasure := by
  rw [compShiftScale_eq_shiftScaleIntervene, shiftScaleIntervene_exMeasure]

/-- `Fin m`-indexed wrapper for finite compositions of shift-scale interventions. -/
noncomputable def compShiftScaleFin {m : ℕ} (A : Fin m → Set ι) (a b : Fin m → ι → ℝ)
    (M : CyclicSCM ι J (fun _ ↦ ℝ) Ex) : CyclicSCM ι J (fun _ ↦ ℝ) Ex :=
  compShiftScale (List.ofFn fun r ↦ (A r, a r, b r)) M
theorem compShiftScaleFin_def {m : ℕ} (A : Fin m → Set ι) (a b : Fin m → ι → ℝ)
    (M : CyclicSCM ι J (fun _ ↦ ℝ) Ex) :
    compShiftScaleFin A a b M = compShiftScale (List.ofFn fun r ↦ (A r, a r, b r)) M := by rfl

/-- Reduction of `compShiftScaleFin` to a single `shiftScaleIntervene`. -/
theorem compShiftScaleFin_eq_shiftScaleIntervene {m : ℕ} (A : Fin m → Set ι) (a b : Fin m → ι → ℝ)
    (M : CyclicSCM ι J (fun _ ↦ ℝ) Ex) [∀ i r, Decidable (i ∈ A r)] :
    compShiftScaleFin A a b M =
      shiftScaleIntervene M (⋃ r, A r) (fun i ↦ ∏ r : Fin m, if i ∈ A r then a r i else 1)
        (compShift (List.ofFn fun r ↦ (A r, a r, b r))) := by
  have hc : compScale (List.ofFn fun r ↦ (A r, a r, b r)) =
      fun i ↦ ∏ r : Fin m, if i ∈ A r then a r i else 1 := funext fun i ↦ compScale_ofFn A a b i
  rw [compShiftScaleFin_def, compShiftScale_eq_shiftScaleIntervene, compTarget_ofFn, hc]

end CompSCM

end CompositionAlgebra

/-! ### 4. `PiLp` Diagonal Scaling and Mechanism Lipschitz Bounds -/

section LpBounds

/-- Diagonal coordinate scaling by `c : ι → ℝ` bounded by `C ≥ 0` scales `PiLp p` norms by `≤ C`.
-/
theorem piLp_norm_diagScale_le {ι : Type*} [Fintype ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {c : ι → ℝ} {C : ℝ} (hC : 0 ≤ C) (hc : ∀ i, |c i| ≤ C) (x : PiLp p (fun _ : ι ↦ ℝ)) :
    ‖WithLp.toLp p (fun i ↦ c i * x i)‖ ≤ C * ‖x‖ := by
  rcases p.dichotomy with rfl | hp
  · rw [PiLp.norm_eq_ciSup]
    refine Real.iSup_le (fun i ↦ ?_) (mul_nonneg hC (norm_nonneg x))
    have hxi : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    rw [PiLp.toLp_apply, Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_right (hc i) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hxi hC)
  · have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp
    rw [PiLp.norm_eq_sum hp_pos, PiLp.norm_eq_sum hp_pos]
    have hsum : ∑ i : ι, ‖(WithLp.toLp p (fun i ↦ c i * x i)) i‖ ^ p.toReal ≤
        C ^ p.toReal * ∑ i : ι, ‖x i‖ ^ p.toReal := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [PiLp.toLp_apply, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _)
        (by simpa [Real.norm_eq_abs] using hc i) hp_pos.le) (Real.rpow_nonneg (norm_nonneg _) _)
    refine (Real.rpow_le_rpow
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hsum
      (one_div_pos.mpr hp_pos).le).trans_eq ?_
    rw [Real.mul_rpow (Real.rpow_nonneg hC _)
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul hC, mul_one_div_cancel hp_pos.ne', Real.rpow_one]

/-- Diagonal scaling by `c : ι → ℝ` with `∀ i, |c i| ≤ 1` does not enlarge `PiLp p` norms. -/
theorem piLp_norm_diagScale_le_self {ι : Type*} [Fintype ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {c : ι → ℝ} (hc : ∀ i, |c i| ≤ 1) (x : PiLp p (fun _ : ι ↦ ℝ)) :
    ‖WithLp.toLp p (fun i ↦ c i * x i)‖ ≤ ‖x‖ := by
  simpa using piLp_norm_diagScale_le zero_le_one hc x

variable {ι J : Type*} {Ex : J → Type*}
  [Fintype ι] [Fintype J] [∀ j, MeasurableSpace (Ex j)] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Lipschitz constant `max 1 M_a * κ` for the shift-scale intervened mechanism on `PiLp p`. -/
theorem lipschitzWith_shiftScaleIntervene_mech (M : CyclicSCM ι J (fun _ ↦ ℝ) Ex)
    (A : Set ι) (a b : ι → ℝ) {κ M_a : ℝ≥0}
    (hκ : ∀ e, LipschitzWith κ (fun x : PiLp p (fun _ : ι ↦ ℝ) ↦ WithLp.toLp p (M.mech x.ofLp e)))
    (ha : ∀ i ∈ A, ‖a i‖₊ ≤ M_a) (e : ∀ j, Ex j) :
    LipschitzWith (max 1 M_a * κ) (fun x : PiLp p (fun _ : ι ↦ ℝ) ↦
      WithLp.toLp p ((shiftScaleIntervene M A a b).mech x.ofLp e)) := by
  classical
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  let c : ι → ℝ := fun i ↦ if i ∈ A then a i else 1
  have hc : ∀ i, |c i| ≤ ((max 1 M_a : ℝ≥0) : ℝ) := fun i ↦ by
    by_cases hi : i ∈ A
    · simp only [c, hi, ↓reduceIte]
      exact le_trans (by simpa [Real.norm_eq_abs] using NNReal.coe_le_coe.mpr (ha i hi))
        (by exact_mod_cast le_max_right (1 : ℝ≥0) M_a)
    · simp only [c, hi, ↓reduceIte, abs_one]; exact_mod_cast le_max_left (1 : ℝ≥0) M_a
  have hdiff : WithLp.toLp p ((shiftScaleIntervene M A a b).mech x.ofLp e) -
      WithLp.toLp p ((shiftScaleIntervene M A a b).mech y.ofLp e) =
      WithLp.toLp p (fun i ↦ c i * (M.mech x.ofLp e i - M.mech y.ofLp e i)) := by
    rw [← WithLp.toLp_sub]; congr 1; funext i
    simp only [Pi.sub_apply, shiftScaleIntervene_mech_apply, c]
    by_cases hi : i ∈ A
    · simp only [hi, ↓reduceIte]; ring
    · simp only [hi, ↓reduceIte, one_mul]
  have hnorm_diff : ‖WithLp.toLp p (fun i ↦ M.mech x.ofLp e i - M.mech y.ofLp e i)‖ =
      dist (WithLp.toLp p (M.mech x.ofLp e)) (WithLp.toLp p (M.mech y.ofLp e)) := by
    rw [dist_eq_norm, ← WithLp.toLp_sub]; rfl
  rw [dist_eq_norm, hdiff]
  refine (piLp_norm_diagScale_le (NNReal.coe_nonneg _) hc
    (WithLp.toLp p fun i ↦ M.mech x.ofLp e i - M.mech y.ofLp e i)).trans ?_
  rw [hnorm_diff, NNReal.coe_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((hκ e).dist_le_mul x y) (NNReal.coe_nonneg _)

/-- When `M_a ≤ 1`, shift-scale intervention preserves the Lipschitz constant `κ`. -/
theorem lipschitzWith_shiftScaleIntervene_mech_of_le_one (M : CyclicSCM ι J (fun _ ↦ ℝ) Ex)
    (A : Set ι) (a b : ι → ℝ) {κ M_a : ℝ≥0}
    (hκ : ∀ e, LipschitzWith κ (fun x : PiLp p (fun _ : ι ↦ ℝ) ↦ WithLp.toLp p (M.mech x.ofLp e)))
    (ha : ∀ i ∈ A, ‖a i‖₊ ≤ M_a) (hMa : M_a ≤ 1) (e : ∀ j, Ex j) :
    LipschitzWith κ (fun x : PiLp p (fun _ : ι ↦ ℝ) ↦
      WithLp.toLp p ((shiftScaleIntervene M A a b).mech x.ofLp e)) := by
  simpa [max_eq_left hMa] using lipschitzWith_shiftScaleIntervene_mech M A a b hκ ha e

/-- Direct `|a i| ≤ 1` specialization preserving the Lipschitz constant `κ`. -/
theorem lipschitzWith_shiftScaleIntervene_mech_of_abs_le_one (M : CyclicSCM ι J (fun _ ↦ ℝ) Ex)
    (A : Set ι) (a b : ι → ℝ) {κ : ℝ≥0}
    (hκ : ∀ e, LipschitzWith κ (fun x : PiLp p (fun _ : ι ↦ ℝ) ↦ WithLp.toLp p (M.mech x.ofLp e)))
    (ha : ∀ i ∈ A, |a i| ≤ 1) (e : ∀ j, Ex j) :
    LipschitzWith κ (fun x : PiLp p (fun _ : ι ↦ ℝ) ↦
      WithLp.toLp p ((shiftScaleIntervene M A a b).mech x.ofLp e)) :=
  lipschitzWith_shiftScaleIntervene_mech_of_le_one M A a b hκ (fun i hi ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]; exact ha i hi) le_rfl e

/-- Remark 1 bound: if `∃ i ∈ A, 1 ≤ |a i|`, then `max 1 M_a = M_a`, giving `M_a * κ`. -/
theorem lipschitzWith_shiftScaleIntervene_mech_of_exists_one_le (M : CyclicSCM ι J (fun _ ↦ ℝ) Ex)
    (A : Set ι) (a b : ι → ℝ) {κ M_a : ℝ≥0}
    (hκ : ∀ e, LipschitzWith κ (fun x : PiLp p (fun _ : ι ↦ ℝ) ↦ WithLp.toLp p (M.mech x.ofLp e)))
    (ha : ∀ i ∈ A, ‖a i‖₊ ≤ M_a) (hge : ∃ i ∈ A, 1 ≤ |a i|) (e : ∀ j, Ex j) :
    LipschitzWith (M_a * κ) (fun x : PiLp p (fun _ : ι ↦ ℝ) ↦
      WithLp.toLp p ((shiftScaleIntervene M A a b).mech x.ofLp e)) := by
  obtain ⟨i₀, hi₀, h1⟩ := hge
  have hMa : 1 ≤ M_a := by
    exact_mod_cast le_trans h1
      (by simpa [Real.norm_eq_abs] using NNReal.coe_le_coe.mpr (ha i₀ hi₀))
  simpa [max_eq_right hMa] using lipschitzWith_shiftScaleIntervene_mech M A a b hκ ha e

/-- `M.twinConst.mech` inherits the `PiLp p` Lipschitz constant `κ` of `M.mech`. -/
theorem lipschitzWith_twinConst_mech (M : CyclicSCM ι J (fun _ ↦ ℝ) Ex) {κ : ℝ≥0}
    (hκ : ∀ e, LipschitzWith κ (fun x : PiLp p (fun _ : ι ↦ ℝ) ↦ WithLp.toLp p (M.mech x.ofLp e)))
    (e : ∀ j, Ex j) :
    LipschitzWith κ
      (fun u : PiLp p (fun _ : ι ⊕ ι ↦ ℝ) ↦ WithLp.toLp p (M.twinConst.mech u.ofLp e)) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  let eSum := PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) p (fun _ : ι ⊕ ι ↦ ℝ)
  let g : PiLp p (fun _ : ι ⊕ ι ↦ ℝ) → PiLp p (fun _ : ι ⊕ ι ↦ ℝ) :=
    fun w ↦ WithLp.toLp p (M.twinConst.mech w.ofLp e)
  have hfst : ∀ w, (eSum (g w)).fst = WithLp.toLp p (M.mech (eSum w).fst.ofLp e) := fun w ↦ by
    ext i; exact CyclicSCM.twinConst_mech_inl M w.ofLp e i
  have hsnd : ∀ w, (eSum (g w)).snd = WithLp.toLp p (M.mech (eSum w).snd.ofLp e) := fun w ↦ by
    ext i; exact CyclicSCM.twinConst_mech_inr M w.ofLp e i
  have hf₁ : dist (eSum (g u)).fst (eSum (g v)).fst ≤ κ * dist (eSum u).fst (eSum v).fst := by
    rw [hfst u, hfst v]; exact (hκ e).dist_le_mul (eSum u).fst (eSum v).fst
  have hf₂ : dist (eSum (g u)).snd (eSum (g v)).snd ≤ κ * dist (eSum u).snd (eSum v).snd := by
    rw [hsnd u, hsnd v]; exact (hκ e).dist_le_mul (eSum u).snd (eSum v).snd
  rw [← eSum.isometry.dist_eq (g u) (g v), ← eSum.isometry.dist_eq u v]
  rcases p.dichotomy with rfl | hp
  · rw [WithLp.prod_dist_eq_sup, WithLp.prod_dist_eq_sup, mul_max_of_nonneg _ _ κ.coe_nonneg]
    exact sup_le_sup hf₁ hf₂
  · have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp
    rw [WithLp.prod_dist_eq_add hp_pos, WithLp.prod_dist_eq_add hp_pos]
    have hle : dist (eSum (g u)).fst (eSum (g v)).fst ^ p.toReal +
        dist (eSum (g u)).snd (eSum (g v)).snd ^ p.toReal ≤
        (κ : ℝ) ^ p.toReal * (dist (eSum u).fst (eSum v).fst ^ p.toReal +
          dist (eSum u).snd (eSum v).snd ^ p.toReal) := by
      rw [mul_add, ← Real.mul_rpow κ.coe_nonneg dist_nonneg,
        ← Real.mul_rpow κ.coe_nonneg dist_nonneg]; gcongr
    refine (Real.rpow_le_rpow (by positivity) hle (one_div_pos.mpr hp_pos).le).trans_eq ?_
    rw [Real.mul_rpow (Real.rpow_nonneg κ.coe_nonneg _) (by positivity),
      ← Real.rpow_mul κ.coe_nonneg, mul_one_div_cancel hp_pos.ne', Real.rpow_one]

end LpBounds

end Papers.arxiv_2510_25005
