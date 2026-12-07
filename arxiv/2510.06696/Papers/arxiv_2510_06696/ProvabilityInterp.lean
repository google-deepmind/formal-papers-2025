module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mojtaba Mojtahedi, Borja Sierra Miranda,
   "Provability Models", arXiv:2510.06696, https://arxiv.org/abs/2510.06696. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Modal.ProvabilityCompleteness
public import Papers.arxiv_2510_06696.Defs

/-!
# Propositional-Provability Interpretations for Modal Logics

Formalization of Appendix A of *Provability Models* by Mojtaba Mojtahedi and Borja Sierra Miranda
(`arXiv:2510.06696`), treating the `T`-provability interpretation of unimodal formulas:

- **Phrases, Conjunctive Normal Form, and `T`-provability interpretation**:
  `atomOrBoxToFormula`, `Phrase`, `Phrase.toFormula`, `Phrase.Holds`,
  `Phrase.holds_iff_forall_propEval`, `exists_cnf`, `ProvInterp`, `provInterp_iff_forall_propEval`,
  `provInterp_iff_exists_cnf`, and `PL`.
- **Non-uniqueness of conjunctive normal forms**:
  `cnf_not_unique` (showing that classically equivalent finite sets of phrases need not coincide as
  sets, while `ProvInterp` remains independent of the chosen conjunctive normal form).
- **Invariance under classical equivalence**:
  `provInterp_congr_of_derivesCL` and `mem_PL_congr_of_derivesCL`.
- **Soundness characterization for $\mathbf{GL}$**:
  `PropTheory.IsLogic`, `gl_subset_PL_iff`, and the substitution-closure counterexample
  `glPlusVarTheory` / `gl_subset_PL_not_isLogic_counterexample` showing that
  $\mathbf{GL} \subseteq \mathrm{PL}(T)$ does not force `T` to be closed under uniform
  substitution.
- **Incompleteness of $\mathbf{GL}$ for `T`-provability**:
  `not_derivesGL_box_bot`, `not_derivesGL_neg_box_bot`, `gl_ne_PL`, and `gl_ne_PL_cases`.

All results use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2510_06696

open UnimodalFormula

/-! ### Phrases, conjunctive normal form, and `T`-provability interpretation -/

section PhrasesAndCNF

variable {P : Type*}

/-- Embeds a propositional variable (`Sum.inl p`) or boxed formula (`Sum.inr φ`) into
`UnimodalFormula P`. -/
@[expose] def atomOrBoxToFormula : Sum P (UnimodalFormula P) → UnimodalFormula P
  | .inl p => var p
  | .inr φ => box φ

/-- Definitional unfolding of `atomOrBoxToFormula`. -/
lemma atomOrBoxToFormula_def (a : Sum P (UnimodalFormula P)) :
    atomOrBoxToFormula a = Sum.casesOn a var box := by
  cases a <;> rfl

/-- Evaluation of `atomOrBoxToFormula` on a propositional variable. -/
@[simp, grind =] lemma atomOrBoxToFormula_inl (p : P) :
    atomOrBoxToFormula (Sum.inl p) = var p := rfl

/-- Evaluation of `atomOrBoxToFormula` on a boxed formula. -/
@[simp, grind =] lemma atomOrBoxToFormula_inr (φ : UnimodalFormula P) :
    atomOrBoxToFormula (Sum.inr φ) = box φ := rfl

/-- Propositional Boolean evaluation of `atomOrBoxToFormula`. -/
lemma propEval_atomOrBoxToFormula (vVar : P → Bool) (vBox : UnimodalFormula P → Bool)
    (a : Sum P (UnimodalFormula P)) :
    propEval vVar vBox (atomOrBoxToFormula a) = Sum.casesOn a vVar vBox := by
  cases a <;> rfl

private lemma propEval_imp_eq_true_iff (vVar : P → Bool) (vBox : UnimodalFormula P → Bool)
    (φ ψ : UnimodalFormula P) :
    propEval vVar vBox (φ.imp ψ) = true ↔
      (propEval vVar vBox φ = true → propEval vVar vBox ψ = true) := by
  simp only [propEval_imp, Bool.or_eq_true, Bool.not_eq_true']
  cases propEval vVar vBox φ <;> cases propEval vVar vBox ψ <;> simp

private lemma propEval_imp_conjList_disjList_eq_true_iff (vVar : P → Bool)
    (vBox : UnimodalFormula P → Bool) (l₁ l₂ : List (Sum P (UnimodalFormula P))) :
    propEval vVar vBox
        ((conjList (l₁.map atomOrBoxToFormula)).imp (disjList (l₂.map atomOrBoxToFormula))) =
        true ↔
      (∀ a ∈ l₁, propEval vVar vBox (atomOrBoxToFormula a) = true) →
        ∃ b ∈ l₂, propEval vVar vBox (atomOrBoxToFormula b) = true := by
  rw [propEval_imp_eq_true_iff, propEval_conjList, propEval_disjList, List.all_eq_true,
    List.any_eq_true]
  simp only [List.mem_map]
  constructor
  · intro h hLhs
    rcases h (by rintro _ ⟨a, ha, rfl⟩; exact hLhs a ha) with ⟨_, ⟨b, hb, rfl⟩, hbTrue⟩
    exact ⟨b, hb, hbTrue⟩
  · intro h hLhs
    rcases h (fun a ha ↦ hLhs _ ⟨a, ha, rfl⟩) with ⟨b, hb, hbTrue⟩
    exact ⟨atomOrBoxToFormula b, ⟨b, hb, rfl⟩, hbTrue⟩

private lemma decide_proves_eq_true_iff (T : PropTheory (UnimodalFormula P))
    (E : UnimodalFormula P) :
    @decide (T.Proves E) (Classical.propDecidable _) = true ↔ T.Proves E :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

/-- A phrase `⋀ X → ⋁ Y` where `X` and `Y` are disjoint finite sets of propositional variables
and boxed formulas (excluding `⊥` and `⊤`). -/
@[ext]
structure Phrase (P : Type*) where
  /-- Antecedent finite set of propositional variables and boxed formulas. -/
  lhs : Finset (Sum P (UnimodalFormula P))
  /-- Succedent finite set of propositional variables and boxed formulas. -/
  rhs : Finset (Sum P (UnimodalFormula P))
  /-- Disjointness of antecedent and succedent sets. -/
  disjoint : Disjoint lhs rhs

namespace Phrase

/-- The unimodal formula `⋀ c.lhs → ⋁ c.rhs` associated to a phrase `c`, with `⋀ ∅ = ⊤` and
`⋁ ∅ = ⊥`. -/
@[expose] noncomputable def toFormula (c : Phrase P) : UnimodalFormula P :=
  (conjList (c.lhs.toList.map atomOrBoxToFormula)).imp
    (disjList (c.rhs.toList.map atomOrBoxToFormula))

/-- Definitional unfolding of `Phrase.toFormula`. -/
lemma toFormula_def (c : Phrase P) :
    c.toFormula =
      (conjList (c.lhs.toList.map atomOrBoxToFormula)).imp
        (disjList (c.rhs.toList.map atomOrBoxToFormula)) := rfl

/-- Boolean evaluation criterion for the formula of a phrase. -/
theorem propEval_toFormula_eq_true_iff (vVar : P → Bool) (vBox : UnimodalFormula P → Bool)
    (c : Phrase P) :
    propEval vVar vBox c.toFormula = true ↔
      (∀ a ∈ c.lhs, propEval vVar vBox (atomOrBoxToFormula a) = true) →
        ∃ b ∈ c.rhs, propEval vVar vBox (atomOrBoxToFormula b) = true := by
  rw [toFormula_def c, propEval_imp_conjList_disjList_eq_true_iff]
  simp only [Finset.mem_toList]

/-- Any list enumerations of `c.lhs` and `c.rhs` yield a formula classically equivalent to
`c.toFormula`. -/
theorem derivesCL_toFormula_iff_of_lists (c : Phrase P)
    (l₁ l₂ : List (Sum P (UnimodalFormula P)))
    (h₁ : ∀ a, a ∈ l₁ ↔ a ∈ c.lhs) (h₂ : ∀ b, b ∈ l₂ ↔ b ∈ c.rhs) :
    DerivesCL ∅
      (c.toFormula.iff
        ((conjList (l₁.map atomOrBoxToFormula)).imp (disjList (l₂.map atomOrBoxToFormula)))) := by
  rw [← isTautology_iff, isTautology_iff_forall_propEval]
  intro vVar vBox
  rw [propEval_iff, beq_iff_eq, Bool.eq_iff_iff, propEval_toFormula_eq_true_iff _ _ c,
    propEval_imp_conjList_disjList_eq_true_iff]
  simp only [h₁, h₂]

/-- Reordering the finite set of phrases in a conjunctive normal form yields a classically
equivalent conjunction. -/
theorem derivesCL_conjList_iff_of_list (Z : Finset (Phrase P)) (l : List (Phrase P))
    (hl : ∀ c, c ∈ l ↔ c ∈ Z) :
    DerivesCL ∅
      ((conjList (Z.toList.map Phrase.toFormula)).iff (conjList (l.map Phrase.toFormula))) := by
  rw [← isTautology_iff, isTautology_iff_forall_propEval]
  intro vVar vBox
  rw [propEval_iff, beq_iff_eq, Bool.eq_iff_iff]
  simp only [propEval_conjList, List.all_eq_true, List.mem_map, Finset.mem_toList]
  exact ⟨fun h _ ⟨c, hc, hEq⟩ ↦ h _ ⟨c, (hl c).mp hc, hEq⟩,
    fun h _ ⟨c, hc, hEq⟩ ↦ h _ ⟨c, (hl c).mpr hc, hEq⟩⟩

/-- The `T`-provability interpretation of a single phrase `c = ⋀ X → ⋁ Y`: if `T` proves every
boxed formula `□E ∈ X`, then `T` proves some boxed formula `□F ∈ Y`. -/
@[expose] def Holds (T : PropTheory (UnimodalFormula P)) (c : Phrase P) : Prop :=
  (∀ E, Sum.inr E ∈ c.lhs → T.Proves E) → ∃ F, Sum.inr F ∈ c.rhs ∧ T.Proves F

/-- Definitional unfolding of `Phrase.Holds`. -/
lemma holds_def (T : PropTheory (UnimodalFormula P)) (c : Phrase P) :
    c.Holds T =
      ((∀ E, Sum.inr E ∈ c.lhs → T.Proves E) → ∃ F, Sum.inr F ∈ c.rhs ∧ T.Proves F) := rfl

/-- Characterization of `Phrase.Holds`. -/
@[simp, grind =] lemma holds_iff {T : PropTheory (UnimodalFormula P)} {c : Phrase P} :
    c.Holds T ↔
      ((∀ E, Sum.inr E ∈ c.lhs → T.Proves E) → ∃ F, Sum.inr F ∈ c.rhs ∧ T.Proves F) := Iff.rfl

/-- A phrase holds under `T` iff its formula evaluates to `true` under every propositional
valuation when each boxed formula `□E` is evaluated by `T`-provability of `E`. -/
theorem holds_iff_forall_propEval (T : PropTheory (UnimodalFormula P)) (c : Phrase P) :
    c.Holds T ↔
      ∀ vVar : P → Bool,
        propEval vVar (fun E ↦ @decide (T.Proves E) (Classical.propDecidable _)) c.toFormula =
          true := by
  classical
  constructor
  · intro hHolds vVar
    rw [propEval_toFormula_eq_true_iff]
    intro hLhs
    have hBox : ∀ E, Sum.inr E ∈ c.lhs → T.Proves E := fun E hE ↦
      (decide_proves_eq_true_iff T E).mp (by simpa using hLhs (Sum.inr E) hE)
    rcases hHolds hBox with ⟨F, hF, hProves⟩
    refine ⟨Sum.inr F, hF, ?_⟩
    simp only [atomOrBoxToFormula_inr, propEval_box, decide_proves_eq_true_iff]
    exact hProves
  · intro hEval hLhs
    let vVar : P → Bool := fun p ↦ decide (Sum.inl p ∈ c.lhs)
    have hAll : ∀ a ∈ c.lhs,
        propEval vVar (fun E ↦ @decide (T.Proves E) (Classical.propDecidable _))
          (atomOrBoxToFormula a) = true := by
      intro a ha
      cases a with
      | inl p => simp [vVar, ha]
      | inr E =>
        simp only [atomOrBoxToFormula_inr, propEval_box, decide_proves_eq_true_iff]
        exact hLhs E ha
    rcases (propEval_toFormula_eq_true_iff vVar
      (fun E ↦ @decide (T.Proves E) (Classical.propDecidable _)) c).mp
      (hEval vVar) hAll with ⟨b, hbRhs, hbTrue⟩
    cases b with
    | inl p =>
      have hpLhs : Sum.inl p ∈ c.lhs := by simpa [vVar] using hbTrue
      exact False.elim ((Finset.disjoint_left.mp c.disjoint) hpLhs hbRhs)
    | inr F =>
      exact ⟨F, hbRhs, (decide_proves_eq_true_iff T F).mp (by simpa using hbTrue)⟩

end Phrase

/-- Finite set of top-level propositional atoms and boxed subformulas appearing in `φ`. -/
private def propAtoms [DecidableEq P] : UnimodalFormula P → Finset (Sum P (UnimodalFormula P))
  | .var p => {Sum.inl p}
  | .bot => ∅
  | .imp ψ χ => propAtoms ψ ∪ propAtoms χ
  | .box ψ => {Sum.inr ψ}

private lemma propEval_congr_of_propAtoms [DecidableEq P] {vVar₁ vVar₂ : P → Bool}
    {vBox₁ vBox₂ : UnimodalFormula P → Bool} {φ : UnimodalFormula P}
    (h : ∀ a ∈ propAtoms φ,
      propEval vVar₁ vBox₁ (atomOrBoxToFormula a) = propEval vVar₂ vBox₂ (atomOrBoxToFormula a)) :
    propEval vVar₁ vBox₁ φ = propEval vVar₂ vBox₂ φ := by
  induction φ with
  | var p => exact h (Sum.inl p) (by simp [propAtoms])
  | bot => rfl
  | imp ψ χ ih₁ ih₂ =>
    simp only [propEval_imp]
    rw [ih₁ (fun a ha ↦ h a (by simp [propAtoms, ha])),
      ih₂ (fun a ha ↦ h a (by simp [propAtoms, ha]))]
  | box ψ => exact h (Sum.inr ψ) (by simp [propAtoms])

private def phraseOfSubset [DecidableEq P] (S A : Finset (Sum P (UnimodalFormula P))) : Phrase P :=
  ⟨A, S \ A, Finset.disjoint_sdiff⟩

private lemma propEval_phraseOfSubset_eq_true_iff [DecidableEq P] (vVar : P → Bool)
    (vBox : UnimodalFormula P → Bool) {S A : Finset (Sum P (UnimodalFormula P))} (hAS : A ⊆ S) :
    propEval vVar vBox (phraseOfSubset S A).toFormula = true ↔
      A ≠ S.filter (fun a ↦ propEval vVar vBox (atomOrBoxToFormula a) = true) := by
  rw [Phrase.propEval_toFormula_eq_true_iff]
  let B := S.filter (fun a ↦ propEval vVar vBox (atomOrBoxToFormula a) = true)
  have hB : ∀ a, a ∈ B ↔ a ∈ S ∧ propEval vVar vBox (atomOrBoxToFormula a) = true := fun a ↦ by
    simp [B]
  constructor
  · intro h hEq
    change A = B at hEq
    rcases h (fun a ha ↦ ((hB a).mp (hEq ▸ ha)).2) with ⟨b, hb, hbTrue⟩
    simp only [phraseOfSubset, Finset.mem_sdiff] at hb
    exact hb.2 (hEq ▸ (hB b).mpr ⟨hb.1, hbTrue⟩)
  · intro hNe hLhs
    by_contra hNo
    push Not at hNo
    apply hNe
    ext a
    refine ⟨fun ha ↦ (hB a).mpr ⟨hAS ha, hLhs a ha⟩, fun haB ↦ ?_⟩
    rcases (hB a).mp haB with ⟨haS, haTrue⟩
    by_contra haNotA
    exact hNo a (by simp [phraseOfSubset, haS, haNotA]) haTrue

/-- Every unimodal formula is classically equivalent to a finite conjunction of phrases
(existence of a conjunctive normal form). -/
theorem exists_cnf (φ : UnimodalFormula P) :
    ∃ Z : Finset (Phrase P),
      DerivesCL ∅ (φ.iff (conjList (Z.toList.map Phrase.toFormula))) := by
  classical
  let S : Finset (Sum P (UnimodalFormula P)) := propAtoms φ
  let vVarOf : Finset (Sum P (UnimodalFormula P)) → P → Bool := fun A p ↦ decide (Sum.inl p ∈ A)
  let vBoxOf : Finset (Sum P (UnimodalFormula P)) → UnimodalFormula P → Bool :=
    fun A E ↦ decide (Sum.inr E ∈ A)
  let bad := S.powerset.filter (fun A ↦ propEval (vVarOf A) (vBoxOf A) φ = false)
  let Z : Finset (Phrase P) := bad.image (phraseOfSubset S)
  refine ⟨Z, ?_⟩
  rw [← isTautology_iff, isTautology_iff_forall_propEval]
  intro vVar vBox
  rw [propEval_iff, beq_iff_eq, Bool.eq_iff_iff]
  let B := S.filter (fun a ↦ propEval vVar vBox (atomOrBoxToFormula a) = true)
  have hB_sub : B ⊆ S := Finset.filter_subset _ S
  have hAgree : propEval vVar vBox φ = propEval (vVarOf B) (vBoxOf B) φ := by
    apply propEval_congr_of_propAtoms
    intro a ha
    have haS : a ∈ S := ha
    cases a with
    | inl p =>
      simp only [atomOrBoxToFormula_inl, propEval_var, vVarOf, B, Finset.mem_filter]
      cases vVar p
      · simp
      · simp [haS]
    | inr E =>
      simp only [atomOrBoxToFormula_inr, propEval_box, vBoxOf, B, Finset.mem_filter]
      cases vBox E
      · simp
      · simp [haS]
  simp only [propEval_conjList, List.all_eq_true, List.mem_map, Finset.mem_toList]
  constructor
  · rintro hφ _ ⟨c, hc, rfl⟩
    rcases Finset.mem_image.mp hc with ⟨A, hA, rfl⟩
    rcases Finset.mem_filter.mp hA with ⟨hApow, hAfalse⟩
    rw [propEval_phraseOfSubset_eq_true_iff vVar vBox (Finset.mem_powerset.mp hApow)]
    intro hAB
    change A = B at hAB
    rw [hAgree, ← hAB, hAfalse] at hφ
    cases hφ
  · intro hZ
    rw [hAgree]
    by_contra hNotTrue
    have hBbad : B ∈ bad :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB_sub, Bool.eq_false_iff.mpr hNotTrue⟩
    have hBtrue := hZ (phraseOfSubset S B).toFormula
      ⟨phraseOfSubset S B, Finset.mem_image.mpr ⟨B, hBbad, rfl⟩, rfl⟩
    exact (propEval_phraseOfSubset_eq_true_iff vVar vBox hB_sub).mp hBtrue rfl

/-- For any conjunctive normal form `Z` of `φ`, every phrase in `Z` holds under `T` iff `φ`
evaluates to `true` for every propositional valuation when boxed formulas are evaluated by
`T`-provability. -/
theorem forall_holds_iff_forall_propEval_of_cnf (T : PropTheory (UnimodalFormula P))
    {φ : UnimodalFormula P} {Z : Finset (Phrase P)}
    (hZ : DerivesCL ∅ (φ.iff (conjList (Z.toList.map Phrase.toFormula)))) :
    (∀ c ∈ Z, c.Holds T) ↔
      ∀ vVar : P → Bool,
        propEval vVar (fun E ↦ @decide (T.Proves E) (Classical.propDecidable _)) φ = true := by
  let vBoxT : UnimodalFormula P → Bool := fun E ↦ @decide (T.Proves E) (Classical.propDecidable _)
  have hEvalEq : ∀ vVar : P → Bool,
      propEval vVar vBoxT φ = propEval vVar vBoxT (conjList (Z.toList.map Phrase.toFormula)) := by
    intro vVar
    have ht := isTautology_iff_forall_propEval.mp hZ vVar vBoxT
    rwa [propEval_iff, beq_iff_eq] at ht
  constructor
  · intro hHolds vVar
    rw [hEvalEq vVar, propEval_conjList, List.all_eq_true]
    rintro _ hmem
    rcases List.mem_map.mp hmem with ⟨c, hc, rfl⟩
    exact (Phrase.holds_iff_forall_propEval T c).mp (hHolds c (Finset.mem_toList.mp hc)) vVar
  · intro hEval c hc
    rw [Phrase.holds_iff_forall_propEval]
    intro vVar
    have hConj := hEval vVar
    rw [hEvalEq vVar, propEval_conjList, List.all_eq_true] at hConj
    exact hConj c.toFormula (List.mem_map.mpr ⟨c, Finset.mem_toList.mpr hc, rfl⟩)

/-- The `T`-provability interpretation of a unimodal formula `φ`: every phrase in any conjunctive
normal form of `φ` holds under `T`. -/
@[expose] def ProvInterp (T : PropTheory (UnimodalFormula P)) (φ : UnimodalFormula P) : Prop :=
  ∀ (Z : Finset (Phrase P)),
    DerivesCL ∅ (φ.iff (conjList (Z.toList.map Phrase.toFormula))) → ∀ c ∈ Z, c.Holds T

/-- Definitional unfolding of `ProvInterp`. -/
lemma provInterp_def (T : PropTheory (UnimodalFormula P)) (φ : UnimodalFormula P) :
    ProvInterp T φ =
      ∀ (Z : Finset (Phrase P)),
        DerivesCL ∅ (φ.iff (conjList (Z.toList.map Phrase.toFormula))) → ∀ c ∈ Z, c.Holds T := rfl

/-- Characterization of `ProvInterp`. -/
lemma provInterp_iff {T : PropTheory (UnimodalFormula P)} {φ : UnimodalFormula P} :
    ProvInterp T φ ↔
      ∀ (Z : Finset (Phrase P)),
        DerivesCL ∅ (φ.iff (conjList (Z.toList.map Phrase.toFormula))) →
          ∀ c ∈ Z, c.Holds T := Iff.rfl

/-- Boolean evaluation characterization of the `T`-provability interpretation: `ProvInterp T φ`
holds iff `φ` evaluates to `true` under all propositional assignments when `□E` is interpreted as
`T.Proves E`. -/
theorem provInterp_iff_forall_propEval (T : PropTheory (UnimodalFormula P))
    (φ : UnimodalFormula P) :
    ProvInterp T φ ↔
      ∀ vVar : P → Bool,
        propEval vVar (fun E ↦ @decide (T.Proves E) (Classical.propDecidable _)) φ = true := by
  constructor
  · intro h
    rcases exists_cnf φ with ⟨Z, hZ⟩
    exact (forall_holds_iff_forall_propEval_of_cnf T hZ).mp (h Z hZ)
  · intro hEval Z hZ
    exact (forall_holds_iff_forall_propEval_of_cnf T hZ).mpr hEval

/-- Existential conjunctive normal form characterization of `ProvInterp`: `ProvInterp T φ` holds
iff `φ` admits some conjunctive normal form whose phrases all hold under `T`. -/
theorem provInterp_iff_exists_cnf (T : PropTheory (UnimodalFormula P)) (φ : UnimodalFormula P) :
    ProvInterp T φ ↔
      ∃ Z : Finset (Phrase P),
        DerivesCL ∅ (φ.iff (conjList (Z.toList.map Phrase.toFormula))) ∧ ∀ c ∈ Z, c.Holds T := by
  constructor
  · intro h
    rcases exists_cnf φ with ⟨Z, hZ⟩
    exact ⟨Z, hZ, h Z hZ⟩
  · rintro ⟨Z, hZ, hHolds⟩
    rw [provInterp_iff_forall_propEval]
    exact (forall_holds_iff_forall_propEval_of_cnf T hZ).mp hHolds

/-- The provability logic `PL(T)` induced by a propositional theory `T`: the set of all unimodal
formulas whose `T`-provability interpretation holds. -/
@[expose] def PL (T : PropTheory (UnimodalFormula P)) : Set (UnimodalFormula P) :=
  {φ | ProvInterp T φ}

/-- Definitional unfolding of `PL`. -/
lemma pl_def (T : PropTheory (UnimodalFormula P)) :
    PL T = {φ | ProvInterp T φ} := rfl

/-- Membership characterization of `PL`. -/
@[simp, grind =] lemma mem_PL_iff {T : PropTheory (UnimodalFormula P)} {φ : UnimodalFormula P} :
    φ ∈ PL T ↔ ProvInterp T φ := Iff.rfl

/-- Conjunctive normal forms as finite sets of phrases are not unique up to classical equivalence:
given two distinct propositional variables `p ≠ q`, `{∅ → {p}}` and `{{q} → {p}, ∅ → {p, q}}` are
distinct finite sets of phrases with classically equivalent conjunctions. -/
theorem cnf_not_unique {p q : P} (hpq : p ≠ q) :
    ∃ Z₁ Z₂ : Finset (Phrase P),
      Z₁ ≠ Z₂ ∧
        DerivesCL ∅
          ((conjList (Z₁.toList.map Phrase.toFormula)).iff
            (conjList (Z₂.toList.map Phrase.toFormula))) := by
  let c₀ : Phrase P := ⟨∅, {Sum.inl p}, by simp⟩
  let c₁ : Phrase P := ⟨{Sum.inl q}, {Sum.inl p}, by simp [hpq.symm]⟩
  let c₂ : Phrase P := ⟨∅, Finset.cons (Sum.inl p) {Sum.inl q} (by simp [hpq]), by simp⟩
  have hc₁₂ : c₁ ≠ c₂ := fun h ↦ by
    have hmem : Sum.inl q ∈ c₁.lhs := by simp [c₁]
    rw [congrArg Phrase.lhs h] at hmem; simp [c₂] at hmem
  have hc₀₁ : c₀ ≠ c₁ := fun h ↦ by
    have hmem : Sum.inl q ∈ c₁.lhs := by simp [c₁]
    rw [← congrArg Phrase.lhs h] at hmem; simp [c₀] at hmem
  have hc₀₂ : c₀ ≠ c₂ := fun h ↦ by
    have hmem : Sum.inl q ∈ c₂.rhs := by simp [c₂]
    rw [← congrArg Phrase.rhs h] at hmem; simp [c₀, hpq.symm] at hmem
  let Z₁ : Finset (Phrase P) := {c₀}
  let Z₂ : Finset (Phrase P) := Finset.cons c₁ {c₂} (by simp [hc₁₂])
  refine ⟨Z₁, Z₂, fun hEq ↦ ?_, ?_⟩
  · have hmem : c₀ ∈ Z₁ := by simp [Z₁]
    rw [hEq] at hmem; simp [Z₂, hc₀₁, hc₀₂] at hmem
  · rw [← isTautology_iff, isTautology_iff_forall_propEval]
    intro vVar vBox
    rw [propEval_iff, beq_iff_eq, Bool.eq_iff_iff]
    simp only [propEval_conjList, List.all_eq_true, List.mem_map, Finset.mem_toList]
    have hc₀Eval : propEval vVar vBox c₀.toFormula = true ↔ vVar p = true := by
      rw [Phrase.propEval_toFormula_eq_true_iff]; simp [c₀]
    have hc₁Eval : propEval vVar vBox c₁.toFormula = true ↔ (vVar q = true → vVar p = true) := by
      rw [Phrase.propEval_toFormula_eq_true_iff]; simp [c₁]
    have hc₂Eval : propEval vVar vBox c₂.toFormula = true ↔ vVar p = true ∨ vVar q = true := by
      rw [Phrase.propEval_toFormula_eq_true_iff]; simp [c₂]
    constructor
    · rintro h _ ⟨c, hc, rfl⟩
      have hp := hc₀Eval.mp (h c₀.toFormula ⟨c₀, by simp [Z₁], rfl⟩)
      simp only [Z₂, Finset.mem_cons, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact hc₁Eval.mpr (fun _ ↦ hp)
      · exact hc₂Eval.mpr (Or.inl hp)
    · rintro h _ ⟨c, hc, rfl⟩
      simp only [Z₁, Finset.mem_singleton] at hc
      subst hc
      have h1 := hc₁Eval.mp (h c₁.toFormula ⟨c₁, by simp [Z₂], rfl⟩)
      have h2 := hc₂Eval.mp (h c₂.toFormula ⟨c₂, by simp [Z₂], rfl⟩)
      exact hc₀Eval.mpr (h2.elim id h1)

/-- Whenever `P` has at least two distinct variables, conjunctive normal forms are not unique up
to classical equivalence. -/
theorem cnf_not_unique_of_nontrivial [Nontrivial P] :
    ∃ Z₁ Z₂ : Finset (Phrase P),
      Z₁ ≠ Z₂ ∧
        DerivesCL ∅
          ((conjList (Z₁.toList.map Phrase.toFormula)).iff
            (conjList (Z₂.toList.map Phrase.toFormula))) := by
  rcases exists_pair_ne P with ⟨p, q, hpq⟩
  exact cnf_not_unique hpq

end PhrasesAndCNF

/-! ### Classical equivalence invariance and connective laws -/

section EquivalenceAndConnectives

variable {P : Type*}

/-- Two classically equivalent formulas have equivalent `T`-provability interpretations. -/
theorem provInterp_congr_of_derivesCL {T : PropTheory (UnimodalFormula P)}
    {φ ψ : UnimodalFormula P} (h : DerivesCL ∅ (φ.iff ψ)) :
    ProvInterp T φ ↔ ProvInterp T ψ := by
  rw [provInterp_iff_forall_propEval, provInterp_iff_forall_propEval]
  have hEq : ∀ vVar : P → Bool,
      propEval vVar (fun E ↦ @decide (T.Proves E) (Classical.propDecidable _)) φ =
        propEval vVar (fun E ↦ @decide (T.Proves E) (Classical.propDecidable _)) ψ := by
    intro vVar
    have ht := isTautology_iff_forall_propEval.mp h vVar
      (fun E ↦ @decide (T.Proves E) (Classical.propDecidable _))
    rwa [propEval_iff, beq_iff_eq] at ht
  exact ⟨fun hφ v ↦ hEq v ▸ hφ v, fun hψ v ↦ (hEq v).symm ▸ hψ v⟩

/-- Membership in `PL(T)` is invariant under classical propositional equivalence. -/
theorem mem_PL_congr_of_derivesCL {T : PropTheory (UnimodalFormula P)}
    {φ ψ : UnimodalFormula P} (h : DerivesCL ∅ (φ.iff ψ)) :
    φ ∈ PL T ↔ ψ ∈ PL T :=
  provInterp_congr_of_derivesCL h

/-- Every classical propositional tautology holds under every `T`-provability interpretation. -/
theorem provInterp_of_isTautology (T : PropTheory (UnimodalFormula P))
    {φ : UnimodalFormula P} (h : IsTautology φ) : ProvInterp T φ := by
  rw [provInterp_iff_forall_propEval]
  intro vVar
  exact isTautology_iff_forall_propEval.mp h vVar
    (fun E ↦ @decide (T.Proves E) (Classical.propDecidable _))

/-- Truth `⊤` always holds under `T`-provability interpretation. -/
theorem provInterp_top (T : PropTheory (UnimodalFormula P)) : ProvInterp T top := by
  rw [provInterp_iff_forall_propEval T]
  intro vVar; simp

/-- Falsum `⊥` never holds under `T`-provability interpretation. -/
theorem not_provInterp_bot (T : PropTheory (UnimodalFormula P)) : ¬ ProvInterp T bot := by
  rw [provInterp_iff_forall_propEval T]
  intro h
  have hfalse := h (fun _ ↦ false)
  simp at hfalse

/-- `T`-provability interpretation commutes with conjunction. -/
theorem provInterp_and (T : PropTheory (UnimodalFormula P)) (φ ψ : UnimodalFormula P) :
    ProvInterp T (φ.and ψ) ↔ ProvInterp T φ ∧ ProvInterp T ψ := by
  simp only [provInterp_iff_forall_propEval, propEval_and, Bool.and_eq_true]
  exact ⟨fun h ↦ ⟨fun v ↦ (h v).1, fun v ↦ (h v).2⟩, fun h v ↦ ⟨h.1 v, h.2 v⟩⟩

/-- `T`-provability interpretation is closed under modus ponens (via conjunction commutation and
classical equivalence of `φ ∧ (φ → ψ)` with `φ ∧ ψ`). -/
theorem provInterp_mp {T : PropTheory (UnimodalFormula P)} {φ ψ : UnimodalFormula P}
    (himp : ProvInterp T (φ.imp ψ)) (hφ : ProvInterp T φ) : ProvInterp T ψ := by
  have hand : ProvInterp T (φ.and (φ.imp ψ)) := (provInterp_and T φ (φ.imp ψ)).mpr ⟨hφ, himp⟩
  have hequiv : DerivesCL ∅ ((φ.and (φ.imp ψ)).iff (φ.and ψ)) := by
    rw [← isTautology_iff, isTautology_iff_forall_propEval]
    intro vVar vBox
    simp only [propEval_iff, propEval_and, propEval_imp]
    cases propEval vVar vBox φ <;> cases propEval vVar vBox ψ <;> rfl
  exact ((provInterp_and T φ ψ).mp ((provInterp_congr_of_derivesCL hequiv).mp hand)).2

/-- `□φ` holds under `T`-provability interpretation iff `T` proves `φ`. -/
theorem provInterp_box_iff (T : PropTheory (UnimodalFormula P)) (φ : UnimodalFormula P) :
    ProvInterp T (box φ) ↔ T.Proves φ := by
  simp only [provInterp_iff_forall_propEval, propEval_box, decide_proves_eq_true_iff]
  exact ⟨fun h ↦ h (fun _ ↦ false), fun h _ ↦ h⟩

/-- `¬□φ` holds under `T`-provability interpretation iff `T` does not prove `φ`. -/
theorem provInterp_neg_box_iff (T : PropTheory (UnimodalFormula P)) (φ : UnimodalFormula P) :
    ProvInterp T (box φ).neg ↔ ¬ T.Proves φ := by
  simp only [provInterp_iff_forall_propEval, propEval_neg, propEval_box, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, decide_proves_eq_true_iff]
  exact ⟨fun h ↦ h (fun _ ↦ false), fun h _ ↦ h⟩

/-- Evaluation of the Kripke distribution axiom under `T`-provability interpretation. -/
theorem provInterp_axiomK_iff (T : PropTheory (UnimodalFormula P)) (φ ψ : UnimodalFormula P) :
    ProvInterp T ((box (φ.imp ψ)).imp ((box φ).imp (box ψ))) ↔
      (T.Proves (φ.imp ψ) → T.Proves φ → T.Proves ψ) := by
  simp only [provInterp_iff_forall_propEval, propEval_imp_eq_true_iff, propEval_box,
    decide_proves_eq_true_iff]
  exact ⟨fun h ↦ h (fun _ ↦ false), fun h _ ↦ h⟩

/-- Evaluation of the transitivity axiom `□φ → □□φ` under `T`-provability interpretation. -/
theorem provInterp_axiom4_iff (T : PropTheory (UnimodalFormula P)) (φ : UnimodalFormula P) :
    ProvInterp T ((box φ).imp (box (box φ))) ↔ (T.Proves φ → T.Proves (box φ)) := by
  simp only [provInterp_iff_forall_propEval, propEval_imp_eq_true_iff, propEval_box,
    decide_proves_eq_true_iff]
  exact ⟨fun h ↦ h (fun _ ↦ false), fun h _ ↦ h⟩

/-- Evaluation of Löb's axiom `□(□φ → φ) → □φ` under `T`-provability interpretation. -/
theorem provInterp_axiomLoeb_iff (T : PropTheory (UnimodalFormula P)) (φ : UnimodalFormula P) :
    ProvInterp T ((box ((box φ).imp φ)).imp (box φ)) ↔ (T.Proves ((box φ).imp φ) → T.Proves φ) := by
  simp only [provInterp_iff_forall_propEval, propEval_imp_eq_true_iff, propEval_box,
    decide_proves_eq_true_iff]
  exact ⟨fun h ↦ h (fun _ ↦ false), fun h _ ↦ h⟩

end EquivalenceAndConnectives

/-! ### Soundness characterization for `GL` and substitution-closure counterexample -/

section SoundnessGL

variable {P : Type*}

namespace PropTheory

/-- A unimodal propositional theory is a logic if its theorems are closed under uniform
substitution. -/
@[expose] def IsLogic (T : PropTheory (UnimodalFormula P)) : Prop :=
  ∀ (σ : P → UnimodalFormula P) (φ : UnimodalFormula P), T.Proves φ → T.Proves (subst σ φ)

/-- Definitional unfolding of `PropTheory.IsLogic`. -/
lemma isLogic_def (T : PropTheory (UnimodalFormula P)) :
    T.IsLogic =
      ∀ (σ : P → UnimodalFormula P) (φ : UnimodalFormula P),
        T.Proves φ → T.Proves (subst σ φ) := rfl

/-- Characterization of `PropTheory.IsLogic`. -/
lemma isLogic_iff {T : PropTheory (UnimodalFormula P)} :
    T.IsLogic ↔
      ∀ (σ : P → UnimodalFormula P) (φ : UnimodalFormula P),
        T.Proves φ → T.Proves (subst σ φ) := Iff.rfl

/-- Any propositional theory containing all theorems of `GL` and closed under modus ponens and
necessitation is automatically closed under Löb's rule. -/
theorem hasLoeb_of_gl_mp_nec {T : PropTheory (UnimodalFormula P)}
    (hGL : ∀ φ, DerivesGL ∅ φ → T.Proves φ) (hMP : T.HasMP) (hNec : T.HasNec) : T.HasLoeb := by
  intro φ hprem
  exact hMP _ _ hprem (hMP _ _ (hGL _ (DerivesGL.axLoeb φ)) (hNec _ hprem))

end PropTheory

/-- Soundness characterization of `GL` for `T`-provability interpretation: `GL ⊆ PL(T)` iff `T`
contains all theorems of `GL` and is closed under modus ponens and necessitation. -/
theorem gl_subset_PL_iff (T : PropTheory (UnimodalFormula P)) :
    (∀ φ, DerivesGL ∅ φ → φ ∈ PL T) ↔
      ((∀ φ, DerivesGL ∅ φ → T.Proves φ) ∧ T.HasMP ∧ T.HasNec) := by
  constructor
  · intro h
    refine ⟨fun φ hφ ↦ (provInterp_box_iff T φ).mp (h (box φ) (DerivesGL.nec hφ)), ?_, ?_⟩
    · intro φ ψ
      exact (provInterp_axiomK_iff T φ ψ).mp
        (h _ (DerivesGL.of_derivesK4 (.of_derivesK (.axK 0 φ ψ))))
    · intro φ
      exact (provInterp_axiom4_iff T φ).mp (h _ (DerivesGL.of_derivesK4 (.ax4 φ)))
  · rintro ⟨hGL, hMP, hNec⟩
    have hLoeb : T.HasLoeb := PropTheory.hasLoeb_of_gl_mp_nec hGL hMP hNec
    have hK_sound : ∀ φ, DerivesK ∅ φ → ProvInterp T φ := by
      intro φ hK
      induction hK with
      | hyp hmem => exact False.elim hmem
      | taut n ht =>
        cases n with
        | zero => exact provInterp_of_isTautology T ht
        | succ k =>
          rw [boxIter_succ, provInterp_box_iff]
          exact hGL _ (DerivesGL.of_derivesK4 (.of_derivesK (.taut k ht)))
      | axK n ψ χ =>
        cases n with
        | zero => exact (provInterp_axiomK_iff T ψ χ).mpr (hMP ψ χ)
        | succ k =>
          rw [boxIter_succ, provInterp_box_iff]
          exact hGL _ (DerivesGL.of_derivesK4 (.of_derivesK (.axK k ψ χ)))
      | mp _ _ ih₁ ih₂ => exact provInterp_mp ih₁ ih₂
    have hK4_sound : ∀ φ, DerivesK4 ∅ φ → ProvInterp T φ := by
      intro φ hK4
      induction hK4 with
      | hyp hmem => exact False.elim hmem
      | ofK hK => exact hK_sound _ hK
      | ax4 ψ => exact (provInterp_axiom4_iff T ψ).mpr (hNec ψ)
      | axBox4 ψ =>
        rw [provInterp_box_iff]
        exact hGL _ (DerivesGL.of_derivesK4 (.ax4 ψ))
      | mp _ _ ih₁ ih₂ => exact provInterp_mp ih₁ ih₂
    intro φ hφ
    rw [mem_PL_iff]
    induction hφ with
    | hyp hmem => exact False.elim hmem
    | ofK4 hK4 => exact hK4_sound _ hK4
    | axLoeb ψ => exact (provInterp_axiomLoeb_iff T ψ).mpr (hLoeb ψ)
    | axBoxLoeb ψ =>
      rw [provInterp_box_iff]
      exact hGL _ (DerivesGL.axLoeb ψ)
    | mp _ _ ih₁ ih₂ => exact provInterp_mp ih₁ ih₂

/-- The propositional theory generated by all theorems of `GL` together with a single propositional
variable `var p`, closed under modus ponens and necessitation. -/
@[expose] def glPlusVarTheory (p : P) : PropTheory (UnimodalFormula P) where
  axioms := {φ | DerivesGL ∅ φ} ∪ {var p}
  rules := {r | (∃ α β, r = mpRule α β) ∨ (∃ α, r = necRule α)}

/-- Axioms of `glPlusVarTheory`. -/
@[simp, grind =] lemma glPlusVarTheory_axioms (p : P) :
    (glPlusVarTheory p).axioms = {φ | DerivesGL ∅ φ} ∪ {var p} := rfl

/-- Rules of `glPlusVarTheory`. -/
@[simp, grind =] lemma glPlusVarTheory_rules (p : P) :
    (glPlusVarTheory p).rules = {r | (∃ α β, r = mpRule α β) ∨ (∃ α, r = necRule α)} := rfl

/-- `glPlusVarTheory p` proves the extra variable axiom `var p`. -/
theorem glPlusVarTheory_proves_var (p : P) : (glPlusVarTheory p).Proves (var p) :=
  PropTheory.Proves.ax (Or.inr rfl)

/-- `glPlusVarTheory p` satisfies `GL ⊆ PL(glPlusVarTheory p)`. -/
theorem gl_subset_PL_glPlusVarTheory (p : P) :
    ∀ φ, DerivesGL ∅ φ → φ ∈ PL (glPlusVarTheory p) := by
  rw [gl_subset_PL_iff]
  refine ⟨fun φ hφ ↦ PropTheory.Proves.ax (Or.inl hφ),
    PropTheory.hasMP_of_mpRule_mem (fun α β ↦ Or.inl ⟨α, β, rfl⟩),
    PropTheory.hasNec_of_necRule_mem (fun α ↦ Or.inr ⟨α, rfl⟩)⟩

/-- `glPlusVarTheory p` is consistent (verified in the 1-world irreflexive Kripke model on `Unit`
with `R = ∅` and all variables true). -/
theorem glPlusVarTheory_not_proves_bot (p : P) : ¬ (glPlusVarTheory p).Proves bot := by
  let R : Unit → Unit → Prop := fun _ _ ↦ False
  let V : P → Set Unit := fun _ ↦ Set.univ
  have hSat : ∀ φ, (glPlusVarTheory p).Proves φ → satisfies R V () φ := by
    intro φ hφ
    induction hφ with
    | ax hax =>
      rcases hax with hGL | hvar
      · exact sound_GL_finite_trans_irrefl R (fun _ _ _ h _ ↦ False.elim h) (fun _ h ↦ h) V ()
          hGL (fun _ h ↦ False.elim h)
      · rw [Set.mem_singleton_iff] at hvar
        subst hvar; simp [V]
    | hyp hmem => exact False.elim hmem
    | rule hr _ ih =>
      rcases hr with ⟨α, β, rfl⟩ | ⟨α, rfl⟩
      · exact ih (α.imp β) (by simp) (ih α (by simp))
      · exact fun _ hu ↦ False.elim hu
  exact fun hbot ↦ hSat bot hbot

/-- `glPlusVarTheory p` is not closed under uniform substitution (substituting `⊥` for `p` fails
to preserve provability). -/
theorem not_isLogic_glPlusVarTheory (p : P) : ¬ (glPlusVarTheory p).IsLogic := by
  intro hLogic
  have hbot : (glPlusVarTheory p).Proves bot := by
    simpa [subst_var] using hLogic (fun _ ↦ bot) (var p) (glPlusVarTheory_proves_var p)
  exact glPlusVarTheory_not_proves_bot p hbot

/-- Counterexample showing that `GL ⊆ PL(T)` does not imply that `T` is a logic (closed under
uniform substitution) whenever the propositional language has at least one variable `p`. -/
theorem gl_subset_PL_not_isLogic_counterexample (p : P) :
    ∃ T : PropTheory (UnimodalFormula P),
      (∀ φ, DerivesGL ∅ φ → φ ∈ PL T) ∧ ¬ T.IsLogic :=
  ⟨glPlusVarTheory p, gl_subset_PL_glPlusVarTheory p, not_isLogic_glPlusVarTheory p⟩

end SoundnessGL

/-! ### Incompleteness of `GL` for `T`-provability and non-vacuity witnesses -/

section IncompletenessGL

variable {P : Type*}

/-- `□⊥` is not a theorem of `GL` (refuted on the 2-world irreflexive transitive chain `Fin 2`). -/
theorem not_derivesGL_box_bot : ¬ DerivesGL (∅ : Set (UnimodalFormula P)) (box bot) := by
  intro h
  have hSat := sound_GL_finite_trans_irrefl (W := Fin 2) (fun x y ↦ x < y)
    (fun _ _ _ h₁ h₂ ↦ lt_trans h₁ h₂) (fun _ ↦ lt_irrefl _) (fun _ ↦ ∅) (0 : Fin 2) h
    (fun _ hmem ↦ False.elim hmem)
  exact hSat (1 : Fin 2) (by decide)

/-- `¬□⊥` is not a theorem of `GL` (refuted on the 1-world irreflexive transitive frame `Unit`). -/
theorem not_derivesGL_neg_box_bot : ¬ DerivesGL (∅ : Set (UnimodalFormula P)) (box bot).neg := by
  intro h
  have hSat := sound_GL_finite_trans_irrefl (W := Unit) (fun _ _ ↦ False)
    (fun _ _ _ h₁ _ ↦ False.elim h₁) (fun _ h₁ ↦ h₁) (fun _ ↦ ∅) () h
    (fun _ hmem ↦ False.elim hmem)
  exact hSat (fun _ hu ↦ False.elim hu)

/-- Explicit separating formula between `GL` and `PL(T)`: `□⊥ ∈ PL(T) \ GL` when `T ⊢ ⊥`, and
`¬□⊥ ∈ PL(T) \ GL` when `T ⊬ ⊥`. -/
theorem gl_ne_PL_cases (T : PropTheory (UnimodalFormula P)) :
    (T.Proves bot ∧ box bot ∈ PL T ∧ ¬ DerivesGL (∅ : Set (UnimodalFormula P)) (box bot)) ∨
      (¬ T.Proves bot ∧ (box bot).neg ∈ PL T ∧
        ¬ DerivesGL (∅ : Set (UnimodalFormula P)) (box bot).neg) := by
  by_cases hbot : T.Proves bot
  · exact Or.inl ⟨hbot, (provInterp_box_iff T bot).mpr hbot, not_derivesGL_box_bot⟩
  · exact Or.inr ⟨hbot, (provInterp_neg_box_iff T bot).mpr hbot, not_derivesGL_neg_box_bot⟩

/-- Incompleteness of `GL` for `T`-provability interpretation: for every propositional theory `T`,
`PL(T)` never coincides with the theorems of `GL`. -/
theorem gl_ne_PL (T : PropTheory (UnimodalFormula P)) :
    {φ : UnimodalFormula P | DerivesGL ∅ φ} ≠ PL T := by
  intro hEq
  rcases gl_ne_PL_cases T with ⟨_, hmem, hnot⟩ | ⟨_, hmem, hnot⟩
  · rw [← hEq] at hmem; exact hnot hmem
  · rw [← hEq] at hmem; exact hnot hmem

/-- The pure theorem theory of `GL` with empty rule set, witnessing that `gl_subset_PL_iff` is
also inhabited by a genuine consistent logic closed under uniform substitution. -/
@[expose] def glEmptyRulesTheory (P : Type*) : PropTheory (UnimodalFormula P) where
  axioms := {φ | DerivesGL ∅ φ}
  rules := ∅

/-- Provability in `glEmptyRulesTheory` coincides with empty-context `DerivesGL`. -/
theorem glEmptyRulesTheory_proves_iff (φ : UnimodalFormula P) :
    (glEmptyRulesTheory P).Proves φ ↔ DerivesGL ∅ φ :=
  PropTheory.proves_iff_of_rules_empty rfl

/-- `glEmptyRulesTheory` is a consistent logic satisfying `GL ⊆ PL(glEmptyRulesTheory)`. -/
theorem glEmptyRulesTheory_witness :
    (∀ φ, DerivesGL ∅ φ → φ ∈ PL (glEmptyRulesTheory P)) ∧
      (glEmptyRulesTheory P).IsLogic ∧ ¬ (glEmptyRulesTheory P).Proves bot := by
  refine ⟨?_, ?_, ?_⟩
  · rw [gl_subset_PL_iff]
    refine ⟨fun φ hφ ↦ (glEmptyRulesTheory_proves_iff φ).mpr hφ, ?_, ?_⟩
    · intro φ ψ himp hφ
      exact (glEmptyRulesTheory_proves_iff ψ).mpr
        (DerivesGL.mp ((glEmptyRulesTheory_proves_iff _).mp himp)
          ((glEmptyRulesTheory_proves_iff _).mp hφ))
    · intro φ hφ
      exact (glEmptyRulesTheory_proves_iff (box φ)).mpr
        (DerivesGL.nec ((glEmptyRulesTheory_proves_iff φ).mp hφ))
  · intro σ φ hφ
    have hsubst := DerivesGL.subst σ ((glEmptyRulesTheory_proves_iff φ).mp hφ)
    rw [Set.image_empty] at hsubst
    exact (glEmptyRulesTheory_proves_iff _).mpr hsubst
  · rw [glEmptyRulesTheory_proves_iff]
    exact not_derivesGL_bot

end IncompletenessGL

end Papers.arxiv_2510_06696
