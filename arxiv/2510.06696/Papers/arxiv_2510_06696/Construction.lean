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

public import Papers.arxiv_2510_06696.BasicLogics

/-!
# Construction of Provability Models, Decidability, and Finitary Completeness of GL

Formalization of §4 (*Construction of Provability Models*) of *Provability Models* by Mojtaba
Mojtahedi and Borja Sierra Miranda (`arXiv:2510.06696`): propositional skeletons and computable
purely modal uniform pre-interpolation (`preInterpolant`), recursive model construction and
decidability on converse well-founded trees (Theorem `bases-gl` with `TrueDep` recursion and
counterexamples), and completeness of $\mathbf{GL}$ for finitary provability models (both the
paper's $\mathbf{GL}_n$ local-tabularity proof for `[Finite P]` and the general proof for arbitrary
atom types `P`). All results use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2510_06696

universe u v

open UnimodalFormula

/-! ### Box-free formulas, propositional skeletons, and uniform pre-interpolation -/

section PreInterpolation

variable {P Q : Type*}

/-- A unimodal formula is box-free if it contains no `box` modality. -/
@[expose] def IsBoxFree : UnimodalFormula P → Prop
  | .var _ | .bot => True
  | .imp φ ψ => IsBoxFree φ ∧ IsBoxFree ψ
  | .box _ => False

lemma isBoxFree_def (φ : UnimodalFormula P) :
    IsBoxFree φ = UnimodalFormula.casesOn φ (fun _ ↦ True) True
      (fun ψ χ ↦ IsBoxFree ψ ∧ IsBoxFree χ) (fun _ ↦ False) := by cases φ <;> rfl
@[simp, grind =] lemma isBoxFree_var (p : P) : IsBoxFree (var p) ↔ True := Iff.rfl
@[simp, grind =] lemma isBoxFree_bot : IsBoxFree (bot : UnimodalFormula P) ↔ True := Iff.rfl
@[simp, grind =] lemma isBoxFree_imp (φ ψ : UnimodalFormula P) :
    IsBoxFree (imp φ ψ) ↔ IsBoxFree φ ∧ IsBoxFree ψ := Iff.rfl
@[simp, grind =] lemma isBoxFree_box (φ : UnimodalFormula P) : IsBoxFree (box φ) ↔ False := Iff.rfl

/-- Simultaneous substitution of atoms from type `P` into unimodal formulas over `Q`. -/
@[expose] def substMap (σ : P → UnimodalFormula Q) : UnimodalFormula P → UnimodalFormula Q
  | .var p => σ p
  | .bot => .bot
  | .imp φ ψ => .imp (substMap σ φ) (substMap σ ψ)
  | .box φ => .box (substMap σ φ)

@[simp, grind =] lemma substMap_var (σ : P → UnimodalFormula Q) (p : P) :
    substMap σ (var p) = σ p := rfl
@[simp, grind =] lemma substMap_bot (σ : P → UnimodalFormula Q) :
    substMap σ (bot : UnimodalFormula P) = bot := rfl
@[simp, grind =] lemma substMap_imp (σ : P → UnimodalFormula Q) (φ ψ : UnimodalFormula P) :
    substMap σ (imp φ ψ) = imp (substMap σ φ) (substMap σ ψ) := rfl
@[simp, grind =] lemma substMap_box (σ : P → UnimodalFormula Q) (φ : UnimodalFormula P) :
    substMap σ (box φ) = box (substMap σ φ) := rfl
lemma substMap_eq_subst (σ : P → UnimodalFormula P) (φ : UnimodalFormula P) :
    substMap σ φ = subst σ φ := by induction φ <;> simp [*]

/-- Box-free skeleton `B` over `P ⊕ Q` with injective `C : Q → UnimodalFormula P` recovering `φ`. -/
@[expose] def IsPropositionalSkeleton (φ : UnimodalFormula P) (B : UnimodalFormula (P ⊕ Q))
    (C : Q → UnimodalFormula P) : Prop :=
  IsBoxFree B ∧ Function.Injective C ∧ substMap (Sum.elim var (fun q ↦ box (C q))) B = φ

lemma isPropositionalSkeleton_def (φ : UnimodalFormula P) (B : UnimodalFormula (P ⊕ Q))
    (C : Q → UnimodalFormula P) :
    IsPropositionalSkeleton φ B C = (IsBoxFree B ∧ Function.Injective C ∧
      substMap (Sum.elim var (fun q ↦ box (C q))) B = φ) := rfl
lemma isPropositionalSkeleton_iff {φ : UnimodalFormula P} {B : UnimodalFormula (P ⊕ Q)}
    {C : Q → UnimodalFormula P} :
    IsPropositionalSkeleton φ B C ↔ IsBoxFree B ∧ Function.Injective C ∧
      substMap (Sum.elim var (fun q ↦ box (C q))) B = φ := Iff.rfl

/-- Canonical propositional skeleton replacing each top-level `box ψ` by `Sum.inr ψ`. -/
@[expose] def canonicalSkeleton : UnimodalFormula P → UnimodalFormula (P ⊕ UnimodalFormula P)
  | .var p => .var (Sum.inl p)
  | .bot => .bot
  | .imp φ ψ => .imp (canonicalSkeleton φ) (canonicalSkeleton ψ)
  | .box φ => .var (Sum.inr φ)

/-- Every unimodal formula admits a propositional skeleton via `canonicalSkeleton`. -/
theorem isPropositionalSkeleton_canonicalSkeleton (φ : UnimodalFormula P) :
    IsPropositionalSkeleton φ (canonicalSkeleton φ) id :=
  ⟨by induction φ <;> simp [canonicalSkeleton, *], Function.injective_id, by
    induction φ with | var _ | bot | box _ => rfl | imp _ _ ih₁ ih₂ =>
      simp only [canonicalSkeleton, substMap_imp, ih₁, ih₂]⟩

/-- The boxed-formula assignment `C` of a skeleton is unique on `Sum.inr q ∈ vars B`. -/
theorem isPropositionalSkeleton_unique_C [DecidableEq P] [DecidableEq Q]
    {φ : UnimodalFormula P} {B : UnimodalFormula (P ⊕ Q)} {C₁ C₂ : Q → UnimodalFormula P}
    (h₁ : IsPropositionalSkeleton φ B C₁) (h₂ : IsPropositionalSkeleton φ B C₂)
    {q : Q} (hq : Sum.inr q ∈ vars B) : C₁ q = C₂ q := by
  have hbf : IsBoxFree B := h₁.1; have heq := h₁.2.2.trans h₂.2.2.symm; clear h₁ h₂
  induction B with
  | var x => rcases x with p | q'
             · simp at hq
             · simp only [vars_var, Finset.mem_singleton, Sum.inr.injEq] at hq
               subst hq; simpa using heq
  | bot => simp at hq
  | imp _ _ ih₁ ih₂ =>
    simp only [substMap_imp, imp.injEq] at heq
    exact (Finset.mem_union.mp hq).elim (fun h ↦ ih₁ h hbf.1 heq.1) (fun h ↦ ih₂ h hbf.2 heq.2)
  | box _ => exact False.elim hbf

/-- General box/atom substitution lemma (`lm:boxes-are-variables`, repaired with injectivity). -/
theorem derivesCL_of_substMap_atomic_injOn [DecidableEq P] {φ : UnimodalFormula P}
    (hbf : IsBoxFree φ) {σ : P → UnimodalFormula Q}
    (hAtom : ∀ p ∈ vars φ, (∃ q, σ p = var q) ∨ (∃ ψ, σ p = box ψ))
    (hInj : Set.InjOn σ (vars φ : Set P)) (h : DerivesCL ∅ (substMap σ φ)) : DerivesCL ∅ φ := by
  classical
  rw [derivesCL_iff_propEval] at h ⊢; intro vVar vBox _
  let vVar' : Q → Bool := fun q ↦
    if hex : ∃ p ∈ vars φ, σ p = var q then vVar hex.choose else false
  let vBox' : UnimodalFormula Q → Bool := fun ψ ↦
    if hex : ∃ p ∈ vars φ, σ p = box ψ then vVar hex.choose else false
  have heval : ∀ χ : UnimodalFormula P, IsBoxFree χ → vars χ ⊆ vars φ →
      propEval vVar' vBox' (substMap σ χ) = propEval vVar vBox χ := fun χ hχbf hsub ↦ by
    induction χ with
    | var p =>
      have hp : p ∈ vars φ := hsub (by simp)
      rcases hAtom p hp with ⟨q, hq⟩ | ⟨ψ, hψ⟩
      · have hex : ∃ p' ∈ vars φ, σ p' = var q := ⟨p, hp, hq⟩
        simp only [substMap_var, hq, propEval_var, vVar', hex, ↓reduceDIte]
        rw [hInj hex.choose_spec.1 hp (hex.choose_spec.2.trans hq.symm)]
      · have hex : ∃ p' ∈ vars φ, σ p' = box ψ := ⟨p, hp, hψ⟩
        simp only [substMap_var, hψ, propEval_box, propEval_var, vBox', hex, ↓reduceDIte]
        rw [hInj hex.choose_spec.1 hp (hex.choose_spec.2.trans hψ.symm)]
    | bot => rfl
    | imp _ _ ih₁ ih₂ => simp only [substMap_imp, propEval_imp,
        ih₁ hχbf.1 (Finset.Subset.trans Finset.subset_union_left hsub),
        ih₂ hχbf.2 (Finset.Subset.trans Finset.subset_union_right hsub)]
    | box _ => exact False.elim hχbf
  rw [← heval φ hbf Finset.Subset.rfl]; exact h vVar' vBox' (fun _ hm ↦ False.elim hm)

/-- Lemma `lm:boxes-are-variables` (repaired with injectivity on `vars φ`). -/
theorem derivesCL_of_subst_box_injOn [DecidableEq P] {φ : UnimodalFormula P} (hbf : IsBoxFree φ)
    {σ : P → UnimodalFormula P} (hBox : ∀ p ∈ vars φ, ∃ ψ, σ p = box ψ)
    (hInj : Set.InjOn σ (vars φ : Set P)) (h : DerivesCL ∅ (subst σ φ)) : DerivesCL ∅ φ :=
  derivesCL_of_substMap_atomic_injOn hbf (fun p hp ↦ Or.inr (hBox p hp)) hInj
    (by rwa [substMap_eq_subst])

/-- Universe-polymorphic form of Lemma `lm:boxes-are-variables` with injective `b`. -/
theorem derivesCL_of_subst_box {φ : UnimodalFormula P} (hbf : IsBoxFree φ)
    {b : P → UnimodalFormula P} (hb : Function.Injective b)
    (h : DerivesCL ∅ (subst (fun p ↦ box (b p)) φ)) : DerivesCL ∅ φ := by
  classical
  exact derivesCL_of_subst_box_injOn hbf (fun p _ ↦ ⟨b p, rfl⟩)
    (fun _ _ _ _ heq ↦ hb (box.inj heq)) h

/-- Counterexample showing Lemma `lm:boxes-are-variables` fails when `B_i` are not distinct. -/
theorem lm_boxes_are_variables_counterexample :
    let φ : UnimodalFormula (Fin 2) := (var 0).imp (var 1)
    let b : Fin 2 → UnimodalFormula (Fin 2) := fun _ ↦ bot
    IsBoxFree φ ∧ DerivesCL ∅ (subst (fun p ↦ box (b p)) φ) ∧ ¬ DerivesCL ∅ φ := by
  refine ⟨⟨trivial, trivial⟩, DerivesCL.imp_refl ∅ (box bot), fun h ↦ ?_⟩
  have hev := (derivesCL_iff_propEval.mp h) (fun i : Fin 2 ↦ i == 0) (fun _ ↦ false)
    (fun _ hm ↦ hm.elim); simp at hev

/-- List of propositional variables occurring outside any `box` modality in `φ`. -/
@[expose] def unboxedVarList : UnimodalFormula P → List P
  | .var p => [p]
  | .bot | .box _ => []
  | .imp φ ψ => unboxedVarList φ ++ unboxedVarList ψ

private lemma mem_unboxedVarList_iff [DecidableEq P] (φ : UnimodalFormula P) (p : P) :
    p ∈ unboxedVarList φ ↔ p ∈ unboxedVars φ := by
  induction φ with | var _ | bot | box _ => simp [unboxedVarList]
                   | imp _ _ ih₁ ih₂ => simp [unboxedVarList, ih₁, ih₂]

/-- Replace every unboxed occurrence of `var p` by `θ`, leaving boxed subformulas unchanged. -/
@[expose] def substUnboxedVar [DecidableEq P] (p : P) (θ : UnimodalFormula P) :
    UnimodalFormula P → UnimodalFormula P
  | .var q => if q = p then θ else .var q
  | .bot => .bot
  | .imp φ ψ => .imp (substUnboxedVar p θ φ) (substUnboxedVar p θ ψ)
  | .box φ => .box φ

/-- One universal-elimination step for variable `p`: `φ[p := ⊤] ∧ φ[p := ⊥]`. -/
@[expose]
def preInterpolantStep [DecidableEq P] (p : P) (φ : UnimodalFormula P) : UnimodalFormula P :=
  (substUnboxedVar p top φ).and (substUnboxedVar p bot φ)

/-- Computable purely modal uniform pre-interpolant `A*` of a unimodal formula `A`. -/
@[expose] def preInterpolant [DecidableEq P] (φ : UnimodalFormula P) : UnimodalFormula P :=
  (unboxedVarList φ).dedup.foldr preInterpolantStep φ

lemma preInterpolant_def [DecidableEq P] (φ : UnimodalFormula P) :
    preInterpolant φ = (unboxedVarList φ).dedup.foldr preInterpolantStep φ := rfl

/-- Finite set of inner formulas `ψ` of top-level (unboxed) occurrences `box ψ` in `φ`. -/
@[expose] def topBoxes [DecidableEq P] : UnimodalFormula P → Finset (UnimodalFormula P)
  | .var _ | .bot => ∅
  | .imp φ ψ => topBoxes φ ∪ topBoxes ψ
  | .box φ => {φ}

@[simp] lemma topBoxes_var [DecidableEq P] (p : P) : topBoxes (var p) = ∅ := rfl
@[simp] lemma topBoxes_bot [DecidableEq P] : topBoxes (bot : UnimodalFormula P) = ∅ := rfl
@[simp] lemma topBoxes_imp [DecidableEq P] (φ ψ : UnimodalFormula P) :
    topBoxes (imp φ ψ) = topBoxes φ ∪ topBoxes ψ := rfl
@[simp] lemma topBoxes_box [DecidableEq P] (φ : UnimodalFormula P) : topBoxes (box φ) = {φ} := rfl
@[simp] lemma topBoxes_neg [DecidableEq P] (φ : UnimodalFormula P) :
    topBoxes φ.neg = topBoxes φ := by rw [neg_def]; simp
@[simp] lemma topBoxes_top [DecidableEq P] : topBoxes (top : UnimodalFormula P) = ∅ := by
  rw [top_def]; simp
@[simp] lemma topBoxes_and [DecidableEq P] (φ ψ : UnimodalFormula P) :
    topBoxes (φ.and ψ) = topBoxes φ ∪ topBoxes ψ := by rw [and_def]; simp

private lemma propEval_substUnboxedVar [DecidableEq P] (p : P) (θ φ : UnimodalFormula P)
    (vVar : P → Bool) (vBox : UnimodalFormula P → Bool) :
    propEval vVar vBox (substUnboxedVar p θ φ) =
      propEval (Function.update vVar p (propEval vVar vBox θ)) vBox φ := by
  induction φ with
  | var q => by_cases hq : q = p <;> simp [substUnboxedVar, hq]
  | bot | box _ => simp [substUnboxedVar]
  | imp _ _ ih₁ ih₂ => simp [substUnboxedVar, ih₁, ih₂]

private lemma propEval_foldr_preInterpolantStep [DecidableEq P] (l : List P)
    (φ : UnimodalFormula P) (vVar : P → Bool) (vBox : UnimodalFormula P → Bool) :
    propEval vVar vBox (l.foldr preInterpolantStep φ) = true ↔
      ∀ v' : P → Bool, (∀ p, p ∉ l → v' p = vVar p) → propEval v' vBox φ = true := by
  induction l generalizing vVar with
  | nil =>
    exact ⟨fun h v' hv' ↦ (funext fun p ↦ hv' p (by simp)).symm ▸ h, fun h ↦ h vVar (by simp)⟩
  | cons a l ih =>
    simp only [List.foldr_cons, preInterpolantStep, propEval_and, Bool.and_eq_true,
      propEval_substUnboxedVar, propEval_top, propEval_bot, ih]
    have hrest : ∀ {b : Bool} {v' : P → Bool},
        (∀ p, p ∉ l → v' p = Function.update vVar a b p) →
        ∀ p, p ∉ a :: l → v' p = vVar p := fun hv' p hp ↦ by
      have hpa : p ≠ a := fun h ↦ hp (by simp [h])
      simpa [Function.update_of_ne hpa] using hv' p (fun hm ↦ hp (by simp [hm]))
    refine ⟨fun ⟨ht, hf⟩ v' hv' ↦ ?_,
      fun h ↦ ⟨fun _ hv' ↦ h _ (hrest hv'), fun _ hv' ↦ h _ (hrest hv')⟩⟩
    have hupd : ∀ p, p ∉ l → v' p = Function.update vVar a (v' a) p := fun p hp ↦ by
      by_cases hpa : p = a
      · simp [hpa]
      · rw [Function.update_of_ne hpa]; exact hv' p (by simp [hpa, hp])
    cases ha : v' a
    · exact hf v' (ha ▸ hupd)
    · exact ht v' (ha ▸ hupd)

private lemma propEval_eq_of_eq_on_unboxedVarList (φ : UnimodalFormula P)
    {v₁ v₂ : P → Bool} (h : ∀ p ∈ unboxedVarList φ, v₁ p = v₂ p)
    (vBox : UnimodalFormula P → Bool) : propEval v₁ vBox φ = propEval v₂ vBox φ := by
  induction φ with
  | var p => exact h p (by simp [unboxedVarList])
  | bot | box _ => rfl
  | imp _ _ ih₁ ih₂ => simp only [propEval_imp, ih₁ (fun p hp ↦ h p (by simp [unboxedVarList, hp])),
      ih₂ (fun p hp ↦ h p (by simp [unboxedVarList, hp]))]

private lemma propEval_eq_of_isPurelyModal {φ : UnimodalFormula P} (hφ : IsPurelyModal φ)
    (v₁ v₂ : P → Bool) (vBox : UnimodalFormula P → Bool) :
    propEval v₁ vBox φ = propEval v₂ vBox φ := by
  induction φ with | var _ => exact False.elim hφ | bot | box _ => rfl
                   | imp _ _ ih₁ ih₂ => simp only [propEval_imp, ih₁ hφ.1, ih₂ hφ.2]

/-- Boolean evaluation characterization of `preInterpolant φ`. -/
theorem propEval_preInterpolant_eq_true_iff [DecidableEq P] (φ : UnimodalFormula P)
    (vVar : P → Bool) (vBox : UnimodalFormula P → Bool) :
    propEval vVar vBox (preInterpolant φ) = true ↔ ∀ v' : P → Bool, propEval v' vBox φ = true := by
  rw [preInterpolant_def, propEval_foldr_preInterpolantStep]
  refine ⟨fun h v' ↦ ?_, fun h v' _ ↦ h v'⟩
  let v'' : P → Bool := fun p ↦ if p ∈ unboxedVarList φ then v' p else vVar p
  rw [propEval_eq_of_eq_on_unboxedVarList φ (v₂ := v'') (fun p hp ↦ by simp [v'', hp]) vBox]
  exact h v'' fun p hp ↦ by
    simp [v'', show p ∉ unboxedVarList φ from fun hm ↦ hp (List.mem_dedup.mpr hm)]

/-- Property 1 of `A*`: `preInterpolant φ` is purely modal. -/
theorem isPurelyModal_preInterpolant [DecidableEq P] (φ : UnimodalFormula P) :
    IsPurelyModal (preInterpolant φ) := by
  have hunbox : ∀ (p : P) (θ ψ : UnimodalFormula P), unboxedVars θ = ∅ →
      unboxedVars (substUnboxedVar p θ ψ) ⊆ (unboxedVars ψ).erase p := fun p θ ψ hθ ↦ by
    induction ψ with
    | var q => by_cases hq : q = p <;> simp [substUnboxedVar, hq, hθ]
    | bot | box _ => simp [substUnboxedVar]
    | imp _ _ ih₁ ih₂ =>
      intro x hx; exact (Finset.mem_union.mp hx).elim
        (fun h ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (ih₁ h)).1,
          Finset.mem_union_left _ (Finset.mem_erase.mp (ih₁ h)).2⟩)
        (fun h ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (ih₂ h)).1,
          Finset.mem_union_right _ (Finset.mem_erase.mp (ih₂ h)).2⟩)
  have hfold : ∀ (l : List P) (ψ : UnimodalFormula P) (x : P),
      x ∈ unboxedVars (l.foldr preInterpolantStep ψ) → x ∈ unboxedVars ψ ∧ x ∉ l := fun l ↦ by
    induction l with
    | nil => exact fun _ _ hx ↦ ⟨hx, by simp⟩
    | cons a l ih =>
      intro ψ x hx
      simp only [List.foldr_cons, preInterpolantStep, unboxedVars_and, Finset.mem_union] at hx
      have hx' := hx.elim (hunbox a top _ (by simp) ·) (hunbox a bot _ (by simp) ·)
      have hrec := ih ψ x (Finset.mem_erase.mp hx').2
      exact ⟨hrec.1, by simp [(Finset.mem_erase.mp hx').1, hrec.2]⟩
  rw [isPurelyModal_iff_unboxedVars_eq_empty, preInterpolant_def, Finset.eq_empty_iff_forall_notMem]
  intro x hx; have ⟨hxφ, hxnot⟩ := hfold (unboxedVarList φ).dedup φ x hx
  exact hxnot (List.mem_dedup.mpr ((mem_unboxedVarList_iff φ x).mpr hxφ))

/-- Property 2 of `A*`: `⊢ A* → A` in classical propositional logic. -/
theorem derivesCL_preInterpolant_imp [DecidableEq P] (φ : UnimodalFormula P) :
    DerivesCL ∅ ((preInterpolant φ).imp φ) := derivesCL_iff_propEval.mpr fun vVar vBox _ ↦ by
  simp only [propEval_imp, Bool.or_eq_true, Bool.not_eq_true']
  by_cases h : propEval vVar vBox (preInterpolant φ) = true
  · exact Or.inr ((propEval_preInterpolant_eq_true_iff φ vVar vBox).mp h vVar)
  · exact Or.inl (Bool.eq_false_iff.mpr h)

/-- Property 3 of `A*`: for purely modal `ψ`, `⊢ ψ → φ` implies `⊢ ψ → preInterpolant φ`. -/
theorem derivesCL_imp_preInterpolant [DecidableEq P] {φ ψ : UnimodalFormula P}
    (hψ : IsPurelyModal ψ) (h : DerivesCL ∅ (ψ.imp φ)) :
    DerivesCL ∅ (ψ.imp (preInterpolant φ)) := derivesCL_iff_propEval.mpr fun vVar vBox _ ↦ by
  simp only [propEval_imp, Bool.or_eq_true, Bool.not_eq_true']
  by_cases hp : propEval vVar vBox ψ = true
  · right; rw [propEval_preInterpolant_eq_true_iff]; intro v'
    have hψ' := (propEval_eq_of_isPurelyModal hψ v' vVar vBox).trans hp
    have himp := (derivesCL_iff_propEval.mp h) v' vBox (fun _ hm ↦ False.elim hm)
    simp only [propEval_imp, hψ', Bool.not_true, Bool.false_or] at himp; exact himp
  · exact Or.inl (Bool.eq_false_iff.mpr hp)

/-- `preInterpolant` introduces no new top-level boxed subformulas. -/
theorem topBoxes_preInterpolant_subset [DecidableEq P] (φ : UnimodalFormula P) :
    topBoxes (preInterpolant φ) ⊆ topBoxes φ := by
  have hstep : ∀ (p : P) (θ ψ : UnimodalFormula P), topBoxes θ = ∅ →
      topBoxes (substUnboxedVar p θ ψ) ⊆ topBoxes ψ := fun p θ ψ hθ ↦ by
    induction ψ with
    | var q => by_cases hq : q = p <;> simp [substUnboxedVar, hq, hθ]
    | bot | box _ => simp [substUnboxedVar]
    | imp _ _ ih₁ ih₂ => exact Finset.union_subset_union ih₁ ih₂
  have hfold : ∀ (l : List P) (ψ : UnimodalFormula P),
      topBoxes (l.foldr preInterpolantStep ψ) ⊆ topBoxes ψ := fun l ↦ by
    induction l with
    | nil => exact fun _ ↦ Finset.Subset.rfl
    | cons a l ih => intro ψ; simp only [List.foldr_cons, preInterpolantStep, topBoxes_and]
                     exact Finset.union_subset ((hstep a top _ (by simp)).trans (ih ψ))
                       ((hstep a bot _ (by simp)).trans (ih ψ))
  exact hfold (unboxedVarList φ).dedup φ

/-- Any propositional skeleton `(B, C)` of `φ` gives a pre-interpolant equivalent to `A*`. -/
theorem derivesCL_preInterpolant_iff_skeleton [DecidableEq P] {φ : UnimodalFormula P}
    {B : UnimodalFormula (P ⊕ Q)} {C : Q → UnimodalFormula P}
    (hSk : IsPropositionalSkeleton φ B C) :
    let evalSkel (a : P → Bool) : UnimodalFormula P :=
      substMap (Sum.elim (fun p ↦ if a p then top else bot) (fun q ↦ box (C q))) B
    ∀ vVar vBox, propEval vVar vBox (preInterpolant φ) = true ↔
      ∀ a : P → Bool, propEval vVar vBox (evalSkel a) = true := by
  intro evalSkel vVar vBox
  have hEval : ∀ (a : P → Bool) (χ : UnimodalFormula (P ⊕ Q)), IsBoxFree χ →
      propEval vVar vBox
        (substMap (Sum.elim (fun p ↦ if a p then top else bot) (fun q ↦ box (C q))) χ) =
      propEval a vBox (substMap (Sum.elim var (fun q ↦ box (C q))) χ) := fun a χ hχ ↦ by
    induction χ with
    | var x => rcases x with p | q
               · cases ha : a p <;> simp [ha]
               · simp
    | bot => rfl
    | imp _ _ ih₁ ih₂ => simp [ih₁ hχ.1, ih₂ hχ.2]
    | box _ => exact False.elim hχ
  rw [propEval_preInterpolant_eq_true_iff]
  exact forall_congr' fun a ↦ by rw [show evalSkel a = _ from rfl, hEval a B hSk.1, hSk.2.2]

end PreInterpolation

/-! ### Recursive construction of provability models on converse well-founded trees -/

section BasesGL

variable {W P : Type*}

/-- Full dependency relation on a tree: `w R⁺ z`, or `ImmediatePred R p w ∧ p R⁺ x ∧ x R⁺ z`. -/
@[expose] def TrueDep (R : W → W → Prop) (w z : W) : Prop :=
  relPlus R w z ∨ ∃ p x, ImmediatePred R p w ∧ relPlus R p x ∧ relPlus R x z

lemma trueDep_def (R : W → W → Prop) (w z : W) :
    TrueDep R w z =
      (relPlus R w z ∨ ∃ p x, ImmediatePred R p w ∧ relPlus R p x ∧ relPlus R x z) := rfl
@[simp, grind =] lemma trueDep_iff {R : W → W → Prop} {w z : W} :
    TrueDep R w z ↔
      relPlus R w z ∨ ∃ p x, ImmediatePred R p w ∧ relPlus R p x ∧ relPlus R x z := Iff.rfl

theorem trueDep_of_depRel {R : W → W → Prop} {w z : W} (h : DepRel R w z) : TrueDep R w z := by
  rcases h with ⟨x, rfl | ⟨p, hpw, hpx⟩, hxz⟩
  · exact Or.inl hxz
  · exact Or.inr ⟨p, x, hpw, hpx.relPlus, hxz⟩

theorem trueDep_of_immediatePred_relPlus_rel {R : W → W → Prop} {p w v z : W}
    (hpw : ImmediatePred R p w) (hpv : relPlus R p v) (hvz : R v z) : TrueDep R w z :=
  Or.inr ⟨p, v, hpw, hpv, relPlus_single hvz⟩

/-- Every target of `TrueDep R` is `R`-accessible. -/
theorem accessible_of_trueDep {R : W → W → Prop} {w z : W} (h : TrueDep R w z) : ∃ u, R u z := by
  have hex : ∀ {a b : W}, relPlus R a b → ∃ u, R u b := fun hab ↦ by
    cases hab with | single h => exact ⟨_, h⟩ | tail _ h => exact ⟨_, h⟩
  exact h.elim hex fun ⟨_, _, _, _, hxz⟩ ↦ hex hxz

/-- On every converse well-founded tree `(W, R)`, `TrueDep R` is converse well-founded. -/
theorem cwf_trueDep {R : W → W → Prop} (hTree : IsTreeRel R) (hCwf : IsConverseWellFounded R) :
    IsConverseWellFounded (TrueDep R) := by
  rw [isConverseWellFounded_iff_no_inf_chain]; rintro ⟨w, hw⟩
  have hex : ∀ i : ℕ, ∃ v : W, (v = w i ∧ relPlus R v (w (i + 1))) ∨
      (ImmediatePred R v (w i) ∧ ∃ x, relPlus R v x ∧ relPlus R x (w (i + 1))) := fun i ↦
    (hw i).elim (fun h ↦ ⟨w i, Or.inl ⟨rfl, h⟩⟩) (fun ⟨p, x, hpw, hpx, hxw⟩ ↦
      ⟨p, Or.inr ⟨hpw, x, hpx, hxw⟩⟩)
  choose v hv using hex
  have hv_rel : ∀ i, relPlus R (v i) (w (i + 1)) := fun i ↦
    (hv i).elim (·.2) fun ⟨_, _, hpx, hxw⟩ ↦ relPlus_trans hpx hxw
  have hv_step : ∀ i, v i = v (i + 1) ∨ relPlus R (v i) (v (i + 1)) := fun i ↦
    (hv (i + 1)).elim (fun ⟨heq, _⟩ ↦ Or.inr (heq ▸ hv_rel i))
      (fun ⟨hp, _⟩ ↦ eq_or_relPlus_of_relPlus_of_immediatePred hCwf hTree (hv_rel i) hp)
  refine (isConverseWellFounded_iff_no_inf_chain (relPlus R)).mp hCwf.transGen
    ⟨fun i ↦ v (2 * i), fun i ↦ ?_⟩
  dsimp only; have h1 := hv_step (2 * i); have h2 := hv_step (2 * i + 1)
  rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega]
  rcases h1 with heq1 | hlt1
  · rcases h2 with heq2 | hlt2
    · exfalso
      rcases hv (2 * i + 1) with ⟨hvw, _⟩ | ⟨_, x, hpx, hxw⟩
      · exact hCwf.relPlus_irrefl _ (by simpa [heq1, hvw] using hv_rel (2 * i))
      · have hx : relPlus R (v (2 * i + 1 + 1)) x ∧ relPlus R x (w (2 * i + 1 + 1)) :=
          ⟨heq2 ▸ hpx, hxw⟩
        exact (hv (2 * i + 1 + 1)).elim
          (fun ⟨hvw2, _⟩ ↦ hCwf.relPlus_irrefl _ (relPlus_trans hx.1 (hvw2 ▸ hx.2)))
          (fun ⟨hp2, _⟩ ↦ hp2.2 ⟨x, hx⟩)
    · exact heq1 ▸ hlt2
  · exact h2.elim (fun heq2 ↦ heq2 ▸ hlt1) (relPlus_trans hlt1)

/-- Reduction of `SatisfiesPlus` to immediate predecessors on converse well-founded frames. -/
theorem satisfiesPlus_iff_immediatePred {M : ProvabilityPreModel W P}
    (hCwf : IsConverseWellFounded M.rel) (w : W) (φ : UnimodalFormula P) :
    M.SatisfiesPlus w φ ↔
      ∃ p, ImmediatePred M.rel p w ∧ ∀ v, relPlus M.rel p v → M.Satisfies v φ :=
  ⟨fun ⟨u, huw, hall⟩ ↦ by
    obtain ⟨p, hpw, rfl | hup⟩ := exists_immediatePred_of_rel hCwf huw
    · exact ⟨p, hpw, hall⟩
    · exact ⟨p, hpw, fun v hpv ↦ hall v (relPlus_trans hup hpv)⟩,
   fun ⟨p, hpw, hall⟩ ↦ ⟨p, hpw.1, hall⟩⟩

/-- Evaluation of a purely modal formula at `v` from an arbitrary successor-provability oracle. -/
@[expose] def purelyModalSat (R : W → W → Prop) {v : W}
    (prov : ∀ z, R v z → UnimodalFormula P → Prop) : UnimodalFormula P → Prop
  | .var _ | .bot => False
  | .imp φ ψ => purelyModalSat R prov φ → purelyModalSat R prov ψ
  | .box φ => ∀ z (hz : R v z), prov z hz φ

private lemma purelyModalSat_iff_satisfies {M : ProvabilityPreModel W P} {v : W}
    {prov : ∀ z, M.rel v z → UnimodalFormula P → Prop}
    (hprov : ∀ z (hz : M.rel v z) ψ, prov z hz ψ ↔ (M.theory z).Proves ψ)
    {φ : UnimodalFormula P} (hφ : IsPurelyModal φ) :
    purelyModalSat M.rel prov φ ↔ M.Satisfies v φ := by
  induction φ with
  | var _ => exact False.elim hφ
  | bot => simp [purelyModalSat]
  | imp _ _ ih₁ ih₂ => simp [purelyModalSat, ih₁ hφ.1, ih₂ hφ.2]
  | box α => exact forall₂_congr fun z hz ↦ hprov z hz α

/-- One recursive step constructing the theory at world `w` from `TrueDep`-successors of `w`. -/
@[expose] noncomputable def generatedTheoryStep (M : ProvabilityPreModel W P) (w : W)
    (recT : ∀ z, TrueDep M.rel w z → PropTheory (UnimodalFormula P)) :
    PropTheory (UnimodalFormula P) := by
  classical
  exact if M.Accessible w then
    let satPlus (φ : UnimodalFormula P) : Prop :=
      ∃ p, ∃ hpw : ImmediatePred M.rel p w, ∀ v (hpv : relPlus M.rel p v),
        purelyModalSat M.rel (v := v)
          (fun z hvz ψ ↦ (recT z (trueDep_of_immediatePred_relPlus_rel hpw hpv hvz)).Proves ψ) φ
    let Γ : Set (UnimodalFormula P) :=
      {φ | (M.theory w).Proves φ} ∪ {φ | IsPurelyModal φ ∧ satPlus φ} ∪ {φ | IsTautology φ}
    { axioms := Γ ∪ (box '' Γ), rules := mpOnlyRules P }
  else M.theory w

/-- Recursive theory assignment `T̄_w` of the provability model generated by `M`. -/
@[expose] noncomputable def generatedTheory (M : ProvabilityPreModel W P)
    (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel) (w : W) :
    PropTheory (UnimodalFormula P) :=
  WellFounded.fix (r := fun u v ↦ TrueDep M.rel v u) (cwf_trueDep hTree hCwf)
    (generatedTheoryStep M) w

/-- The provability model `M̄` generated by a converse well-founded tree pre-model `M`. -/
@[expose] noncomputable def generatedModel (M : ProvabilityPreModel W P)
    (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel) :
    ProvabilityPreModel W P where
  nonempty := M.nonempty; relSet := M.relSet; theory := generatedTheory M hTree hCwf; val := M.val

@[simp] lemma generatedModel_rel (M : ProvabilityPreModel W P)
    (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel) :
    (generatedModel M hTree hCwf).rel = M.rel := rfl
@[simp] lemma generatedModel_val (M : ProvabilityPreModel W P)
    (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel) :
    (generatedModel M hTree hCwf).val = M.val := rfl

/-- Generating base set `Γ(w)` at an accessible world `w` of `generatedModel M hTree hCwf`. -/
@[expose] def generatedBase (M : ProvabilityPreModel W P) (hTree : IsTreeRel M.rel)
    (hCwf : IsConverseWellFounded M.rel) (w : W) : Set (UnimodalFormula P) :=
  {φ | (M.theory w).Proves φ} ∪
  {φ | IsPurelyModal φ ∧ (generatedModel M hTree hCwf).SatisfiesPlus w φ} ∪
  {φ | IsTautology φ}

/-- Exact unfolding of `(generatedModel M hTree hCwf).theory w` at an accessible world `w`. -/
theorem generatedModel_theory_of_accessible (M : ProvabilityPreModel W P)
    (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel) {w : W} (hw : M.Accessible w) :
    (generatedModel M hTree hCwf).theory w =
      { axioms := generatedBase M hTree hCwf w ∪ (box '' generatedBase M hTree hCwf w)
        rules := mpOnlyRules P } := by
  have hfix : (generatedModel M hTree hCwf).theory w =
      generatedTheoryStep M w (fun z _ ↦ (generatedModel M hTree hCwf).theory z) :=
    WellFounded.fix_eq (cwf_trueDep hTree hCwf) (generatedTheoryStep M) w
  rw [hfix]; simp only [generatedTheoryStep, hw, ↓reduceIte]
  have hbase : ({φ | (M.theory w).Proves φ} ∪
      {φ | IsPurelyModal φ ∧ ∃ p, ∃ _ : ImmediatePred M.rel p w, ∀ v (_ : relPlus M.rel p v),
        purelyModalSat M.rel (v := v)
          (fun z _ ψ ↦ ((generatedModel M hTree hCwf).theory z).Proves ψ) φ} ∪
      {φ | IsTautology φ}) = generatedBase M hTree hCwf w := by
    ext φ; simp only [generatedBase, Set.mem_union, Set.mem_ofPred_eq]
    refine or_congr_left (or_congr_right (and_congr_right fun hpm ↦ ?_))
    rw [satisfiesPlus_iff_immediatePred (M := generatedModel M hTree hCwf) hCwf]
    have hsat := fun v ↦ purelyModalSat_iff_satisfies (M := generatedModel M hTree hCwf)
      (v := v) (fun _ _ _ ↦ Iff.rfl) hpm
    exact exists_congr fun p ↦ ⟨fun ⟨hpw, hall⟩ ↦ ⟨hpw, fun v hpv ↦ (hsat v).mp (hall v hpv)⟩,
      fun ⟨hpw, hall⟩ ↦ ⟨hpw, fun v hpv ↦ (hsat v).mpr (hall v hpv)⟩⟩
  simp only [hbase]

/-- At a non-accessible world `w`, `(generatedModel M hTree hCwf).theory w` equals `M.theory w`. -/
theorem generatedModel_theory_of_not_accessible (M : ProvabilityPreModel W P)
    (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel)
    {w : W} (hw : ¬ M.Accessible w) :
    (generatedModel M hTree hCwf).theory w = M.theory w := by
  have hfix : (generatedModel M hTree hCwf).theory w =
      generatedTheoryStep M w (fun z _ ↦ (generatedModel M hTree hCwf).theory z) :=
    WellFounded.fix_eq (cwf_trueDep hTree hCwf) (generatedTheoryStep M) w
  rw [hfix]; simp only [generatedTheoryStep, hw, ↓reduceIte]

private lemma derivesCL_of_proves_mpOnly {T : PropTheory (UnimodalFormula P)}
    (hr : T.rules = mpOnlyRules P) {φ : UnimodalFormula P} (h : T.Proves φ) :
    DerivesCL T.axioms φ := by
  induction h with
  | ax hax => exact .hyp hax
  | hyp hhyp => exact False.elim hhyp
  | rule hmem _ ih =>
    rw [hr] at hmem; rcases hmem with ⟨α, β, rfl⟩
    exact .mp (ih (α.imp β) (by simp)) (ih α (by simp))

/-- Theorem `bases-gl` (part 1a): `generatedModel M hTree hCwf` is a provability model. -/
theorem generatedModel_isProvabilityModel (M : ProvabilityPreModel W P)
    (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel) :
    (generatedModel M hTree hCwf).IsProvabilityModel :=
  ⟨fun w hw ↦ by
      have hth := generatedModel_theory_of_accessible M hTree hCwf hw
      exact ⟨PropTheory.hasMP_of_mpRule_mem (fun φ ψ ↦ by rw [hth]; exact ⟨φ, ψ, rfl⟩),
        fun φ ht ↦ PropTheory.Proves.ax (by rw [hth]; exact Or.inl (Or.inr ht))⟩,
   fun w φ hφ hplus ↦ by
      have hth := generatedModel_theory_of_accessible M hTree hCwf hplus.accessible
      exact PropTheory.Proves.ax (by rw [hth]; exact Or.inl (Or.inl (Or.inr ⟨hφ, hplus⟩)))⟩

/-- Induction core for Theorem `bases-gl` (part 1b): `K4` theoremhood and necessitation at every
accessible world of `generatedModel M hTree hCwf`. -/
theorem generatedModel_proves_K4_and_hasNec (M : ProvabilityPreModel W P)
    (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel) (w : W) :
    M.Accessible w →
      (∀ φ, DerivesK4 ∅ φ → ((generatedModel M hTree hCwf).theory w).Proves φ) ∧
      ((generatedModel M hTree hCwf).theory w).HasNec := by
  let Mbar := generatedModel M hTree hCwf
  have hPM := generatedModel_isProvabilityModel M hTree hCwf
  refine WellFounded.induction (cwf_trueDep hTree hCwf)
    (C := fun w ↦ M.Accessible w →
      (∀ φ, DerivesK4 ∅ φ → (Mbar.theory w).Proves φ) ∧ (Mbar.theory w).HasNec) w ?_
  rintro w ih ⟨u₀, hu₀w⟩
  obtain ⟨p, hpw, _⟩ := exists_immediatePred_of_rel hCwf hu₀w
  have hclW := hPM.1 w ⟨u₀, hu₀w⟩
  have hboxK4 : ∀ φ, DerivesK4 ∅ φ → (Mbar.theory w).Proves (box φ) := fun φ hK4 ↦
    hPM.2 w (box φ) (by simp) ⟨p, hpw.1, fun v hpv z hvz ↦
      (ih z (trueDep_of_immediatePred_relPlus_rel hpw hpv hvz) ⟨v, hvz⟩).1 φ hK4⟩
  have hK4w : ∀ φ, DerivesK4 ∅ φ → (Mbar.theory w).Proves φ := fun φ hK4 ↦ by
    induction hK4 with
    | hyp hm => exact False.elim hm
    | ofK hK =>
      induction hK with
      | hyp hm => exact False.elim hm
      | taut n ht => cases n with | zero => exact hclW.2 _ ht
                                  | succ m => exact hboxK4 _ (.ofK (.taut m ht))
      | axK n α β => cases n with
        | zero => exact hPM.2 w _ (by simp) ⟨p, hpw.1, fun v _ himp hα z hvz ↦
            (hPM.1 z ⟨v, hvz⟩).1 α β (himp z hvz) (hα z hvz)⟩
        | succ m => exact hboxK4 _ (.ofK (.axK m α β))
      | mp _ _ ih₁ ih₂ => exact hclW.1 _ _ ih₁ ih₂
    | ax4 α => exact hPM.2 w _ (by simp) ⟨p, hpw.1, fun v hpv hbox z hvz ↦
        (ih z (trueDep_of_immediatePred_relPlus_rel hpw hpv hvz) ⟨v, hvz⟩).2 α (hbox z hvz)⟩
    | axBox4 α => exact hboxK4 _ (.ax4 α)
    | mp _ _ ih₁ ih₂ => exact hclW.1 _ _ ih₁ ih₂
  refine ⟨hK4w, fun φ hprov ↦ ?_⟩
  have hth := generatedModel_theory_of_accessible M hTree hCwf ⟨u₀, hu₀w⟩
  obtain ⟨l, hl, hd⟩ := derivesCL_iff_exists_conjList.mp
    (derivesCL_of_proves_mpOnly (by rw [hth]) hprov)
  have hKbox : DerivesK ∅ ((conjList (l.map box)).imp (box φ)) :=
    .mp (.mp (.of_derivesCL (isTautology_iff_forall_propEval.mpr fun v b ↦ by
      simp only [propEval_imp]
      cases propEval v b (conjList (l.map box)) <;> cases propEval v b (box (conjList l)) <;>
        cases propEval v b (box φ) <;> rfl))
      (.conjList_map_box_imp_box_conjList l)) (DerivesK.of_derivesCL hd).box_mono
  refine hclW.1 _ _ (hK4w _ (.ofK hKbox))
    (hclW.proves_of_derivesCL (Γ := {ψ | ψ ∈ l.map box})
      (DerivesCL.conjList_intro fun _ h ↦ .hyp h) fun ψ hψ ↦ ?_)
  rcases List.mem_map.mp hψ with ⟨θ, hθl, rfl⟩
  have hθax := hl θ hθl; rw [hth] at hθax
  exact hθax.elim (fun hb ↦ PropTheory.Proves.ax (by rw [hth]; exact Or.inr ⟨θ, hb, rfl⟩))
    fun ⟨χ, hχ, heq⟩ ↦ heq ▸ hclW.1 _ _ (hK4w _ (.ax4 χ))
      (PropTheory.Proves.ax (by rw [hth]; exact Or.inr ⟨χ, hχ, rfl⟩))

/-- Theorem `bases-gl` (part 1b): `generatedModel M hTree hCwf` has necessitation. -/
theorem generatedModel_hasNec (M : ProvabilityPreModel W P)
    (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel) :
    (generatedModel M hTree hCwf).HasNec :=
  fun w hw ↦ (generatedModel_proves_K4_and_hasNec M hTree hCwf w hw).2

/-- Theorem `bases-gl` (part 2): `M` is a submodel of `generatedModel M hTree hCwf`. -/
theorem generatedModel_isSubmodel (M : ProvabilityPreModel W P)
    (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel) :
    M.IsSubmodel (generatedModel M hTree hCwf) := ⟨rfl, rfl, fun w φ hprov ↦ by
  by_cases hw : M.Accessible w
  · exact PropTheory.Proves.ax (by rw [generatedModel_theory_of_accessible M hTree hCwf hw]
                                   exact Or.inl (Or.inl (Or.inl hprov)))
  · rw [generatedModel_theory_of_not_accessible M hTree hCwf hw]; exact hprov⟩

/-- Local minimality: if `M'` extends `M` and agrees with `generatedModel M` on `TrueDep`-successors
of `w`, then `(generatedModel M).theory w ⊆ M'.theory w`. -/
theorem generatedModel_local_minimal (M : ProvabilityPreModel W P)
    (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel)
    {M' : ProvabilityPreModel W P} (hM' : M'.IsProvabilityModel) (hNec' : M'.HasNec)
    (hSub : M.IsSubmodel M') {w : W}
    (hAgree : ∀ z, TrueDep M.rel w z →
      ((generatedModel M hTree hCwf).theory z).TheoryEquiv (M'.theory z)) :
    ((generatedModel M hTree hCwf).theory w).TheorySub (M'.theory w) := by
  by_cases hw : M.Accessible w
  · have hw' : M'.Accessible w := by
      rcases hw with ⟨u, hu⟩
      exact ⟨u, hSub.1 ▸ hu⟩
    have hcl' := hM'.1 w hw'; have hth := generatedModel_theory_of_accessible M hTree hCwf hw
    have hbase : ∀ ψ ∈ generatedBase M hTree hCwf w, (M'.theory w).Proves ψ := by
      rintro ψ ((hM | ⟨hpm, hplus⟩) | htaut)
      · exact hSub.2.2 w ψ hM
      · rw [satisfiesPlus_iff_immediatePred (M := generatedModel M hTree hCwf) hCwf] at hplus
        rcases hplus with ⟨p, hpw, hall⟩
        refine hM'.2 w ψ hpm ⟨p, hSub.1 ▸ hpw.1, fun v hpv ↦ ?_⟩
        have hpvM : relPlus M.rel p v := hSub.1.symm ▸ hpv
        exact (ProvabilityPreModel.satisfies_congr_of_isPurelyModal
          (fun _ ↦ by rw [generatedModel_rel, hSub.1])
          (fun z hvz ↦ hAgree z (trueDep_of_immediatePred_relPlus_rel hpw hpvM hvz)) hpm).mp
          (hall v hpvM)
      · exact hcl'.2 ψ htaut
    intro φ hprov
    refine hcl'.proves_of_derivesCL (derivesCL_of_proves_mpOnly (by rw [hth]) hprov) fun ψ hψ ↦ ?_
    rw [hth] at hψ
    exact hψ.elim (hbase ψ) fun ⟨χ, hχ, heq⟩ ↦ heq ▸ hNec' w hw' χ (hbase χ hχ)
  · rw [generatedModel_theory_of_not_accessible M hTree hCwf hw]; exact hSub.2.2 w

/-- Theorem `bases-gl` (part 3, repaired `⊆`-minimality): `generatedModel M hTree hCwf` is a
minimal provability model with necessitation including `M`. -/
theorem generatedModel_minimal (M : ProvabilityPreModel W P)
    (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel)
    {M' : ProvabilityPreModel W P} (hM' : M'.IsProvabilityModel) (hNec' : M'.HasNec)
    (hSub : M.IsSubmodel M') (hLe : M'.IsSubmodel (generatedModel M hTree hCwf)) :
    (generatedModel M hTree hCwf).IsLIsomorphic M' :=
  ⟨hSub.1, hSub.2.1, fun w ↦ WellFounded.induction (cwf_trueDep hTree hCwf)
    (C := fun w ↦ ((generatedModel M hTree hCwf).theory w).TheoryEquiv (M'.theory w)) w
    fun w ih ↦ ⟨generatedModel_local_minimal M hTree hCwf hM' hNec' hSub ih, hLe.2.2 w⟩⟩

end BasesGL

/-! ### Decidability for bi-finite pre-models and Theorem `bases-gl` counterexamples -/

section DecidabilityAndCounterexamples

variable {W P : Type*}

private lemma generatedModel_proves_iff_satisfiesPlus_preInterpolant_gen [DecidableEq P]
    {M : ProvabilityPreModel W P} (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel)
    {w : W} (hw : M.Accessible w) {ax : List (UnimodalFormula P)}
    (hax : ∀ φ, (M.theory w).Proves φ ↔ φ ∈ ax) {Φ : UnimodalFormula P}
    (hΦprov : ((generatedModel M hTree hCwf).theory w).Proves Φ)
    (hΦax : ∀ θ ∈ ax, DerivesCL ∅ (Φ.imp θ))
    (hΦbox : ∀ θ ∈ ax, ∃ B : UnimodalFormula P, IsPurelyModal B ∧
      (generatedModel M hTree hCwf).SatisfiesPlus w B ∧ DerivesCL ∅ ((B.and Φ).imp (box θ)))
    (A : UnimodalFormula P) :
    ((generatedModel M hTree hCwf).theory w).Proves A ↔
      (generatedModel M hTree hCwf).SatisfiesPlus w (preInterpolant (Φ.imp A)) := by
  let Mbar := generatedModel M hTree hCwf
  have hPM := generatedModel_isProvabilityModel M hTree hCwf
  have hclW := hPM.1 w hw
  have htopP : Mbar.SatisfiesPlus w top := ProvabilityPreModel.Valid.satisfiesPlus
    (fun _ ↦ (ProvabilityPreModel.satisfies_top _ _).mpr trivial) hw
  have hproj : ∀ χ : UnimodalFormula P, DerivesCL ∅ ((χ.and Φ).imp χ) := fun χ ↦
    derivesCL_iff_propEval.mpr fun v b _ ↦ by
      simp only [propEval_imp, propEval_and]; cases propEval v b χ <;> cases propEval v b Φ <;> rfl
  refine ⟨fun hprov ↦ ?_, fun hplus ↦ hclW.1 _ _
    (hclW.1 _ _ (hclW.2 _ (derivesCL_preInterpolant_imp (Φ.imp A)))
      (hPM.2 w _ (isPurelyModal_preInterpolant _) hplus)) hΦprov⟩
  have hth := generatedModel_theory_of_accessible M hTree hCwf hw
  obtain ⟨l, hl, hd⟩ := derivesCL_iff_exists_conjList.mp
    (derivesCL_of_proves_mpOnly (by rw [hth]) hprov)
  have hstep : ∀ θ ∈ l, ∃ B : UnimodalFormula P, IsPurelyModal B ∧
      Mbar.SatisfiesPlus w B ∧ DerivesCL ∅ ((B.and Φ).imp θ) := fun θ hθl ↦ by
    have hθax := hl θ hθl; rw [hth] at hθax
    rcases hθax with ((hM | ⟨hpm, hplus⟩) | ht) | ⟨χ, ((hM | ⟨hpm, hplus⟩) | ht), rfl⟩
    · exact ⟨top, by simp, htopP, (derivesCL_iff_propEval.mpr fun v b _ ↦ by
        simp only [propEval_imp, propEval_and, propEval_top, Bool.true_and]
        cases propEval v b Φ <;> rfl).imp_trans (hΦax θ ((hax θ).mp hM))⟩
    · exact ⟨θ, hpm, hplus, hproj θ⟩
    · exact ⟨top, by simp, htopP, derivesCL_iff_propEval.mpr fun v b _ ↦ by
        simp [isTautology_iff_forall_propEval.mp ht v b]⟩
    · exact hΦbox χ ((hax χ).mp hM)
    · rcases hplus with ⟨u, huw, hall⟩
      exact ⟨box χ, by simp, ⟨u, huw, fun v huv z hvz ↦
        hPM.2 z χ hpm ⟨v, hvz, fun y hvy ↦ hall y (relPlus_trans huv hvy)⟩⟩, hproj (box χ)⟩
    · rcases hw with ⟨u, huw⟩
      exact ⟨box χ, by simp, ⟨u, huw, fun v _ z hvz ↦ (hPM.1 z ⟨v, hvz⟩).2 χ ht⟩, hproj (box χ)⟩
  obtain ⟨u₀, hu₀w⟩ := hw; obtain ⟨p, hpw, _⟩ := exists_immediatePred_of_rel hCwf hu₀w
  have hexB : ∃ B : UnimodalFormula P, IsPurelyModal B ∧
      (∀ v, relPlus M.rel p v → Mbar.Satisfies v B) ∧
      DerivesCL ∅ (B.imp (Φ.imp (conjList l))) := by
    clear hd hl; induction l with
    | nil => exact ⟨top, by simp, fun _ _ ↦ (ProvabilityPreModel.satisfies_top _ _).mpr trivial,
        derivesCL_iff_propEval.mpr fun _ _ _ ↦ by simp⟩
    | cons θ l ih =>
      obtain ⟨B₁, hpm₁, hplus₁, hcl₁⟩ := hstep θ (by simp)
      obtain ⟨B₂, hpm₂, hall₂, hcl₂⟩ := ih (fun ψ hψ ↦ hstep ψ (by simp [hψ]))
      rw [satisfiesPlus_iff_immediatePred (M := Mbar) hCwf] at hplus₁
      rcases hplus₁ with ⟨p', hp'w, hall₁⟩
      obtain rfl : p' = p := immediatePred_unique hTree hp'w hpw
      refine ⟨B₁.and B₂, (isPurelyModal_and B₁ B₂).mpr ⟨hpm₁, hpm₂⟩,
        fun v hpv ↦ (ProvabilityPreModel.satisfies_and _ _ _ _).mpr ⟨hall₁ v hpv, hall₂ v hpv⟩,
        derivesCL_iff_propEval.mpr fun v b _ ↦ ?_⟩
      have e₁ := hcl₁.propEval_eq_true v b (fun _ h ↦ h.elim)
      have e₂ := hcl₂.propEval_eq_true v b (fun _ h ↦ h.elim)
      simp only [conjList_cons, propEval_imp, propEval_and] at e₁ e₂ ⊢
      cases h1 : propEval v b B₁ <;> cases h2 : propEval v b B₂ <;> cases h3 : propEval v b Φ <;>
        cases h4 : propEval v b θ <;> cases h5 : propEval v b (conjList l) <;> simp_all
  obtain ⟨B, hpmB, hallB, hBconj⟩ := hexB
  have hBimp : DerivesCL ∅ (B.imp (Φ.imp A)) := derivesCL_iff_propEval.mpr fun v b _ ↦ by
    have e₁ := hBconj.propEval_eq_true v b (fun _ h ↦ h.elim)
    have e₂ := hd.propEval_eq_true v b (fun _ h ↦ h.elim)
    simp only [propEval_imp] at e₁ e₂ ⊢
    cases h1 : propEval v b B <;> cases h2 : propEval v b Φ <;>
      cases h3 : propEval v b (conjList l) <;> cases h4 : propEval v b A <;> simp_all
  exact ⟨p, hpw.1, fun v hpv ↦ Mbar.satisfies_of_derivesCL v
    (derivesCL_imp_preInterpolant hpmB hBimp) (fun _ h ↦ h.elim) (hallB v hpv)⟩

private lemma proves_conjList_generated {M : ProvabilityPreModel W P} (hTree : IsTreeRel M.rel)
    (hCwf : IsConverseWellFounded M.rel) {w : W} (hw : M.Accessible w)
    {ax : List (UnimodalFormula P)} (hax : ∀ φ, (M.theory w).Proves φ ↔ φ ∈ ax) :
    ((generatedModel M hTree hCwf).theory w).Proves (conjList ax) :=
  ((generatedModel_isProvabilityModel M hTree hCwf).1 w hw).proves_of_derivesCL
    (Γ := {ψ | ψ ∈ ax}) (DerivesCL.conjList_intro fun _ h ↦ .hyp h)
    (fun ψ hψ ↦ (generatedModel_isSubmodel M hTree hCwf).2.2 w ψ ((hax ψ).mpr hψ))

private lemma derivesCL_and_conjList_mem {l : List (UnimodalFormula P)} {ψ : UnimodalFormula P}
    (hψ : ψ ∈ l) (χ : UnimodalFormula P) :
    DerivesCL ∅ (((conjList l).and χ).imp ψ) ∧ DerivesCL ∅ ((χ.and (conjList l)).imp ψ) :=
  ⟨derivesCL_iff_propEval.mpr fun v b _ ↦ by
      simp only [propEval_imp, propEval_and, propEval_conjList, Bool.or_eq_true, Bool.not_eq_true']
      by_cases h : (l.all (propEval v b) && propEval v b χ) = true
      · exact Or.inr (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp h).1 ψ hψ)
      · exact Or.inl (Bool.eq_false_iff.mpr h),
   derivesCL_iff_propEval.mpr fun v b _ ↦ by
      simp only [propEval_imp, propEval_and, propEval_conjList, Bool.or_eq_true, Bool.not_eq_true']
      by_cases h : (propEval v b χ && l.all (propEval v b)) = true
      · exact Or.inr (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp h).2 ψ hψ)
      · exact Or.inl (Bool.eq_false_iff.mpr h)⟩

/-- Characterization of theoremhood at an accessible world `w` of `generatedModel` using
`(conjList ax).and (conjList (ax.map box))` and `preInterpolant`. -/
theorem generatedModel_proves_iff_satisfiesPlus_preInterpolant_conjBox [DecidableEq P]
    {M : ProvabilityPreModel W P} (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel)
    {w : W} (hw : M.Accessible w) {ax : List (UnimodalFormula P)}
    (hax : ∀ φ, (M.theory w).Proves φ ↔ φ ∈ ax) (A : UnimodalFormula P) :
    ((generatedModel M hTree hCwf).theory w).Proves A ↔
      (generatedModel M hTree hCwf).SatisfiesPlus w
        (preInterpolant (((conjList ax).and (conjList (ax.map box))).imp A)) := by
  have hclW := (generatedModel_isProvabilityModel M hTree hCwf).1 w hw
  have hconj := proves_conjList_generated hTree hCwf hw hax
  have hboxconj : ((generatedModel M hTree hCwf).theory w).Proves (conjList (ax.map box)) :=
    hclW.proves_of_derivesCL (Γ := {ψ | ψ ∈ ax.map box})
      (DerivesCL.conjList_intro fun _ h ↦ .hyp h) fun _ hψ ↦ by
        rcases List.mem_map.mp hψ with ⟨θ, hθ, rfl⟩
        exact generatedModel_hasNec M hTree hCwf w hw θ
          ((generatedModel_isSubmodel M hTree hCwf).2.2 w θ ((hax θ).mpr hθ))
  have hboth := hclW.proves_of_derivesCL (Γ := {conjList ax, conjList (ax.map box)})
    (DerivesCL.and_intro (φ := conjList ax) (ψ := conjList (ax.map box))
      (.hyp (by simp)) (.hyp (by simp))) fun _ h ↦
      h.elim (fun heq ↦ heq ▸ hconj) (fun heq ↦ heq ▸ hboxconj)
  refine generatedModel_proves_iff_satisfiesPlus_preInterpolant_gen hTree hCwf hw hax hboth
    (fun θ hθ ↦ (derivesCL_and_conjList_mem hθ _).1) (fun θ hθ ↦ ⟨top, by simp,
      ProvabilityPreModel.Valid.satisfiesPlus
        (fun _ ↦ (ProvabilityPreModel.satisfies_top _ _).mpr trivial) hw,
      (derivesCL_iff_propEval.mpr fun v b _ ↦ by
        simp only [propEval_imp, propEval_and, propEval_top, Bool.true_and,
          Bool.not_or_self]).imp_trans
        (derivesCL_and_conjList_mem (List.mem_map_of_mem hθ) (conjList ax)).2⟩) A

/-- Paper's decidability characterization (`K-seman.tex:1209-1229`): at an accessible world `w` with
finite theorem list `ax`, `T̄_w ⊢ A ↔ M̄, w ||⊨⁺ (⊞(⋀ ax) → A)*`. -/
theorem generatedModel_proves_iff_satisfiesPlus_preInterpolant_boxdot [DecidableEq P]
    {M : ProvabilityPreModel W P} (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel)
    {w : W} (hw : M.Accessible w) {ax : List (UnimodalFormula P)}
    (hax : ∀ φ, (M.theory w).Proves φ ↔ φ ∈ ax) (A : UnimodalFormula P) :
    ((generatedModel M hTree hCwf).theory w).Proves A ↔
      (generatedModel M hTree hCwf).SatisfiesPlus w
        (preInterpolant ((conjList ax).boxdot.imp A)) := by
  have hPM := generatedModel_isProvabilityModel M hTree hCwf; have hclW := hPM.1 w hw
  have hconj := proves_conjList_generated hTree hCwf hw hax
  have hbd : ((generatedModel M hTree hCwf).theory w).Proves (conjList ax).boxdot :=
    hclW.proves_of_derivesCL (Γ := {conjList ax, box (conjList ax)})
      (DerivesCL.and_intro (φ := conjList ax) (ψ := box (conjList ax))
        (.hyp (by simp)) (.hyp (by simp))) fun _ h ↦
        h.elim (fun heq ↦ heq ▸ hconj)
          (fun heq ↦ heq ▸ generatedModel_hasNec M hTree hCwf w hw _ hconj)
  refine generatedModel_proves_iff_satisfiesPlus_preInterpolant_gen hTree hCwf hw hax hbd
    (fun θ hθ ↦ by rw [boxdot_def]; exact (derivesCL_and_conjList_mem hθ _).1)
    (fun θ hθ ↦ ⟨(box (conjList ax)).imp (box θ), by simp, ?_,
      derivesCL_iff_propEval.mpr fun v b _ ↦ by
        rw [boxdot_def]; simp only [propEval_imp, propEval_and, propEval_box]
        cases b (conjList ax) <;> cases b θ <;> cases propEval v b (conjList ax) <;> rfl⟩) A
  rcases hw with ⟨u, huw⟩
  exact ⟨u, huw, fun v _ hbox z hvz ↦ (hPM.1 z ⟨v, hvz⟩).proves_of_derivesCL (Γ := {conjList ax})
    (DerivesCL.conjList_mem (.hyp (by simp)) hθ)
    (fun _ hψ ↦ by rw [Set.mem_singleton_iff] at hψ; subst hψ; exact hbox z hvz)⟩

/-- Bounded-length reachability check on a finite type `W` (`1` to `k` steps of `R`). -/
@[expose] def relUpTo [Fintype W] (R : W → W → Prop) [DecidableRel R] : ℕ → W → W → Bool
  | 0, _, _ => false
  | k + 1, x, y => decide (R x y) || decide (∃ z : W, R x z ∧ relUpTo R k z y = true)

private lemma relUpTo_mono [Fintype W] (R : W → W → Prop) [DecidableRel R] :
    ∀ {k₁ k₂ : ℕ} {x y : W}, k₁ ≤ k₂ → relUpTo R k₁ x y = true → relUpTo R k₂ x y = true
  | 0, _, _, _, _, h => by simp [relUpTo] at h
  | _ + 1, _ + 1, _, _, hle, h => by
    rw [relUpTo] at h ⊢; simp only [Bool.or_eq_true, decide_eq_true_eq] at h ⊢
    exact h.elim Or.inl fun ⟨z, hxz, hzy⟩ ↦
      Or.inr ⟨z, hxz, relUpTo_mono R (Nat.le_of_succ_le_succ hle) hzy⟩

private lemma relPlus_of_relUpTo [Fintype W] (R : W → W → Prop) [DecidableRel R] :
    ∀ {k : ℕ} {x y : W}, relUpTo R k x y = true → relPlus R x y
  | 0, _, _, h => by simp [relUpTo] at h
  | _ + 1, _, _, h => by
    rw [relUpTo] at h; simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    exact h.elim relPlus_single fun ⟨_, hxz, hzy⟩ ↦
      relPlus_trans (relPlus_single hxz) (relPlus_of_relUpTo R hzy)

/-- On a finite converse well-founded frame, `relUpTo R (Fintype.card W)` decides `relPlus R`. -/
theorem relUpTo_card_eq_true_iff [Fintype W] (R : W → W → Prop) [DecidableRel R]
    (hCwf : IsConverseWellFounded R) (x y : W) :
    relUpTo R (Fintype.card W) x y = true ↔ relPlus R x y := by
  refine ⟨relPlus_of_relUpTo R, fun h ↦ ?_⟩
  have hchain : ∀ {a b : W}, relPlus R a b →
      ∃ l : List W, l.IsChain R ∧ l.head? = some a ∧ relUpTo R (l.length - 1) a b = true := by
    intro a b hab
    refine Relation.TransGen.head_induction_on hab (fun {a} ha ↦
      ⟨[a, b], List.isChain_cons_cons.mpr ⟨ha, List.isChain_singleton b⟩, rfl, by
        simp [relUpTo, ha]⟩) fun {a c} hac _ ih ↦ ?_
    rcases ih with ⟨l, hch, hhd, hup⟩
    refine ⟨a :: l, ?_, rfl, ?_⟩
    · cases l with | nil => simp at hhd | cons _ _ =>
        simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
        exact List.isChain_cons_cons.mpr ⟨hac, hch⟩
    · cases l with | nil => simp at hhd | cons d t =>
        cases t with
        | nil => simp [relUpTo] at hup
        | cons a₂ t₂ =>
          simp only [List.head?_cons, Option.some.injEq] at hhd
          have hlen : (a :: d :: a₂ :: t₂).length - 1 = (d :: a₂ :: t₂).length - 1 + 1 := by simp
          rw [hlen, relUpTo]
          simp only [Bool.or_eq_true, decide_eq_true_eq]
          exact Or.inr ⟨c, hac, hup⟩
  obtain ⟨l, hch, _, hup⟩ := hchain h
  have hnodup := KripkeFrame.isChain_nodup (R := relPlus R) (fun _ _ _ ↦ relPlus_trans)
    hCwf.relPlus_irrefl (hch.imp fun _ _ ↦ relPlus_single)
  exact relUpTo_mono R (by have := hnodup.length_le_card; omega) hup

/-- Computable decidability of `relPlus R` on a finite converse well-founded frame. -/
@[expose] def decidableRelPlusOfCwf [Fintype W] (R : W → W → Prop) [DecidableRel R]
    (hCwf : IsConverseWellFounded R) (x y : W) : Decidable (relPlus R x y) :=
  decidable_of_iff (relUpTo R (Fintype.card W) x y = true) (relUpTo_card_eq_true_iff R hCwf x y)

/-- Computable Boolean evaluator for purely modal formulas from a successor-provability oracle. -/
@[expose] def decidePmSat [Fintype W] (R : W → W → Prop) [DecidableRel R] (v : W)
    (prov : ∀ z, R v z → UnimodalFormula P → Bool) : UnimodalFormula P → Bool
  | .var _ | .bot => false
  | .imp φ ψ => !decidePmSat R v prov φ || decidePmSat R v prov ψ
  | .box φ => decide (∀ z : W, ∀ hz : R v z, prov z hz φ = true)

private lemma decidePmSat_eq_true_iff [Fintype W] {M : ProvabilityPreModel W P}
    {R : W → W → Prop} [DecidableRel R] (hR : M.rel = R) {v : W}
    {prov : ∀ z, R v z → UnimodalFormula P → Bool}
    (hprov : ∀ z (hz : R v z) ψ, prov z hz ψ = true ↔ (M.theory z).Proves ψ)
    {φ : UnimodalFormula P} (hφ : IsPurelyModal φ) :
    decidePmSat R v prov φ = true ↔ M.Satisfies v φ := by
  induction φ with
  | var _ => exact False.elim hφ | bot => simp [decidePmSat]
  | imp α β ih₁ ih₂ =>
    simp only [decidePmSat, Bool.or_eq_true, Bool.not_eq_true', ProvabilityPreModel.satisfies_imp,
      ← ih₁ hφ.1, ← ih₂ hφ.2]
    cases decidePmSat R v prov α <;> cases decidePmSat R v prov β <;> simp
  | box α => simp only [decidePmSat, decide_eq_true_eq, ProvabilityPreModel.satisfies_box, hR]
             exact forall₂_congr fun z hz ↦ hprov z hz α

/-- One recursive step of the computable theoremhood decision procedure `decideGeneratedProves`. -/
@[expose]
def decideGeneratedProvesStep [Fintype W] [DecidableEq P] (R : W → W → Prop) [DecidableRel R]
    (hCwf : IsConverseWellFounded R) (ax : W → List (UnimodalFormula P)) (w : W)
    (recDec : ∀ z, TrueDep R w z → UnimodalFormula P → Bool) (φ : UnimodalFormula P) : Bool :=
  let _ : DecidableRel (relPlus R) := fun x y ↦ decidableRelPlusOfCwf R hCwf x y
  let _ : DecidableRel (ImmediatePred R) := fun x y ↦
    inferInstanceAs (Decidable (R x y ∧ ¬ ∃ v : W, relPlus R x v ∧ relPlus R v y))
  if _ : ∃ u : W, R u w then
    let target := preInterpolant ((conjList (ax w)).boxdot.imp φ)
    decide (∃ p : W, ∃ hpw : ImmediatePred R p w, ∀ v : W, ∀ hpv : relPlus R p v,
      decidePmSat R v (fun z hvz ψ ↦ recDec z (trueDep_of_immediatePred_relPlus_rel hpw hpv hvz) ψ)
        target = true)
  else decide (φ ∈ ax w)

/-- Computable recursive decision procedure for theoremhood in `generatedModel` (Theorem `bases-gl`,
part 4). -/
@[expose] def decideGeneratedProves [Fintype W] [DecidableEq P] (R : W → W → Prop) [DecidableRel R]
    (hTree : IsTreeRel R) (hCwf : IsConverseWellFounded R)
    (ax : W → List (UnimodalFormula P)) (w : W) (φ : UnimodalFormula P) : Bool :=
  WellFounded.fix (C := fun _ ↦ UnimodalFormula P → Bool) (r := fun u v ↦ TrueDep R v u)
    (cwf_trueDep hTree hCwf) (decideGeneratedProvesStep R hCwf ax) w φ

/-- Correctness of `decideGeneratedProves` (Theorem `bases-gl`, part 4). -/
theorem decideGeneratedProves_eq_true_iff [Fintype W] [DecidableEq P]
    (M : ProvabilityPreModel W P) [DecidableRel M.rel]
    (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel)
    {ax : W → List (UnimodalFormula P)}
    (hax : ∀ w φ, (M.theory w).Proves φ ↔ φ ∈ ax w) (w : W) (φ : UnimodalFormula P) :
    decideGeneratedProves M.rel hTree hCwf ax w φ = true ↔
      ((generatedModel M hTree hCwf).theory w).Proves φ := by
  refine WellFounded.induction (cwf_trueDep hTree hCwf)
    (C := fun w ↦ ∀ φ, decideGeneratedProves M.rel hTree hCwf ax w φ = true ↔
      ((generatedModel M hTree hCwf).theory w).Proves φ) w ?_ φ
  intro w ih φ
  have hfix : decideGeneratedProves M.rel hTree hCwf ax w φ =
      decideGeneratedProvesStep M.rel hCwf ax w
        (fun z _ ψ ↦ decideGeneratedProves M.rel hTree hCwf ax z ψ) φ :=
    congrFun (WellFounded.fix_eq (r := fun u v ↦ TrueDep M.rel v u)
      (cwf_trueDep hTree hCwf) (decideGeneratedProvesStep M.rel hCwf ax) w) φ
  rw [hfix]; unfold decideGeneratedProvesStep
  by_cases hw : M.Accessible w
  · have hacc : ∃ u : W, M.rel u w := hw
    simp only [hacc, ↓reduceDIte, decide_eq_true_eq]
    rw [generatedModel_proves_iff_satisfiesPlus_preInterpolant_boxdot hTree hCwf hw (hax w) φ,
      satisfiesPlus_iff_immediatePred (M := generatedModel M hTree hCwf) hCwf]
    exact exists_congr fun p ↦ ⟨fun ⟨hpw, hall⟩ ↦ ⟨hpw, fun v hpv ↦
      (decidePmSat_eq_true_iff (M := generatedModel M hTree hCwf) (R := M.rel) rfl
        (fun z hvz ψ ↦ ih z (trueDep_of_immediatePred_relPlus_rel hpw hpv hvz) ψ)
        (isPurelyModal_preInterpolant _)).mp (hall v hpv)⟩,
      fun ⟨hpw, hall⟩ ↦ ⟨hpw, fun v hpv ↦
      (decidePmSat_eq_true_iff (M := generatedModel M hTree hCwf) (R := M.rel) rfl
        (fun z hvz ψ ↦ ih z (trueDep_of_immediatePred_relPlus_rel hpw hpv hvz) ψ)
        (isPurelyModal_preInterpolant _)).mpr (hall v hpv)⟩⟩
  · have hnot : ¬ ∃ u : W, M.rel u w := hw
    simp only [hnot, ↓reduceDIte, decide_eq_true_eq]
    rw [generatedModel_theory_of_not_accessible M hTree hCwf hw, hax w φ]

/-- Computable `Decidable` instance for theoremhood in `generatedModel` of a bi-finite pre-model. -/
@[expose] def decidableGeneratedProves [Fintype W] [DecidableEq P]
    (M : ProvabilityPreModel W P) [DecidableRel M.rel]
    (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel)
    (ax : W → List (UnimodalFormula P))
    (hax : ∀ w φ, (M.theory w).Proves φ ↔ φ ∈ ax w) (w : W) (φ : UnimodalFormula P) :
    Decidable (((generatedModel M hTree hCwf).theory w).Proves φ) :=
  decidable_of_iff (decideGeneratedProves M.rel hTree hCwf ax w φ = true)
    (decideGeneratedProves_eq_true_iff M hTree hCwf hax w φ)

/-- Computable satisfaction decision procedure for `generatedModel` of a bi-finite pre-model. -/
@[expose] def decideGeneratedSatisfies [Fintype W] [DecidableEq P] (M : ProvabilityPreModel W P)
    [DecidableRel M.rel] [∀ p, DecidablePred (· ∈ M.val p)]
    (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel)
    (ax : W → List (UnimodalFormula P)) (w : W) : UnimodalFormula P → Bool
  | .var p => decide (w ∈ M.val p)
  | .bot => false
  | .imp φ ψ => !decideGeneratedSatisfies M hTree hCwf ax w φ ||
      decideGeneratedSatisfies M hTree hCwf ax w ψ
  | .box φ => decide (∀ u : W, M.rel w u → decideGeneratedProves M.rel hTree hCwf ax u φ = true)

/-- Correctness of `decideGeneratedSatisfies`. -/
theorem decideGeneratedSatisfies_eq_true_iff [Fintype W] [DecidableEq P]
    (M : ProvabilityPreModel W P) [DecidableRel M.rel] [∀ p, DecidablePred (· ∈ M.val p)]
    (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel)
    {ax : W → List (UnimodalFormula P)}
    (hax : ∀ w φ, (M.theory w).Proves φ ↔ φ ∈ ax w) (w : W) (φ : UnimodalFormula P) :
    decideGeneratedSatisfies M hTree hCwf ax w φ = true ↔
      (generatedModel M hTree hCwf).Satisfies w φ := by
  induction φ with
  | var _ | bot => simp [decideGeneratedSatisfies]
  | imp α β ih₁ ih₂ =>
    simp only [decideGeneratedSatisfies, Bool.or_eq_true, Bool.not_eq_true',
      ProvabilityPreModel.satisfies_imp, ← ih₁, ← ih₂]
    cases decideGeneratedSatisfies M hTree hCwf ax w α <;>
      cases decideGeneratedSatisfies M hTree hCwf ax w β <;> simp
  | box α =>
    simp only [decideGeneratedSatisfies, decide_eq_true_eq, ProvabilityPreModel.satisfies_box,
      generatedModel_rel]
    exact forall₂_congr fun u _ ↦ decideGeneratedProves_eq_true_iff M hTree hCwf hax u α

/-- Computable `Decidable` instance for satisfaction in `generatedModel` (bi-finite pre-model). -/
@[expose] def decidableGeneratedSatisfies [Fintype W] [DecidableEq P]
    (M : ProvabilityPreModel W P) [DecidableRel M.rel] [∀ p, DecidablePred (· ∈ M.val p)]
    (hTree : IsTreeRel M.rel) (hCwf : IsConverseWellFounded M.rel)
    (ax : W → List (UnimodalFormula P))
    (hax : ∀ w φ, (M.theory w).Proves φ ↔ φ ∈ ax w) (w : W) (φ : UnimodalFormula P) :
    Decidable ((generatedModel M hTree hCwf).Satisfies w φ) :=
  decidable_of_iff (decideGeneratedSatisfies M hTree hCwf ax w φ = true)
    (decideGeneratedSatisfies_eq_true_iff M hTree hCwf hax w φ)

/-- Counterexample showing raw `(M.theory w).axioms` instead of `{φ | (M.theory w).Proves φ}` in
Theorem `bases-gl` (`K-seman.tex:1155`) fails `M ⊆ M̄` for a non-`mp`/`nec` rule. -/
theorem bases_gl_axioms_vs_proves_counterexample :
    let M : ProvabilityPreModel (Fin 2) (Fin 2) :=
      { nonempty := ⟨0⟩, relSet := {p | p.1 < p.2}
        theory := fun w ↦ if w = 1 then { axioms := {var 0}, rules := {⟨{var 0}, var 1⟩} }
          else { axioms := ∅, rules := ∅ }
        val := fun _ ↦ ∅ }
    let Γlit : Set (UnimodalFormula (Fin 2)) :=
      (M.theory 1).axioms ∪
      {φ | IsPurelyModal φ ∧ propEval (fun _ ↦ false) (fun _ ↦ true) φ = true} ∪
      {φ | IsTautology φ}
    let Tlit : PropTheory (UnimodalFormula (Fin 2)) :=
      { axioms := Γlit ∪ (box '' Γlit), rules := mpOnlyRules (Fin 2) }
    IsTreeRel M.rel ∧ IsConverseWellFounded M.rel ∧
      (M.theory 1).Proves (var 1) ∧ ¬ Tlit.Proves (var 1) := by
  intro M Γlit Tlit
  refine ⟨fun w u _ _ _ ↦ (lt_trichotomy w u).elim (fun h ↦ Or.inr (Or.inl (relPlus_single h)))
      fun h ↦ h.elim Or.inl (fun h ↦ Or.inr (Or.inr (relPlus_single h))),
    IsConverseWellFounded.of_finite_trans_irrefl (R := M.rel)
      (fun a b c (hab : M.rel a b) (hbc : M.rel b c) ↦
        lt_trans (show a < b from hab) (show b < c from hbc))
      (fun x (hx : M.rel x x) ↦ lt_irrefl x (show x < x from hx)),
    PropTheory.Proves.rule (r := ⟨{var 0}, var 1⟩) (by simp [M]) fun ψ hψ ↦ by
      rw [Finset.mem_singleton] at hψ; subst hψ; exact PropTheory.Proves.ax (by simp [M]),
    fun hprov ↦ ?_⟩
  have hev := (derivesCL_of_proves_mpOnly rfl hprov).propEval_eq_true
    (fun i : Fin 2 ↦ i == 0) (fun _ ↦ true) fun ψ hψ ↦ by
      rcases hψ with ((hax | ⟨hpm, htr⟩) | ht) | ⟨_, _, rfl⟩
      · obtain rfl : ψ = var 0 := by simpa [M] using hax
        rfl
      · rwa [propEval_eq_of_isPurelyModal hpm _ (fun _ ↦ false)]
      · exact isTautology_iff_forall_propEval.mp ht _ _
      · rfl
  simp at hev

/-- Bi-finite converse well-founded tree pre-model on `(Fin 3, <)` with empty theories and
`V(()) = {2}`, witnessing the obstruction to global minimum existence in Theorem `bases-gl`. -/
@[expose] def emptyFin3PreModel : ProvabilityPreModel (Fin 3) Unit where
  nonempty := ⟨0⟩; relSet := {p | p.1 < p.2}
  theory _ := { axioms := ∅, rules := ∅ }; val _ := {2}

private lemma not_proves_var_emptyFin3_top :
    have hTree := fin3ProvabilityModel_isTreeRel emptyFin3PreModel.val
    have hCwf := fin3ProvabilityModel_isConverseWellFounded emptyFin3PreModel.val
    ¬ ((generatedModel emptyFin3PreModel hTree hCwf).theory 2).Proves (var ()) := by
  intro hTree hCwf hprov
  have hth := generatedModel_theory_of_accessible emptyFin3PreModel hTree hCwf
    ⟨1, show (1 : Fin 3) < 2 by decide⟩
  have hev := (derivesCL_of_proves_mpOnly (by rw [hth]) hprov).propEval_eq_true
    (fun _ ↦ false) (fun _ ↦ true) fun ψ hψ ↦ by
      rw [hth] at hψ; rcases hψ with ((hM | ⟨hpm, hplus⟩) | ht) | ⟨_, _, rfl⟩
      · exact False.elim ((PropTheory.proves_iff_of_rules_empty rfl).mp hM)
      · have heq : ∀ θ : UnimodalFormula Unit, IsPurelyModal θ →
            ((generatedModel emptyFin3PreModel hTree hCwf).Satisfies 2 θ ↔
              propEval (fun _ ↦ false) (fun _ ↦ true) θ = true) := fun θ hθ ↦ by
          induction θ with
          | var _ => exact False.elim hθ | bot => simp
          | imp α β ih₁ ih₂ =>
            simp only [ProvabilityPreModel.satisfies_imp, propEval_imp, Bool.or_eq_true,
              Bool.not_eq_true', ih₁ hθ.1, ih₂ hθ.2]
            cases propEval (fun _ ↦ false) (fun _ ↦ true) α <;>
              cases propEval (fun _ ↦ false) (fun _ ↦ true) β <;> simp
          | box _ => simp only [ProvabilityPreModel.satisfies_box, propEval_box, iff_true]
                     intro u hu; change (2 : Fin 3) < u at hu; omega
        exact (heq ψ hpm).mp hplus.satisfies
      · exact isTautology_iff_forall_propEval.mp ht _ _
      · rfl
  simp at hev

private lemma not_ofTransKripkeModel_emptyFin3_proves :
    ¬ ((ofTransKripkeModel (· < ·) emptyFin3PreModel.val).theory 1).Proves
      ((box (var ())).imp (box bot)) := fun h ↦
  ((satisfies_boxdot _ _ _ _).mp ((ofTransKripkeModel_proves_iff (· < ·) (fun _ _ _ ↦ lt_trans)
    emptyFin3PreModel.val 1 _).mp h)).1 (fun u hu ↦ by
      obtain rfl : u = 2 := by omega
      simp [emptyFin3PreModel]) 2 (by decide)

private lemma proves_imp_box_bot_of_not_proves_top {Mstar : ProvabilityPreModel (Fin 3) Unit}
    (hPM : Mstar.IsProvabilityModel) (hrelEq : Mstar.rel = (· < ·))
    (hnot2 : ¬ (Mstar.theory 2).Proves (var ())) :
    (Mstar.theory 1).Proves ((box (var ())).imp (box bot)) := by
  refine hPM.2 1 _ (by simp) ⟨0, hrelEq ▸ show (0 : Fin 3) < 1 by decide, fun v hv ↦ ?_⟩
  have hlt : (0 : Fin 3) < v :=
    (relPlus_iff_of_trans (R := (· < ·)) (fun _ _ _ ↦ lt_trans)).mp (hrelEq ▸ hv)
  rcases (show v = 1 ∨ v = 2 by omega) with rfl | rfl
  · exact fun hbox ↦ False.elim (hnot2 (hbox 2 (hrelEq ▸ show (1 : Fin 3) < 2 by decide)))
  · intro _ u hu; rw [hrelEq] at hu; omega

/-- Counterexample to the global-minimum claim in Theorem `bases-gl` (`K-seman.tex:1130-1132`):
`M' = ofTransKripkeModel (<) V` extends `emptyFin3PreModel`, yet `¬ M̄.IsSubmodel M'`. -/
theorem bases_gl_minimum_counterexample :
    have hTree : IsTreeRel emptyFin3PreModel.rel :=
      fin3ProvabilityModel_isTreeRel emptyFin3PreModel.val
    have hCwf : IsConverseWellFounded emptyFin3PreModel.rel :=
      fin3ProvabilityModel_isConverseWellFounded emptyFin3PreModel.val
    let M' : ProvabilityPreModel (Fin 3) Unit := ofTransKripkeModel (· < ·) emptyFin3PreModel.val
    emptyFin3PreModel.IsBiFinite ∧ M'.IsProvabilityModel ∧ M'.HasNec ∧
      emptyFin3PreModel.IsSubmodel M' ∧
      ¬ (generatedModel emptyFin3PreModel hTree hCwf).IsSubmodel M' := by
  intro hTree hCwf M'
  exact ⟨⟨inferInstance, fun _ ↦ ⟨Set.finite_empty, rfl⟩⟩,
    ofTransKripkeModel_isProvabilityModel (· < ·) (fun _ _ _ ↦ lt_trans) _,
    ofTransKripkeModel_hasNec (· < ·) _,
    ⟨rfl, rfl, fun _ _ h ↦ False.elim ((PropTheory.proves_iff_of_rules_empty rfl).mp h)⟩,
    fun hsub ↦ not_ofTransKripkeModel_emptyFin3_proves (hsub.2.2 1 _
      (proves_imp_box_bot_of_not_proves_top
        (generatedModel_isProvabilityModel emptyFin3PreModel hTree hCwf) rfl
        not_proves_var_emptyFin3_top))⟩

/-- Stronger obstruction to Theorem `bases-gl` (`K-seman.tex:1130-1132`): for `emptyFin3PreModel`,
no minimum provability model with necessitation extending it exists at all. -/
theorem bases_gl_no_minimum_counterexample :
    ¬ ∃ Mstar : ProvabilityPreModel (Fin 3) Unit,
        Mstar.IsProvabilityModel ∧ Mstar.HasNec ∧ emptyFin3PreModel.IsSubmodel Mstar ∧
        ∀ M' : ProvabilityPreModel (Fin 3) Unit,
          M'.IsProvabilityModel → M'.HasNec → emptyFin3PreModel.IsSubmodel M' →
          ∀ w, emptyFin3PreModel.Accessible w → (Mstar.theory w).TheorySub (M'.theory w) := by
  rintro ⟨Mstar, hPM, _, hMsub, hMin⟩
  have hTree := fin3ProvabilityModel_isTreeRel emptyFin3PreModel.val
  have hCwf := fin3ProvabilityModel_isConverseWellFounded emptyFin3PreModel.val
  have hnot2 : ¬ (Mstar.theory 2).Proves (var ()) := fun h ↦ not_proves_var_emptyFin3_top
    (hMin _ (generatedModel_isProvabilityModel emptyFin3PreModel hTree hCwf)
      (generatedModel_hasNec emptyFin3PreModel hTree hCwf)
      (generatedModel_isSubmodel emptyFin3PreModel hTree hCwf)
      2 ⟨1, show (1 : Fin 3) < 2 by decide⟩ (var ()) h)
  exact not_ofTransKripkeModel_emptyFin3_proves (hMin _
    (ofTransKripkeModel_isProvabilityModel (· < ·) (fun _ _ _ ↦ lt_trans) _)
    (ofTransKripkeModel_hasNec (· < ·) _)
    ⟨rfl, rfl, fun _ _ h ↦ False.elim ((PropTheory.proves_iff_of_rules_empty rfl).mp h)⟩
    1 ⟨0, show (0 : Fin 3) < 1 by decide⟩ _
    (proves_imp_box_bot_of_not_proves_top hPM hMsub.1.symm hnot2))

end DecidabilityAndCounterexamples

/-! ### Finitary provability models and completeness of $\mathbf{GL}$ -/

section FinitaryCompleteness

variable {W P : Type*}

/-- Definition `finitary` (`K-seman.tex:1234-1242`): generated by a bi-finite cwf tree pre-model. -/
@[expose] def IsFinitary (M : ProvabilityPreModel W P) : Prop :=
  ∃ (M₀ : ProvabilityPreModel W P) (hTree : IsTreeRel M₀.rel) (hCwf : IsConverseWellFounded M₀.rel),
    M₀.IsBiFinite ∧ (generatedModel M₀ hTree hCwf).IsLIsomorphic M

lemma isFinitary_def (M : ProvabilityPreModel W P) :
    IsFinitary M = (∃ (M₀ : ProvabilityPreModel W P) (hTree : IsTreeRel M₀.rel)
      (hCwf : IsConverseWellFounded M₀.rel),
      M₀.IsBiFinite ∧ (generatedModel M₀ hTree hCwf).IsLIsomorphic M) := rfl
lemma isFinitary_iff {M : ProvabilityPreModel W P} :
    IsFinitary M ↔ ∃ (M₀ : ProvabilityPreModel W P) (hTree : IsTreeRel M₀.rel)
      (hCwf : IsConverseWellFounded M₀.rel),
      M₀.IsBiFinite ∧ (generatedModel M₀ hTree hCwf).IsLIsomorphic M := Iff.rfl

private lemma isPurelyModal_boxIter_bot :
    ∀ n : ℕ, IsPurelyModal (boxIter n (bot : UnimodalFormula P))
  | 0 | _ + 1 => trivial

/-- Every finite converse well-founded provability model satisfies `□^(Fintype.card W) ⊥`. -/
theorem valid_boxIter_card_bot [Fintype W] {M : ProvabilityPreModel W P}
    (hM : M.IsProvabilityModel) (hCwf : IsConverseWellFounded M.rel) :
    M.Valid (boxIter (Fintype.card W) bot) := by
  have hstep : ∀ (k : ℕ) (w : W),
      (∀ l : List W, l.IsChain (relPlus M.rel) → l.head? = some w → l.length ≤ k) →
      M.Satisfies w (boxIter k bot) := fun k ↦ by
    induction k with
    | zero => exact fun w hlen ↦ False.elim (Nat.not_succ_le_zero 0
        (hlen [w] (List.isChain_singleton w) rfl))
    | succ k ih =>
      refine fun w hlen u hwu ↦ hM.2 u _ (isPurelyModal_boxIter_bot k) ⟨w, hwu, fun v hwv ↦ ih v ?_⟩
      intro l hch hhd
      have hch' : (w :: l).IsChain (relPlus M.rel) := by
        cases l with | nil => exact List.isChain_singleton w
                     | cons _ _ => simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
                                   exact List.isChain_cons_cons.mpr ⟨hwv, hch⟩
      simpa using hlen (w :: l) hch' rfl
  exact fun w ↦ hstep (Fintype.card W) w fun _ hch _ ↦
    (KripkeFrame.isChain_nodup (R := relPlus M.rel) (fun _ _ _ ↦ relPlus_trans)
      hCwf.relPlus_irrefl hch).length_le_card

private lemma exists_ulift_tree_countermodel {P : Type u} {φ : UnimodalFormula P}
    (hnot : ¬ DerivesGL ∅ φ) :
    ∃ (W : Type v) (_ : Fintype W) (_ : Nonempty W) (R : W → W → Prop) (V : P → Set W) (w₀ : W),
      (∀ x y z, R x y → R y z → R x z) ∧ (∀ x, ¬ R x x) ∧ IsTreeRel R ∧
      IsConverseWellFounded R ∧ ¬ satisfies R V w₀ φ := by
  obtain ⟨m, R, V, w₀, hTrans, hIrrefl, hTreeK, _, hnsat⟩ :=
    exists_fin_trans_irrefl_tree_countermodel_of_not_derivesGL hnot
  let e : Fin (m + 1) ≃ ULift.{v} (Fin (m + 1)) := Equiv.ulift.symm
  let R' : ULift.{v} (Fin (m + 1)) → ULift.{v} (Fin (m + 1)) → Prop :=
    fun x y ↦ R (e.symm x) (e.symm y)
  have hTr' : ∀ x y z, R' x y → R' y z → R' x z := fun _ _ _ ↦ hTrans _ _ _
  have hIrr' : ∀ x, ¬ R' x x := fun x ↦ hIrrefl (e.symm x)
  exact ⟨ULift.{v} (Fin (m + 1)), inferInstance, ⟨e w₀⟩, R', fun p ↦ e.symm ⁻¹' V p, e w₀, hTr',
    hIrr', fun u v z huz hvz ↦ (hTreeK _ _ _ huz hvz).elim (fun h ↦ Or.inl (e.symm.injective h))
      fun h ↦ h.elim (fun huv ↦ Or.inr (Or.inl (relPlus_single huv)))
        (fun hvu ↦ Or.inr (Or.inr (relPlus_single hvu))),
    IsConverseWellFounded.of_finite_trans_irrefl hTr' hIrr',
    fun hs ↦ hnsat ((satisfies_equiv_iff e R V w₀ φ).mp hs)⟩

/-- Theorem `completeness-gl-finitary` for `[Finite P]` (`K-seman.tex:1250-1332`, `GL_n` proof). -/
theorem completeness_GL_finitary_of_finite [Finite P] {φ : UnimodalFormula P}
    (h : ∀ (W : Type v) (M : ProvabilityPreModel W P),
      M.IsProvabilityModel → M.HasNec → IsFinitary M → M.Valid φ) :
    DerivesGL ∅ φ := by
  classical
  by_contra hnot
  obtain ⟨W, _, _, R', V', w₀, hTrans', hIrrefl', hTree', hCwf', hnsat⟩ :=
    exists_ulift_tree_countermodel.{_, v} hnot
  let n := Fintype.card W; obtain ⟨X, hX⟩ := gl_local_tabularity (P := P) n
  let M₀ : ProvabilityPreModel W P :=
    { nonempty := ⟨w₀⟩, relSet := {p | R' p.1 p.2}
      theory := fun w ↦ { axioms := {B | B ∈ X ∧ satisfies R' V' w B.boxdot}, rules := ∅ }
      val := V' }
  let Mbar := generatedModel M₀ hTree' hCwf'; let M' := ofTransKripkeModel R' V'
  have hPMbar := generatedModel_isProvabilityModel M₀ hTree' hCwf'
  have hNecBar := generatedModel_hasNec M₀ hTree' hCwf'
  have hM₀sub : M₀.IsSubmodel M' := ⟨rfl, rfl, fun w B hB ↦
    (ofTransKripkeModel_proves_iff R' hTrans' V' w B).mpr
      ((PropTheory.proves_iff_of_rules_empty rfl).mp hB).2⟩
  have hGLn_imp : ∀ {B : UnimodalFormula P},
      DerivesGL {boxIter n bot} B → DerivesGL ∅ ((boxIter n bot).imp B) :=
    fun hGLn ↦ derivesGL_imp_iff.mpr (by simpa using hGLn)
  have hGLn_bar : ∀ w, M₀.Accessible w → ∀ B,
      DerivesGL {boxIter n bot} B → (Mbar.theory w).Proves B := fun w ⟨u, huw⟩ B hGLn ↦
    soundness_GL hPMbar (Or.inl hNecBar) (Or.inr hCwf')
      (DerivesGL.of_derivesK4 (.ofK (.axK 0 (boxIter n bot) B))) u
      (soundness_GL hPMbar (Or.inl hNecBar) (Or.inr hCwf') (DerivesGL.nec (hGLn_imp hGLn)) u)
      (fun z huz ↦ hPMbar.2 z _ (isPurelyModal_boxIter_bot n)
        ((valid_boxIter_card_bot hPMbar hCwf').satisfiesPlus ⟨u, huz⟩)) w huw
  have hGLn_K : ∀ B, DerivesGL {boxIter n bot} B → ∀ v : W, satisfies R' V' v B := fun B hGLn v ↦
    sound_GL_finite_trans_irrefl R' hTrans' hIrrefl' V' v (hGLn_imp hGLn)
      (fun _ (hm : _ ∈ (∅ : Set _)) ↦ hm.elim) (satisfies_boxIter_card_bot R' hTrans' hIrrefl' V' v)
  have hM'_sub_bar : ∀ w, M₀.Accessible w → (M'.theory w).TheorySub (Mbar.theory w) := by
    intro w hw B hB
    have hbd := (ofTransKripkeModel_proves_iff R' hTrans' V' w B).mp hB
    obtain ⟨B', hB'X, hiff⟩ := hX B
    have hbd' : satisfies R' V' w B'.boxdot := by
      have h1 := hGLn_K (B.iff B') hiff; rw [satisfies_boxdot] at hbd ⊢
      have hmp : ∀ v, satisfies R' V' v B → satisfies R' V' v B' := fun v hv ↦ by
        have h' := h1 v; rw [UnimodalFormula.iff_def, satisfies_and] at h'; exact h'.1 hv
      exact ⟨hmp w hbd.1, fun u hwu ↦ hmp u (hbd.2 u hwu)⟩
    have hprovB' := (generatedModel_isSubmodel M₀ hTree' hCwf').2.2 w B'
      (PropTheory.Proves.ax ⟨hB'X, hbd'⟩)
    exact (hPMbar.1 w hw).proves_of_derivesCL (Γ := {B', B.iff B'})
      (derivesCL_iff_propEval.mpr fun v b hΓ ↦ by
        have h1 := hΓ B' (by simp); have h2 := hΓ (B.iff B') (by simp)
        rw [UnimodalFormula.iff_def] at h2; simp only [propEval_and, propEval_imp, h1] at h2
        cases hBval : propEval v b B <;> simp_all)
      (fun _ hm ↦ hm.elim (fun heq ↦ heq ▸ hprovB') (fun heq ↦ heq ▸ hGLn_bar w hw _ hiff))
  have hbar_sub_M' : ∀ w, M₀.Accessible w → (Mbar.theory w).TheorySub (M'.theory w) := fun w ↦
    WellFounded.induction (cwf_trueDep hTree' hCwf')
      (C := fun w ↦ M₀.Accessible w → (Mbar.theory w).TheorySub (M'.theory w)) w
      fun w ih _ ↦ generatedModel_local_minimal M₀ hTree' hCwf'
        (ofTransKripkeModel_isProvabilityModel R' hTrans' V')
        (ofTransKripkeModel_hasNec R' V') hM₀sub
        fun z hdep ↦ ⟨ih z hdep (accessible_of_trueDep hdep),
          hM'_sub_bar z (accessible_of_trueDep hdep)⟩
  have hsatEq : ∀ w ψ, Mbar.Satisfies w ψ ↔ M'.Satisfies w ψ := fun w ψ ↦ by
    induction ψ generalizing w with
    | var _ | bot => rfl | imp _ _ ih₁ ih₂ => simp [ih₁ w, ih₂ w]
    | box χ => exact forall₂_congr fun u hwu ↦
        ⟨fun hp ↦ hbar_sub_M' u ⟨w, hwu⟩ χ hp, fun hp ↦ hM'_sub_bar u ⟨w, hwu⟩ χ hp⟩
  exact hnsat ((ofTransKripkeModel_satisfies_iff R' hTrans' V' w₀ φ).mpr
    ((hsatEq w₀ φ).mp (h W Mbar hPMbar hNecBar ⟨M₀, hTree', hCwf',
      ⟨inferInstance, fun _ ↦ ⟨X.finite_toSet.subset fun _ h ↦ h.1, rfl⟩⟩,
      ProvabilityPreModel.IsLIsomorphic.refl Mbar⟩ w₀)))

private def subformulaList : UnimodalFormula P → List (UnimodalFormula P)
  | .var p => [.var p] | .bot => [.bot]
  | .imp φ ψ => .imp φ ψ :: (subformulaList φ ++ subformulaList ψ)
  | .box φ => .box φ :: subformulaList φ

private lemma self_mem_subformulaList (φ : UnimodalFormula P) : φ ∈ subformulaList φ := by
  cases φ <;> simp [subformulaList]

private lemma subformulaList_trans {φ ψ χ : UnimodalFormula P}
    (h1 : ψ ∈ subformulaList φ) (h2 : χ ∈ subformulaList ψ) : χ ∈ subformulaList φ := by
  induction φ with
  | var _ | bot => simp only [subformulaList, List.mem_singleton] at h1; subst h1; exact h2
  | imp _ _ ih₁ ih₂ =>
    simp only [subformulaList, List.mem_cons, List.mem_append] at h1
    rcases h1 with rfl | hα | hβ
    · exact h2
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (ih₁ hα))
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (ih₂ hβ))
  | box _ ih =>
    simp only [subformulaList, List.mem_cons] at h1
    exact h1.elim (fun heq ↦ heq ▸ h2) fun hα ↦ List.mem_cons_of_mem _ (ih hα)

private lemma topBoxes_conjList_subset [DecidableEq P] :
    ∀ (l : List (UnimodalFormula P)) (S : Finset (UnimodalFormula P)),
      (∀ ψ ∈ l, topBoxes ψ ⊆ S) → topBoxes (conjList l) ⊆ S
  | [], _, _ => by simp
  | a :: t, S, h => by
    rw [conjList_cons, topBoxes_and]
    exact Finset.union_subset (h a (by simp))
      (topBoxes_conjList_subset t S fun ψ hψ ↦ h ψ (by simp [hψ]))

private lemma topBoxes_sub_of_mem_subformulaList [DecidableEq P] {φ ψ : UnimodalFormula P}
    (hψ : ψ ∈ subformulaList φ) : ∀ θ ∈ topBoxes ψ, box θ ∈ subformulaList φ := by
  induction ψ with
  | var _ | bot => simp
  | imp _ _ ih₁ ih₂ =>
    intro θ hθ; exact (Finset.mem_union.mp hθ).elim
      (ih₁ (subformulaList_trans hψ (by simp [subformulaList, self_mem_subformulaList])) θ)
      (ih₂ (subformulaList_trans hψ (by simp [subformulaList, self_mem_subformulaList])) θ)
  | box _ => intro θ hθ; simp only [topBoxes_box, Finset.mem_singleton] at hθ; subst hθ; exact hψ

/-- Theorem `completeness-gl-finitary` (`K-seman.tex:1250-1332`), generalizing the compiled
finite-language proof to arbitrary atom types `P`. -/
theorem completeness_GL_finitary {φ : UnimodalFormula P}
    (h : ∀ (W : Type v) (M : ProvabilityPreModel W P),
      M.IsProvabilityModel → M.HasNec → IsFinitary M → M.Valid φ) :
    DerivesGL ∅ φ := by
  classical
  by_contra hnot
  obtain ⟨W, _, _, R', V', w₀, hTrans', hIrrefl', hTree', hCwf', hnsat⟩ :=
    exists_ulift_tree_countermodel.{_, v} hnot
  let G := subformulaList φ; let boxS := G.toFinset.biUnion topBoxes
  have hboxS_mem : ∀ θ ∈ boxS, box θ ∈ G := fun θ hθ ↦ by
    rcases Finset.mem_biUnion.mp hθ with ⟨ψ, hψ, hθψ⟩
    exact topBoxes_sub_of_mem_subformulaList (List.mem_toFinset.mp hψ) θ hθψ
  have htop_mem_boxS : ∀ ψ ∈ G, topBoxes ψ ⊆ boxS :=
    fun ψ hψ ↦ Finset.subset_biUnion_of_mem topBoxes (List.mem_toFinset.mpr hψ)
  let M₀ : ProvabilityPreModel W P :=
    { nonempty := ⟨w₀⟩, relSet := {p | R' p.1 p.2}
      theory := fun w ↦ { axioms := {B | B ∈ G ∧ satisfies R' V' w B.boxdot}, rules := ∅ }
      val := V' }
  let Mbar := generatedModel M₀ hTree' hCwf'
  have hSubBar := generatedModel_isSubmodel M₀ hTree' hCwf'
  have hMain : ∀ w : W, ∀ ψ ∈ G, Mbar.Satisfies w ψ ↔ satisfies R' V' w ψ := fun w ↦
    WellFounded.induction hCwf' (C := fun w ↦ ∀ ψ ∈ G, Mbar.Satisfies w ψ ↔ satisfies R' V' w ψ) w
      fun w ihW ψ hψG ↦ by
        induction ψ with
        | var _ | bot => rfl
        | imp _ _ ih₁ ih₂ =>
          exact imp_congr
            (ih₁ (subformulaList_trans hψG (by simp [subformulaList, self_mem_subformulaList])))
            (ih₂ (subformulaList_trans hψG (by simp [subformulaList, self_mem_subformulaList])))
        | box C =>
          have hCG : C ∈ G :=
            subformulaList_trans hψG (by simp [subformulaList, self_mem_subformulaList])
          simp only [ProvabilityPreModel.satisfies_box, satisfies_box]
          refine ⟨fun hbox u hwu ↦ ?_, fun hbox u hwu ↦ hSubBar.2.2 u C (PropTheory.Proves.ax
            ⟨hCG, (satisfies_boxdot R' V' u C).mpr
              ⟨hbox u hwu, fun z huz ↦ hbox z (hTrans' w u z hwu huz)⟩⟩)⟩
          let axU := G.filter (fun B ↦ decide (satisfies R' V' u B.boxdot))
          have hax_eq : ∀ χ, (M₀.theory u).Proves χ ↔ χ ∈ axU := fun χ ↦ by
            rw [PropTheory.proves_iff_of_rules_empty rfl]; simp [M₀, axU]
          have hplusE := (generatedModel_proves_iff_satisfiesPlus_preInterpolant_conjBox
            (M := M₀) hTree' hCwf' ⟨w, hwu⟩ hax_eq C).mp (hbox u hwu)
          let E := preInterpolant (((conjList axU).and (conjList (axU.map box))).imp C)
          have htopE : topBoxes E ⊆ boxS ∪ axU.toFinset :=
            (topBoxes_preInterpolant_subset _).trans (by
              simp only [topBoxes_imp, topBoxes_and]
              exact Finset.union_subset (Finset.union_subset
                ((topBoxes_conjList_subset axU boxS fun B hB ↦
                  htop_mem_boxS B (List.mem_of_mem_filter hB)).trans Finset.subset_union_left)
                ((topBoxes_conjList_subset (axU.map box) axU.toFinset fun ψ hψ ↦ by
                  rcases List.mem_map.mp hψ with ⟨B, hB, rfl⟩; simp [hB]).trans
                    Finset.subset_union_right))
                ((htop_mem_boxS C hCG).trans Finset.subset_union_left))
          have hboxAgree : ∀ θ ∈ topBoxes E,
              Mbar.Satisfies u (box θ) ↔ satisfies R' V' u (box θ) := fun θ hθ ↦ by
            rcases Finset.mem_union.mp (htopE hθ) with h1 | h2
            · exact ihW u hwu (box θ) (hboxS_mem θ h1)
            · have hB := List.mem_filter.mp (List.mem_toFinset.mp h2)
              have hbdU := (satisfies_boxdot R' V' u θ).mp (of_decide_eq_true hB.2)
              exact ⟨fun _ ↦ hbdU.2, fun _ z huz ↦ hSubBar.2.2 z θ (PropTheory.Proves.ax
                ⟨hB.1, (satisfies_boxdot R' V' z θ).mpr
                  ⟨hbdU.2 z huz, fun y hzy ↦ hbdU.2 y (hTrans' u z y huz hzy)⟩⟩)⟩
          have hKE : satisfies R' V' u E := by
            have heq : ∀ χ : UnimodalFormula P, IsPurelyModal χ → topBoxes χ ⊆ topBoxes E →
                (Mbar.Satisfies u χ ↔ satisfies R' V' u χ) := fun χ hχpm hχtop ↦ by
              induction χ with
              | var _ => exact False.elim hχpm | bot => rfl
              | imp _ _ ih₁ ih₂ =>
                exact imp_congr
                  (ih₁ hχpm.1 (Finset.Subset.trans Finset.subset_union_left hχtop))
                  (ih₂ hχpm.2 (Finset.Subset.trans Finset.subset_union_right hχtop))
              | box θ => exact hboxAgree θ (hχtop (by simp))
            exact (heq E (isPurelyModal_preInterpolant _) Finset.Subset.rfl).mp hplusE.satisfies
          refine sound_GL_finite_trans_irrefl R' hTrans' hIrrefl' V' u
            (DerivesGL.of_derivesCL (derivesCL_preInterpolant_imp _))
            (fun _ (hm : _ ∈ (∅ : Set _)) ↦ hm.elim) hKE ((satisfies_and R' V' u _ _).mpr
            ⟨(satisfies_conjList R' V' u axU).mpr fun B hB ↦
              ((satisfies_boxdot R' V' u B).mp (of_decide_eq_true (List.mem_filter.mp hB).2)).1,
            (satisfies_conjList R' V' u (axU.map box)).mpr fun _ hψ ↦ by
              rcases List.mem_map.mp hψ with ⟨B, hB, rfl⟩
              exact ((satisfies_boxdot R' V' u B).mp
                (of_decide_eq_true (List.mem_filter.mp hB).2)).2⟩)
  exact hnsat ((hMain w₀ φ (self_mem_subformulaList φ)).mp
    (h W Mbar (generatedModel_isProvabilityModel M₀ hTree' hCwf')
      (generatedModel_hasNec M₀ hTree' hCwf')
      ⟨M₀, hTree', hCwf', ⟨inferInstance, fun _ ↦ ⟨G.toFinset.finite_toSet.subset fun _ h ↦
        List.mem_toFinset.mpr h.1, rfl⟩⟩, ProvabilityPreModel.IsLIsomorphic.refl Mbar⟩ w₀))

/-- Bi-finite converse well-founded tree pre-model on `(Fin 3, <)` over `Bool` atoms with empty
theories and distinct atom valuations (`val true = {2}`, `val false = ∅`). -/
@[expose] def fin3BoolPreModel : ProvabilityPreModel (Fin 3) Bool where
  nonempty := ⟨0⟩
  relSet := {p | p.1 < p.2}
  theory _ := { axioms := ∅, rules := ∅ }
  val b := {w | b = true ∧ w = 2}

private lemma not_proves_var_fin3Bool_top :
    have hTree := fin3ProvabilityModel_isTreeRel fin3BoolPreModel.val
    have hCwf := fin3ProvabilityModel_isConverseWellFounded fin3BoolPreModel.val
    ¬ ((generatedModel fin3BoolPreModel hTree hCwf).theory 2).Proves (var true) := by
  intro hTree hCwf hprov
  have hth := generatedModel_theory_of_accessible fin3BoolPreModel hTree hCwf
    ⟨1, show (1 : Fin 3) < 2 by decide⟩
  have hev := (derivesCL_of_proves_mpOnly (by rw [hth]) hprov).propEval_eq_true
    (fun _ ↦ false) (fun _ ↦ true) fun ψ hψ ↦ by
      rw [hth] at hψ; rcases hψ with ((hM | ⟨hpm, hplus⟩) | ht) | ⟨_, _, rfl⟩
      · exact False.elim ((PropTheory.proves_iff_of_rules_empty rfl).mp hM)
      · have heq : ∀ θ : UnimodalFormula Bool, IsPurelyModal θ →
            ((generatedModel fin3BoolPreModel hTree hCwf).Satisfies 2 θ ↔
              propEval (fun _ ↦ false) (fun _ ↦ true) θ = true) := fun θ hθ ↦ by
          induction θ with
          | var _ => exact False.elim hθ | bot => simp
          | imp α β ih₁ ih₂ =>
            simp only [ProvabilityPreModel.satisfies_imp, propEval_imp, Bool.or_eq_true,
              Bool.not_eq_true', ih₁ hθ.1, ih₂ hθ.2]
            cases propEval (fun _ ↦ false) (fun _ ↦ true) α <;>
              cases propEval (fun _ ↦ false) (fun _ ↦ true) β <;> simp
          | box _ => simp only [ProvabilityPreModel.satisfies_box, propEval_box, iff_true]
                     intro u hu; change (2 : Fin 3) < u at hu; omega
        exact (heq ψ hpm).mp hplus.satisfies
      · exact isTautology_iff_forall_propEval.mp ht _ _
      · rfl
  simp at hev

/-- Non-vacuity witness: `generatedModel fin3BoolPreModel` is finitary with necessitation,
computable satisfaction decider, and modal separation between `0` (`⊭ □⊥`) and `2` (`⊨ □⊥`). -/
theorem fin3Finitary_nonvacuity :
    let _ : DecidableRel fin3BoolPreModel.rel :=
      inferInstanceAs (DecidableRel ((· < ·) : Fin 3 → _))
    let _ : ∀ p, DecidablePred (· ∈ fin3BoolPreModel.val p) := fun b _ ↦
      inferInstanceAs (Decidable (b = true ∧ _ = (2 : Fin 3)))
    let hTree := fin3ProvabilityModel_isTreeRel fin3BoolPreModel.val
    let hCwf := fin3ProvabilityModel_isConverseWellFounded fin3BoolPreModel.val
    let Mbar := generatedModel fin3BoolPreModel hTree hCwf
    Mbar.IsProvabilityModel ∧ Mbar.HasNec ∧ IsFinitary Mbar ∧
      Mbar.Satisfies 2 (box bot) ∧ ¬ Mbar.Satisfies 0 (box bot) ∧
      decideGeneratedSatisfies fin3BoolPreModel hTree hCwf (fun _ ↦ []) 2 (box bot) = true ∧
      decideGeneratedSatisfies fin3BoolPreModel hTree hCwf (fun _ ↦ []) 0 (box bot) = false := by
  dsimp only
  let _ : DecidableRel fin3BoolPreModel.rel :=
    inferInstanceAs (DecidableRel ((· < ·) : Fin 3 → _))
  let _ : ∀ p, DecidablePred (· ∈ fin3BoolPreModel.val p) := fun b _ ↦
    inferInstanceAs (Decidable (b = true ∧ _ = (2 : Fin 3)))
  have hTree := fin3ProvabilityModel_isTreeRel fin3BoolPreModel.val
  have hCwf := fin3ProvabilityModel_isConverseWellFounded fin3BoolPreModel.val
  have hax : ∀ (w : Fin 3) (ψ : UnimodalFormula Bool),
      (fin3BoolPreModel.theory w).Proves ψ ↔ ψ ∈ ([] : List (UnimodalFormula Bool)) := fun _ _ ↦ by
    rw [PropTheory.proves_iff_of_rules_empty rfl]; simp [fin3BoolPreModel]
  have hPM := generatedModel_isProvabilityModel fin3BoolPreModel hTree hCwf
  have hsat2 : (generatedModel fin3BoolPreModel hTree hCwf).Satisfies 2 (box bot) := fun u hu ↦ by
    change (2 : Fin 3) < u at hu; omega
  have hnsat0 : ¬ (generatedModel fin3BoolPreModel hTree hCwf).Satisfies 0 (box bot) := fun h0 ↦
    not_proves_var_fin3Bool_top ((hPM.1 2 ⟨1, show (1 : Fin 3) < 2 by decide⟩).1 bot (var true)
      ((hPM.1 2 ⟨1, show (1 : Fin 3) < 2 by decide⟩).2 _
        (isTautology_iff_forall_propEval.mpr fun _ _ ↦ by simp))
      (h0 2 (show (0 : Fin 3) < 2 by decide)))
  exact ⟨hPM, generatedModel_hasNec fin3BoolPreModel hTree hCwf,
    ⟨fin3BoolPreModel, hTree, hCwf, ⟨inferInstance, fun _ ↦ ⟨Set.finite_empty, rfl⟩⟩,
      ProvabilityPreModel.IsLIsomorphic.refl _⟩, hsat2, hnsat0,
    (decideGeneratedSatisfies_eq_true_iff fin3BoolPreModel hTree hCwf hax 2 _).mpr hsat2,
    Bool.eq_false_iff.mpr fun ht ↦ hnsat0
      ((decideGeneratedSatisfies_eq_true_iff fin3BoolPreModel hTree hCwf hax 0 _).mp ht)⟩

end FinitaryCompleteness

end Papers.arxiv_2510_06696
