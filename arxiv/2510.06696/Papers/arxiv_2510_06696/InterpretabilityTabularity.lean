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

public import Papers.arxiv_2510_06696.Interpretability
public import Papers.arxiv_2510_06696.Construction

/-!
# Pre-Interpolation, Computable $\mathbf{ILM}_n$ Representatives, and Atom Elimination

Supporting syntactic infrastructure for §5.3 of *Provability Models* by Mojtaba Mojtahedi and
Borja Sierra Miranda (`arXiv:2510.06696`):

- **Purely modal uniform pre-interpolation for `L_▷`**: `preInterpolantILM`,
  `isPurelyModalILM_preInterpolantILM`, `derivesCL_preInterpolantILM_imp`, and
  `derivesCL_imp_preInterpolantILM`.
- **Computable finite-atom $\mathbf{ILM}_n$ representatives**: `ilmnRepsFinset`,
  `vars_subset_of_mem_ilmnRepsFinset`, and `exists_mem_ilmnRepsFinset_equiv`, computing a finite
  set of $\mathbf{ILM}_n$-representatives for all formulas with variables in a given `S : Finset P`.
- **Atom elimination outside a finite support `S`**: `existsOutS`, `forallOutS`, and `collapseM`,
  enabling extension of finitary decidability and completeness of $\mathbf{ILM}$ to arbitrary
  atom types `P`.

All results use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2510_06696

open ModalLogic ModalLogic.InterpretabilityFormula

/-! ### Purely modal uniform pre-interpolation for `L_▷` -/

section PreInterpolationILM

variable {P : Type*}

lemma propEval_eq_of_isPurelyModalILM {φ : InterpretabilityFormula P}
    (hpm : IsPurelyModalILM φ) (v₁ v₂ : P → Bool)
    (r : InterpretabilityFormula P → InterpretabilityFormula P → Bool) :
    propEval v₁ r φ = propEval v₂ r φ := by
  induction φ with
  | var _ => exact False.elim hpm
  | bot | rhd _ _ => rfl
  | imp _ _ ih₁ ih₂ => simp only [propEval_imp, ih₁ hpm.1, ih₂ hpm.2]

lemma propEval_conjList_ILM (v : P → Bool)
    (r : InterpretabilityFormula P → InterpretabilityFormula P → Bool)
    (l : List (InterpretabilityFormula P)) :
    propEval v r (conjList l) = l.all (propEval v r) := by
  induction l with
  | nil => simp [conjList_nil]
  | cons a t ih => simp [conjList_cons, propEval_and, ih]

lemma propEval_disjList_ILM (v : P → Bool)
    (r : InterpretabilityFormula P → InterpretabilityFormula P → Bool)
    (l : List (InterpretabilityFormula P)) :
    propEval v r (disjList l) = l.any (propEval v r) := by
  induction l with
  | nil => simp [disjList_nil]
  | cons a t ih => simp [disjList_cons, propEval_or, ih]

/-- List of propositional variables occurring outside any `▷` operator in `φ`. -/
@[expose] def unboxedVarListILM : InterpretabilityFormula P → List P
  | .var p => [p]
  | .bot | .rhd _ _ => []
  | .imp φ ψ => unboxedVarListILM φ ++ unboxedVarListILM ψ

@[simp, grind =] lemma unboxedVarListILM_var (p : P) :
    unboxedVarListILM (var p) = [p] := rfl
@[simp, grind =] lemma unboxedVarListILM_bot :
    unboxedVarListILM (bot : InterpretabilityFormula P) = [] := rfl
@[simp, grind =] lemma unboxedVarListILM_imp (φ ψ : InterpretabilityFormula P) :
    unboxedVarListILM (imp φ ψ) = unboxedVarListILM φ ++ unboxedVarListILM ψ := rfl
@[simp, grind =] lemma unboxedVarListILM_rhd (φ ψ : InterpretabilityFormula P) :
    unboxedVarListILM (rhd φ ψ) = [] := rfl

lemma unboxedVarListILM_top :
    unboxedVarListILM (top : InterpretabilityFormula P) = [] := by
  simp [top_def, neg_def]

lemma unboxedVarListILM_eq_nil_of_isPurelyModalILM {φ : InterpretabilityFormula P}
    (h : IsPurelyModalILM φ) : unboxedVarListILM φ = [] := by
  induction φ with
  | var _ => exact False.elim h
  | bot | rhd _ _ => rfl
  | imp _ _ ih₁ ih₂ => simp [ih₁ h.1, ih₂ h.2]

/-- Substitution of `θ` for all unboxed occurrences of `p` in `φ` (leaving `▷`-subformulas
unchanged). -/
@[expose] def substUnboxedVarILM [DecidableEq P] (p : P) (θ : InterpretabilityFormula P) :
    InterpretabilityFormula P → InterpretabilityFormula P
  | .var q => if q = p then θ else .var q
  | .bot => .bot
  | .imp φ ψ => .imp (substUnboxedVarILM p θ φ) (substUnboxedVarILM p θ ψ)
  | .rhd φ ψ => .rhd φ ψ

/-- Single-atom elimination step `φ[p := ⊤] ∧ φ[p := ⊥]`. -/
@[expose] def preInterpolantStepILM [DecidableEq P] (p : P) (φ : InterpretabilityFormula P) :
    InterpretabilityFormula P :=
  (substUnboxedVarILM p top φ).and (substUnboxedVarILM p bot φ)

/-- Computable purely modal uniform pre-interpolant `φ*` in `L_▷`. -/
@[expose] def preInterpolantILM [DecidableEq P] (φ : InterpretabilityFormula P) :
    InterpretabilityFormula P :=
  (unboxedVarListILM φ).foldr preInterpolantStepILM φ

lemma propEval_substUnboxedVarILM [DecidableEq P] (p : P)
    (θ φ : InterpretabilityFormula P) (v : P → Bool)
    (r : InterpretabilityFormula P → InterpretabilityFormula P → Bool) :
    propEval v r (substUnboxedVarILM p θ φ) =
      propEval (Function.update v p (propEval v r θ)) r φ := by
  induction φ with
  | var q => by_cases hq : q = p <;> simp [substUnboxedVarILM, hq]
  | bot | rhd _ _ => simp [substUnboxedVarILM]
  | imp _ _ ih₁ ih₂ => simp [substUnboxedVarILM, ih₁, ih₂]

lemma propEval_foldr_preInterpolantStepILM [DecidableEq P] (l : List P)
    (φ : InterpretabilityFormula P) (v : P → Bool)
    (r : InterpretabilityFormula P → InterpretabilityFormula P → Bool) :
    propEval v r (l.foldr preInterpolantStepILM φ) = true ↔
      ∀ v' : P → Bool, (∀ p, p ∉ l → v' p = v p) → propEval v' r φ = true := by
  induction l generalizing v with
  | nil =>
    exact ⟨fun h v' hv' ↦ (funext fun p ↦ hv' p (by simp)).symm ▸ h, fun h ↦ h v (by simp)⟩
  | cons a l ih =>
    simp only [List.foldr_cons, preInterpolantStepILM, propEval_and, Bool.and_eq_true,
      propEval_substUnboxedVarILM, propEval_top, propEval_bot, ih]
    have hrest : ∀ {b : Bool} {v' : P → Bool},
        (∀ p, p ∉ l → v' p = Function.update v a b p) →
        ∀ p, p ∉ a :: l → v' p = v p := fun hv' p hp ↦ by
      have hpa : p ≠ a := fun h ↦ hp (by simp [h])
      simpa [Function.update_of_ne hpa] using hv' p (fun hm ↦ hp (by simp [hm]))
    refine ⟨fun ⟨ht, hf⟩ v' hv' ↦ ?_,
      fun h ↦ ⟨fun _ hv' ↦ h _ (hrest hv'), fun _ hv' ↦ h _ (hrest hv')⟩⟩
    have hupd : ∀ p, p ∉ l → v' p = Function.update v a (v' a) p := fun p hp ↦ by
      by_cases hpa : p = a
      · simp [hpa]
      · rw [Function.update_of_ne hpa]; exact hv' p (by simp [hpa, hp])
    cases ha : v' a
    · exact hf v' (ha ▸ hupd)
    · exact ht v' (ha ▸ hupd)

lemma propEval_eq_of_eq_on_unboxedVarListILM (φ : InterpretabilityFormula P)
    {v₁ v₂ : P → Bool} (h : ∀ p ∈ unboxedVarListILM φ, v₁ p = v₂ p)
    (r : InterpretabilityFormula P → InterpretabilityFormula P → Bool) :
    propEval v₁ r φ = propEval v₂ r φ := by
  induction φ with
  | var p => exact h p (by simp)
  | bot | rhd _ _ => rfl
  | imp _ _ ih₁ ih₂ =>
    simp only [propEval_imp, ih₁ (fun p hp ↦ h p (by simp [hp])),
      ih₂ (fun p hp ↦ h p (by simp [hp]))]

lemma mem_unboxedVarListILM_iff_mem_unboxedVars [DecidableEq P] (φ : InterpretabilityFormula P)
    (p : P) : p ∈ unboxedVarListILM φ ↔ p ∈ unboxedVars φ := by
  induction φ with
  | var q => simp
  | bot | rhd _ _ => simp
  | imp α β ih₁ ih₂ => simp [ih₁, ih₂]

private lemma unboxedVarListILM_substUnboxedVarILM [DecidableEq P] (p : P)
    {θ : InterpretabilityFormula P} (hθ : unboxedVarListILM θ = [])
    (φ : InterpretabilityFormula P) :
    ∀ q ∈ unboxedVarListILM (substUnboxedVarILM p θ φ), q ∈ unboxedVarListILM φ ∧ q ≠ p := by
  induction φ with
  | var a =>
    intro q hq
    by_cases ha : a = p
    · simp [substUnboxedVarILM, ha, hθ] at hq
    · simp only [substUnboxedVarILM, ha, ↓reduceIte, unboxedVarListILM_var,
        List.mem_singleton] at hq
      subst hq; exact ⟨by simp, ha⟩
  | bot | rhd _ _ => intro q hq; simp [substUnboxedVarILM] at hq
  | imp _ _ ih₁ ih₂ =>
    intro q hq
    simp only [substUnboxedVarILM, unboxedVarListILM_imp, List.mem_append] at hq ⊢
    exact hq.elim (fun h ↦ ⟨Or.inl (ih₁ q h).1, (ih₁ q h).2⟩)
      (fun h ↦ ⟨Or.inr (ih₂ q h).1, (ih₂ q h).2⟩)

private lemma unboxedVarListILM_foldr_of_step
    (step : P → InterpretabilityFormula P → InterpretabilityFormula P)
    (hstep : ∀ a ψ q, q ∈ unboxedVarListILM (step a ψ) → q ∈ unboxedVarListILM ψ ∧ q ≠ a)
    (l : List P) (φ : InterpretabilityFormula P) :
    ∀ q ∈ unboxedVarListILM (l.foldr step φ), q ∈ unboxedVarListILM φ ∧ q ∉ l := by
  induction l with
  | nil => intro q hq; exact ⟨hq, by simp⟩
  | cons a l ih =>
    intro q hq
    have h' := hstep a (l.foldr step φ) q hq
    exact ⟨(ih q h'.1).1, by simp [h'.2, (ih q h'.1).2]⟩

private lemma isPurelyModalILM_of_unboxedVarListILM_nil {φ : InterpretabilityFormula P}
    (h : unboxedVarListILM φ = []) : IsPurelyModalILM φ := by
  induction φ with
  | var _ => simp at h
  | bot | rhd _ _ => trivial
  | imp _ _ ih₁ ih₂ =>
    simp only [unboxedVarListILM_imp, List.append_eq_nil_iff] at h
    exact ⟨ih₁ h.1, ih₂ h.2⟩

/-- `preInterpolantILM φ` is purely modal in `L_▷`. -/
theorem isPurelyModalILM_preInterpolantILM [DecidableEq P] (φ : InterpretabilityFormula P) :
    IsPurelyModalILM (preInterpolantILM φ) := by
  have hstep : ∀ (a : P) (ψ : InterpretabilityFormula P) q,
      q ∈ unboxedVarListILM (preInterpolantStepILM a ψ) →
      q ∈ unboxedVarListILM ψ ∧ q ≠ a := by
    intro a ψ q hq
    simp only [preInterpolantStepILM, and_def, neg_def, unboxedVarListILM_imp,
      unboxedVarListILM_bot, List.mem_append, List.not_mem_nil, or_false] at hq
    exact hq.elim (unboxedVarListILM_substUnboxedVarILM a (unboxedVarListILM_top (P := P)) ψ q)
      (unboxedVarListILM_substUnboxedVarILM a rfl ψ q)
  refine isPurelyModalILM_of_unboxedVarListILM_nil
    (List.eq_nil_iff_forall_not_mem.mpr fun q hq ↦ ?_)
  have ⟨h1, h2⟩ := unboxedVarListILM_foldr_of_step preInterpolantStepILM hstep
    (unboxedVarListILM φ) φ q hq
  exact h2 h1

/-- Classical implication `φ* → φ` in `L_▷`. -/
theorem derivesCL_preInterpolantILM_imp [DecidableEq P] (φ : InterpretabilityFormula P) :
    DerivesCL ∅ ((preInterpolantILM φ).imp φ) :=
  (derivesCL_iff_propEval ∅ _).mpr fun v r _ ↦ by
    rw [propEval_imp_eq_true_iff]
    intro h
    exact (propEval_foldr_preInterpolantStepILM (unboxedVarListILM φ) φ v r).mp h v (fun _ _ ↦ rfl)

/-- Universal property of `preInterpolantILM`: any purely modal `B` implying `φ` in `CL` implies
`preInterpolantILM φ`. -/
theorem derivesCL_imp_preInterpolantILM [DecidableEq P] {B φ : InterpretabilityFormula P}
    (hB : IsPurelyModalILM B) (himp : DerivesCL ∅ (B.imp φ)) :
    DerivesCL ∅ (B.imp (preInterpolantILM φ)) :=
  (derivesCL_iff_propEval ∅ _).mpr fun v r _ ↦ by
    rw [propEval_imp_eq_true_iff]
    intro hBv
    refine (propEval_foldr_preInterpolantStepILM (unboxedVarListILM φ) φ v r).mpr fun v' _ ↦ ?_
    have himp' := himp.sound v' r (fun _ hm ↦ hm.elim)
    rw [propEval_imp_eq_true_iff] at himp'
    exact himp' ((propEval_eq_of_isPurelyModalILM hB v' v r).trans hBv)

end PreInterpolationILM

/-! ### Computable $\mathbf{ILM}_n$ representatives over finite atom sets -/

section ComputableILMnReps

variable {P : Type*}

/-- One step of conjunction closure: adds `a.and b` for `a ∈ L` and `b ∈ S` to `S`. -/
@[expose] def addAnd [DecidableEq P] (L S : Finset (InterpretabilityFormula P)) :
    Finset (InterpretabilityFormula P) :=
  S ∪ (L ×ˢ S).image (fun p ↦ p.1.and p.2)

/-- One step of disjunction closure: adds `a.or b` for `a ∈ M` and `b ∈ S` to `S`. -/
@[expose] def addOr [DecidableEq P] (M S : Finset (InterpretabilityFormula P)) :
    Finset (InterpretabilityFormula P) :=
  S ∪ (M ×ˢ S).image (fun p ↦ p.1.or p.2)

/-- Computable `Finset` containing a classical representative for every Boolean combination of
formulas in `B`. -/
@[expose] def allBoolCombosFinset [DecidableEq P] (B : Finset (InterpretabilityFormula P)) :
    Finset (InterpretabilityFormula P) :=
  let conjs := (addAnd (B ∪ B.image neg))^[B.card] {top}
  (addOr conjs)^[2 ^ B.card] {bot}

/-- Computable finite set of $\mathbf{ILM}_n$-representatives for all interpretability formulas
whose atoms lie in `S : Finset P`. -/
@[expose] def ilmnRepsFinset [DecidableEq P] (S : Finset P) :
    ℕ → Finset (InterpretabilityFormula P)
  | 0 => {bot}
  | n + 1 =>
    let Xn := ilmnRepsFinset S n
    allBoolCombosFinset (S.image var ∪ (Xn ×ˢ Xn).image (fun p ↦ p.1.rhd p.2))

private lemma vars_subset_iterate_addAnd [DecidableEq P] {L S₀ : Finset (InterpretabilityFormula P)}
    {S : Finset P} (hL : ∀ x ∈ L, vars x ⊆ S) (hS₀ : ∀ x ∈ S₀, vars x ⊆ S) :
    ∀ k x, x ∈ (addAnd L)^[k] S₀ → vars x ⊆ S
  | 0, x, hx => hS₀ x hx
  | k + 1, x, hx => by
    rw [Function.iterate_succ_apply'] at hx
    rcases Finset.mem_union.mp hx with h | h
    · exact vars_subset_iterate_addAnd hL hS₀ k x h
    · rcases Finset.mem_image.mp h with ⟨⟨a, b⟩, hab, rfl⟩
      rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
      rw [vars_and]
      exact Finset.union_subset (hL a ha) (vars_subset_iterate_addAnd hL hS₀ k b hb)

private lemma vars_subset_iterate_addOr [DecidableEq P] {M S₀ : Finset (InterpretabilityFormula P)}
    {S : Finset P} (hM : ∀ x ∈ M, vars x ⊆ S) (hS₀ : ∀ x ∈ S₀, vars x ⊆ S) :
    ∀ k x, x ∈ (addOr M)^[k] S₀ → vars x ⊆ S
  | 0, x, hx => hS₀ x hx
  | k + 1, x, hx => by
    rw [Function.iterate_succ_apply'] at hx
    rcases Finset.mem_union.mp hx with h | h
    · exact vars_subset_iterate_addOr hM hS₀ k x h
    · rcases Finset.mem_image.mp h with ⟨⟨a, b⟩, hab, rfl⟩
      rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
      rw [vars_or]
      exact Finset.union_subset (hM a ha) (vars_subset_iterate_addOr hM hS₀ k b hb)

/-- Every formula in `ilmnRepsFinset S n` uses only propositional variables in `S`. -/
theorem vars_subset_of_mem_ilmnRepsFinset [DecidableEq P] {S : Finset P} {n : ℕ}
    {φ : InterpretabilityFormula P} (h : φ ∈ ilmnRepsFinset S n) : vars φ ⊆ S := by
  induction n generalizing φ with
  | zero =>
    simp only [ilmnRepsFinset, Finset.mem_singleton] at h
    subst h; simp
  | succ n ih =>
    simp only [ilmnRepsFinset, allBoolCombosFinset] at h
    let Xn := ilmnRepsFinset S n
    let B := S.image var ∪ (Xn ×ˢ Xn).image (fun p ↦ p.1.rhd p.2)
    have hB : ∀ x ∈ B, vars x ⊆ S := by
      intro x hx
      rcases Finset.mem_union.mp hx with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨p, hp, rfl⟩; simpa using hp
      · rcases Finset.mem_image.mp h2 with ⟨⟨a, b⟩, hab, rfl⟩
        rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
        exact Finset.union_subset (ih ha) (ih hb)
    have hL : ∀ x ∈ B ∪ B.image neg, vars x ⊆ S := by
      intro x hx
      rcases Finset.mem_union.mp hx with h1 | h2
      · exact hB x h1
      · rcases Finset.mem_image.mp h2 with ⟨a, ha, rfl⟩; simpa using hB a ha
    refine vars_subset_iterate_addOr (M := (addAnd (B ∪ B.image neg))^[B.card] {top})
      ?_ (fun x hx ↦ ?_) (2 ^ B.card) φ h
    · exact fun x hx ↦ vars_subset_iterate_addAnd hL (fun y hy ↦ by
        simp only [Finset.mem_singleton] at hy; subst hy; simp) B.card x hx
    · simp only [Finset.mem_singleton] at hx; subst hx; simp

private lemma conjList_mem_iterate_addAnd [DecidableEq P]
    {L : Finset (InterpretabilityFormula P)} :
    ∀ (k : ℕ) (l : List (InterpretabilityFormula P)),
      l.length ≤ k → (∀ x ∈ l, x ∈ L) → conjList l ∈ (addAnd L)^[k] {top}
  | 0, [], _, _ => by simp
  | 0, _ :: _, hlen, _ => by simp at hlen
  | k + 1, [], _, _ => by
    rw [Function.iterate_succ_apply']
    exact Finset.mem_union_left _
      (conjList_mem_iterate_addAnd k [] (by simp) (fun _ h ↦ by simp at h))
  | k + 1, a :: t, hlen, hl => by
    rw [Function.iterate_succ_apply', conjList_cons]
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, conjList t), ?_, rfl⟩)
    exact Finset.mem_product.mpr ⟨hl a (by simp),
      conjList_mem_iterate_addAnd k t (Nat.le_of_succ_le_succ hlen)
        (fun x hx ↦ hl x (by simp [hx]))⟩

private lemma disjList_mem_iterate_addOr [DecidableEq P]
    {M : Finset (InterpretabilityFormula P)} :
    ∀ (k : ℕ) (l : List (InterpretabilityFormula P)),
      l.length ≤ k → (∀ x ∈ l, x ∈ M) → disjList l ∈ (addOr M)^[k] {bot}
  | 0, [], _, _ => by simp
  | 0, _ :: _, hlen, _ => by simp at hlen
  | k + 1, [], _, _ => by
    rw [Function.iterate_succ_apply']
    exact Finset.mem_union_left _
      (disjList_mem_iterate_addOr k [] (by simp) (fun _ h ↦ by simp at h))
  | k + 1, a :: t, hlen, hl => by
    rw [Function.iterate_succ_apply', disjList_cons]
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, disjList t), ?_, rfl⟩)
    exact Finset.mem_product.mpr ⟨hl a (by simp),
      disjList_mem_iterate_addOr k t (Nat.le_of_succ_le_succ hlen)
        (fun x hx ↦ hl x (by simp [hx]))⟩

private lemma derivesILM_iff_trans' {P : Type*} {Γ : Set (InterpretabilityFormula P)}
    {φ ψ χ : InterpretabilityFormula P}
    (h₁ : DerivesILM Γ (φ.iff ψ)) (h₂ : DerivesILM Γ (ψ.iff χ)) : DerivesILM Γ (φ.iff χ) :=
  .mp (.mp (.taut 0 ((isTautology_iff_forall_propEval _).mpr fun v r ↦ by
    simp only [propEval_imp, propEval_iff]
    cases propEval v r φ <;> cases propEval v r ψ <;> cases propEval v r χ <;> rfl)) h₁) h₂

private lemma derivesILM_imp_congr' {P : Type*} {Γ : Set (InterpretabilityFormula P)}
    {α₁ α₂ β₁ β₂ : InterpretabilityFormula P}
    (hα : DerivesILM Γ (α₁.iff α₂)) (hβ : DerivesILM Γ (β₁.iff β₂)) :
    DerivesILM Γ ((α₁.imp β₁).iff (α₂.imp β₂)) :=
  .mp (.mp (.taut 0 ((isTautology_iff_forall_propEval _).mpr fun v r ↦ by
    simp only [propEval_imp, propEval_iff]
    cases propEval v r α₁ <;> cases propEval v r α₂ <;>
      cases propEval v r β₁ <;> cases propEval v r β₂ <;> rfl)) hα) hβ

private lemma derivesILM_box_of_singleton' {P : Type*} {θ χ : InterpretabilityFormula P}
    (h : DerivesILM {θ} χ) : DerivesILM {θ.box} χ.box := by
  have h0 : DerivesILM ∅ (θ.imp χ) := (derivesILM_imp_iff ∅ θ χ).mpr (by simpa using h)
  simpa using (derivesILM_imp_iff ∅ θ.box χ.box).mp h0.nec.box_mono

/-- Every formula whose atoms lie in `S : Finset P` is $\mathbf{ILM}_n$-equivalent to an explicit
member of the computable set `ilmnRepsFinset S n`. -/
theorem exists_mem_ilmnRepsFinset_equiv [DecidableEq P] (S : Finset P) (n : ℕ)
    {φ : InterpretabilityFormula P} (hvars : vars φ ⊆ S) :
    ∃ ψ ∈ ilmnRepsFinset S n, DerivesILM {boxIter n bot} (φ.iff ψ) := by
  classical
  induction n generalizing φ with
  | zero =>
    exact ⟨bot, Finset.mem_singleton_self bot,
      .of_derivesCL (.mp (DerivesCL.efq _ _) (.hyp rfl))⟩
  | succ n ih =>
    let Xn := ilmnRepsFinset S n
    let B : Finset (InterpretabilityFormula P) :=
      S.image var ∪ (Xn ×ˢ Xn).image (fun p ↦ p.1.rhd p.2)
    let ι := {x : InterpretabilityFormula P // x ∈ B}
    let lB : List ι := (Finset.univ : Finset ι).toList
    let minterm (a : ι → Bool) : InterpretabilityFormula P :=
      conjList (lB.map fun i ↦ if a i then i.1 else i.1.neg)
    let dnf (f : (ι → Bool) → Bool) : InterpretabilityFormula P :=
      disjList (((Finset.univ : Finset (ι → Bool)).filter (fun a ↦ f a = true)).toList.map
        minterm)
    have hdnf_mem : ∀ f : (ι → Bool) → Bool, dnf f ∈ ilmnRepsFinset S (n + 1) := fun f ↦ by
      refine disjList_mem_iterate_addOr (2 ^ B.card) _ ?_ fun x hx ↦ ?_
      · rw [List.length_map, Finset.length_toList]
        calc ((Finset.univ : Finset (ι → Bool)).filter (fun a ↦ f a = true)).card
            ≤ (Finset.univ : Finset (ι → Bool)).card := Finset.card_filter_le _ _
          _ = 2 ^ Fintype.card ι := by simp
          _ = 2 ^ B.card := by simp [ι]
      · rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
        refine conjList_mem_iterate_addAnd B.card _ ?_ fun y hy ↦ ?_
        · rw [List.length_map, Finset.length_toList]; simp [ι]
        · rcases List.mem_map.mp hy with ⟨i, _, rfl⟩
          cases a i
          · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i.1, i.2, rfl⟩)
          · exact Finset.mem_union_left _ i.2
    have hmin_eval : ∀ (a : ι → Bool) v r,
        propEval v r (minterm a) = true ↔ (fun i : ι ↦ propEval v r i.1) = a := fun a v r ↦ by
      simp only [minterm, propEval_conjList_ILM, List.all_map, List.all_eq_true, Finset.mem_toList,
        Finset.mem_univ, forall_true_left, Function.comp_apply, funext_iff, lB]
      refine forall_congr' fun i ↦ ?_; cases a i <;> simp
    have hdnf_eval : ∀ (f : (ι → Bool) → Bool) v r,
        propEval v r (dnf f) = f (fun i : ι ↦ propEval v r i.1) := fun f v r ↦ by
      rw [Bool.eq_iff_iff]
      simp only [dnf, propEval_disjList_ILM, List.any_map, List.any_eq_true, Finset.mem_toList,
        Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, hmin_eval]
      exact ⟨fun ⟨a, hfa, heq⟩ ↦ heq ▸ hfa, fun hf ↦ ⟨_, hf, rfl⟩⟩
    suffices h : ∃ f : (ι → Bool) → Bool,
        DerivesILM {boxIter (n + 1) bot} (φ.iff (dnf f)) by
      obtain ⟨f, hf⟩ := h
      exact ⟨dnf f, hdnf_mem f, hf⟩
    induction φ with
    | var p =>
      have hpB : var p ∈ B := Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨p, hvars (by simp), rfl⟩)
      exact ⟨fun a ↦ a ⟨var p, hpB⟩, .taut 0 ((isTautology_iff_forall_propEval _).mpr fun v r ↦ by
        simp [hdnf_eval])⟩
    | bot =>
      exact ⟨fun _ ↦ false, .taut 0 ((isTautology_iff_forall_propEval _).mpr fun v r ↦ by
        simp [hdnf_eval])⟩
    | imp α β ihα ihβ =>
      obtain ⟨f₁, hf₁⟩ := ihα (Finset.union_subset_left hvars)
      obtain ⟨f₂, hf₂⟩ := ihβ (Finset.union_subset_right hvars)
      have htaut : IsTautology (((dnf f₁).imp (dnf f₂)).iff (dnf fun a ↦ !f₁ a || f₂ a)) :=
        (isTautology_iff_forall_propEval _).mpr fun v r ↦ by
          simp only [propEval_iff, propEval_imp, hdnf_eval]
          cases f₁ (fun i ↦ propEval v r i.1) <;> cases f₂ (fun i ↦ propEval v r i.1) <;> rfl
      exact ⟨fun a ↦ !f₁ a || f₂ a,
        derivesILM_iff_trans' (derivesILM_imp_congr' hf₁ hf₂) (.taut 0 htaut)⟩
    | rhd α β _ _ =>
      obtain ⟨α', hα'mem, hα'⟩ := ih (Finset.union_subset_left hvars)
      obtain ⟨β', hβ'mem, hβ'⟩ := ih (Finset.union_subset_right hvars)
      have hcongr : DerivesILM {boxIter (n + 1) bot} ((α.rhd β).iff (α'.rhd β')) :=
        derivesILM_rhd_congr_ctx (derivesILM_box_of_singleton' hα')
          (derivesILM_box_of_singleton' hβ')
      have hrhdB : α'.rhd β' ∈ B := Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(α', β'), Finset.mem_product.mpr ⟨hα'mem, hβ'mem⟩, rfl⟩)
      exact ⟨fun a ↦ a ⟨α'.rhd β', hrhdB⟩, derivesILM_iff_trans' hcongr
        (.taut 0 ((isTautology_iff_forall_propEval _).mpr fun v r ↦ by simp [hdnf_eval]))⟩

end ComputableILMnReps

/-! ### Atom elimination outside a finite support `S` -/

section AtomEliminationILM

variable {P : Type*}

/-- Single-atom existential elimination step `φ[p := ⊤] ∨ φ[p := ⊥]`. -/
@[expose] def existsStepILM [DecidableEq P] (p : P) (φ : InterpretabilityFormula P) :
    InterpretabilityFormula P :=
  (substUnboxedVarILM p top φ).or (substUnboxedVarILM p bot φ)

/-- Existentially eliminate all unboxed occurrences of atoms outside `S`. -/
@[expose] def existsOutS [DecidableEq P] (S : Finset P) (φ : InterpretabilityFormula P) :
    InterpretabilityFormula P :=
  ((unboxedVarListILM φ).filter (· ∉ S)).foldr existsStepILM φ

/-- Universally eliminate all unboxed occurrences of atoms outside `S`. -/
@[expose] def forallOutS [DecidableEq P] (S : Finset P) (φ : InterpretabilityFormula P) :
    InterpretabilityFormula P :=
  ((unboxedVarListILM φ).filter (· ∉ S)).foldr preInterpolantStepILM φ

/-- Recursively collapse every `▷`-subformula to use only atoms in `S`. -/
@[expose] def collapseM [DecidableEq P] (S : Finset P) :
    InterpretabilityFormula P → InterpretabilityFormula P
  | .var p => .var p
  | .bot => .bot
  | .imp α β => (collapseM S α).imp (collapseM S β)
  | .rhd A B => (existsOutS S (collapseM S A)).rhd (existsOutS S (collapseM S B))

@[simp, grind =] lemma collapseM_var [DecidableEq P] (S : Finset P) (p : P) :
    collapseM S (var p) = var p := rfl
@[simp, grind =] lemma collapseM_bot [DecidableEq P] (S : Finset P) :
    collapseM S (bot : InterpretabilityFormula P) = bot := rfl
@[simp, grind =] lemma collapseM_imp [DecidableEq P] (S : Finset P)
    (α β : InterpretabilityFormula P) :
    collapseM S (imp α β) = (collapseM S α).imp (collapseM S β) := rfl
@[simp, grind =] lemma collapseM_rhd [DecidableEq P] (S : Finset P)
    (A B : InterpretabilityFormula P) :
    collapseM S (rhd A B) = (existsOutS S (collapseM S A)).rhd (existsOutS S (collapseM S B)) := rfl
lemma collapseM_box [DecidableEq P] (S : Finset P) (φ : InterpretabilityFormula P) :
    collapseM S (box φ) = (existsOutS S (collapseM S φ.neg)).rhd bot := rfl

lemma propEval_foldr_existsStepILM [DecidableEq P] (l : List P)
    (φ : InterpretabilityFormula P) (v : P → Bool)
    (r : InterpretabilityFormula P → InterpretabilityFormula P → Bool) :
    propEval v r (l.foldr existsStepILM φ) = true ↔
      ∃ v' : P → Bool, (∀ p, p ∉ l → v' p = v p) ∧ propEval v' r φ = true := by
  induction l generalizing v with
  | nil =>
    exact ⟨fun h ↦ ⟨v, fun _ _ ↦ rfl, h⟩,
      fun ⟨v', hv', hφ⟩ ↦ (funext fun p ↦ hv' p (by simp)).symm ▸ hφ⟩
  | cons a l ih =>
    simp only [List.foldr_cons, existsStepILM, propEval_or, Bool.or_eq_true,
      propEval_substUnboxedVarILM, propEval_top, propEval_bot, ih]
    have hrest : ∀ {b : Bool} {v' : P → Bool},
        (∀ p, p ∉ l → v' p = Function.update v a b p) →
        ∀ p, p ∉ a :: l → v' p = v p := fun hv' p hp ↦ by
      have hpa : p ≠ a := fun h ↦ hp (by simp [h])
      simpa [Function.update_of_ne hpa] using hv' p (fun hm ↦ hp (by simp [hm]))
    constructor
    · rintro (⟨v', hv', hφ⟩ | ⟨v', hv', hφ⟩)
      · exact ⟨v', hrest hv', hφ⟩
      · exact ⟨v', hrest hv', hφ⟩
    · rintro ⟨v', hv', hφ⟩
      have hupd : ∀ p, p ∉ l → v' p = Function.update v a (v' a) p := fun p hp ↦ by
        by_cases hpa : p = a
        · simp [hpa]
        · rw [Function.update_of_ne hpa]; exact hv' p (by simp [hpa, hp])
      cases ha : v' a
      · exact Or.inr ⟨v', ha ▸ hupd, hφ⟩
      · exact Or.inl ⟨v', ha ▸ hupd, hφ⟩

lemma propEval_forallOutS [DecidableEq P] (S : Finset P) (φ : InterpretabilityFormula P)
    (v : P → Bool) (r : InterpretabilityFormula P → InterpretabilityFormula P → Bool) :
    propEval v r (forallOutS S φ) = true ↔
      ∀ v' : P → Bool, (∀ p ∈ S, v' p = v p) → propEval v' r φ = true := by
  rw [forallOutS, propEval_foldr_preInterpolantStepILM]
  refine ⟨fun h v' hv' ↦ ?_, fun h v' hv' ↦ h v' fun p hpS ↦ hv' p (by simp [hpS])⟩
  let v'' : P → Bool := fun p ↦ if p ∈ unboxedVarListILM φ ∧ p ∉ S then v' p else v p
  have hv'' : ∀ p, p ∉ (unboxedVarListILM φ).filter (· ∉ S) → v'' p = v p := fun p hp ↦ by
    simp only [List.mem_filter, decide_eq_true_eq, not_and] at hp
    by_cases hmem : p ∈ unboxedVarListILM φ
    · simp [v'', hmem, hp hmem]
    · simp [v'', hmem]
  rw [propEval_eq_of_eq_on_unboxedVarListILM φ (v₁ := v') (v₂ := v'') (fun p hp ↦ by
    by_cases hpS : p ∈ S
    · simp [v'', hpS, hv' p hpS]
    · simp [v'', hp, hpS]) r]
  exact h v'' hv''

/-- Predicate asserting that every `▷`-subformula of `φ` has all atoms in `S`. -/
def rhdVarsSubset [DecidableEq P] (S : Finset P) : InterpretabilityFormula P → Prop
  | .var _ | .bot => True
  | .imp α β => rhdVarsSubset S α ∧ rhdVarsSubset S β
  | .rhd A B => vars A ⊆ S ∧ vars B ⊆ S

private lemma rhdVarsSubset_substUnboxedVarILM [DecidableEq P] {S : Finset P} (p : P)
    {θ φ : InterpretabilityFormula P} (hθ : rhdVarsSubset S θ) (hφ : rhdVarsSubset S φ) :
    rhdVarsSubset S (substUnboxedVarILM p θ φ) := by
  induction φ with
  | var q =>
    by_cases hq : q = p
    · simp [substUnboxedVarILM, hq, hθ]
    · simp [substUnboxedVarILM, hq, rhdVarsSubset]
  | bot => trivial
  | imp _ _ ih₁ ih₂ => exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩
  | rhd _ _ => exact hφ

private lemma vars_subset_of_rhdVarsSubset [DecidableEq P] {S : Finset P}
    {φ : InterpretabilityFormula P} (hφ : rhdVarsSubset S φ) :
    ∀ p ∈ vars φ, p ∈ S ∨ p ∈ unboxedVarListILM φ := by
  induction φ with
  | var q =>
    intro p hp; simp only [vars_var, Finset.mem_singleton] at hp; subst hp
    simp
  | bot => intro p hp; simp at hp
  | imp α β ih₁ ih₂ =>
    intro p hp
    rcases Finset.mem_union.mp (by simpa using hp) with h1 | h2
    · exact (ih₁ hφ.1 p h1).elim Or.inl fun h ↦ Or.inr (by simp [h])
    · exact (ih₂ hφ.2 p h2).elim Or.inl fun h ↦ Or.inr (by simp [h])
  | rhd A B =>
    intro p hp
    rcases Finset.mem_union.mp (by simpa using hp) with h1 | h2
    · exact Or.inl (hφ.1 h1)
    · exact Or.inl (hφ.2 h2)

private lemma rhdVarsSubset_foldr_existsStepILM [DecidableEq P] {S : Finset P}
    (l : List P) {φ : InterpretabilityFormula P} (hφ : rhdVarsSubset S φ) :
    rhdVarsSubset S (l.foldr existsStepILM φ) := by
  induction l with
  | nil => exact hφ
  | cons a l ih =>
    exact ⟨⟨rhdVarsSubset_substUnboxedVarILM a (by trivial) ih, by trivial⟩,
      rhdVarsSubset_substUnboxedVarILM a (by trivial) ih⟩

private lemma rhdVarsSubset_foldr_preInterpolantStepILM [DecidableEq P] {S : Finset P}
    (l : List P) {φ : InterpretabilityFormula P} (hφ : rhdVarsSubset S φ) :
    rhdVarsSubset S (l.foldr preInterpolantStepILM φ) := by
  induction l with
  | nil => exact hφ
  | cons a l ih =>
    exact ⟨⟨rhdVarsSubset_substUnboxedVarILM a (by trivial) ih,
      ⟨rhdVarsSubset_substUnboxedVarILM a (by trivial) ih, by trivial⟩⟩, by trivial⟩

private lemma unboxedVarListILM_foldr_existsStepILM [DecidableEq P]
    (l : List P) (φ : InterpretabilityFormula P) :
    ∀ q ∈ unboxedVarListILM (l.foldr existsStepILM φ), q ∈ unboxedVarListILM φ ∧ q ∉ l :=
  unboxedVarListILM_foldr_of_step existsStepILM (fun a ψ q hq ↦ by
    simp only [existsStepILM, or_def, neg_def, unboxedVarListILM_imp, unboxedVarListILM_bot,
      List.mem_append, List.not_mem_nil, or_false] at hq
    exact hq.elim (unboxedVarListILM_substUnboxedVarILM a unboxedVarListILM_top ψ q)
      (unboxedVarListILM_substUnboxedVarILM a rfl ψ q)) l φ

private lemma unboxedVarListILM_foldr_preInterpolantStepILM [DecidableEq P]
    (l : List P) (φ : InterpretabilityFormula P) :
    ∀ q ∈ unboxedVarListILM (l.foldr preInterpolantStepILM φ),
      q ∈ unboxedVarListILM φ ∧ q ∉ l :=
  unboxedVarListILM_foldr_of_step preInterpolantStepILM (fun a ψ q hq ↦ by
    simp only [preInterpolantStepILM, and_def, neg_def, unboxedVarListILM_imp,
      unboxedVarListILM_bot, List.mem_append, List.not_mem_nil, or_false] at hq
    exact hq.elim (unboxedVarListILM_substUnboxedVarILM a unboxedVarListILM_top ψ q)
      (unboxedVarListILM_substUnboxedVarILM a rfl ψ q)) l φ

lemma vars_existsOutS_subset [DecidableEq P] {S : Finset P} {φ : InterpretabilityFormula P}
    (hφ : rhdVarsSubset S φ) : vars (existsOutS S φ) ⊆ S := by
  intro p hp
  rcases vars_subset_of_rhdVarsSubset (rhdVarsSubset_foldr_existsStepILM _ hφ) p hp with hS | hu
  · exact hS
  · have ⟨h1, h2⟩ := unboxedVarListILM_foldr_existsStepILM
      ((unboxedVarListILM φ).filter (· ∉ S)) φ p hu
    by_contra hpS
    exact h2 (List.mem_filter.mpr ⟨h1, decide_eq_true hpS⟩)

lemma vars_forallOutS_subset [DecidableEq P] {S : Finset P} {φ : InterpretabilityFormula P}
    (hφ : rhdVarsSubset S φ) : vars (forallOutS S φ) ⊆ S := by
  intro p hp
  rcases vars_subset_of_rhdVarsSubset (rhdVarsSubset_foldr_preInterpolantStepILM _ hφ) p hp with
    hS | hu
  · exact hS
  · have ⟨h1, h2⟩ := unboxedVarListILM_foldr_preInterpolantStepILM
      ((unboxedVarListILM φ).filter (· ∉ S)) φ p hu
    by_contra hpS
    exact h2 (List.mem_filter.mpr ⟨h1, decide_eq_true hpS⟩)

lemma rhdVarsSubset_collapseM [DecidableEq P] (S : Finset P) (φ : InterpretabilityFormula P) :
    rhdVarsSubset S (collapseM S φ) := by
  induction φ with
  | var _ | bot => trivial
  | imp _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | rhd A B ihA ihB => exact ⟨vars_existsOutS_subset ihA, vars_existsOutS_subset ihB⟩

lemma vars_forallOutS_collapseM_subset [DecidableEq P] (S : Finset P)
    (φ : InterpretabilityFormula P) : vars (forallOutS S (collapseM S φ)) ⊆ S :=
  vars_forallOutS_subset (rhdVarsSubset_collapseM S φ)

lemma vars_existsOutS_collapseM_subset [DecidableEq P] (S : Finset P)
    (φ : InterpretabilityFormula P) : vars (existsOutS S (collapseM S φ)) ⊆ S :=
  vars_existsOutS_subset (rhdVarsSubset_collapseM S φ)

lemma unboxedVarListILM_subset_vars [DecidableEq P] (φ : InterpretabilityFormula P) :
    ∀ p ∈ unboxedVarListILM φ, p ∈ vars φ := by
  intro p hp
  exact unboxedVars_subset_vars φ ((mem_unboxedVarListILM_iff_mem_unboxedVars φ p).mp hp)

lemma existsOutS_eq_self_of_vars_subset [DecidableEq P] {S : Finset P}
    {φ : InterpretabilityFormula P} (h : vars φ ⊆ S) : existsOutS S φ = φ := by
  have hnil : (unboxedVarListILM φ).filter (· ∉ S) = [] :=
    List.eq_nil_iff_forall_not_mem.mpr fun p hp ↦
      of_decide_eq_true (List.mem_filter.mp hp).2 (h (unboxedVarListILM_subset_vars φ p
        (List.mem_filter.mp hp).1))
  unfold existsOutS
  rw [show (unboxedVarListILM φ).filter (fun x ↦ decide (x ∉ S)) = [] from hnil]
  rfl

lemma forallOutS_eq_self_of_vars_subset [DecidableEq P] {S : Finset P}
    {φ : InterpretabilityFormula P} (h : vars φ ⊆ S) : forallOutS S φ = φ := by
  have hnil : (unboxedVarListILM φ).filter (· ∉ S) = [] :=
    List.eq_nil_iff_forall_not_mem.mpr fun p hp ↦
      of_decide_eq_true (List.mem_filter.mp hp).2 (h (unboxedVarListILM_subset_vars φ p
        (List.mem_filter.mp hp).1))
  unfold forallOutS
  rw [show (unboxedVarListILM φ).filter (fun x ↦ decide (x ∉ S)) = [] from hnil]
  rfl

lemma collapseM_eq_self_of_vars_subset [DecidableEq P] {S : Finset P}
    {φ : InterpretabilityFormula P} (h : vars φ ⊆ S) : collapseM S φ = φ := by
  induction φ with
  | var _ | bot => rfl
  | imp α β ih₁ ih₂ =>
    simp only [collapseM, ih₁ (Finset.union_subset_left h), ih₂ (Finset.union_subset_right h)]
  | rhd A B ihA ihB =>
    rw [vars_rhd] at h
    have hA := Finset.union_subset_left h
    have hB := Finset.union_subset_right h
    simp only [collapseM, ihA hA, ihB hB,
      existsOutS_eq_self_of_vars_subset hA, existsOutS_eq_self_of_vars_subset hB]

lemma isPurelyModalILM_collapseM_iff [DecidableEq P] (S : Finset P)
    (φ : InterpretabilityFormula P) :
    IsPurelyModalILM (collapseM S φ) ↔ IsPurelyModalILM φ := by
  induction φ with
  | var _ | bot | rhd _ _ => simp [collapseM]
  | imp _ _ ih₁ ih₂ => simp [collapseM, ih₁, ih₂]

lemma unboxedVarListILM_collapseM [DecidableEq P] (S : Finset P)
    (φ : InterpretabilityFormula P) :
    unboxedVarListILM (collapseM S φ) = unboxedVarListILM φ := by
  induction φ with
  | var _ | bot | rhd _ _ => rfl
  | imp _ _ ih₁ ih₂ => simp [collapseM, unboxedVarListILM, ih₁, ih₂]

private lemma collapseM_substUnboxedVarILM [DecidableEq P] (S : Finset P) (p : P)
    {θ : InterpretabilityFormula P} (hθ : collapseM S θ = θ) (φ : InterpretabilityFormula P) :
    collapseM S (substUnboxedVarILM p θ φ) = substUnboxedVarILM p θ (collapseM S φ) := by
  induction φ with
  | var q => by_cases hq : q = p <;> simp [substUnboxedVarILM, hq, collapseM, hθ]
  | bot | rhd _ _ => rfl
  | imp _ _ ih₁ ih₂ => simp [substUnboxedVarILM, collapseM, ih₁, ih₂]

lemma collapseM_preInterpolantILM [DecidableEq P] (S : Finset P)
    (φ : InterpretabilityFormula P) :
    collapseM S (preInterpolantILM φ) = preInterpolantILM (collapseM S φ) := by
  simp only [preInterpolantILM, unboxedVarListILM_collapseM]
  induction (unboxedVarListILM φ) generalizing φ with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldr_cons, preInterpolantStepILM]
    have hand : ∀ x y : InterpretabilityFormula P,
        collapseM S (x.and y) = (collapseM S x).and (collapseM S y) := fun x y ↦ rfl
    have htop : collapseM S (top : InterpretabilityFormula P) = top := rfl
    have hbot : collapseM S (bot : InterpretabilityFormula P) = bot := rfl
    rw [hand, collapseM_substUnboxedVarILM S a htop, collapseM_substUnboxedVarILM S a hbot, ih]

lemma derivesCL_forallOutS_imp [DecidableEq P] (S : Finset P) (φ : InterpretabilityFormula P) :
    DerivesCL ∅ ((forallOutS S φ).imp φ) :=
  (derivesCL_iff_propEval ∅ _).mpr fun v r _ ↦ by
    rw [propEval_imp_eq_true_iff]
    intro h
    exact (propEval_foldr_preInterpolantStepILM _ φ v r).mp h v (fun _ _ ↦ rfl)

lemma derivesCL_imp_existsOutS [DecidableEq P] (S : Finset P) (φ : InterpretabilityFormula P) :
    DerivesCL ∅ (φ.imp (existsOutS S φ)) :=
  (derivesCL_iff_propEval ∅ _).mpr fun v r _ ↦ by
    rw [propEval_imp_eq_true_iff]
    intro h
    exact (propEval_foldr_existsStepILM _ φ v r).mpr ⟨v, fun _ _ ↦ rfl, h⟩

lemma derivesCL_forallOutS_imp_iff_existsOutS_imp [DecidableEq P] (S : Finset P)
    {φ ψ : InterpretabilityFormula P} (hψ : IsPurelyModalILM ψ) :
    DerivesCL ∅ ((forallOutS S (φ.imp ψ)).iff ((existsOutS S φ).imp ψ)) := by
  refine (derivesCL_iff_propEval ∅ _).mpr fun v r _ ↦ ?_
  have hnil : unboxedVarListILM ψ = [] := by
    induction ψ with
    | var _ => exact False.elim hψ
    | bot | rhd _ _ => rfl
    | imp _ _ ih₁ ih₂ => simp [unboxedVarListILM, ih₁ hψ.1, ih₂ hψ.2]
  have hl : (unboxedVarListILM (φ.imp ψ)).filter (· ∉ S) =
      (unboxedVarListILM φ).filter (· ∉ S) := by simp [unboxedVarListILM, hnil]
  rw [propEval_iff, beq_iff_eq, Bool.eq_iff_iff]
  simp only [forallOutS, existsOutS, hl, propEval_foldr_preInterpolantStepILM,
    propEval_imp_eq_true_iff, propEval_foldr_existsStepILM]
  constructor
  · rintro h ⟨v', hv', hφ⟩
    simpa [propEval_eq_of_isPurelyModalILM hψ v v' r] using h v' hv' hφ
  · intro h v' hv' hφ
    simpa [propEval_eq_of_isPurelyModalILM hψ v' v r] using h ⟨v', hv', hφ⟩

lemma derivesCL_existsOutS_neg_neg_iff [DecidableEq P] (S : Finset P)
    (φ : InterpretabilityFormula P) :
    DerivesCL ∅ ((existsOutS S (φ.neg.neg)).iff (existsOutS S φ).neg.neg) := by
  refine (derivesCL_iff_propEval ∅ _).mpr fun v r _ ↦ ?_
  have hl : (unboxedVarListILM φ.neg.neg).filter (· ∉ S) =
      (unboxedVarListILM φ).filter (· ∉ S) := by simp [unboxedVarListILM, neg_def]
  rw [propEval_iff, beq_iff_eq, Bool.eq_iff_iff]
  simp only [existsOutS, hl, propEval_neg, Bool.not_not, propEval_foldr_existsStepILM]

private lemma mem_unboxedVarListILM_substUnboxedVarILM_of_ne [DecidableEq P] {a p : P}
    (hne : p ≠ a) (θ φ : InterpretabilityFormula P)
    (hp : p ∈ unboxedVarListILM φ) : p ∈ unboxedVarListILM (substUnboxedVarILM a θ φ) := by
  induction φ with
  | var q =>
    simp only [unboxedVarListILM_var, List.mem_singleton] at hp; subst hp
    simp [substUnboxedVarILM, hne]
  | bot | rhd _ _ => simp at hp
  | imp α β ih₁ ih₂ =>
    simp only [unboxedVarListILM_imp, List.mem_append, substUnboxedVarILM] at hp ⊢
    exact hp.elim (fun h ↦ Or.inl (ih₁ h)) (fun h ↦ Or.inr (ih₂ h))

private lemma mem_unboxedVarListILM_foldr_preInterpolantStepILM [DecidableEq P]
    (l : List P) (φ : InterpretabilityFormula P) {p : P} (hp : p ∈ unboxedVarListILM φ)
    (hpl : p ∉ l) : p ∈ unboxedVarListILM (l.foldr preInterpolantStepILM φ) := by
  induction l with
  | nil => exact hp
  | cons a l ih =>
    simp only [List.foldr_cons, preInterpolantStepILM, and_def, neg_def, unboxedVarListILM,
      List.mem_append, List.not_mem_nil, or_false]
    have hne : p ≠ a := fun h ↦ hpl (by simp [h])
    exact Or.inl (mem_unboxedVarListILM_substUnboxedVarILM_of_ne hne top _
      (ih (fun hm ↦ hpl (by simp [hm]))))

lemma derivesCL_preInterpolantILM_forallOutS_iff [DecidableEq P] {S : Finset P}
    {φ : InterpretabilityFormula P} (hφ : vars φ ⊆ S) (θ : InterpretabilityFormula P) :
    DerivesCL ∅ ((preInterpolantILM (φ.imp θ)).iff
      (preInterpolantILM (φ.imp (forallOutS S θ)))) := by
  refine (derivesCL_iff_propEval ∅ _).mpr fun v r _ ↦ ?_
  rw [propEval_iff, beq_iff_eq, Bool.eq_iff_iff]
  simp only [preInterpolantILM, propEval_foldr_preInterpolantStepILM, propEval_imp_eq_true_iff,
    forallOutS]
  constructor
  · intro h v' hv' hφv' v'' hv''
    have hv''_agree : ∀ p, p ∉ unboxedVarListILM (φ.imp θ) → v'' p = v p := fun p hp ↦ by
      simp only [unboxedVarListILM, List.mem_append, not_or] at hp
      by_cases hpS : p ∈ S
      · have h1 : p ∉ unboxedVarListILM (φ.imp (forallOutS S θ)) := by
          simp only [unboxedVarListILM, List.mem_append, not_or]
          refine ⟨hp.1, fun hmem ↦ hp.2 (unboxedVarListILM_foldr_preInterpolantStepILM
            ((unboxedVarListILM θ).filter (· ∉ S)) θ p hmem).1⟩
        exact (hv'' p (fun hm ↦
          of_decide_eq_true (List.mem_filter.mp hm).2 hpS)).trans (hv' p h1)
      · have hv''f : v'' p = v' p := hv'' p (fun hmem ↦ hp.2 (List.mem_filter.mp hmem).1)
        have h1 : p ∉ unboxedVarListILM (φ.imp (forallOutS S θ)) := by
          simp only [unboxedVarListILM, List.mem_append, not_or]
          refine ⟨fun hmem ↦ hpS (hφ (unboxedVarListILM_subset_vars φ p hmem)), fun hmem ↦ ?_⟩
          exact hp.2 (unboxedVarListILM_foldr_preInterpolantStepILM
            ((unboxedVarListILM θ).filter (· ∉ S)) θ p hmem).1
        exact hv''f.trans (hv' p h1)
    have hφv'' : propEval v'' r φ = true := by
      rw [← hφv']
      exact propEval_eq_of_eq_on_unboxedVarListILM φ (fun p hp ↦ hv'' p fun hmem ↦
        absurd (hφ (unboxedVarListILM_subset_vars φ p hp))
          (of_decide_eq_true (List.mem_filter.mp hmem).2)) r
    exact h v'' hv''_agree hφv''
  · intro h v' hv' hφv'
    let v'' : P → Bool := fun p ↦ if p ∈ S then v' p else v p
    have hv''_agree : ∀ p, p ∉ unboxedVarListILM (φ.imp (forallOutS S θ)) → v'' p = v p :=
      fun p hp ↦ by
      simp only [unboxedVarListILM, List.mem_append, not_or] at hp
      dsimp only [v'']
      split_ifs with hpS
      · refine hv' p ?_
        simp only [unboxedVarListILM, List.mem_append, not_or]
        refine ⟨hp.1, fun hmem ↦ hp.2 (mem_unboxedVarListILM_foldr_preInterpolantStepILM
          ((unboxedVarListILM θ).filter (· ∉ S)) θ hmem ?_)⟩
        intro hflt
        exact of_decide_eq_true (List.mem_filter.mp hflt).2 hpS
      · rfl
    have hφv'' : propEval v'' r φ = true := by
      rw [← hφv']
      exact propEval_eq_of_eq_on_unboxedVarListILM φ (fun p hp ↦ by
        simp [v'', hφ (unboxedVarListILM_subset_vars φ p hp)]) r
    have h1 := h v'' hv''_agree hφv''
    let u' : P → Bool := fun p ↦
      if p ∈ S then v' p else if p ∈ unboxedVarListILM θ then v' p else v p
    have hu' : ∀ p, p ∉ (unboxedVarListILM θ).filter (· ∉ S) → u' p = v'' p := fun p hp ↦ by
      dsimp only [u', v'']
      by_cases hpS : p ∈ S
      · simp [hpS]
      · by_cases hmem : p ∈ unboxedVarListILM θ
        · exact False.elim (hp (List.mem_filter.mpr ⟨hmem, decide_eq_true hpS⟩))
        · simp [hpS, hmem]
    have hθ := h1 u' hu'
    rw [← hθ]
    exact propEval_eq_of_eq_on_unboxedVarListILM θ (fun p hp ↦ by
      dsimp only [u']; split_ifs <;> simp_all) r

/-- Computable union of propositional variables occurring in a list of `L_▷` formulas. -/
@[expose] def listVarsFinset [DecidableEq P] (l : List (InterpretabilityFormula P)) : Finset P :=
  l.foldr (fun φ s ↦ vars φ ∪ s) ∅

lemma vars_subset_listVarsFinset_of_mem [DecidableEq P] {l : List (InterpretabilityFormula P)}
    {φ : InterpretabilityFormula P} (hφ : φ ∈ l) : vars φ ⊆ listVarsFinset l := by
  induction l with
  | nil => simp at hφ
  | cons a t ih =>
    simp only [listVarsFinset, List.foldr_cons]
    rcases List.mem_cons.mp hφ with rfl | hmem
    · exact Finset.subset_union_left
    · exact (ih hmem).trans Finset.subset_union_right

lemma vars_conjList_subset [DecidableEq P] {l : List (InterpretabilityFormula P)} {S : Finset P}
    (hl : ∀ φ ∈ l, vars φ ⊆ S) : vars (conjList l) ⊆ S := by
  induction l with
  | nil => simp [conjList_nil]
  | cons a t ih =>
    simp only [conjList_cons, vars_and]
    exact Finset.union_subset (hl a (by simp)) (ih fun φ hφ ↦ hl φ (by simp [hφ]))

lemma propEval_collapseM [DecidableEq P] (S : Finset P) (v : P → Bool)
    (r : InterpretabilityFormula P → InterpretabilityFormula P → Bool)
    (φ : InterpretabilityFormula P) :
    propEval v r (collapseM S φ) =
      propEval v (fun A B ↦ r (existsOutS S (collapseM S A)) (existsOutS S (collapseM S B)))
        φ := by
  induction φ with
  | var _ | bot => rfl
  | imp α β ih₁ ih₂ => simp only [collapseM, propEval_imp, ih₁, ih₂]
  | rhd A B => rfl

lemma isTautology_collapseM [DecidableEq P] (S : Finset P) {φ : InterpretabilityFormula P}
    (h : IsTautology φ) : IsTautology (collapseM S φ) :=
  (isTautology_iff_forall_propEval _).mpr fun v r ↦ by
    rw [propEval_collapseM]
    exact (isTautology_iff_forall_propEval φ).mp h v _

lemma vars_collapseM_subset_of_isPurelyModalILM [DecidableEq P] (S : Finset P)
    {φ : InterpretabilityFormula P} (hpm : IsPurelyModalILM φ) :
    vars (collapseM S φ) ⊆ S := fun q hq ↦
  (vars_subset_of_rhdVarsSubset (rhdVarsSubset_collapseM S φ) q hq).elim id fun hu ↦ by
    exfalso
    have hnil := unboxedVarListILM_eq_nil_of_isPurelyModalILM
      ((isPurelyModalILM_collapseM_iff S φ).mpr hpm)
    rw [hnil] at hu
    simp at hu

lemma isTautology_neg_existsOutS_collapseM_neg [DecidableEq P] (S : Finset P)
    {χ : InterpretabilityFormula P} (ht : IsTautology χ) :
    IsTautology (existsOutS S (collapseM S χ.neg)).neg :=
  (isTautology_iff_forall_propEval _).mpr fun v r ↦ by
    rw [propEval_neg]
    cases hη : propEval v r (existsOutS S (collapseM S χ.neg))
    · rfl
    · exfalso
      obtain ⟨v', _, hv'⟩ := (propEval_foldr_existsStepILM _ _ v r).mp hη
      have ht' := (isTautology_iff_forall_propEval _).mp (isTautology_collapseM S ht) v' r
      have hneg : propEval v' r (collapseM S χ.neg) = false := by
        simp only [neg_def, collapseM_imp, collapseM_bot, propEval_imp, propEval_bot, ht']; rfl
      rw [hv'] at hneg; cases hneg

lemma collapseM_eq_self_of_rhdVarsSubset [DecidableEq P] {S : Finset P}
    {φ : InterpretabilityFormula P} (h : rhdVarsSubset S φ) : collapseM S φ = φ := by
  induction φ with
  | var _ | bot => rfl
  | imp α β ih₁ ih₂ => simp only [collapseM, ih₁ h.1, ih₂ h.2]
  | rhd A B =>
    simp only [collapseM, collapseM_eq_self_of_vars_subset h.1,
      collapseM_eq_self_of_vars_subset h.2, existsOutS_eq_self_of_vars_subset h.1,
      existsOutS_eq_self_of_vars_subset h.2]

lemma collapseM_idem [DecidableEq P] (S : Finset P) (φ : InterpretabilityFormula P) :
    collapseM S (collapseM S φ) = collapseM S φ :=
  collapseM_eq_self_of_rhdVarsSubset (rhdVarsSubset_collapseM S φ)

lemma derivesILM_rhd_congr_empty {A A' B B' : InterpretabilityFormula P}
    (hA : DerivesILM ∅ (A.iff A')) (hB : DerivesILM ∅ (B.iff B')) :
    DerivesILM ∅ ((A.rhd B).iff (A'.rhd B')) :=
  derivesILM_rhd_congr_ctx hA.nec hB.nec

lemma derivesILM_collapseM_diamond_iff [DecidableEq P] (S : Finset P)
    (E : InterpretabilityFormula P) :
    DerivesILM ∅ ((collapseM S E.diamond).iff (existsOutS S (collapseM S E)).diamond) := by
  rw [diamond_def, box_def, diamond_def, box_def]
  have hbot : existsOutS S (collapseM S (bot : InterpretabilityFormula P)) = bot := rfl
  change DerivesILM ∅
    ((((existsOutS S (collapseM S E.neg.neg)).rhd
        (existsOutS S (collapseM S bot))).neg).iff
      (((existsOutS S (collapseM S E)).neg.neg.rhd bot).neg))
  rw [hbot]
  have h1 : DerivesILM ∅
      ((existsOutS S (collapseM S E.neg.neg)).iff (existsOutS S (collapseM S E)).neg.neg) := by
    have heq : collapseM S E.neg.neg = (collapseM S E).neg.neg := rfl
    rw [heq]
    exact (derivesCL_existsOutS_neg_neg_iff S (collapseM S E)).toILM
  have hbotIff : DerivesILM ∅ ((bot : InterpretabilityFormula P).iff bot) :=
    .taut 0 ((isTautology_iff_forall_propEval _).mpr fun _ _ ↦ by simp)
  have hrhd := derivesILM_rhd_congr_empty h1 hbotIff
  exact .mp (.taut 0 ((isTautology_iff_forall_propEval _).mpr fun v r ↦ by
    simp only [propEval_imp, propEval_iff, propEval_neg]
    cases propEval v r ((existsOutS S (collapseM S E.neg.neg)).rhd bot) <;>
      cases propEval v r ((existsOutS S (collapseM S E)).neg.neg.rhd bot) <;> rfl)) hrhd

lemma derivesILM_subst {Q : Type*} (σ : P → InterpretabilityFormula Q)
    {φ : InterpretabilityFormula P} (h : DerivesILM ∅ φ) : DerivesILM ∅ (φ.subst σ) := by
  have h' : DerivesILM (subst σ '' (∅ : Set (InterpretabilityFormula P))) (φ.subst σ) := by
    induction h with
    | hyp hmem => exact .hyp ⟨_, hmem, rfl⟩
    | taut n ht =>
      rw [subst_boxIter]
      exact .taut n ((isTautology_iff_forall_propEval _).mpr fun v r ↦ by
        have hp : ∀ ψ : InterpretabilityFormula P,
            propEval v r (ψ.subst σ) = propEval (fun p ↦ propEval v r (σ p))
              (fun A B ↦ r (A.subst σ) (B.subst σ)) ψ := fun ψ ↦ by
          induction ψ with
          | var _ | bot | rhd _ _ => rfl
          | imp _ _ ih₁ ih₂ => simp only [subst_imp, propEval_imp, ih₁, ih₂]
        rw [hp]
        exact (isTautology_iff_forall_propEval _).mp ht _ _)
    | axK n α β => simp only [subst_boxIter, subst_imp, subst_box]; exact .axK n _ _
    | ax4 α => simp only [subst_imp, subst_box]; exact .ax4 _
    | axBox4 α => simp only [subst_box, subst_imp]; exact .axBox4 _
    | axLoeb α => simp only [subst_imp, subst_box]; exact .axLoeb _
    | axBoxLoeb α => simp only [subst_box, subst_imp]; exact .axBoxLoeb _
    | axJ1 α β => simp only [subst_imp, subst_box, subst_rhd]; exact .axJ1 _ _
    | axBoxJ1 α β => simp only [subst_box, subst_imp, subst_rhd]; exact .axBoxJ1 _ _
    | axJ2 α β γ => simp only [subst_imp, subst_and, subst_rhd]; exact .axJ2 _ _ _
    | axBoxJ2 α β γ => simp only [subst_box, subst_imp, subst_and, subst_rhd]; exact .axBoxJ2 _ _ _
    | axJ3 α β γ => simp only [subst_imp, subst_and, subst_or, subst_rhd]; exact .axJ3 _ _ _
    | axBoxJ3 α β γ =>
      simp only [subst_box, subst_imp, subst_and, subst_or, subst_rhd]; exact .axBoxJ3 _ _ _
    | axJ5 α => simp only [subst_rhd, subst_diamond]; exact .axJ5 _
    | axBoxJ5 α => simp only [subst_box, subst_rhd, subst_diamond]; exact .axBoxJ5 _
    | axM α β γ => simp only [subst_imp, subst_rhd, subst_and, subst_box]; exact .axM _ _ _
    | axBoxM α β γ =>
      simp only [subst_box, subst_imp, subst_rhd, subst_and]; exact .axBoxM _ _ _
    | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  simpa using h'

lemma derivesCL_conjList_intro_ILM {Γ : Set (InterpretabilityFormula P)}
    {l : List (InterpretabilityFormula P)} (h : ∀ ψ ∈ l, DerivesCL Γ ψ) :
    DerivesCL Γ (conjList l) :=
  (derivesCL_iff_propEval Γ (conjList l)).mpr fun v r hΓ ↦ by
    rw [propEval_conjList_ILM, List.all_eq_true]
    exact fun ψ hψ ↦ (h ψ hψ).sound v r hΓ

lemma derivesCL_and_conjList_mem_ILM {l : List (InterpretabilityFormula P)}
    {ψ : InterpretabilityFormula P} (hψ : ψ ∈ l) (χ : InterpretabilityFormula P) :
    DerivesCL ∅ (((conjList l).and χ).imp ψ) :=
  (derivesCL_iff_propEval ∅ _).mpr fun v r _ ↦ by
    simp only [propEval_imp, propEval_and, propEval_conjList_ILM, Bool.or_eq_true,
      Bool.not_eq_true']
    by_cases h : (l.all (propEval v r) && propEval v r χ) = true
    · exact Or.inr (List.all_eq_true.mp ((Bool.and_eq_true _ _).mp h).1 ψ hψ)
    · exact Or.inl (Bool.eq_false_iff.mpr h)

lemma derivesCL_exists_conjList_ILM {Γ : Set (InterpretabilityFormula P)}
    {φ : InterpretabilityFormula P} (h : DerivesCL Γ φ) :
    ∃ l : List (InterpretabilityFormula P),
      (∀ ψ ∈ l, ψ ∈ Γ) ∧ DerivesCL ∅ ((conjList l).imp φ) := by
  obtain ⟨Δ, hΔ, hd⟩ := (derivesCL_iff_exists_finset Γ φ).mp h
  refine ⟨Δ.toList, fun ψ hψ ↦ hΔ (Finset.mem_toList.mp hψ),
    (derivesCL_iff_propEval ∅ _).mpr fun v r _ ↦ ?_⟩
  rw [propEval_imp_eq_true_iff, propEval_conjList_ILM, List.all_eq_true]
  intro hAll
  exact hd.sound v r fun ψ hψ ↦ hAll ψ (Finset.mem_toList.mpr hψ)

/-- Restrict an `L_▷` formula to the subtype `{p // p ∈ S}` by mapping variables outside `S`
to `⊥`. -/
@[expose] def restrictFormula [DecidableEq P] (S : Finset P) :
    InterpretabilityFormula P → InterpretabilityFormula {p : P // p ∈ S}
  | .var p => if hp : p ∈ S then .var ⟨p, hp⟩ else .bot
  | .bot => .bot
  | .imp α β => (restrictFormula S α).imp (restrictFormula S β)
  | .rhd A B => (restrictFormula S A).rhd (restrictFormula S B)

@[simp] lemma restrictFormula_var_of_mem [DecidableEq P] {S : Finset P} {p : P} (hp : p ∈ S) :
    restrictFormula S (var p) = var ⟨p, hp⟩ := by simp [restrictFormula, hp]
@[simp] lemma restrictFormula_var_of_not_mem [DecidableEq P] {S : Finset P} {p : P} (hp : p ∉ S) :
    restrictFormula S (var p) = bot := by simp [restrictFormula, hp]
@[simp, grind =] lemma restrictFormula_bot [DecidableEq P] (S : Finset P) :
    restrictFormula S (bot : InterpretabilityFormula P) = bot := rfl
@[simp, grind =] lemma restrictFormula_imp [DecidableEq P] (S : Finset P)
    (α β : InterpretabilityFormula P) :
    restrictFormula S (imp α β) = (restrictFormula S α).imp (restrictFormula S β) := rfl
@[simp, grind =] lemma restrictFormula_rhd [DecidableEq P] (S : Finset P)
    (A B : InterpretabilityFormula P) :
    restrictFormula S (rhd A B) = (restrictFormula S A).rhd (restrictFormula S B) := rfl

lemma restrictFormula_subst_val [DecidableEq P] (S : Finset P)
    (ψ : InterpretabilityFormula {p : P // p ∈ S}) :
    restrictFormula S (ψ.subst fun p ↦ .var p.1) = ψ := by
  induction ψ with
  | var p => simp
  | bot => rfl
  | imp α β ih₁ ih₂ => simp [ih₁, ih₂]
  | rhd A B ihA ihB => simp [ihA, ihB]

lemma subst_val_restrictFormula [DecidableEq P] {S : Finset P} {φ : InterpretabilityFormula P}
    (h : vars φ ⊆ S) : (restrictFormula S φ).subst (fun p ↦ .var p.1) = φ := by
  induction φ with
  | var p =>
    have hp : p ∈ S := h (by simp)
    simp [hp]
  | bot => rfl
  | imp α β ih₁ ih₂ =>
    simp [ih₁ (Finset.union_subset_left h), ih₂ (Finset.union_subset_right h)]
  | rhd A B ihA ihB =>
    simp [ihA (Finset.union_subset_left h), ihB (Finset.union_subset_right h)]

lemma isPurelyModalILM_restrictFormula [DecidableEq P] (S : Finset P)
    {φ : InterpretabilityFormula P} (h : IsPurelyModalILM φ) :
    IsPurelyModalILM (restrictFormula S φ) := by
  induction φ with
  | var _ => exact False.elim h
  | bot | rhd _ _ => trivial
  | imp _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩

lemma restrictFormula_conjList [DecidableEq P] (S : Finset P)
    (l : List (InterpretabilityFormula P)) :
    restrictFormula S (conjList l) = conjList (l.map (restrictFormula S)) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [conjList_cons, List.map_cons, and_def, neg_def, restrictFormula, ih]

lemma derivesCL_restrictFormula [DecidableEq P] (S : Finset P) {φ : InterpretabilityFormula P}
    (h : DerivesCL ∅ φ) : DerivesCL ∅ (restrictFormula S φ) :=
  (derivesCL_iff_propEval ∅ _).mpr fun v r _ ↦ by
    have hp : ∀ ψ : InterpretabilityFormula P,
        propEval v r (restrictFormula S ψ) =
          propEval (fun p ↦ if hp : p ∈ S then v ⟨p, hp⟩ else false)
            (fun A B ↦ r (restrictFormula S A) (restrictFormula S B)) ψ := fun ψ ↦ by
      induction ψ with
      | var p => by_cases hp : p ∈ S <;> simp [restrictFormula, hp]
      | bot | rhd _ _ => rfl
      | imp _ _ ih₁ ih₂ => simp only [restrictFormula, propEval_imp, ih₁, ih₂]
    rw [hp]
    exact h.sound _ _ (fun _ hm ↦ hm.elim)

lemma isClassicILM_iff_mp {T : PropTheory (InterpretabilityFormula P)} (hcl : T.IsClassicILM)
    {A B : InterpretabilityFormula P} (hA : T.Proves A) (hIff : T.Proves (A.iff B)) :
    T.Proves B :=
  hcl.proves_of_derivesCL (Γ := {A, A.iff B})
    ((derivesCL_iff_propEval _ _).mpr fun v r hΓ ↦ by
      have e1 := hΓ A (by simp)
      have e2 := hΓ (A.iff B) (by simp)
      simp only [propEval_iff] at e2
      cases h1 : propEval v r A <;> cases h2 : propEval v r B <;> simp_all)
    (fun _ hm ↦ hm.elim (fun h ↦ h ▸ hA) (fun h ↦ h ▸ hIff))

lemma isClassicILM_iff_mpr {T : PropTheory (InterpretabilityFormula P)} (hcl : T.IsClassicILM)
    {A B : InterpretabilityFormula P} (hB : T.Proves B) (hIff : T.Proves (A.iff B)) :
    T.Proves A :=
  hcl.proves_of_derivesCL (Γ := {B, A.iff B})
    ((derivesCL_iff_propEval _ _).mpr fun v r hΓ ↦ by
      have e1 := hΓ B (by simp)
      have e2 := hΓ (A.iff B) (by simp)
      simp only [propEval_iff] at e2
      cases h1 : propEval v r A <;> cases h2 : propEval v r B <;> simp_all)
    (fun _ hm ↦ hm.elim (fun h ↦ h ▸ hB) (fun h ↦ h ▸ hIff))

lemma isClassicILM_iff_trans {T : PropTheory (InterpretabilityFormula P)} (hcl : T.IsClassicILM)
    {A B C : InterpretabilityFormula P}
    (h1 : T.Proves (A.iff B)) (h2 : T.Proves (B.iff C)) : T.Proves (A.iff C) :=
  hcl.proves_of_derivesCL (Γ := {A.iff B, B.iff C})
    ((derivesCL_iff_propEval _ _).mpr fun v r hΓ ↦ by
      have e1 := hΓ (A.iff B) (by simp)
      have e2 := hΓ (B.iff C) (by simp)
      simp only [propEval_iff] at e1 e2 ⊢
      cases hA : propEval v r A <;> cases hB : propEval v r B <;>
        cases hC : propEval v r C <;> simp_all)
    (fun _ hm ↦ hm.elim (fun h ↦ h ▸ h1) (fun h ↦ h ▸ h2))

lemma isClassicILM_iff_imp_congr {T : PropTheory (InterpretabilityFormula P)} (hcl : T.IsClassicILM)
    {A A' B B' : InterpretabilityFormula P}
    (hA : T.Proves (A.iff A')) (hB : T.Proves (B.iff B')) :
    T.Proves ((A.imp B).iff (A'.imp B')) :=
  hcl.proves_of_derivesCL (Γ := {A.iff A', B.iff B'})
    ((derivesCL_iff_propEval _ _).mpr fun v r hΓ ↦ by
      have e1 := hΓ (A.iff A') (by simp)
      have e2 := hΓ (B.iff B') (by simp)
      simp only [propEval_iff, propEval_imp] at e1 e2 ⊢
      cases h1 : propEval v r A <;> cases h2 : propEval v r A' <;>
        cases h3 : propEval v r B <;> cases h4 : propEval v r B' <;> simp_all)
    (fun _ hm ↦ hm.elim (fun h ↦ h ▸ hA) (fun h ↦ h ▸ hB))

lemma isClassicILM_iff_symm {T : PropTheory (InterpretabilityFormula P)} (hcl : T.IsClassicILM)
    {A B : InterpretabilityFormula P} (h : T.Proves (A.iff B)) : T.Proves (B.iff A) :=
  hcl.proves_of_derivesCL (Γ := {A.iff B})
    ((derivesCL_iff_propEval _ _).mpr fun v r hΓ ↦ by
      have e := hΓ (A.iff B) (by simp)
      simp only [propEval_iff] at e ⊢
      cases h1 : propEval v r A <;> cases h2 : propEval v r B <;> simp_all)
    (fun _ hm ↦ by rw [Set.mem_singleton_iff] at hm; subst hm; exact h)

lemma isClassicILM_imp_of_iff {T : PropTheory (InterpretabilityFormula P)} (hcl : T.IsClassicILM)
    {A A' B B' : InterpretabilityFormula P}
    (hImp : T.Proves (A.imp B)) (hA : T.Proves (A.iff A')) (hB : T.Proves (B.iff B')) :
    T.Proves (A'.imp B') :=
  isClassicILM_iff_mp hcl hImp (isClassicILM_iff_imp_congr hcl hA hB)

/-- Atom-elimination equivalence for `Preserves (PiSet P)` under a theory satisfying
`forallOutS S (collapseM S ·)`. -/
lemma preserves_piSet_iff_existsOutS_collapseM [DecidableEq P]
    {T : PropTheory (InterpretabilityFormula P)} (hcl : T.IsClassicILM)
    (hILM : ∀ χ : InterpretabilityFormula P, DerivesILM ∅ χ → T.Proves χ)
    {S : Finset P} (hEq : ∀ ψ : InterpretabilityFormula P,
      T.Proves ψ ↔ T.Proves (forallOutS S (collapseM S ψ)))
    (A B : InterpretabilityFormula P) :
    Preserves (PiSet P) T A B ↔
      Preserves (PiSet P) T (existsOutS S (collapseM S A)) (existsOutS S (collapseM S B)) := by
  have hSelf : ∀ φ : InterpretabilityFormula P, T.Proves (φ.iff (collapseM S φ)) := fun φ ↦ by
    refine (hEq (φ.iff (collapseM S φ))).mpr (hcl.2 _ ?_)
    refine (isTautology_iff_forall_propEval _).mpr fun v r ↦ ?_
    rw [forallOutS, (propEval_foldr_preInterpolantStepILM _ _ v r).mpr fun v' _ ↦ ?_]
    change propEval v' r ((collapseM S φ).iff (collapseM S (collapseM S φ))) = true
    rw [collapseM_idem, propEval_iff]
    cases propEval v' r (collapseM S φ) <;> rfl
  have hDiam : ∀ E : InterpretabilityFormula P,
      T.Proves (E.diamond.iff (existsOutS S (collapseM S E)).diamond) := fun E ↦
    isClassicILM_iff_trans hcl (hSelf E.diamond)
      (hILM _ (derivesILM_collapseM_diamond_iff S E))
  have hImpCollapse : ∀ X E : InterpretabilityFormula P,
      T.Proves (X.imp E.diamond) ↔
        T.Proves ((existsOutS S (collapseM S X)).imp (existsOutS S (collapseM S E)).diamond) :=
    fun X E ↦ by
    have hX₀ := hSelf X
    have hE' := hDiam E
    have h1 : T.Proves (X.imp E.diamond) ↔
        T.Proves ((collapseM S X).imp (existsOutS S (collapseM S E)).diamond) :=
      ⟨fun hp ↦ isClassicILM_imp_of_iff hcl hp hX₀ hE', fun hp ↦
        isClassicILM_imp_of_iff hcl hp (isClassicILM_iff_symm hcl hX₀)
          (isClassicILM_iff_symm hcl hE')⟩
    have hvarsE' : vars (existsOutS S (collapseM S E)).diamond ⊆ S := by
      rw [diamond_def, box_def, vars_neg, vars_rhd, vars_neg, vars_neg, vars_bot,
        Finset.union_empty]
      exact vars_existsOutS_collapseM_subset S E
    have hCol : collapseM S ((collapseM S X).imp (existsOutS S (collapseM S E)).diamond) =
        (collapseM S X).imp (existsOutS S (collapseM S E)).diamond := by
      change (collapseM S (collapseM S X)).imp
          (collapseM S (existsOutS S (collapseM S E)).diamond) = _
      rw [collapseM_idem, collapseM_eq_self_of_vars_subset hvarsE']
    have hclIff : T.Proves
        ((forallOutS S ((collapseM S X).imp (existsOutS S (collapseM S E)).diamond)).iff
          ((existsOutS S (collapseM S X)).imp (existsOutS S (collapseM S E)).diamond)) :=
      hcl.proves_of_derivesCL (derivesCL_forallOutS_imp_iff_existsOutS_imp S (by simp))
        (fun _ hm ↦ hm.elim)
    have h2 : T.Proves ((collapseM S X).imp (existsOutS S (collapseM S E)).diamond) ↔
        T.Proves ((existsOutS S (collapseM S X)).imp (existsOutS S (collapseM S E)).diamond) := by
      rw [hEq ((collapseM S X).imp (existsOutS S (collapseM S E)).diamond), hCol]
      exact ⟨fun hp ↦ isClassicILM_iff_mp hcl hp hclIff,
        fun hp ↦ isClassicILM_iff_mpr hcl hp hclIff⟩
    exact h1.trans h2
  have hImpPrime : ∀ X E : InterpretabilityFormula P,
      T.Proves ((existsOutS S (collapseM S X)).imp E.diamond) ↔
        T.Proves ((existsOutS S (collapseM S X)).imp (existsOutS S (collapseM S E)).diamond) :=
    fun X E ↦ by
    have hIffX : T.Proves
        ((existsOutS S (collapseM S X)).iff (existsOutS S (collapseM S X))) :=
      hcl.proves_of_propEval fun v r ↦ by simp [propEval_iff]
    have hE' := hDiam E
    exact ⟨fun hp ↦ isClassicILM_imp_of_iff hcl hp hIffX hE',
      fun hp ↦ isClassicILM_imp_of_iff hcl hp hIffX (isClassicILM_iff_symm hcl hE')⟩
  rw [preserves_piSet_iff, preserves_piSet_iff]
  constructor
  · intro h E hBE'
    rw [hImpPrime] at hBE' ⊢
    exact (hImpCollapse A E).mp (h E ((hImpCollapse B E).mpr hBE'))
  · intro h E hBE
    rw [hImpCollapse] at hBE ⊢
    exact (hImpPrime A E).mp (h E ((hImpPrime B E).mpr hBE))

lemma isClassicILM_diamond_iff_of_iff {T : PropTheory (InterpretabilityFormula P)}
    (hcl : T.IsClassicILM) (hnec : T.HasNecILM)
    (hK : ∀ α β : InterpretabilityFormula P, T.Proves ((box (α.imp β)).imp ((box α).imp (box β))))
    {α β : InterpretabilityFormula P} (hiff : T.Proves (α.iff β)) :
    T.Proves (α.diamond.iff β.diamond) := by
  have hdn : ∀ {x y : InterpretabilityFormula P},
      T.Proves (x.imp y) → T.Proves (x.diamond.imp y.diamond) := fun {x y} hxy ↦ by
    have hcontra : T.Proves (y.neg.imp x.neg) :=
      hcl.proves_of_derivesCL (Γ := {x.imp y})
        ((derivesCL_iff_propEval _ _).mpr fun v r hΓ ↦ by
          have e := hΓ (x.imp y) (by simp)
          simp only [propEval_imp, propEval_neg] at e ⊢
          cases h1 : propEval v r x <;> cases h2 : propEval v r y <;> simp_all)
        (fun _ hm ↦ by rw [Set.mem_singleton_iff] at hm; subst hm; exact hxy)
    have hbm := hcl.1 _ _ (hK y.neg x.neg) (hnec _ hcontra)
    exact hcl.proves_of_derivesCL (Γ := {(box y.neg).imp (box x.neg)})
      ((derivesCL_iff_propEval _ _).mpr fun v r hΓ ↦ by
        have e := hΓ ((box y.neg).imp (box x.neg)) (by simp)
        rw [diamond_def, diamond_def]
        simp only [propEval_imp, propEval_neg] at e ⊢
        cases h1 : propEval v r (box y.neg) <;> cases h2 : propEval v r (box x.neg) <;> simp_all)
      (fun _ hm ↦ by rw [Set.mem_singleton_iff] at hm; subst hm; exact hbm)
  have hαβ : T.Proves (α.imp β) := hcl.proves_of_derivesCL (Γ := {α.iff β})
    ((derivesCL_iff_propEval _ _).mpr fun v r hΓ ↦ by
      have e := hΓ (α.iff β) (by simp)
      simp only [propEval_iff, propEval_imp] at e ⊢
      cases h1 : propEval v r α <;> cases h2 : propEval v r β <;> simp_all)
    (fun _ hm ↦ by rw [Set.mem_singleton_iff] at hm; subst hm; exact hiff)
  have hβα : T.Proves (β.imp α) := hcl.proves_of_derivesCL (Γ := {α.iff β})
    ((derivesCL_iff_propEval _ _).mpr fun v r hΓ ↦ by
      have e := hΓ (α.iff β) (by simp)
      simp only [propEval_iff, propEval_imp] at e ⊢
      cases h1 : propEval v r α <;> cases h2 : propEval v r β <;> simp_all)
    (fun _ hm ↦ by rw [Set.mem_singleton_iff] at hm; subst hm; exact hiff)
  have hd1 := hdn hαβ
  have hd2 := hdn hβα
  exact hcl.proves_of_derivesCL (Γ := {α.diamond.imp β.diamond, β.diamond.imp α.diamond})
    ((derivesCL_iff_propEval _ _).mpr fun v r hΓ ↦ by
      have e1 := hΓ (α.diamond.imp β.diamond) (by simp)
      have e2 := hΓ (β.diamond.imp α.diamond) (by simp)
      simp only [propEval_iff, propEval_imp] at e1 e2 ⊢
      cases h1 : propEval v r α.diamond <;> cases h2 : propEval v r β.diamond <;> simp_all)
    (fun _ hm ↦ hm.elim (fun h ↦ h ▸ hd1) (fun h ↦ h ▸ hd2))

/-- Every finite converse well-founded `ILM` provability model with necessitation satisfies
`□^(Fintype.card W) ⊥`. -/
theorem valid_boxIter_card_bot_ILM {W : Type*} [Fintype W] {M : ILMProvabilityPreModel W P}
    (hM : M.IsProvabilityModel) (hNec : M.HasNec) (hCwf : IsConverseWellFounded M.rel) :
    M.Valid (boxIter (Fintype.card W) bot) := by
  have hstep : ∀ (k : ℕ) (w : W),
      (∀ l : List W, l.IsChain (relPlus M.rel) → l.head? = some w → l.length ≤ k) →
      M.Satisfies w (boxIter k bot) := fun k ↦ by
    induction k with
    | zero => exact fun w hlen ↦ False.elim (Nat.not_succ_le_zero 0
        (hlen [w] (List.isChain_singleton w) rfl))
    | succ k ih =>
      intro w hlen
      rw [boxIter_succ, ILMProvabilityPreModel.satisfies_box_iff_of_hasNec hM.1 hNec]
      refine fun u hwu ↦ hM.2 u _ (isPurelyModalILM_boxIter_bot k) ⟨w, hwu, fun v hwv ↦ ih v ?_⟩
      intro l hch hhd
      have hch' : (w :: l).IsChain (relPlus M.rel) := by
        cases l with
        | nil => exact List.isChain_singleton w
        | cons _ _ =>
          simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
          exact List.isChain_cons_cons.mpr ⟨hwv, hch⟩
      simpa using hlen (w :: l) hch' rfl
  exact fun w ↦ hstep (Fintype.card W) w fun _ hch _ ↦
    (KripkeFrame.isChain_nodup (R := relPlus M.rel) (fun _ _ _ ↦ relPlus_trans)
      hCwf.relPlus_irrefl hch).length_le_card

/-- Every accessible world's theory in a finite converse well-founded `ILM` provability model with
necessitation contains all theorems of $\mathbf{ILM}_{|W|} = \mathbf{ILM} + \Box^{|W|}\bot$. -/
theorem proves_ILMn_card_of_accessible {W : Type*} [Fintype W] {M : ILMProvabilityPreModel W P}
    (hM : M.IsProvabilityModel) (hNec : M.HasNec) (hCwf : IsConverseWellFounded M.rel)
    {u : W} (hu : M.Accessible u) {φ : InterpretabilityFormula P}
    (h : DerivesILM {boxIter (Fintype.card W) bot} φ) : (M.theory u).Proves φ := by
  have himp : DerivesILM ∅ ((boxIter (Fintype.card W) bot).imp φ) :=
    (derivesILM_imp_iff ∅ _ _).mpr (by simpa using h)
  have h1 := proves_of_derivesILM_of_accessible hM hNec hCwf hu himp
  have h2 : (M.theory u).Proves (boxIter (Fintype.card W) bot) :=
    hM.2 u _ (isPurelyModalILM_boxIter_bot _)
      ((valid_boxIter_card_bot_ILM hM hNec hCwf).satisfiesPlus hu)
  exact (hM.1 u hu).1 _ _ h1 h2

/-- Finite reduction of `Π`-conservativity using an $\mathbf{ILM}_{|W|}$-representative list `X`
(`K-seman.tex:1857-1869`). -/
theorem preserves_piSet_iff_mem_list {W : Type*} [Fintype W] {M : ILMProvabilityPreModel W P}
    (hM : M.IsProvabilityModel) (hNec : M.HasNec) (hCwf : IsConverseWellFounded M.rel)
    {X : List (InterpretabilityFormula P)}
    (hX : ∀ φ : InterpretabilityFormula P,
      ∃ ψ ∈ X, DerivesILM {boxIter (Fintype.card W) bot} (φ.iff ψ))
    {u : W} (hu : M.Accessible u) (A B : InterpretabilityFormula P) :
    Preserves (PiSet P) (M.theory u) A B ↔
      ∀ E ∈ X, (M.theory u).Proves (B.imp E.diamond) → (M.theory u).Proves (A.imp E.diamond) := by
  rw [preserves_piSet_iff]
  refine ⟨fun h E _ ↦ h E, fun h E hBE ↦ ?_⟩
  obtain ⟨E', hE'X, hiff⟩ := hX E
  have hcl := hM.1 u hu
  have hiff_u : (M.theory u).Proves (E.iff E') :=
    proves_ILMn_card_of_accessible hM hNec hCwf hu hiff
  have hd : (M.theory u).Proves (E.diamond.iff E'.diamond) :=
    isClassicILM_diamond_iff_of_iff hcl (hNec u hu)
      (fun α β ↦ proves_of_derivesILM_of_accessible hM hNec hCwf hu (DerivesILM.axK 0 α β))
      hiff_u
  have hIffB := hcl.proves_of_propEval (φ := B.iff B) fun _ _ ↦ by simp [propEval_iff]
  have hIffA := hcl.proves_of_propEval (φ := A.iff A) fun _ _ ↦ by simp [propEval_iff]
  have hAE' := h E' hE'X (isClassicILM_imp_of_iff hcl hBE hIffB hd)
  exact isClassicILM_imp_of_iff hcl hAE' hIffA (isClassicILM_iff_symm hcl hd)

/-- Computable finite atom support of a bi-finite base model given `ax : W → List _`. -/
@[expose] def generatedILMFinitarySupport {W : Type*} [Fintype W] [DecidableEq P]
    (ax : W → List (InterpretabilityFormula P)) : Finset P :=
  Finset.univ.biUnion fun w ↦ listVarsFinset (ax w)

lemma vars_subset_generatedILMFinitarySupport {W : Type*} [Fintype W] [DecidableEq P]
    (ax : W → List (InterpretabilityFormula P)) {w : W} {φ : InterpretabilityFormula P}
    (hφ : φ ∈ ax w) : vars φ ⊆ generatedILMFinitarySupport ax :=
  (vars_subset_listVarsFinset_of_mem hφ).trans
    (Finset.subset_biUnion_of_mem (fun z ↦ listVarsFinset (ax z)) (Finset.mem_univ w))

/-- Computable finite set of $\mathbf{ILM}_{|W|}$-representatives computed from `(W, ax)` for an
arbitrary atom type `P` (Theorem `bases-ilm`, `K-seman.tex:1829-1872`). -/
@[expose] def generatedILMFinitaryReps {W : Type*} [Fintype W] [DecidableEq P]
    (ax : W → List (InterpretabilityFormula P)) : Finset (InterpretabilityFormula P) :=
  ilmnRepsFinset (generatedILMFinitarySupport ax) (Fintype.card W)

lemma isPurelyModalILM_subst_var {Q : Type*} (f : P → Q) {φ : InterpretabilityFormula P}
    (h : IsPurelyModalILM φ) : IsPurelyModalILM (φ.subst fun p ↦ .var (f p)) := by
  induction φ with
  | var _ => exact False.elim h
  | bot | rhd _ _ => trivial
  | imp _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩

lemma vars_subst_var_subset [DecidableEq P] {S : Finset P}
    (ψ : InterpretabilityFormula {p // p ∈ S}) :
    vars (ψ.subst fun p ↦ .var p.1) ⊆ S := by
  induction ψ with
  | var p => simp
  | bot => simp
  | imp _ _ ih₁ ih₂ => exact Finset.union_subset ih₁ ih₂
  | rhd _ _ ihA ihB => exact Finset.union_subset ihA ihB

lemma isTautology_subst {Q : Type*} (σ : P → InterpretabilityFormula Q)
    {φ : InterpretabilityFormula P} (h : IsTautology φ) : IsTautology (φ.subst σ) :=
  (isTautology_iff_forall_propEval _).mpr fun v r ↦ by
    have hp : ∀ ψ : InterpretabilityFormula P,
        propEval v r (ψ.subst σ) = propEval (fun p ↦ propEval v r (σ p))
          (fun A B ↦ r (A.subst σ) (B.subst σ)) ψ := fun ψ ↦ by
      induction ψ with
      | var _ | bot | rhd _ _ => rfl
      | imp _ _ ih₁ ih₂ => simp only [subst_imp, propEval_imp, ih₁, ih₂]
    rw [hp]
    exact (isTautology_iff_forall_propEval _).mp h _ _

end AtomEliminationILM

end Papers.arxiv_2510_06696
