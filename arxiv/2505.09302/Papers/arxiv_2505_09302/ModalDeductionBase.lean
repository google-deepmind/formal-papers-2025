module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Luis Castiglioni, Rodolfo C.
   Ertola-Biraben, "Rough sets semantics for the three-valued extension of first-order Priest's
   da Costa logic", arXiv:2505.09302v2, https://arxiv.org/abs/2505.09302. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2505_09302.Syntax

/-!
# Core Gentzen Natural Deduction for `I□₃` (Section 2.1)

Core inductive deduction relations `ModalFinDerives` and `ModalDerives` together with weakening,
cut, `lemma_BLB`, and `prop_SB_i`–`prop_SB_iii`. Re-exported publicly by
`Papers.arxiv_2505_09302.ModalDeduction`.
-/

public section

namespace Papers.arxiv_2505_09302

universe u v

/-! ### Gentzen natural deduction for `I□₃` (Section 2.1) -/

section IBox3Deduction
variable {Rel : ℕ+ → Type u} {Var : Type v} [DecidableEq Var] [Infinite Var]

/-- Finite-context Gentzen natural deduction derivability `Δ ⊢_□ α` for the modal logic
$\mathbf{I\Box_3}$ (`Section 2.1`, lines 357–393). -/
inductive ModalFinDerives : List (ModalFormula Rel Var) → ModalFormula Rel Var → Prop
  /-- Hypothesis rule `α ∈ Δ ⟹ Δ ⊢_□ α`. -/
  | hyp {Δ : List (ModalFormula Rel Var)} {α : ModalFormula Rel Var} (h : α ∈ Δ) :
      ModalFinDerives Δ α
  /-- Conjunction introduction `(∧I)`. -/
  | andIntro {Δ : List (ModalFormula Rel Var)} {α β : ModalFormula Rel Var} :
      ModalFinDerives Δ α → ModalFinDerives Δ β → ModalFinDerives Δ (.and α β)
  /-- Left conjunction elimination `(∧E_l)`. -/
  | andElimLeft {Δ : List (ModalFormula Rel Var)} {α β : ModalFormula Rel Var} :
      ModalFinDerives Δ (.and α β) → ModalFinDerives Δ α
  /-- Right conjunction elimination `(∧E_r)`. -/
  | andElimRight {Δ : List (ModalFormula Rel Var)} {α β : ModalFormula Rel Var} :
      ModalFinDerives Δ (.and α β) → ModalFinDerives Δ β
  /-- Left disjunction introduction `(∨I_l)`. -/
  | orIntroLeft {Δ : List (ModalFormula Rel Var)} {α β : ModalFormula Rel Var} :
      ModalFinDerives Δ α → ModalFinDerives Δ (.or α β)
  /-- Right disjunction introduction `(∨I_r)`. -/
  | orIntroRight {Δ : List (ModalFormula Rel Var)} {α β : ModalFormula Rel Var} :
      ModalFinDerives Δ β → ModalFinDerives Δ (.or α β)
  /-- Disjunction elimination `(∨E)`. -/
  | orElim {Δ : List (ModalFormula Rel Var)} {α β γ : ModalFormula Rel Var} :
      ModalFinDerives Δ (.or α β) → ModalFinDerives (α :: Δ) γ →
      ModalFinDerives (β :: Δ) γ → ModalFinDerives Δ γ
  /-- Intuitionistic negation introduction `(¬I)`. -/
  | negIntro {Δ : List (ModalFormula Rel Var)} {α : ModalFormula Rel Var} :
      ModalFinDerives (α :: Δ) .bot → ModalFinDerives Δ (.neg α)
  /-- Intuitionistic negation elimination `(¬E)`. -/
  | negElim {Δ : List (ModalFormula Rel Var)} {α : ModalFormula Rel Var} :
      ModalFinDerives Δ α → ModalFinDerives Δ (.neg α) → ModalFinDerives Δ .bot
  /-- Ex absurdo sequitur quodlibet `(EASQ)`. -/
  | easq {Δ : List (ModalFormula Rel Var)} {α : ModalFormula Rel Var} :
      ModalFinDerives Δ .bot → ModalFinDerives Δ α
  /-- Negated-necessity introduction `(¬□I)`: `⊢_□ α ∨ ¬□α`. -/
  | negBoxIntro {Δ : List (ModalFormula Rel Var)} {α : ModalFormula Rel Var} :
      ModalFinDerives Δ (.or α (.neg (.box α)))
  /-- Negated-necessity elimination `(¬□E)`: from `¬□α` and theorem `[] ⊢_□ α ∨ β`, derive `β`. -/
  | negBoxElim {Δ : List (ModalFormula Rel Var)} {α β : ModalFormula Rel Var} :
      ModalFinDerives Δ (.neg (.box α)) → ModalFinDerives [] (.or α β) → ModalFinDerives Δ β
  /-- Modal Stone rule `(□S)`: from `¬α`, derive `□¬α`. -/
  | boxS {Δ : List (ModalFormula Rel Var)} {α : ModalFormula Rel Var} :
      ModalFinDerives Δ (.neg α) → ModalFinDerives Δ (.box (.neg α))
  /-- Modal co-Stone rule `(□cS)`: from `¬□¬□α`, derive `□α`. -/
  | boxCS {Δ : List (ModalFormula Rel Var)} {α : ModalFormula Rel Var} :
      ModalFinDerives Δ (.neg (.box (.neg (.box α)))) → ModalFinDerives Δ (.box α)
  /-- Modal regularity rule `(□Reg)`: from `α` and `¬□α`, derive `β ∨ ¬β`. -/
  | boxReg {Δ : List (ModalFormula Rel Var)} {α β : ModalFormula Rel Var} :
      ModalFinDerives Δ α → ModalFinDerives Δ (.neg (.box α)) → ModalFinDerives Δ (.or β (.neg β))
  /-- Universal introduction `(∀I)` with cofinite freshness. -/
  | allIntro {Δ : List (ModalFormula Rel Var)} {x : Var} {α : ModalFormula Rel Var}
      (S : Finset Var) :
      (∀ y ∉ S, ModalFinDerives Δ (α.subst x y)) → ModalFinDerives Δ (.all x α)
  /-- Universal elimination `(∀E)`. -/
  | allElim {Δ : List (ModalFormula Rel Var)} {x y : Var} {α : ModalFormula Rel Var} :
      ModalFinDerives Δ (.all x α) → ModalFinDerives Δ (α.subst x y)
  /-- Existential introduction `(∃I)`. -/
  | exIntro {Δ : List (ModalFormula Rel Var)} {x y : Var} {α : ModalFormula Rel Var} :
      ModalFinDerives Δ (α.subst x y) → ModalFinDerives Δ (.ex x α)
  /-- Existential elimination `(∃E)` with cofinite freshness. -/
  | exElim {Δ : List (ModalFormula Rel Var)} {x : Var} {α γ : ModalFormula Rel Var}
      (S : Finset Var) :
      ModalFinDerives Δ (.ex x α) →
      (∀ y ∉ S, ModalFinDerives (α.subst x y :: Δ) γ) → ModalFinDerives Δ γ

/-- Set-context consequence relation `Γ ⊢_□ α` for $\mathbf{I\Box_3}$, defined by finite
compactness (`Section 2.2`, line 559). -/
@[expose] def ModalDerives (Γ : Set (ModalFormula Rel Var)) (α : ModalFormula Rel Var) : Prop :=
  ∃ Δ : List (ModalFormula Rel Var), (∀ φ ∈ Δ, φ ∈ Γ) ∧ ModalFinDerives Δ α

/-- Structural weakening for `ModalFinDerives`. -/
theorem ModalFinDerives.weaken {Δ₁ Δ₂ : List (ModalFormula Rel Var)}
    (hsub : ∀ φ ∈ Δ₁, φ ∈ Δ₂) {α : ModalFormula Rel Var} (h : ModalFinDerives Δ₁ α) :
    ModalFinDerives Δ₂ α := by
  induction h generalizing Δ₂ with
  | hyp hm => exact .hyp (hsub _ hm)
  | andIntro _ _ ih₁ ih₂ => exact .andIntro (ih₁ hsub) (ih₂ hsub)
  | andElimLeft _ ih => exact .andElimLeft (ih hsub)
  | andElimRight _ ih => exact .andElimRight (ih hsub)
  | orIntroLeft _ ih => exact .orIntroLeft (ih hsub)
  | orIntroRight _ ih => exact .orIntroRight (ih hsub)
  | orElim _ _ _ ih₁ ih₂ ih₃ =>
    exact .orElim (ih₁ hsub)
      (ih₂ fun _ h ↦ (List.mem_cons.mp h).elim (fun e ↦ e ▸ List.mem_cons_self)
        (fun hm ↦ List.mem_cons_of_mem _ (hsub _ hm)))
      (ih₃ fun _ h ↦ (List.mem_cons.mp h).elim (fun e ↦ e ▸ List.mem_cons_self)
        (fun hm ↦ List.mem_cons_of_mem _ (hsub _ hm)))
  | negIntro _ ih =>
    exact .negIntro (ih fun _ h ↦ (List.mem_cons.mp h).elim (fun e ↦ e ▸ List.mem_cons_self)
      (fun hm ↦ List.mem_cons_of_mem _ (hsub _ hm)))
  | negElim _ _ ih₁ ih₂ => exact .negElim (ih₁ hsub) (ih₂ hsub)
  | easq _ ih => exact .easq (ih hsub)
  | negBoxIntro => exact .negBoxIntro
  | negBoxElim _ h₀ ih _ => exact .negBoxElim (ih hsub) h₀
  | boxS _ ih => exact .boxS (ih hsub)
  | boxCS _ ih => exact .boxCS (ih hsub)
  | boxReg _ _ ih₁ ih₂ => exact .boxReg (ih₁ hsub) (ih₂ hsub)
  | allIntro S _ ih => exact .allIntro S fun y hy ↦ ih y hy hsub
  | allElim _ ih => exact .allElim (ih hsub)
  | exIntro _ ih => exact .exIntro (ih hsub)
  | exElim S _ _ ih₁ ih₂ =>
    exact .exElim S (ih₁ hsub) fun y hy ↦
      ih₂ y hy fun _ h ↦ (List.mem_cons.mp h).elim (fun e ↦ e ▸ List.mem_cons_self)
        (fun hm ↦ List.mem_cons_of_mem _ (hsub _ hm))

private theorem ModalFinDerives.cutGeneral {Δ₁ Δ₂ : List (ModalFormula Rel Var)}
    {α β : ModalFormula Rel Var}
    (hsub : ∀ φ ∈ Δ₁, φ = α ∨ φ ∈ Δ₂) (h₁ : ModalFinDerives Δ₂ α) (h₂ : ModalFinDerives Δ₁ β) :
    ModalFinDerives Δ₂ β := by
  induction h₂ generalizing Δ₂ with
  | hyp hm =>
    rcases hsub _ hm with rfl | hm'
    · exact h₁
    · exact .hyp hm'
  | andIntro _ _ ih₁ ih₂ => exact .andIntro (ih₁ hsub h₁) (ih₂ hsub h₁)
  | andElimLeft _ ih => exact .andElimLeft (ih hsub h₁)
  | andElimRight _ ih => exact .andElimRight (ih hsub h₁)
  | orIntroLeft _ ih => exact .orIntroLeft (ih hsub h₁)
  | orIntroRight _ ih => exact .orIntroRight (ih hsub h₁)
  | @orElim _ α₀ β₀ _ _ _ _ ih₁ ih₂ ih₃ =>
    refine .orElim (ih₁ hsub h₁)
      (ih₂ (fun φ hφ ↦ ?_) (h₁.weaken fun _ h ↦ List.mem_cons_of_mem _ h))
      (ih₃ (fun φ hφ ↦ ?_) (h₁.weaken fun _ h ↦ List.mem_cons_of_mem _ h))
    · rcases List.mem_cons.mp hφ with rfl | hm
      · exact Or.inr List.mem_cons_self
      · exact (hsub φ hm).imp_right (List.mem_cons_of_mem _)
    · rcases List.mem_cons.mp hφ with rfl | hm
      · exact Or.inr List.mem_cons_self
      · exact (hsub φ hm).imp_right (List.mem_cons_of_mem _)
  | @negIntro _ α₀ _ ih =>
    refine .negIntro (ih (fun φ hφ ↦ ?_) (h₁.weaken fun _ h ↦ List.mem_cons_of_mem _ h))
    rcases List.mem_cons.mp hφ with rfl | hm
    · exact Or.inr List.mem_cons_self
    · exact (hsub φ hm).imp_right (List.mem_cons_of_mem _)
  | negElim _ _ ih₁ ih₂ => exact .negElim (ih₁ hsub h₁) (ih₂ hsub h₁)
  | easq _ ih => exact .easq (ih hsub h₁)
  | negBoxIntro => exact .negBoxIntro
  | negBoxElim _ h₀ ih _ => exact .negBoxElim (ih hsub h₁) h₀
  | boxS _ ih => exact .boxS (ih hsub h₁)
  | boxCS _ ih => exact .boxCS (ih hsub h₁)
  | boxReg _ _ ih₁ ih₂ => exact .boxReg (ih₁ hsub h₁) (ih₂ hsub h₁)
  | allIntro S _ ih => exact .allIntro S fun y hy ↦ ih y hy hsub h₁
  | allElim _ ih => exact .allElim (ih hsub h₁)
  | exIntro _ ih => exact .exIntro (ih hsub h₁)
  | @exElim _ x α₀ γ S _ _ ih₁ ih₂ =>
    refine .exElim S (ih₁ hsub h₁) fun y hy ↦
      ih₂ y hy (fun φ hφ ↦ ?_) (h₁.weaken fun _ h ↦ List.mem_cons_of_mem _ h)
    rcases List.mem_cons.mp hφ with rfl | hm
    · exact Or.inr List.mem_cons_self
    · exact (hsub φ hm).imp_right (List.mem_cons_of_mem _)

/-- Cut for `ModalFinDerives`. -/
theorem ModalFinDerives.cut {Δ : List (ModalFormula Rel Var)} {α β : ModalFormula Rel Var}
    (h₁ : ModalFinDerives Δ α) (h₂ : ModalFinDerives (α :: Δ) β) : ModalFinDerives Δ β :=
  ModalFinDerives.cutGeneral (fun _ hφ ↦ List.mem_cons.mp hφ) h₁ h₂

/-- Monotonicity of `ModalDerives` along set inclusions. -/
theorem ModalDerives.weaken {Γ₁ Γ₂ : Set (ModalFormula Rel Var)} (hsub : Γ₁ ⊆ Γ₂)
    {α : ModalFormula Rel Var} (h : ModalDerives Γ₁ α) : ModalDerives Γ₂ α := by
  rcases h with ⟨Δ, hΔ, hd⟩
  exact ⟨Δ, fun φ hφ ↦ hsub (hΔ φ hφ), hd⟩

/-- Cut rule for `ModalDerives`. -/
theorem ModalDerives.cut {Γ : Set (ModalFormula Rel Var)} {α β : ModalFormula Rel Var}
    (h₁ : ModalDerives Γ α) (h₂ : ModalDerives (insert α Γ) β) : ModalDerives Γ β := by
  classical
  rcases h₁ with ⟨Δ₁, hΔ₁, hd₁⟩
  rcases h₂ with ⟨Δ₂, hΔ₂, hd₂⟩
  let Δ := Δ₁ ++ Δ₂.filter (fun φ ↦ decide (φ ≠ α))
  refine ⟨Δ, ?_, ?_⟩
  · intro φ hφ
    rcases List.mem_append.mp hφ with hφ | hφ
    · exact hΔ₁ φ hφ
    · rw [List.mem_filter, decide_eq_true_eq] at hφ
      exact (Set.mem_insert_iff.mp (hΔ₂ φ hφ.1)).resolve_left hφ.2
  · have hd₁' : ModalFinDerives Δ α := hd₁.weaken fun φ hφ ↦ List.mem_append_left _ hφ
    have hd₂' : ModalFinDerives (α :: Δ) β := by
      refine hd₂.weaken fun φ hφ ↦ ?_
      by_cases hφα : φ = α
      · subst hφα; exact List.mem_cons_self
      · refine List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
        rw [List.mem_filter, decide_eq_true_eq]; exact ⟨hφ, hφα⟩
    exact hd₁'.cut hd₂'

/-- Empty-context `ModalDerives ∅ α` coincides with `ModalFinDerives [] α`. -/
theorem modalDerives_empty_iff {α : ModalFormula Rel Var} :
    ModalDerives (∅ : Set (ModalFormula Rel Var)) α ↔ ModalFinDerives [] α := by
  constructor
  · rintro ⟨Δ, hΔ, hd⟩
    exact hd.weaken fun φ hφ ↦ False.elim (hΔ φ hφ)
  · exact fun hd ↦ ⟨[], ⟨(fun _ h ↦ nomatch h), hd⟩⟩

theorem ModalDerives.hyp {Γ : Set (ModalFormula Rel Var)} {α : ModalFormula Rel Var}
    (h : α ∈ Γ) : ModalDerives Γ α :=
  ⟨[α], ⟨fun _ hφ ↦ (List.mem_singleton.mp hφ) ▸ h, .hyp List.mem_cons_self⟩⟩

theorem ModalDerives.andIntro {Γ : Set (ModalFormula Rel Var)} {α β : ModalFormula Rel Var}
    (h₁ : ModalDerives Γ α) (h₂ : ModalDerives Γ β) : ModalDerives Γ (.and α β) := by
  rcases h₁ with ⟨Δ₁, hΔ₁, hd₁⟩
  rcases h₂ with ⟨Δ₂, hΔ₂, hd₂⟩
  refine ⟨Δ₁ ++ Δ₂, ⟨fun φ hφ ↦ ?_,
    .andIntro (hd₁.weaken fun _ h ↦ List.mem_append_left _ h)
      (hd₂.weaken fun _ h ↦ List.mem_append_right _ h)⟩⟩
  rcases List.mem_append.mp hφ with hφ | hφ
  · exact hΔ₁ φ hφ
  · exact hΔ₂ φ hφ

theorem ModalDerives.andElimLeft {Γ : Set (ModalFormula Rel Var)} {α β : ModalFormula Rel Var}
    (h : ModalDerives Γ (.and α β)) : ModalDerives Γ α := by
  rcases h with ⟨Δ, hΔ, hd⟩; exact ⟨Δ, ⟨hΔ, .andElimLeft hd⟩⟩

theorem ModalDerives.andElimRight {Γ : Set (ModalFormula Rel Var)} {α β : ModalFormula Rel Var}
    (h : ModalDerives Γ (.and α β)) : ModalDerives Γ β := by
  rcases h with ⟨Δ, hΔ, hd⟩; exact ⟨Δ, ⟨hΔ, .andElimRight hd⟩⟩

theorem ModalDerives.orIntroLeft {Γ : Set (ModalFormula Rel Var)} {α β : ModalFormula Rel Var}
    (h : ModalDerives Γ α) : ModalDerives Γ (.or α β) := by
  rcases h with ⟨Δ, hΔ, hd⟩; exact ⟨Δ, ⟨hΔ, .orIntroLeft hd⟩⟩

theorem ModalDerives.orIntroRight {Γ : Set (ModalFormula Rel Var)} {α β : ModalFormula Rel Var}
    (h : ModalDerives Γ β) : ModalDerives Γ (.or α β) := by
  rcases h with ⟨Δ, hΔ, hd⟩; exact ⟨Δ, ⟨hΔ, .orIntroRight hd⟩⟩

theorem ModalDerives.orElim {Γ : Set (ModalFormula Rel Var)} {α β γ : ModalFormula Rel Var}
    (h₁ : ModalDerives Γ (.or α β)) (h₂ : ModalDerives (insert α Γ) γ)
    (h₃ : ModalDerives (insert β Γ) γ) : ModalDerives Γ γ := by
  classical
  rcases h₁ with ⟨Δ₁, hΔ₁, hd₁⟩
  rcases h₂ with ⟨Δ₂, hΔ₂, hd₂⟩
  rcases h₃ with ⟨Δ₃, hΔ₃, hd₃⟩
  let Δ := Δ₁ ++ Δ₂.filter (fun φ ↦ decide (φ ≠ α)) ++ Δ₃.filter (fun φ ↦ decide (φ ≠ β))
  refine ⟨Δ, ⟨?_, ?_⟩⟩
  · intro φ hφ
    rcases List.mem_append.mp hφ with hφ | hφ
    · rcases List.mem_append.mp hφ with hφ | hφ
      · exact hΔ₁ φ hφ
      · rw [List.mem_filter, decide_eq_true_eq] at hφ
        exact (Set.mem_insert_iff.mp (hΔ₂ φ hφ.1)).resolve_left hφ.2
    · rw [List.mem_filter, decide_eq_true_eq] at hφ
      exact (Set.mem_insert_iff.mp (hΔ₃ φ hφ.1)).resolve_left hφ.2
  · refine .orElim
      (hd₁.weaken fun φ hφ ↦ List.mem_append_left _ (List.mem_append_left _ hφ))
      (hd₂.weaken fun φ hφ ↦ ?_) (hd₃.weaken fun φ hφ ↦ ?_)
    · by_cases hφα : φ = α
      · subst hφα; exact List.mem_cons_self
      · refine List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ ?_))
        rw [List.mem_filter, decide_eq_true_eq]; exact ⟨hφ, hφα⟩
    · by_cases hφβ : φ = β
      · subst hφβ; exact List.mem_cons_self
      · refine List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
        rw [List.mem_filter, decide_eq_true_eq]; exact ⟨hφ, hφβ⟩

theorem ModalDerives.negIntro {Γ : Set (ModalFormula Rel Var)} {α : ModalFormula Rel Var}
    (h : ModalDerives (insert α Γ) .bot) : ModalDerives Γ (.neg α) := by
  classical
  rcases h with ⟨Δ, hΔ, hd⟩
  refine ⟨Δ.filter (fun φ ↦ decide (φ ≠ α)), ⟨?_, .negIntro (hd.weaken fun φ hφ ↦ ?_)⟩⟩
  · intro φ hφ
    rw [List.mem_filter, decide_eq_true_eq] at hφ
    exact (Set.mem_insert_iff.mp (hΔ φ hφ.1)).resolve_left hφ.2
  · by_cases hφα : φ = α
    · subst hφα; exact List.mem_cons_self
    · refine List.mem_cons_of_mem _ ?_
      rw [List.mem_filter, decide_eq_true_eq]; exact ⟨hφ, hφα⟩

theorem ModalDerives.negElim {Γ : Set (ModalFormula Rel Var)} {α : ModalFormula Rel Var}
    (h₁ : ModalDerives Γ α) (h₂ : ModalDerives Γ (.neg α)) : ModalDerives Γ .bot := by
  rcases h₁ with ⟨Δ₁, hΔ₁, hd₁⟩
  rcases h₂ with ⟨Δ₂, hΔ₂, hd₂⟩
  refine ⟨Δ₁ ++ Δ₂, ⟨fun φ hφ ↦ ?_,
    .negElim (hd₁.weaken fun _ h ↦ List.mem_append_left _ h)
      (hd₂.weaken fun _ h ↦ List.mem_append_right _ h)⟩⟩
  rcases List.mem_append.mp hφ with hφ | hφ
  · exact hΔ₁ φ hφ
  · exact hΔ₂ φ hφ

theorem ModalDerives.easq {Γ : Set (ModalFormula Rel Var)} {α : ModalFormula Rel Var}
    (h : ModalDerives Γ .bot) : ModalDerives Γ α := by
  rcases h with ⟨Δ, hΔ, hd⟩; exact ⟨Δ, ⟨hΔ, .easq hd⟩⟩

theorem ModalDerives.negBoxIntro {Γ : Set (ModalFormula Rel Var)} {α : ModalFormula Rel Var} :
    ModalDerives Γ (.or α (.neg (.box α))) :=
  ⟨[], ⟨(fun _ h ↦ nomatch h), ModalFinDerives.negBoxIntro⟩⟩

theorem ModalDerives.negBoxElim {Γ : Set (ModalFormula Rel Var)} {α β : ModalFormula Rel Var}
    (h₁ : ModalDerives Γ (.neg (.box α))) (h₂ : ModalDerives ∅ (.or α β)) : ModalDerives Γ β := by
  rcases h₁ with ⟨Δ, hΔ, hd₁⟩
  exact ⟨Δ, ⟨hΔ, .negBoxElim hd₁ (modalDerives_empty_iff.mp h₂)⟩⟩

theorem ModalDerives.boxS {Γ : Set (ModalFormula Rel Var)} {α : ModalFormula Rel Var}
    (h : ModalDerives Γ (.neg α)) : ModalDerives Γ (.box (.neg α)) := by
  rcases h with ⟨Δ, hΔ, hd⟩; exact ⟨Δ, ⟨hΔ, .boxS hd⟩⟩

theorem ModalDerives.boxCS {Γ : Set (ModalFormula Rel Var)} {α : ModalFormula Rel Var}
    (h : ModalDerives Γ (.neg (.box (.neg (.box α))))) : ModalDerives Γ (.box α) := by
  rcases h with ⟨Δ, hΔ, hd⟩; exact ⟨Δ, ⟨hΔ, .boxCS hd⟩⟩

theorem ModalDerives.boxReg {Γ : Set (ModalFormula Rel Var)} {α β : ModalFormula Rel Var}
    (h₁ : ModalDerives Γ α) (h₂ : ModalDerives Γ (.neg (.box α))) :
    ModalDerives Γ (.or β (.neg β)) := by
  rcases h₁ with ⟨Δ₁, hΔ₁, hd₁⟩
  rcases h₂ with ⟨Δ₂, hΔ₂, hd₂⟩
  refine ⟨Δ₁ ++ Δ₂, ⟨fun φ hφ ↦ ?_,
    .boxReg (hd₁.weaken fun _ h ↦ List.mem_append_left _ h)
      (hd₂.weaken fun _ h ↦ List.mem_append_right _ h)⟩⟩
  rcases List.mem_append.mp hφ with hφ | hφ
  · exact hΔ₁ φ hφ
  · exact hΔ₂ φ hφ

theorem ModalDerives.allElim {Γ : Set (ModalFormula Rel Var)} {x y : Var}
    {α : ModalFormula Rel Var} (h : ModalDerives Γ (.all x α)) : ModalDerives Γ (α.subst x y) := by
  rcases h with ⟨Δ, hΔ, hd⟩; exact ⟨Δ, ⟨hΔ, .allElim hd⟩⟩

theorem ModalDerives.exIntro {Γ : Set (ModalFormula Rel Var)} {x y : Var}
    {α : ModalFormula Rel Var} (h : ModalDerives Γ (α.subst x y)) : ModalDerives Γ (.ex x α) := by
  rcases h with ⟨Δ, hΔ, hd⟩; exact ⟨Δ, ⟨hΔ, .exIntro hd⟩⟩

/-! ### Lemma 2 and Proposition 2 -/

/-- Lemma 2(S) (Section 2.1, line 397): `⊢_□ ¬α ∨ ¬¬α`. -/
theorem lemma_BLB_S {Γ : Set (ModalFormula Rel Var)} {α : ModalFormula Rel Var} :
    ModalDerives Γ (.or (.neg α) (.neg (.neg α))) := by
  refine .orElim (ModalDerives.negBoxIntro (α := .neg α))
    (.orIntroLeft (.hyp (Set.mem_insert _ _))) ?_
  refine .orIntroRight (.negIntro (.negElim
    (.boxS (.hyp (Set.mem_insert _ _)))
    (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))))

/-- Lemma 2(T) (Section 2.1, line 399): `□α ⊢_□ α`. -/
theorem lemma_BLB_T {Γ : Set (ModalFormula Rel Var)} {α : ModalFormula Rel Var}
    (h : ModalDerives Γ (.box α)) : ModalDerives Γ α := by
  refine .orElim ModalDerives.negBoxIntro (.hyp (Set.mem_insert _ _)) ?_
  exact .easq (.negElim (h.weaken (Set.subset_insert _ _)) (.hyp (Set.mem_insert _ _)))

/-- Lemma 2(`□DN`) (Section 2.1, line 401): `¬¬□α ⊣⊢_□ □α`. -/
theorem lemma_BLB_boxDN {Γ : Set (ModalFormula Rel Var)} {α : ModalFormula Rel Var} :
    ModalDerives Γ (.neg (.neg (.box α))) ↔ ModalDerives Γ (.box α) := by
  refine ⟨fun h ↦ .boxCS (.negIntro ?_), fun h ↦ .negIntro ?_⟩
  · exact .negElim (lemma_BLB_T (.hyp (Set.mem_insert _ _))) (h.weaken (Set.subset_insert _ _))
  · exact .negElim (h.weaken (Set.subset_insert _ _)) (.hyp (Set.mem_insert _ _))

/-- Lemma 2(`□TND`) (Section 2.1, line 403): `⊢_□ □α ∨ ¬□α`. -/
theorem lemma_BLB_boxTND {Γ : Set (ModalFormula Rel Var)} {α : ModalFormula Rel Var} :
    ModalDerives Γ (.or (.box α) (.neg (.box α))) := by
  refine .orElim (lemma_BLB_S (α := .box α))
    (.orIntroRight (.hyp (Set.mem_insert _ _))) ?_
  exact .orIntroLeft (lemma_BLB_boxDN.mp (.hyp (Set.mem_insert _ _)))

/-- Lemma 2(N) (Section 2.1, line 405): Necessitation `∅ ⊢_□ α ⟹ Γ ⊢_□ □α`. -/
theorem lemma_BLB_N {Γ : Set (ModalFormula Rel Var)} {α : ModalFormula Rel Var}
    (h : ModalDerives ∅ α) : ModalDerives Γ (.box α) := by
  refine lemma_BLB_boxDN.mp (.negIntro ?_)
  exact .negBoxElim (.hyp (Set.mem_insert _ _)) (h.orIntroLeft (β := .bot))

/-- Proposition 2(i) (Section 2.1, line 488): `α ⊢_□ β ⟹ ¬□β ⊢_□ ¬□α`. -/
theorem prop_SB_i {α β : ModalFormula Rel Var} (h : ModalDerives {α} β) :
    ModalDerives {.neg (.box β)} (.neg (.box α)) := by
  have hor : ModalDerives (∅ : Set (ModalFormula Rel Var)) (.or β (.neg (.box α))) := by
    refine .orElim ModalDerives.negBoxIntro ?_ (.orIntroRight (.hyp (Set.mem_insert _ _)))
    exact .orIntroLeft (h.weaken (by simp))
  exact .negBoxElim (.hyp (Set.mem_singleton _)) hor

/-- Proposition 2(ii) (Section 2.1, line 490): `α ⊢_□ β ⟹ □α ⊢_□ □β`. -/
theorem prop_SB_ii {α β : ModalFormula Rel Var} (h : ModalDerives {α} β) :
    ModalDerives {.box α} (.box β) := by
  have h₁ : ModalDerives {.box α} (.neg (.neg (.box α))) :=
    lemma_BLB_boxDN.mpr (.hyp (Set.mem_singleton _))
  have h₂ : ModalDerives {.neg (.box β)} (.neg (.box α)) := prop_SB_i h
  refine lemma_BLB_boxDN.mp (.negIntro (.negElim ?_ (h₁.weaken (Set.subset_insert _ _))))
  exact h₂.weaken (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))

/-- Proposition 2(iii) (Section 2.1, line 492): `α ⊣⊢_□ β ⟹ □α ⊣⊢_□ □β`. -/
theorem prop_SB_iii {α β : ModalFormula Rel Var}
    (h : ModalDerives {α} β ∧ ModalDerives {β} α) :
    ModalDerives {.box α} (.box β) ∧ ModalDerives {.box β} (.box α) :=
  ⟨prop_SB_ii h.1, prop_SB_ii h.2⟩

/-- Lemma 2(4) (Section 2.1, line 407): `□□α ⊣⊢_□ □α`. -/
theorem lemma_BLB_four {Γ : Set (ModalFormula Rel Var)} {α : ModalFormula Rel Var} :
    ModalDerives Γ (.box (.box α)) ↔ ModalDerives Γ (.box α) := by
  refine ⟨lemma_BLB_T, fun h ↦ ?_⟩
  have h₁ : ModalDerives Γ (.box (.neg (.neg (.box α)))) :=
    .boxS (lemma_BLB_boxDN.mpr h)
  have h₂ : ModalDerives {.box (.neg (.neg (.box α)))} (.box (.box α)) :=
    prop_SB_ii (lemma_BLB_boxDN.mp (.hyp (Set.mem_singleton _)))
  exact h₁.cut (h₂.weaken (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))

/-- Lemma 2 (Section 2.1, lines 394–408): all six derived laws of
$\mathbf{I\Box_3}$. -/
theorem lemma_BLB {Γ : Set (ModalFormula Rel Var)} {α : ModalFormula Rel Var} :
    ModalDerives Γ (.or (.neg α) (.neg (.neg α))) ∧
    (ModalDerives Γ (.box α) → ModalDerives Γ α) ∧
    (ModalDerives Γ (.neg (.neg (.box α))) ↔ ModalDerives Γ (.box α)) ∧
    ModalDerives Γ (.or (.box α) (.neg (.box α))) ∧
    (ModalDerives ∅ α → ModalDerives Γ (.box α)) ∧
    (ModalDerives Γ (.box (.box α)) ↔ ModalDerives Γ (.box α)) :=
  ⟨lemma_BLB_S, lemma_BLB_T, lemma_BLB_boxDN, lemma_BLB_boxTND, lemma_BLB_N, lemma_BLB_four⟩

end IBox3Deduction

end Papers.arxiv_2505_09302
