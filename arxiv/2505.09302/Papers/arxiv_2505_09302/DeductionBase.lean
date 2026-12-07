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

public import Papers.arxiv_2505_09302.Syntax

/-!
# Core Gentzen Natural Deduction for $\mathbf{ID}_3$ (Section 2)

Core inductive deduction relations `FinDerives` and `Derives` together with weakening, cut,
equivalent rules `(S')`/`(cS')`/`(DE')`, `lemma_DND`, homogeneous modality chains, and
contraposition/congruence (`prop_SD_i`, `prop_SD_ii`). Re-exported publicly by
`Papers.arxiv_2505_09302.Deduction`.
-/

public section

namespace Papers.arxiv_2505_09302

universe u v

/-! ### Gentzen natural deduction for `ID_3` (Section 2) -/

section ID3Deduction
variable {Rel : ℕ+ → Type u} {Var : Type v} [DecidableEq Var] [Infinite Var]

/-- Finite-context Gentzen natural deduction derivability `Δ ⊢ α` for the first-order logic
$\mathbf{ID}_3$ (`Section 2`, lines 93–355). -/
inductive FinDerives : List (Formula Rel Var) → Formula Rel Var → Prop
  /-- Hypothesis rule `α ∈ Δ ⟹ Δ ⊢ α`. -/
  | hyp {Δ : List (Formula Rel Var)} {α : Formula Rel Var} (h : α ∈ Δ) : FinDerives Δ α
  /-- Conjunction introduction `(∧I)`. -/
  | andIntro {Δ : List (Formula Rel Var)} {α β : Formula Rel Var} :
      FinDerives Δ α → FinDerives Δ β → FinDerives Δ (.and α β)
  /-- Left conjunction elimination `(∧E_l)`. -/
  | andElimLeft {Δ : List (Formula Rel Var)} {α β : Formula Rel Var} :
      FinDerives Δ (.and α β) → FinDerives Δ α
  /-- Right conjunction elimination `(∧E_r)`. -/
  | andElimRight {Δ : List (Formula Rel Var)} {α β : Formula Rel Var} :
      FinDerives Δ (.and α β) → FinDerives Δ β
  /-- Left disjunction introduction `(∨I_l)`. -/
  | orIntroLeft {Δ : List (Formula Rel Var)} {α β : Formula Rel Var} :
      FinDerives Δ α → FinDerives Δ (.or α β)
  /-- Right disjunction introduction `(∨I_r)`. -/
  | orIntroRight {Δ : List (Formula Rel Var)} {α β : Formula Rel Var} :
      FinDerives Δ β → FinDerives Δ (.or α β)
  /-- Disjunction elimination `(∨E)`. -/
  | orElim {Δ : List (Formula Rel Var)} {α β γ : Formula Rel Var} :
      FinDerives Δ (.or α β) → FinDerives (α :: Δ) γ → FinDerives (β :: Δ) γ →
      FinDerives Δ γ
  /-- Intuitionistic negation introduction `(¬I)`. -/
  | negIntro {Δ : List (Formula Rel Var)} {α : Formula Rel Var} :
      FinDerives (α :: Δ) .bot → FinDerives Δ (.neg α)
  /-- Intuitionistic negation elimination `(¬E)`. -/
  | negElim {Δ : List (Formula Rel Var)} {α : Formula Rel Var} :
      FinDerives Δ α → FinDerives Δ (.neg α) → FinDerives Δ .bot
  /-- Ex absurdo sequitur quodlibet `(EASQ)`. -/
  | easq {Δ : List (Formula Rel Var)} {α : Formula Rel Var} :
      FinDerives Δ .bot → FinDerives Δ α
  /-- Dual negation introduction `(DI)`: `⊢ α ∨ Dα`. -/
  | dualNegIntro {Δ : List (Formula Rel Var)} {α : Formula Rel Var} :
      FinDerives Δ (.or α (.dualNeg α))
  /-- Dual negation elimination `(DE)`: from `Dα` and theorem `[] ⊢ α ∨ β`, deduce `β`. -/
  | dualNegElim {Δ : List (Formula Rel Var)} {α β : Formula Rel Var} :
      FinDerives Δ (.dualNeg α) → FinDerives [] (.or α β) → FinDerives Δ β
  /-- Stone axiom `(S)`: `⊢ ¬α ∨ ¬¬α`. -/
  | stone {Δ : List (Formula Rel Var)} {α : Formula Rel Var} :
      FinDerives Δ (.or (.neg α) (.neg (.neg α)))
  /-- Co-Stone rule `(cS)`: `Dα` and `DDα` derive `⊥`. -/
  | coStone {Δ : List (Formula Rel Var)} {α : Formula Rel Var} :
      FinDerives Δ (.dualNeg α) → FinDerives Δ (.dualNeg (.dualNeg α)) → FinDerives Δ .bot
  /-- Regularity rule `(Reg)`: `α` and `Dα` derive `β ∨ ¬β`. -/
  | reg {Δ : List (Formula Rel Var)} {α β : Formula Rel Var} :
      FinDerives Δ α → FinDerives Δ (.dualNeg α) → FinDerives Δ (.or β (.neg β))
  /-- Universal introduction `(∀I)` with cofinite freshness. -/
  | allIntro {Δ : List (Formula Rel Var)} {x : Var} {α : Formula Rel Var} (S : Finset Var) :
      (∀ y ∉ S, FinDerives Δ (α.subst x y)) → FinDerives Δ (.all x α)
  /-- Universal elimination `(∀E)`. -/
  | allElim {Δ : List (Formula Rel Var)} {x y : Var} {α : Formula Rel Var} :
      FinDerives Δ (.all x α) → FinDerives Δ (α.subst x y)
  /-- Existential introduction `(∃I)`. -/
  | exIntro {Δ : List (Formula Rel Var)} {x y : Var} {α : Formula Rel Var} :
      FinDerives Δ (α.subst x y) → FinDerives Δ (.ex x α)
  /-- Existential elimination `(∃E)` with cofinite freshness. -/
  | exElim {Δ : List (Formula Rel Var)} {x : Var} {α γ : Formula Rel Var} (S : Finset Var) :
      FinDerives Δ (.ex x α) →
      (∀ y ∉ S, FinDerives (α.subst x y :: Δ) γ) →
      FinDerives Δ γ

/-- General set-context derivability `Γ ⊢ α` in $\mathbf{ID}_3$ (`Section 2`, line 263), defined by
the existence of a finite list of assumptions `Δ ⊆ Γ` deriving `α`. -/
@[expose] def Derives (Γ : Set (Formula Rel Var)) (α : Formula Rel Var) : Prop :=
  ∃ Δ : List (Formula Rel Var), (∀ φ ∈ Δ, φ ∈ Γ) ∧ FinDerives Δ α

/-- Monotonicity (weakening) of `FinDerives` along finite context inclusions. -/
theorem FinDerives.weaken {Δ₁ Δ₂ : List (Formula Rel Var)} (hsub : ∀ φ ∈ Δ₁, φ ∈ Δ₂)
    {α : Formula Rel Var} (h : FinDerives Δ₁ α) : FinDerives Δ₂ α := by
  induction h generalizing Δ₂ with
  | hyp hm => exact .hyp (hsub _ hm)
  | andIntro _ _ ih₁ ih₂ => exact .andIntro (ih₁ hsub) (ih₂ hsub)
  | andElimLeft _ ih => exact .andElimLeft (ih hsub)
  | andElimRight _ ih => exact .andElimRight (ih hsub)
  | orIntroLeft _ ih => exact .orIntroLeft (ih hsub)
  | orIntroRight _ ih => exact .orIntroRight (ih hsub)
  | orElim _ _ _ ih₁ ih₂ ih₃ =>
    have hcons {α₀ : Formula Rel Var} {Δ₀ Δ₃ : List (Formula Rel Var)}
        (h : ∀ φ ∈ Δ₀, φ ∈ Δ₃) : ∀ φ ∈ α₀ :: Δ₀, φ ∈ α₀ :: Δ₃ := by
      intro φ hφ
      rcases List.mem_cons.mp hφ with rfl | hφ'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (h _ hφ')
    exact .orElim (ih₁ hsub) (ih₂ (hcons hsub)) (ih₃ (hcons hsub))
  | negIntro _ ih =>
    refine .negIntro (ih fun φ hφ ↦ ?_)
    rcases List.mem_cons.mp hφ with rfl | hφ'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hsub _ hφ')
  | negElim _ _ ih₁ ih₂ => exact .negElim (ih₁ hsub) (ih₂ hsub)
  | easq _ ih => exact .easq (ih hsub)
  | dualNegIntro => exact .dualNegIntro
  | dualNegElim _ h₀ ih _ => exact .dualNegElim (ih hsub) h₀
  | stone => exact .stone
  | coStone _ _ ih₁ ih₂ => exact .coStone (ih₁ hsub) (ih₂ hsub)
  | reg _ _ ih₁ ih₂ => exact .reg (ih₁ hsub) (ih₂ hsub)
  | allIntro S _ ih => exact .allIntro S fun y hy ↦ ih y hy hsub
  | allElim _ ih => exact .allElim (ih hsub)
  | exIntro _ ih => exact .exIntro (ih hsub)
  | exElim S _ _ ih₁ ih₂ =>
    refine .exElim S (ih₁ hsub) fun y hy ↦ ih₂ y hy fun φ hφ ↦ ?_
    rcases List.mem_cons.mp hφ with rfl | hφ'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hsub _ hφ')

/-- Generalized cut admissibility along context maps `∀ φ ∈ Δ₁, φ = α ∨ φ ∈ Δ₂`. -/
private theorem FinDerives.cutGeneral {Δ₁ Δ₂ : List (Formula Rel Var)} {α β : Formula Rel Var}
    (hsub : ∀ φ ∈ Δ₁, φ = α ∨ φ ∈ Δ₂) (h₁ : FinDerives Δ₂ α) (h₂ : FinDerives Δ₁ β) :
    FinDerives Δ₂ β := by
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
  | dualNegIntro => exact .dualNegIntro
  | dualNegElim _ h₀ ih _ => exact .dualNegElim (ih hsub h₁) h₀
  | stone => exact .stone
  | coStone _ _ ih₁ ih₂ => exact .coStone (ih₁ hsub h₁) (ih₂ hsub h₁)
  | reg _ _ ih₁ ih₂ => exact .reg (ih₁ hsub h₁) (ih₂ hsub h₁)
  | allIntro S _ ih => exact .allIntro S fun y hy ↦ ih y hy hsub h₁
  | allElim _ ih => exact .allElim (ih hsub h₁)
  | exIntro _ ih => exact .exIntro (ih hsub h₁)
  | @exElim _ x α₀ γ S _ _ ih₁ ih₂ =>
    refine .exElim S (ih₁ hsub h₁) fun y hy ↦
      ih₂ y hy (fun φ hφ ↦ ?_) (h₁.weaken fun _ h ↦ List.mem_cons_of_mem _ h)
    rcases List.mem_cons.mp hφ with rfl | hm
    · exact Or.inr List.mem_cons_self
    · exact (hsub φ hm).imp_right (List.mem_cons_of_mem _)

/-- Cut (admissibility of substituting a derivation) for `FinDerives`. -/
theorem FinDerives.cut {Δ : List (Formula Rel Var)} {α β : Formula Rel Var}
    (h₁ : FinDerives Δ α) (h₂ : FinDerives (α :: Δ) β) : FinDerives Δ β :=
  FinDerives.cutGeneral (fun _ hφ ↦ List.mem_cons.mp hφ) h₁ h₂

/-- Monotonicity of `Derives` along set inclusions. -/
theorem Derives.weaken {Γ₁ Γ₂ : Set (Formula Rel Var)} (hsub : Γ₁ ⊆ Γ₂)
    {α : Formula Rel Var} : Derives Γ₁ α → Derives Γ₂ α
  | ⟨Δ, hΔ, hd⟩ => ⟨Δ, fun φ hφ ↦ hsub (hΔ φ hφ), hd⟩

/-- Cut rule for `Derives`. -/
theorem Derives.cut {Γ : Set (Formula Rel Var)} {α β : Formula Rel Var}
    (h₁ : Derives Γ α) (h₂ : Derives (insert α Γ) β) : Derives Γ β := by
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
  · have hd₁' : FinDerives Δ α := hd₁.weaken fun φ hφ ↦ List.mem_append_left _ hφ
    have hd₂' : FinDerives (α :: Δ) β := by
      refine hd₂.weaken fun φ hφ ↦ ?_
      by_cases hφα : φ = α
      · subst hφα; exact List.mem_cons_self
      · refine List.mem_cons_of_mem _ (List.mem_append_right _ ?_)
        rw [List.mem_filter, decide_eq_true_eq]; exact ⟨hφ, hφα⟩
    exact hd₁'.cut hd₂'

/-- Empty-context `Derives ∅ α` coincides with `FinDerives [] α`. -/
theorem derives_empty_iff {α : Formula Rel Var} :
    Derives (∅ : Set (Formula Rel Var)) α ↔ FinDerives [] α := by
  constructor
  · rintro ⟨Δ, hΔ, hd⟩
    exact hd.weaken fun φ hφ ↦ False.elim (hΔ φ hφ)
  · exact fun hd ↦ ⟨[], ⟨(fun _ h ↦ nomatch h), hd⟩⟩

theorem Derives.hyp {Γ : Set (Formula Rel Var)} {α : Formula Rel Var} (h : α ∈ Γ) :
    Derives Γ α :=
  ⟨[α], ⟨fun _ hφ ↦ (List.mem_singleton.mp hφ) ▸ h, .hyp List.mem_cons_self⟩⟩

theorem Derives.andIntro {Γ : Set (Formula Rel Var)} {α β : Formula Rel Var}
    (h₁ : Derives Γ α) (h₂ : Derives Γ β) : Derives Γ (.and α β) := by
  rcases h₁ with ⟨Δ₁, hΔ₁, hd₁⟩
  rcases h₂ with ⟨Δ₂, hΔ₂, hd₂⟩
  refine ⟨Δ₁ ++ Δ₂, ⟨fun φ hφ ↦ ?_,
    .andIntro (hd₁.weaken fun _ h ↦ List.mem_append_left _ h)
      (hd₂.weaken fun _ h ↦ List.mem_append_right _ h)⟩⟩
  rcases List.mem_append.mp hφ with hφ | hφ
  · exact hΔ₁ φ hφ
  · exact hΔ₂ φ hφ

theorem Derives.andElimLeft {Γ : Set (Formula Rel Var)} {α β : Formula Rel Var} :
    Derives Γ (.and α β) → Derives Γ α
  | ⟨Δ, hΔ, hd⟩ => ⟨Δ, ⟨hΔ, .andElimLeft hd⟩⟩

theorem Derives.andElimRight {Γ : Set (Formula Rel Var)} {α β : Formula Rel Var} :
    Derives Γ (.and α β) → Derives Γ β
  | ⟨Δ, hΔ, hd⟩ => ⟨Δ, ⟨hΔ, .andElimRight hd⟩⟩

theorem Derives.orIntroLeft {Γ : Set (Formula Rel Var)} {α β : Formula Rel Var} :
    Derives Γ α → Derives Γ (.or α β)
  | ⟨Δ, hΔ, hd⟩ => ⟨Δ, ⟨hΔ, .orIntroLeft hd⟩⟩

theorem Derives.orIntroRight {Γ : Set (Formula Rel Var)} {α β : Formula Rel Var} :
    Derives Γ β → Derives Γ (.or α β)
  | ⟨Δ, hΔ, hd⟩ => ⟨Δ, ⟨hΔ, .orIntroRight hd⟩⟩

theorem Derives.orElim {Γ : Set (Formula Rel Var)} {α β γ : Formula Rel Var}
    (h₁ : Derives Γ (.or α β)) (h₂ : Derives (insert α Γ) γ) (h₃ : Derives (insert β Γ) γ) :
    Derives Γ γ := by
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

theorem Derives.negIntro {Γ : Set (Formula Rel Var)} {α : Formula Rel Var}
    (h : Derives (insert α Γ) .bot) : Derives Γ (.neg α) := by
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

theorem Derives.negElim {Γ : Set (Formula Rel Var)} {α : Formula Rel Var}
    (h₁ : Derives Γ α) (h₂ : Derives Γ (.neg α)) : Derives Γ .bot := by
  rcases h₁ with ⟨Δ₁, hΔ₁, hd₁⟩
  rcases h₂ with ⟨Δ₂, hΔ₂, hd₂⟩
  refine ⟨Δ₁ ++ Δ₂, ⟨fun φ hφ ↦ ?_,
    .negElim (hd₁.weaken fun _ h ↦ List.mem_append_left _ h)
      (hd₂.weaken fun _ h ↦ List.mem_append_right _ h)⟩⟩
  rcases List.mem_append.mp hφ with hφ | hφ
  · exact hΔ₁ φ hφ
  · exact hΔ₂ φ hφ

theorem Derives.easq {Γ : Set (Formula Rel Var)} {α : Formula Rel Var}
    (h : Derives Γ .bot) : Derives Γ α := by
  rcases h with ⟨Δ, hΔ, hd⟩; exact ⟨Δ, ⟨hΔ, .easq hd⟩⟩

theorem Derives.dualNegIntro {Γ : Set (Formula Rel Var)} {α : Formula Rel Var} :
    Derives Γ (.or α (.dualNeg α)) :=
  ⟨[], ⟨(fun _ h ↦ nomatch h), FinDerives.dualNegIntro⟩⟩

theorem Derives.dualNegElim {Γ : Set (Formula Rel Var)} {α β : Formula Rel Var}
    (h₁ : Derives Γ (.dualNeg α)) (h₂ : Derives ∅ (.or α β)) : Derives Γ β := by
  rcases h₁ with ⟨Δ, hΔ, hd₁⟩
  exact ⟨Δ, ⟨hΔ, .dualNegElim hd₁ (derives_empty_iff.mp h₂)⟩⟩

theorem Derives.stone {Γ : Set (Formula Rel Var)} {α : Formula Rel Var} :
    Derives Γ (.or (.neg α) (.neg (.neg α))) :=
  ⟨[], ⟨(fun _ h ↦ nomatch h), FinDerives.stone⟩⟩

theorem Derives.coStone {Γ : Set (Formula Rel Var)} {α : Formula Rel Var}
    (h₁ : Derives Γ (.dualNeg α)) (h₂ : Derives Γ (.dualNeg (.dualNeg α))) : Derives Γ .bot := by
  rcases h₁ with ⟨Δ₁, hΔ₁, hd₁⟩
  rcases h₂ with ⟨Δ₂, hΔ₂, hd₂⟩
  refine ⟨Δ₁ ++ Δ₂, ⟨fun φ hφ ↦ ?_,
    .coStone (hd₁.weaken fun _ h ↦ List.mem_append_left _ h)
      (hd₂.weaken fun _ h ↦ List.mem_append_right _ h)⟩⟩
  rcases List.mem_append.mp hφ with hφ | hφ
  · exact hΔ₁ φ hφ
  · exact hΔ₂ φ hφ

theorem Derives.reg {Γ : Set (Formula Rel Var)} {α β : Formula Rel Var}
    (h₁ : Derives Γ α) (h₂ : Derives Γ (.dualNeg α)) : Derives Γ (.or β (.neg β)) := by
  rcases h₁ with ⟨Δ₁, hΔ₁, hd₁⟩
  rcases h₂ with ⟨Δ₂, hΔ₂, hd₂⟩
  refine ⟨Δ₁ ++ Δ₂, ⟨fun φ hφ ↦ ?_,
    .reg (hd₁.weaken fun _ h ↦ List.mem_append_left _ h)
      (hd₂.weaken fun _ h ↦ List.mem_append_right _ h)⟩⟩
  rcases List.mem_append.mp hφ with hφ | hφ
  · exact hΔ₁ φ hφ
  · exact hΔ₂ φ hφ

theorem Derives.allElim {Γ : Set (Formula Rel Var)} {x y : Var} {α : Formula Rel Var}
    (h : Derives Γ (.all x α)) : Derives Γ (α.subst x y) := by
  rcases h with ⟨Δ, hΔ, hd⟩; exact ⟨Δ, ⟨hΔ, .allElim hd⟩⟩

theorem Derives.exIntro {Γ : Set (Formula Rel Var)} {x y : Var} {α : Formula Rel Var}
    (h : Derives Γ (α.subst x y)) : Derives Γ (.ex x α) := by
  rcases h with ⟨Δ, hΔ, hd⟩; exact ⟨Δ, ⟨hΔ, .exIntro hd⟩⟩

/-- Equivalent Stone rule `(S')`: `D¬α ⊢ ¬¬α` (`Section 2`, line 230). -/
theorem derives_rule_S' {Γ : Set (Formula Rel Var)} {α : Formula Rel Var}
    (h : Derives Γ (.dualNeg (.neg α))) : Derives Γ (.neg (.neg α)) :=
  h.dualNegElim Derives.stone

/-- Equivalent co-Stone rule `(cS')`: `DDα ⊢ ¬Dα` (`Section 2`, line 235). -/
theorem derives_rule_cS' {Γ : Set (Formula Rel Var)} {α : Formula Rel Var}
    (h : Derives Γ (.dualNeg (.dualNeg α))) : Derives Γ (.neg (.dualNeg α)) :=
  .negIntro (.coStone (.hyp (Set.mem_insert _ _)) (h.weaken (Set.subset_insert _ _)))

/-- Equivalent dual-negation elimination rule `(DE')`: `Dα` and `∅ ⊢ α` derive `⊥`
(`Section 2`, line 247). -/
theorem derives_rule_DE' {Γ : Set (Formula Rel Var)} {α : Formula Rel Var}
    (h₁ : Derives Γ (.dualNeg α)) (h₂ : Derives ∅ α) : Derives Γ .bot :=
  h₁.dualNegElim h₂.orIntroLeft

/-- Theoremhood implication `∅ ⊢ α ⟹ Γ ⊢ ¬Dα` (`Section 2`, line 255). -/
theorem derives_neg_dualNeg_of_empty {Γ : Set (Formula Rel Var)} {α : Formula Rel Var}
    (h : Derives ∅ α) : Derives Γ (.neg (.dualNeg α)) :=
  .negIntro (derives_rule_DE' (.hyp (Set.mem_insert _ _)) h)

/-- Lemma 1 (Section 2, line 266): `¬¬Dα ⊣⊢ Dα`. -/
theorem lemma_DND {Γ : Set (Formula Rel Var)} {α : Formula Rel Var} :
    Derives Γ (.neg (.neg (.dualNeg α))) ↔ Derives Γ (.dualNeg α) := by
  constructor
  · intro h
    refine .orElim Derives.dualNegIntro (.hyp (Set.mem_insert _ _)) ?_
    refine .easq (.negElim ?_ (h.weaken (Set.subset_insert _ _)))
    refine .negIntro (.negElim (.hyp (Set.mem_insert _ _)) ?_)
    exact derives_rule_cS' (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  · intro h
    exact .negIntro (.negElim (h.weaken (Set.subset_insert _ _)) (.hyp (Set.mem_insert _ _)))

/-- Note on line 242: `¬Dα ⊢ ¬D¬Dα` and `D¬D¬α ⊢ D¬α`. -/
theorem derives_note_neg_dual {Γ : Set (Formula Rel Var)} {α : Formula Rel Var} :
    (Derives Γ (.neg (.dualNeg α)) →
      Derives Γ (.neg (.dualNeg (.neg (.dualNeg α))))) ∧
    (Derives Γ (.dualNeg (.neg (.dualNeg (.neg α)))) →
      Derives Γ (.dualNeg (.neg α))) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine .negIntro ?_
    have h₁ : Derives (insert (.dualNeg (.neg (.dualNeg α))) Γ) (.neg (.neg (.dualNeg α))) :=
      derives_rule_S' (.hyp (Set.mem_insert _ _))
    have h₂ : Derives (insert (.dualNeg (.neg (.dualNeg α))) Γ) (.dualNeg α) :=
      lemma_DND.mp h₁
    have h₃ : Derives (insert (.dualNeg (.neg (.dualNeg α))) Γ) (.neg (.dualNeg α)) :=
      h.weaken (Set.subset_insert _ _)
    exact .negElim h₂ h₃
  · exact lemma_DND.mp (derives_rule_S' h)

/-- Interaction laws `D¬α ⊣⊢ ¬¬α` and `¬Dα ⊣⊢ DDα` (`Section 2`, Figure on lines 313–315). -/
theorem derives_dualNeg_neg_iff {Γ : Set (Formula Rel Var)} {α : Formula Rel Var} :
    Derives Γ (.dualNeg (.neg α)) ↔ Derives Γ (.neg (.neg α)) := by
  refine ⟨derives_rule_S', fun h ↦ ?_⟩
  refine .orElim (α := .neg α) (β := .dualNeg (.neg α)) Derives.dualNegIntro ?_
    (.hyp (Set.mem_insert _ _))
  exact .easq (.negElim (.hyp (Set.mem_insert _ _)) (h.weaken (Set.subset_insert _ _)))

theorem derives_neg_dualNeg_iff {Γ : Set (Formula Rel Var)} {α : Formula Rel Var} :
    Derives Γ (.neg (.dualNeg α)) ↔ Derives Γ (.dualNeg (.dualNeg α)) := by
  refine ⟨fun h ↦ ?_, derives_rule_cS'⟩
  refine .orElim Derives.dualNegIntro ?_ (.hyp (Set.mem_insert _ _))
  refine .easq (.negElim (.hyp (Set.mem_insert _ _)) (h.weaken (Set.subset_insert _ _)))

/-- Even/odd positive and negative modality string reduction (`Section 2`, line 305). -/
theorem modality_chain_neg {Γ : Set (Formula Rel Var)} {α : Formula Rel Var} (k : ℕ) :
    (Derives Γ (Formula.iterNeg (2 * k + 1) α) ↔ Derives Γ (.neg α)) ∧
    (Derives Γ (Formula.iterNeg (2 * k + 2) α) ↔ Derives Γ (.neg (.neg α))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have htriple (φ : Formula Rel Var) :
        Derives Γ (.neg (.neg (.neg φ))) ↔ Derives Γ (.neg φ) := by
      refine ⟨fun h ↦ .negIntro (.negElim (.negIntro (.negElim
        (.hyp (Set.mem_insert_of_mem φ.neg (Set.mem_insert φ Γ)))
        (.hyp (Set.mem_insert φ.neg (insert φ Γ)))))
        (h.weaken (Set.subset_insert _ _))),
        fun h ↦ .negIntro (.negElim (h.weaken (Set.subset_insert _ _))
          (.hyp (Set.mem_insert _ _)))⟩
    have h₁ : Derives Γ (Formula.iterNeg (2 * (k + 1) + 1) α) ↔ Derives Γ (.neg α) := by
      have heq : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [heq, Formula.iterNeg_succ, Formula.iterNeg_succ]
      exact (htriple _).trans ih.1
    have h₂ : Derives Γ (Formula.iterNeg (2 * (k + 1) + 2) α) ↔ Derives Γ (.neg (.neg α)) := by
      have heq : 2 * (k + 1) + 2 = (2 * k + 2) + 2 := by omega
      rw [heq, Formula.iterNeg_succ, Formula.iterNeg_succ]
      exact (htriple _).trans ih.2
    exact ⟨h₁, h₂⟩

theorem modality_chain_dualNeg {Γ : Set (Formula Rel Var)} {α : Formula Rel Var} (k : ℕ) :
    (Derives Γ (Formula.iterDualNeg (2 * k + 1) α) ↔ Derives Γ (.dualNeg α)) ∧
    (Derives Γ (Formula.iterDualNeg (2 * k + 2) α) ↔ Derives Γ (.dualNeg (.dualNeg α))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have htriple (φ : Formula Rel Var) :
        Derives Γ (.dualNeg (.dualNeg (.dualNeg φ))) ↔ Derives Γ (.dualNeg φ) := by
      calc Derives Γ (.dualNeg (.dualNeg (.dualNeg φ)))
        _ ↔ Derives Γ (.neg (.dualNeg (.dualNeg φ))) := derives_neg_dualNeg_iff.symm
        _ ↔ Derives Γ (.neg (.neg (.dualNeg φ))) := by
            refine ⟨fun h ↦ .negIntro (.negElim
              (derives_neg_dualNeg_iff.mp (.hyp (Set.mem_insert _ _)))
              (h.weaken (Set.subset_insert _ _))),
              fun h ↦ .negIntro (.negElim
              (derives_neg_dualNeg_iff.mpr (.hyp (Set.mem_insert _ _)))
              (h.weaken (Set.subset_insert _ _)))⟩
        _ ↔ Derives Γ (.dualNeg φ) := lemma_DND
    have h₁ : Derives Γ (Formula.iterDualNeg (2 * (k + 1) + 1) α) ↔ Derives Γ (.dualNeg α) := by
      have heq : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [heq, Formula.iterDualNeg_succ, Formula.iterDualNeg_succ]
      exact (htriple _).trans ih.1
    have h₂ : Derives Γ (Formula.iterDualNeg (2 * (k + 1) + 2) α) ↔
        Derives Γ (.dualNeg (.dualNeg α)) := by
      have heq : 2 * (k + 1) + 2 = (2 * k + 2) + 2 := by omega
      rw [heq, Formula.iterDualNeg_succ, Formula.iterDualNeg_succ]
      exact (htriple _).trans ih.2
    exact ⟨h₁, h₂⟩

/-- Proposition 1(i) (Section 2, line 334): if `α ⊢ β`, then `Dβ ⊢ Dα`. -/
theorem prop_SD_i {α β : Formula Rel Var} (h : Derives {α} β) :
    Derives {Formula.dualNeg β} (Formula.dualNeg α) := by
  have h0 : Derives (∅ : Set (Formula Rel Var)) (.or β (.dualNeg α)) := by
    refine .orElim (Derives.dualNegIntro (α := α)) ?_ ?_
    · have h' : Derives (insert α ∅) β := by simpa using h
      exact Derives.orIntroLeft (β := .dualNeg α) h'
    · exact (Derives.hyp (Set.mem_insert _ _)).orIntroRight
  exact (Derives.hyp (Set.mem_singleton _)).dualNegElim h0

/-- Proposition 1(ii) (Section 2, line 336): if `α ⊣⊢ β`, then `Dα ⊣⊢ Dβ`. -/
theorem prop_SD_ii {α β : Formula Rel Var} (h : Derives {α} β ∧ Derives {β} α) :
    Derives {Formula.dualNeg α} (Formula.dualNeg β) ∧
      Derives {Formula.dualNeg β} (Formula.dualNeg α) :=
  ⟨prop_SD_i h.2, prop_SD_i h.1⟩

end ID3Deduction

end Papers.arxiv_2505_09302
