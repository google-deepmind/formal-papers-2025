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

public import «Papers».arxiv_2505_09302.ModalDeductionBase

/-!
# Gentzen Natural Deduction for `I□₃` (Section 2.1): Derived Rules and Congruence

Re-exports the core $\mathbf{I\Box_3}$ deduction calculus from `ModalDeductionBase` and develops:

- **Derived constant-domain and `[MCTN]` rules (`ModalFinDerives.negBoxOr`,
  `ModalFinDerives.constDomain`, `ModalFinDerives.doubleNegShift`, `ModalFinDerives.negBoxShift`)**:
  All four are proved directly from Section 2.1's Gentzen natural deduction rules with zero extra
  primitive constructors in `ModalFinDerives`.
- **Alpha-equivalence, bijective variable transport (`ModalFinDerives.mapVarsEquiv`), and
  Proposition 2(iv) (`prop_SB_iv`)**: Replacement of provably equivalent subformulas.
-/

public section

namespace Papers.arxiv_2505_09302

universe u v

section IBox3Deduction
variable {Rel : ℕ+ → Type u} {Var : Type v} [DecidableEq Var] [Infinite Var]

private theorem ModalFinDerives.weakenSingleton {Δ : List (ModalFormula Rel Var)}
    {ψ φ : ModalFormula Rel Var} (hψ : ψ ∈ Δ) (h : ModalFinDerives [ψ] φ) :
    ModalFinDerives Δ φ :=
  h.weaken fun _ hx ↦ (List.mem_singleton.mp hx) ▸ hψ

private lemma modalFinDerives_S {Δ : List (ModalFormula Rel Var)} {α : ModalFormula Rel Var} :
    ModalFinDerives Δ (.or (.neg α) (.neg (.neg α))) :=
  (modalDerives_empty_iff.mp (lemma_BLB_S (Γ := ∅))).weaken
    fun _ hφ ↦ False.elim (List.not_mem_nil hφ)

private lemma modalFinDerives_boxTND {Δ : List (ModalFormula Rel Var)} {α : ModalFormula Rel Var} :
    ModalFinDerives Δ (.or (.box α) (.neg (.box α))) :=
  (modalDerives_empty_iff.mp (lemma_BLB_boxTND (Γ := ∅))).weaken
    fun _ hφ ↦ False.elim (List.not_mem_nil hφ)

private lemma modalFinDerives_boxT {Δ : List (ModalFormula Rel Var)} {α : ModalFormula Rel Var}
    (h : ModalFinDerives Δ (.box α)) : ModalFinDerives Δ α := by
  have hd : ModalDerives {φ | φ ∈ Δ} (.box α) := ⟨Δ, fun _ hφ ↦ hφ, h⟩
  rcases lemma_BLB_T hd with ⟨Δ', hΔ', hd'⟩
  exact hd'.weaken hΔ'

private lemma modalFinDerives_boxDN_mp {Δ : List (ModalFormula Rel Var)}
    {α : ModalFormula Rel Var} (h : ModalFinDerives Δ (.neg (.neg (.box α)))) :
    ModalFinDerives Δ (.box α) := by
  have hd : ModalDerives {φ | φ ∈ Δ} (.neg (.neg (.box α))) := ⟨Δ, fun _ hφ ↦ hφ, h⟩
  rcases lemma_BLB_boxDN.mp hd with ⟨Δ', hΔ', hd'⟩
  exact hd'.weaken hΔ'

/-- Derived negated-necessity disjunction rule `¬□α, ¬□β ⊢_□ ¬□(α ∨ β)` from Section 2.1
rules. -/
theorem ModalFinDerives.negBoxOr {Δ : List (ModalFormula Rel Var)}
    {α β : ModalFormula Rel Var} (h₁ : ModalFinDerives Δ (.neg (.box α)))
    (h₂ : ModalFinDerives Δ (.neg (.box β))) :
    ModalFinDerives Δ (.neg (.box (.or α β))) := by
  have h_di : ModalFinDerives ([] : List (ModalFormula Rel Var))
      (.or α (.or β (.neg (.box (.or α β))))) :=
    .orElim (.negBoxIntro (α := .or α β))
      (.orElim (.hyp List.mem_cons_self)
        (.orIntroLeft (.hyp List.mem_cons_self))
        (.orIntroRight (.orIntroLeft (.hyp List.mem_cons_self))))
      (.orIntroRight (.orIntroRight (.hyp List.mem_cons_self)))
  have h_empty : ModalFinDerives ([] : List (ModalFormula Rel Var))
      (.or β (.or (.box α) (.neg (.box (.or α β))))) := by
    refine .orElim modalFinDerives_boxTND
      (.orIntroRight (.orIntroLeft (.hyp List.mem_cons_self))) ?_
    refine .orElim (.negBoxElim (.hyp List.mem_cons_self) h_di)
      (.orIntroLeft (.hyp List.mem_cons_self))
      (.orIntroRight (.orIntroRight (.hyp List.mem_cons_self)))
  refine .orElim (.negBoxElim h₂ h_empty) ?_ (.hyp List.mem_cons_self)
  exact .easq (.negElim (.hyp List.mem_cons_self)
    (h₁.weaken fun _ hφ ↦ List.mem_cons_of_mem _ hφ))

theorem ModalDerives.negBoxOr {Γ : Set (ModalFormula Rel Var)} {α β : ModalFormula Rel Var}
    (h₁ : ModalDerives Γ (.neg (.box α))) (h₂ : ModalDerives Γ (.neg (.box β))) :
    ModalDerives Γ (.neg (.box (.or α β))) := by
  rcases h₁ with ⟨Δ₁, hΔ₁, hd₁⟩
  rcases h₂ with ⟨Δ₂, hΔ₂, hd₂⟩
  refine ⟨Δ₁ ++ Δ₂, fun φ hφ ↦ (List.mem_append.mp hφ).elim (hΔ₁ φ) (hΔ₂ φ),
    .negBoxOr (hd₁.weaken fun _ h ↦ List.mem_append_left _ h)
      (hd₂.weaken fun _ h ↦ List.mem_append_right _ h)⟩

/-- Constant-domain schema `∀ x (α ∨ Q) ⊢_□ α ∨ ∀ x Q` when `x ∉ α.freeVars` (`Section 3.2`),
derived directly from Section 2.1 rules. -/
theorem ModalFinDerives.constDomain {Δ : List (ModalFormula Rel Var)} {x : Var}
    {α Q : ModalFormula Rel Var} (hx : x ∉ α.freeVars)
    (h : ModalFinDerives Δ (.all x (.or α Q))) :
    ModalFinDerives Δ (.or α (.all x Q)) := by
  let β : ModalFormula Rel Var := .all x (.or α Q)
  have hsplit : ModalFinDerives Δ
      (.or α (.or (.neg α) (.and (.box β) (.neg (.box α))))) := by
    refine .orElim (.negBoxIntro (α := α))
      (.orIntroLeft (.hyp List.mem_cons_self)) ?_
    refine .orElim (modalFinDerives_S (α := α))
      (.orIntroRight (.orIntroLeft (.hyp List.mem_cons_self))) ?_
    refine .orElim (modalFinDerives_boxTND (α := β))
      (.orIntroRight (.orIntroRight (.andIntro (.hyp List.mem_cons_self)
        (.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))) ?_
    have hβ : ModalFinDerives (.neg (.box β) :: .neg (.neg α) :: .neg (.box α) :: Δ) β :=
      h.weaken fun _ hφ ↦ List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hφ))
    exact .orElim (.boxReg hβ (.hyp List.mem_cons_self))
      (.orIntroLeft (.hyp List.mem_cons_self))
      (.orIntroRight (.orIntroLeft (.hyp List.mem_cons_self)))
  refine .orElim hsplit (.orIntroLeft (.hyp List.mem_cons_self)) ?_
  refine .orElim (.hyp List.mem_cons_self) ?_ ?_
  · refine .orIntroRight (.allIntro ∅ fun y _ ↦ ?_)
    have hall : ModalFinDerives
        (.neg α :: (.or (.neg α) (.and (.box β) (.neg (.box α)))) :: Δ)
        (.or α (Q.subst x y)) := by
      have heq : (ModalFormula.or α Q).subst x y = .or α (Q.subst x y) := by
        rw [ModalFormula.subst_or, ModalFormula.subst_eq_self_of_notMem_freeVars y hx]
      rw [← heq]
      exact .allElim (h.weaken fun _ hφ ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hφ))
    refine .orElim hall ?_ (.hyp List.mem_cons_self)
    exact .easq (.negElim (.hyp List.mem_cons_self)
      (.hyp (List.mem_cons_of_mem _ List.mem_cons_self)))
  · refine .orIntroRight (.allIntro ∅ fun y _ ↦ ?_)
    let Δy := (.and (.box β) (.neg (.box α))) ::
      (.or (.neg α) (.and (.box β) (.neg (.box α)))) :: Δ
    have hBoxβ : ModalFinDerives Δy (.box β) := .andElimLeft (.hyp List.mem_cons_self)
    have hnotBoxα : ModalFinDerives Δy (.neg (.box α)) := .andElimRight (.hyp List.mem_cons_self)
    have hsub_β : ModalDerives {β} (.or α (Q.subst x y)) := by
      have heq : (ModalFormula.or α Q).subst x y = .or α (Q.subst x y) := by
        rw [ModalFormula.subst_or, ModalFormula.subst_eq_self_of_notMem_freeVars y hx]
      rw [← heq]
      exact ModalDerives.allElim (.hyp (Set.mem_singleton _))
    have h_contra : ModalFinDerives (.neg (.box (.or α (Q.subst x y))) :: Δy) (.neg (.box β)) := by
      rcases prop_SB_i hsub_β with ⟨Δ', hΔ', hd'⟩
      exact hd'.weaken fun φ hφ ↦ by
        rcases Set.mem_singleton_iff.mp (hΔ' φ hφ) with rfl
        exact List.mem_cons_self
    have hnotBox_Q : ModalFinDerives Δy (.neg (.neg (.box (Q.subst x y)))) := by
      refine .negIntro ?_
      have hor : ModalFinDerives (.neg (.box (Q.subst x y)) :: Δy)
          (.neg (.box (.or α (Q.subst x y)))) :=
        .negBoxOr (hnotBoxα.weaken fun _ hφ ↦ List.mem_cons_of_mem _ hφ)
          (.hyp List.mem_cons_self)
      have hnb := hor.cut (h_contra.weaken fun φ hφ ↦ by
        rcases List.mem_cons.mp hφ with rfl | hm
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
      exact .negElim (hBoxβ.weaken fun _ hφ ↦ List.mem_cons_of_mem _ hφ) hnb
    exact modalFinDerives_boxT (modalFinDerives_boxDN_mp hnotBox_Q)

theorem ModalDerives.constDomain {Γ : Set (ModalFormula Rel Var)} {x : Var}
    {α Q : ModalFormula Rel Var} (hx : x ∉ α.freeVars)
    (h : ModalDerives Γ (.all x (.or α Q))) : ModalDerives Γ (.or α (.all x Q)) := by
  rcases h with ⟨Δ, hΔ, hd⟩; exact ⟨Δ, ⟨hΔ, .constDomain hx hd⟩⟩

/-- Constant-domain double-negation shift `∀ x ¬¬α ⊢_□ ¬¬∀ x α` (`MCTN`, Theorem 1), derived
from Section 2.1 rules. -/
theorem ModalFinDerives.doubleNegShift {Δ : List (ModalFormula Rel Var)} {x : Var}
    {α : ModalFormula Rel Var} (h : ModalFinDerives Δ (.all x (.neg (.neg α)))) :
    ModalFinDerives Δ (.neg (.neg (.all x α))) := by
  have h_lem : ModalFinDerives ([] : List (ModalFormula Rel Var))
      (.or (.ex x (.neg (.box α))) (.all x (.box α))) := by
    have hx : x ∉ (ModalFormula.ex x (.neg (.box α))).freeVars := by simp
    have hall : ModalFinDerives ([] : List (ModalFormula Rel Var))
        (.all x (.or (.ex x (.neg (.box α))) (.box α))) := by
      refine .allIntro ∅ fun y _ ↦ ?_
      rw [ModalFormula.subst_or, ModalFormula.subst_eq_self_of_notMem_freeVars y hx,
        ModalFormula.subst_box]
      refine .orElim (modalFinDerives_boxTND (α := α.subst x y))
        (.orIntroRight (.hyp List.mem_cons_self)) ?_
      refine .orIntroLeft (.exIntro (α := .neg (.box α)) (y := y) ?_)
      simpa only [ModalFormula.subst_neg, ModalFormula.subst_box] using .hyp List.mem_cons_self
    exact ModalFinDerives.constDomain hx hall
  refine .negIntro ?_
  refine .orElim (h_lem.weaken fun _ hφ ↦ False.elim (List.not_mem_nil hφ)) ?_ ?_
  · refine .exElim ∅ (.hyp List.mem_cons_self) fun y _ ↦ ?_
    let nbα : ModalFormula Rel Var := .neg (.box α)
    have hy_subst : nbα.subst x y = .neg (.box (α.subst x y)) := by simp [nbα]
    have hnotBox : ModalFinDerives
        (nbα.subst x y :: .ex x nbα :: .neg (.all x α) :: Δ)
        (.neg (.box (α.subst x y))) := by
      rw [← hy_subst]
      exact .hyp List.mem_cons_self
    have hnot_α : ModalFinDerives
        (nbα.subst x y :: .ex x nbα :: .neg (.all x α) :: Δ)
        (.neg (α.subst x y)) := by
      refine .negIntro ?_
      have hall_α : ModalFinDerives (α.subst x y :: nbα.subst x y ::
          .ex x nbα :: .neg (.all x α) :: Δ) (.all x α) := by
        refine .allIntro ∅ fun z _ ↦ ?_
        have hreg : ModalFinDerives (α.subst x y :: nbα.subst x y ::
            .ex x nbα :: .neg (.all x α) :: Δ)
            (.or (α.subst x z) (.neg (α.subst x z))) :=
          .boxReg (.hyp List.mem_cons_self) (hnotBox.weaken fun _ hφ ↦ List.mem_cons_of_mem _ hφ)
        refine .orElim hreg (.hyp List.mem_cons_self) ?_
        have hnn : ModalFinDerives (.neg (α.subst x z) :: α.subst x y ::
            nbα.subst x y :: .ex x nbα :: .neg (.all x α) :: Δ)
            (.neg (.neg (α.subst x z))) := by
          have heq : (ModalFormula.neg (.neg α)).subst x z = .neg (.neg (α.subst x z)) := by simp
          rw [← heq]
          exact .allElim (h.weaken fun _ hφ ↦
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hφ)))))
        exact .easq (.negElim (.hyp List.mem_cons_self) hnn)
      exact .negElim hall_α (.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))))
    have hnn_y : ModalFinDerives (nbα.subst x y :: .ex x nbα ::
        .neg (.all x α) :: Δ) (.neg (.neg (α.subst x y))) := by
      have heq : (ModalFormula.neg (.neg α)).subst x y = .neg (.neg (α.subst x y)) := by simp
      rw [← heq]
      exact .allElim (h.weaken fun _ hφ ↦ List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hφ)))
    exact .negElim hnot_α hnn_y
  · have hall_α : ModalFinDerives (.all x (.box α) :: .neg (.all x α) :: Δ) (.all x α) := by
      refine .allIntro ∅ fun z _ ↦ ?_
      have hbox : ModalFinDerives (.all x (.box α) :: .neg (.all x α) :: Δ)
          (.box (α.subst x z)) := by
        have heq : (ModalFormula.box α).subst x z = .box (α.subst x z) := by simp
        rw [← heq]
        exact .allElim (.hyp List.mem_cons_self)
      exact modalFinDerives_boxT hbox
    exact .negElim hall_α (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))

theorem ModalDerives.doubleNegShift {Γ : Set (ModalFormula Rel Var)} {x : Var}
    {α : ModalFormula Rel Var} (h : ModalDerives Γ (.all x (.neg (.neg α)))) :
    ModalDerives Γ (.neg (.neg (.all x α))) := by
  rcases h with ⟨Δ, hΔ, hd⟩; exact ⟨Δ, ⟨hΔ, .doubleNegShift hd⟩⟩

/-- Constant-domain negated-necessity shift `∀ x ¬□α ⊢_□ ¬□∃ x α` (`MCTN`), derived directly
from Section 2.1 rules. -/
theorem ModalFinDerives.negBoxShift {Δ : List (ModalFormula Rel Var)} {x : Var}
    {α : ModalFormula Rel Var} (h : ModalFinDerives Δ (.all x (.neg (.box α)))) :
    ModalFinDerives Δ (.neg (.box (.ex x α))) := by
  let c : ModalFormula Rel Var := .all x (.neg (.box α))
  let d : ModalFormula Rel Var := .box (.ex x α)
  let e : ModalFormula Rel Var := .and c d
  have hc_tnd : ModalFinDerives ([] : List (ModalFormula Rel Var)) (.or c (.neg c)) := by
    refine .orElim (modalFinDerives_S (α := c)) (.orIntroRight (.hyp List.mem_cons_self)) ?_
    refine .orIntroLeft (.allIntro ∅ fun y _ ↦ ?_)
    rw [ModalFormula.subst_neg, ModalFormula.subst_box]
    refine .negIntro ?_
    have hnotc : ModalFinDerives [.box (α.subst x y), .neg (.neg c)] (.neg c) := by
      refine .negIntro (.negElim (.hyp (List.mem_cons_of_mem _ List.mem_cons_self)) ?_)
      have hall : ModalFinDerives [c, .box (α.subst x y), .neg (.neg c)]
          ((ModalFormula.neg (.box α)).subst x y) :=
        ModalFinDerives.allElim (y := y) (.hyp List.mem_cons_self)
      simpa only [ModalFormula.subst_neg, ModalFormula.subst_box] using hall
    exact .negElim hnotc (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
  have he_tnd : ModalFinDerives ([] : List (ModalFormula Rel Var)) (.or e (.neg e)) := by
    refine .orElim hc_tnd ?_ ?_
    · refine .orElim (modalFinDerives_boxTND (α := .ex x α)) ?_ ?_
      · exact .orIntroLeft (.andIntro
          (.hyp (List.mem_cons_of_mem _ List.mem_cons_self)) (.hyp List.mem_cons_self))
      · exact .orIntroRight (.negIntro (.negElim
          (.andElimRight (.hyp List.mem_cons_self))
          (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))))
    · exact .orIntroRight (.negIntro (.negElim
        (.andElimLeft (.hyp List.mem_cons_self))
        (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))))
  have hex_e : ModalFinDerives [e] (.ex x α) :=
    modalFinDerives_boxT (.andElimRight (.hyp List.mem_cons_self))
  have hnot_z : ∀ z : Var, ModalFinDerives [e] (.neg (α.subst x z)) := by
    intro z
    have hreg_z : ModalFinDerives [e] (.or (α.subst x z) (.neg (α.subst x z))) := by
      refine .exElim ∅ hex_e fun y _ ↦ ?_
      have hnby : ModalFinDerives (α.subst x y :: [e]) (.neg (.box (α.subst x y))) := by
        have hall := ModalFinDerives.allElim (y := y)
          (.andElimLeft (.hyp (List.mem_cons_of_mem _ List.mem_cons_self) :
            ModalFinDerives (α.subst x y :: [e]) e))
        simpa only [ModalFormula.subst_neg, ModalFormula.subst_box] using hall
      exact .boxReg (.hyp List.mem_cons_self) hnby
    have h_empty_z : ModalFinDerives ([] : List (ModalFormula Rel Var))
        (.or (α.subst x z) (.or (.neg (α.subst x z)) (.neg e))) := by
      refine .orElim he_tnd ?_ (.orIntroRight (.orIntroRight (.hyp List.mem_cons_self)))
      exact .orElim (hreg_z.weakenSingleton List.mem_cons_self)
        (.orIntroLeft (.hyp List.mem_cons_self))
        (.orIntroRight (.orIntroLeft (.hyp List.mem_cons_self)))
    have hnbz : ModalFinDerives [e] (.neg (.box (α.subst x z))) := by
      have hall := ModalFinDerives.allElim (y := z)
        (.andElimLeft (.hyp List.mem_cons_self : ModalFinDerives [e] e))
      simpa only [ModalFormula.subst_neg, ModalFormula.subst_box] using hall
    refine .orElim (.negBoxElim hnbz h_empty_z) (.hyp List.mem_cons_self) ?_
    exact .easq (.negElim (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
      (.hyp List.mem_cons_self))
  have he_bot : ModalFinDerives [e] .bot :=
    .exElim ∅ hex_e fun z _ ↦ .negElim (.hyp List.mem_cons_self)
      ((hnot_z z).weaken fun _ hm ↦ List.mem_cons_of_mem _ hm)
  refine .negIntro ?_
  have he : ModalFinDerives (d :: Δ) e :=
    .andIntro (h.weaken fun _ hφ ↦ List.mem_cons_of_mem _ hφ) (.hyp List.mem_cons_self)
  exact he.cut (he_bot.weakenSingleton List.mem_cons_self)

theorem ModalDerives.negBoxShift {Γ : Set (ModalFormula Rel Var)} {x : Var}
    {α : ModalFormula Rel Var} (h : ModalDerives Γ (.all x (.neg (.box α)))) :
    ModalDerives Γ (.neg (.box (.ex x α))) := by
  rcases h with ⟨Δ, hΔ, hd⟩; exact ⟨Δ, ⟨hΔ, .negBoxShift hd⟩⟩

/-! ### Alpha-equivalence, bijective variable renaming, and Proposition 2(iv) -/

private inductive ModalAlphaEqN : ℕ → ModalFormula Rel Var → ModalFormula Rel Var → Prop
  | refl (φ : ModalFormula Rel Var) : ModalAlphaEqN 0 φ φ
  | trans {n m : ℕ} {φ ψ χ : ModalFormula Rel Var} :
      ModalAlphaEqN n φ ψ → ModalAlphaEqN m ψ χ → ModalAlphaEqN (max n m + 1) φ χ
  | and {n m : ℕ} {α₁ α₂ β₁ β₂ : ModalFormula Rel Var} :
      ModalAlphaEqN n α₁ α₂ → ModalAlphaEqN m β₁ β₂ →
      ModalAlphaEqN (max n m + 1) (.and α₁ β₁) (.and α₂ β₂)
  | or {n m : ℕ} {α₁ α₂ β₁ β₂ : ModalFormula Rel Var} :
      ModalAlphaEqN n α₁ α₂ → ModalAlphaEqN m β₁ β₂ →
      ModalAlphaEqN (max n m + 1) (.or α₁ β₁) (.or α₂ β₂)
  | neg {n : ℕ} {α β : ModalFormula Rel Var} :
      ModalAlphaEqN n α β → ModalAlphaEqN (n + 1) (.neg α) (.neg β)
  | box {n : ℕ} {α β : ModalFormula Rel Var} :
      ModalAlphaEqN n α β → ModalAlphaEqN (n + 1) (.box α) (.box β)
  | allCong {n : ℕ} {x : Var} {α β : ModalFormula Rel Var} :
      ModalAlphaEqN n α β → ModalAlphaEqN (n + 1) (.all x α) (.all x β)
  | exCong {n : ℕ} {x : Var} {α β : ModalFormula Rel Var} :
      ModalAlphaEqN n α β → ModalAlphaEqN (n + 1) (.ex x α) (.ex x β)
  | allRename {x y : Var} {α : ModalFormula Rel Var} (hy : y ∉ α.allVars) :
      ModalAlphaEqN 0 (.all x α) (.all y (α.mapVars (Equiv.swap x y)))
  | exRename {x y : Var} {α : ModalFormula Rel Var} (hy : y ∉ α.allVars) :
      ModalAlphaEqN 0 (.ex x α) (.ex y (α.mapVars (Equiv.swap x y)))

private inductive ModalAlphaEq : ModalFormula Rel Var → ModalFormula Rel Var → Prop
  | mk (n : ℕ) {φ ψ : ModalFormula Rel Var} (proof : ModalAlphaEqN n φ ψ) : ModalAlphaEq φ ψ

omit [Infinite Var] in
private theorem ModalAlphaEqN.size_eq {n : ℕ} {φ ψ : ModalFormula Rel Var}
    (h : ModalAlphaEqN n φ ψ) : φ.size = ψ.size := by
  induction h with
  | refl => rfl
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | and _ _ ih₁ ih₂ => simp [ModalFormula.size, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [ModalFormula.size, ih₁, ih₂]
  | neg _ ih => simp [ModalFormula.size, ih]
  | box _ ih => simp [ModalFormula.size, ih]
  | allCong _ ih => simp [ModalFormula.size, ih]
  | exCong _ ih => simp [ModalFormula.size, ih]
  | allRename => simp [ModalFormula.size, ModalFormula.size_mapVars]
  | exRename => simp [ModalFormula.size, ModalFormula.size_mapVars]

section
omit [Infinite Var]
private theorem ModalAlphaEq.refl (φ : ModalFormula Rel Var) : ModalAlphaEq φ φ := ⟨0, .refl φ⟩
private theorem ModalAlphaEq.trans {φ ψ χ : ModalFormula Rel Var}
    (h₁ : ModalAlphaEq φ ψ) (h₂ : ModalAlphaEq ψ χ) : ModalAlphaEq φ χ := by
  rcases h₁ with ⟨_, hn⟩; rcases h₂ with ⟨_, hm⟩; exact ⟨_, .trans hn hm⟩
private theorem ModalAlphaEq.and {α₁ α₂ β₁ β₂ : ModalFormula Rel Var}
    (h₁ : ModalAlphaEq α₁ α₂) (h₂ : ModalAlphaEq β₁ β₂) :
    ModalAlphaEq (.and α₁ β₁) (.and α₂ β₂) := by
  rcases h₁ with ⟨_, hn⟩; rcases h₂ with ⟨_, hm⟩; exact ⟨_, .and hn hm⟩
private theorem ModalAlphaEq.or {α₁ α₂ β₁ β₂ : ModalFormula Rel Var}
    (h₁ : ModalAlphaEq α₁ α₂) (h₂ : ModalAlphaEq β₁ β₂) :
    ModalAlphaEq (.or α₁ β₁) (.or α₂ β₂) := by
  rcases h₁ with ⟨_, hn⟩; rcases h₂ with ⟨_, hm⟩; exact ⟨_, .or hn hm⟩
private theorem ModalAlphaEq.neg {α β : ModalFormula Rel Var} (h : ModalAlphaEq α β) :
    ModalAlphaEq (.neg α) (.neg β) := by
  rcases h with ⟨_, hn⟩; exact ⟨_, .neg hn⟩
private theorem ModalAlphaEq.box {α β : ModalFormula Rel Var} (h : ModalAlphaEq α β) :
    ModalAlphaEq (.box α) (.box β) := by
  rcases h with ⟨_, hn⟩; exact ⟨_, .box hn⟩
private theorem ModalAlphaEq.allCong {x : Var} {α β : ModalFormula Rel Var}
    (h : ModalAlphaEq α β) : ModalAlphaEq (.all x α) (.all x β) := by
  rcases h with ⟨_, hn⟩; exact ⟨_, .allCong hn⟩
private theorem ModalAlphaEq.exCong {x : Var} {α β : ModalFormula Rel Var}
    (h : ModalAlphaEq α β) : ModalAlphaEq (.ex x α) (.ex x β) := by
  rcases h with ⟨_, hn⟩; exact ⟨_, .exCong hn⟩
private theorem ModalAlphaEq.allRename {x y : Var} {α : ModalFormula Rel Var}
    (hy : y ∉ α.allVars) :
    ModalAlphaEq (.all x α) (.all y (α.mapVars (Equiv.swap x y))) := ⟨0, .allRename hy⟩
private theorem ModalAlphaEq.exRename {x y : Var} {α : ModalFormula Rel Var}
    (hy : y ∉ α.allVars) :
    ModalAlphaEq (.ex x α) (.ex y (α.mapVars (Equiv.swap x y))) := ⟨0, .exRename hy⟩
end

omit [Infinite Var] in
private theorem mem_modalAllVars_mapVars_equiv_iff {σ : Var ≃ Var}
    {φ : ModalFormula Rel Var} {v : Var} :
    v ∈ (φ.mapVars σ).allVars ↔ σ.symm v ∈ φ.allVars := by
  induction φ with
  | bot => simp
  | rel _ _ args =>
    simp only [ModalFormula.mapVars_rel, ModalFormula.allVars_rel, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i, by simp⟩
    · rintro ⟨i, hi⟩; exact ⟨i, by simp [hi]⟩
  | and _ _ h₁ h₂ => simp [h₁, h₂]
  | or _ _ h₁ h₂ => simp [h₁, h₂]
  | neg _ h => simpa using h
  | box _ h => simpa using h
  | all z _ h =>
    simp only [ModalFormula.mapVars_all, ModalFormula.allVars_all, Finset.mem_insert, h]
    constructor
    · rintro (rfl | hm)
      · exact Or.inl (σ.symm_apply_apply z)
      · exact Or.inr hm
    · rintro (hm | hm)
      · exact Or.inl (by rw [← hm, σ.apply_symm_apply])
      · exact Or.inr hm
  | ex z _ h =>
    simp only [ModalFormula.mapVars_ex, ModalFormula.allVars_ex, Finset.mem_insert, h]
    constructor
    · rintro (rfl | hm)
      · exact Or.inl (σ.symm_apply_apply z)
      · exact Or.inr hm
    · rintro (hm | hm)
      · exact Or.inl (by rw [← hm, σ.apply_symm_apply])
      · exact Or.inr hm

omit [Infinite Var] in
private theorem mem_modalFreeVars_mapVars_equiv_iff {σ : Var ≃ Var}
    {φ : ModalFormula Rel Var} {v : Var} :
    v ∈ (φ.mapVars σ).freeVars ↔ σ.symm v ∈ φ.freeVars := by
  induction φ with
  | bot => simp
  | rel _ _ args =>
    simp only [ModalFormula.mapVars_rel, ModalFormula.freeVars_rel, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i, by simp⟩
    · rintro ⟨i, hi⟩; exact ⟨i, by simp [hi]⟩
  | and _ _ h₁ h₂ => simp [h₁, h₂]
  | or _ _ h₁ h₂ => simp [h₁, h₂]
  | neg _ h => simpa using h
  | box _ h => simpa using h
  | all z _ h =>
    simp only [ModalFormula.mapVars_all, ModalFormula.freeVars_all, Finset.mem_erase, ne_eq, h]
    constructor
    · rintro ⟨hvz, hm⟩
      exact ⟨fun h' ↦ hvz (by rw [← h', σ.apply_symm_apply]), hm⟩
    · rintro ⟨hvz, hm⟩
      exact ⟨fun h' ↦ hvz (by subst h'; exact σ.symm_apply_apply z), hm⟩
  | ex z _ h =>
    simp only [ModalFormula.mapVars_ex, ModalFormula.freeVars_ex, Finset.mem_erase, ne_eq, h]
    constructor
    · rintro ⟨hvz, hm⟩
      exact ⟨fun h' ↦ hvz (by rw [← h', σ.apply_symm_apply]), hm⟩
    · rintro ⟨hvz, hm⟩
      exact ⟨fun h' ↦ hvz (by subst h'; exact σ.symm_apply_apply z), hm⟩

omit [Infinite Var] in
private theorem ModalAlphaEq.symm {φ ψ : ModalFormula Rel Var} (h : ModalAlphaEq φ ψ) :
    ModalAlphaEq ψ φ := by
  rcases h with ⟨_, hn⟩
  induction hn with
  | refl _ => exact .refl _
  | trans _ _ ih₁ ih₂ => exact .trans ih₂ ih₁
  | and _ _ ih₁ ih₂ => exact .and ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact .or ih₁ ih₂
  | neg _ ih => exact .neg ih
  | box _ ih => exact .box ih
  | allCong _ ih => exact .allCong ih
  | exCong _ ih => exact .exCong ih
  | @allRename x y α hy =>
    by_cases hxy : x = y
    · subst hxy
      simp only [Equiv.swap_self, Equiv.coe_refl, ModalFormula.mapVars_id]
      exact ModalAlphaEq.refl _
    · have hx : x ∉ (α.mapVars (Equiv.swap x y)).allVars := by
        rw [mem_modalAllVars_mapVars_equiv_iff]; simpa using hy
      have hback : (α.mapVars (Equiv.swap x y)).mapVars (Equiv.swap y x) = α := by
        rw [ModalFormula.mapVars_comp, Equiv.swap_comm]
        have hid : (⇑(Equiv.swap x y) ∘ ⇑(Equiv.swap x y)) = id := by
          funext v
          simp only [Function.comp_def, Equiv.swap_apply_def]
          split_ifs <;> simp_all
        rw [hid]; exact ModalFormula.mapVars_id _
      conv_rhs => rw [← hback]
      exact .allRename hx
  | @exRename x y α hy =>
    by_cases hxy : x = y
    · subst hxy
      simp only [Equiv.swap_self, Equiv.coe_refl, ModalFormula.mapVars_id]
      exact ModalAlphaEq.refl _
    · have hx : x ∉ (α.mapVars (Equiv.swap x y)).allVars := by
        rw [mem_modalAllVars_mapVars_equiv_iff]; simpa using hy
      have hback : (α.mapVars (Equiv.swap x y)).mapVars (Equiv.swap y x) = α := by
        rw [ModalFormula.mapVars_comp, Equiv.swap_comm]
        have hid : (⇑(Equiv.swap x y) ∘ ⇑(Equiv.swap x y)) = id := by
          funext v
          simp only [Function.comp_def, Equiv.swap_apply_def]
          split_ifs <;> simp_all
        rw [hid]; exact ModalFormula.mapVars_id _
      conv_rhs => rw [← hback]
      exact .exRename hx

private theorem modal_mapVars_swap_alpha_subst (x : Var) {y : Var} {φ : ModalFormula Rel Var}
    (hy : y ∉ φ.allVars) :
    ModalAlphaEq (φ.mapVars (Equiv.swap x y)) (φ.subst x y) := by
  induction φ with
  | bot => simp only [ModalFormula.mapVars_bot, ModalFormula.subst_bot]; exact ModalAlphaEq.refl _
  | rel n r args =>
    simp only [ModalFormula.allVars_rel, Finset.mem_image, Finset.mem_univ, true_and,
      not_exists] at hy
    simp only [ModalFormula.mapVars_rel, ModalFormula.subst_rel]
    suffices h : (fun i ↦ Equiv.swap x y (args i)) =
        (fun i ↦ if args i = x then y else args i) by
      rw [h]; exact .refl _
    funext i
    by_cases hix : args i = x
    · simp [hix]
    · simp [Equiv.swap_apply_of_ne_of_ne hix (hy i), hix]
  | and α β h₁ h₂ =>
    simp only [ModalFormula.allVars_and, Finset.mem_union, not_or] at hy
    simp only [ModalFormula.mapVars_and, ModalFormula.subst_and]
    exact .and (h₁ hy.1) (h₂ hy.2)
  | or α β h₁ h₂ =>
    simp only [ModalFormula.allVars_or, Finset.mem_union, not_or] at hy
    simp only [ModalFormula.mapVars_or, ModalFormula.subst_or]
    exact .or (h₁ hy.1) (h₂ hy.2)
  | neg α h => simp only [ModalFormula.mapVars_neg, ModalFormula.subst_neg]; exact .neg (h hy)
  | box α h => simp only [ModalFormula.mapVars_box, ModalFormula.subst_box]; exact .box (h hy)
  | all z α h =>
    simp only [ModalFormula.allVars_all, Finset.mem_insert, not_or] at hy
    rw [ModalFormula.mapVars_all, ModalFormula.subst]
    split_ifs with hzx hzy
    · subst hzx
      rw [Equiv.swap_apply_left]
      exact (ModalAlphaEq.allRename hy.2).symm
    · exact absurd hzy.1 (Ne.symm hy.1)
    · rw [Equiv.swap_apply_of_ne_of_ne hzx (Ne.symm hy.1)]
      exact .allCong (h hy.2)
  | ex z α h =>
    simp only [ModalFormula.allVars_ex, Finset.mem_insert, not_or] at hy
    rw [ModalFormula.mapVars_ex, ModalFormula.subst]
    split_ifs with hzx hzy
    · subst hzx
      rw [Equiv.swap_apply_left]
      exact (ModalAlphaEq.exRename hy.2).symm
    · exact absurd hzy.1 (Ne.symm hy.1)
    · rw [Equiv.swap_apply_of_ne_of_ne hzx (Ne.symm hy.1)]
      exact .exCong (h hy.2)

private theorem modal_subst_swap_alpha_subst (x : Var) {y z : Var} {φ : ModalFormula Rel Var}
    (hy : y ∉ φ.allVars) (hz : z ∉ ({x, y} : Finset Var) ∪ φ.allVars) :
    ModalAlphaEq ((φ.mapVars (Equiv.swap x y)).subst y z) (φ.subst x z) := by
  have hz_all : z ∉ φ.allVars := fun h ↦ hz (Finset.mem_union_right _ h)
  have hz_swap : z ∉ (φ.mapVars (Equiv.swap x y)).allVars := by
    rw [mem_modalAllVars_mapVars_equiv_iff]
    have hzx : z ≠ x := fun h ↦ hz (by simp [h])
    have hzy : z ≠ y := fun h ↦ hz (by simp [h])
    simpa [Equiv.swap_apply_of_ne_of_ne hzx hzy] using hz_all
  have h1 : ModalAlphaEq ((φ.mapVars (Equiv.swap x y)).subst y z)
      ((φ.mapVars (Equiv.swap x y)).mapVars (Equiv.swap y z)) :=
    (modal_mapVars_swap_alpha_subst y hz_swap).symm
  have h2 : (φ.mapVars (Equiv.swap x y)).mapVars (Equiv.swap y z) =
      φ.mapVars (Equiv.swap x z) := by
    rw [ModalFormula.mapVars_comp]
    apply ModalFormula.mapVars_congr_allVars
    intro v hv
    have hvy : v ≠ y := fun h ↦ hy (h ▸ hv)
    have hvz : v ≠ z := fun h ↦ hz_all (h ▸ hv)
    by_cases hvx : v = x
    · subst hvx; simp
    · simp [Equiv.swap_apply_of_ne_of_ne hvx hvy,
        Equiv.swap_apply_of_ne_of_ne hvy hvz, Equiv.swap_apply_of_ne_of_ne hvx hvz]
  exact .trans h1 (h2 ▸ modal_mapVars_swap_alpha_subst x hz_all)

omit [Infinite Var] in
private theorem ModalAlphaEq.mapVars_equiv (σ : Var ≃ Var) {φ ψ : ModalFormula Rel Var}
    (h : ModalAlphaEq φ ψ) : ModalAlphaEq (φ.mapVars σ) (ψ.mapVars σ) := by
  rcases h with ⟨_, hn⟩
  induction hn with
  | refl _ => exact .refl _
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | and _ _ ih₁ ih₂ => exact .and ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact .or ih₁ ih₂
  | neg _ ih => exact .neg ih
  | box _ ih => exact .box ih
  | allCong _ ih => exact .allCong ih
  | exCong _ ih => exact .exCong ih
  | @allRename x y α hy =>
    have hy' : σ y ∉ (α.mapVars σ).allVars := by
      rwa [mem_modalAllVars_mapVars_equiv_iff, Equiv.symm_apply_apply]
    have hcomp : (α.mapVars (Equiv.swap x y)).mapVars σ =
        (α.mapVars σ).mapVars (Equiv.swap (σ x) (σ y)) := by
      rw [ModalFormula.mapVars_comp, ModalFormula.mapVars_comp]
      congr 1; funext v
      simp only [Function.comp_def, Equiv.swap_apply_def]
      split_ifs <;> simp_all
    rw [ModalFormula.mapVars_all, ModalFormula.mapVars_all, hcomp]
    exact .allRename hy'
  | @exRename x y α hy =>
    have hy' : σ y ∉ (α.mapVars σ).allVars := by
      rwa [mem_modalAllVars_mapVars_equiv_iff, Equiv.symm_apply_apply]
    have hcomp : (α.mapVars (Equiv.swap x y)).mapVars σ =
        (α.mapVars σ).mapVars (Equiv.swap (σ x) (σ y)) := by
      rw [ModalFormula.mapVars_comp, ModalFormula.mapVars_comp]
      congr 1; funext v
      simp only [Function.comp_def, Equiv.swap_apply_def]
      split_ifs <;> simp_all
    rw [ModalFormula.mapVars_ex, ModalFormula.mapVars_ex, hcomp]
    exact .exRename hy'

private theorem ModalAlphaEqN.modalFinDerives_both {n : ℕ} {φ ψ : ModalFormula Rel Var}
    (h : ModalAlphaEqN n φ ψ) :
    ModalFinDerives [φ] ψ ∧ ModalFinDerives [ψ] φ := by
  cases h with
  | refl _ =>
    exact ⟨.hyp List.mem_cons_self, .hyp List.mem_cons_self⟩
  | trans h₁ h₂ =>
    have hsz := (ModalAlphaEqN.size_eq h₁).symm
    have ih₁ := h₁.modalFinDerives_both
    have ih₂ := h₂.modalFinDerives_both
    refine ⟨ih₁.1.cut (ih₂.1.weakenSingleton List.mem_cons_self),
      ih₂.2.cut (ih₁.2.weakenSingleton List.mem_cons_self)⟩
  | and h₁ h₂ =>
    have ih₁ := h₁.modalFinDerives_both
    have ih₂ := h₂.modalFinDerives_both
    refine ⟨.andIntro
      ((ModalFinDerives.andElimLeft (.hyp List.mem_cons_self)).cut
        (ih₁.1.weakenSingleton List.mem_cons_self))
      ((ModalFinDerives.andElimRight (.hyp List.mem_cons_self)).cut
        (ih₂.1.weakenSingleton List.mem_cons_self)),
      .andIntro
      ((ModalFinDerives.andElimLeft (.hyp List.mem_cons_self)).cut
        (ih₁.2.weakenSingleton List.mem_cons_self))
      ((ModalFinDerives.andElimRight (.hyp List.mem_cons_self)).cut
        (ih₂.2.weakenSingleton List.mem_cons_self))⟩
  | or h₁ h₂ =>
    have ih₁ := h₁.modalFinDerives_both
    have ih₂ := h₂.modalFinDerives_both
    refine ⟨.orElim (.hyp List.mem_cons_self)
        (.orIntroLeft (ih₁.1.weakenSingleton List.mem_cons_self))
        (.orIntroRight (ih₂.1.weakenSingleton List.mem_cons_self)),
      .orElim (.hyp List.mem_cons_self)
        (.orIntroLeft (ih₁.2.weakenSingleton List.mem_cons_self))
        (.orIntroRight (ih₂.2.weakenSingleton List.mem_cons_self))⟩
  | neg h₁ =>
    have ih := h₁.modalFinDerives_both
    refine ⟨.negIntro (.negElim
        (ih.2.weakenSingleton List.mem_cons_self)
        (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))),
      .negIntro (.negElim
        (ih.1.weakenSingleton List.mem_cons_self)
        (.hyp (List.mem_cons_of_mem _ List.mem_cons_self)))⟩
  | @box _ α β h₁ =>
    have ih := h₁.modalFinDerives_both
    have hd₁ : ModalDerives {.box α} (.box β) :=
      prop_SB_ii ⟨[α], fun _ h ↦ (List.mem_singleton.mp h) ▸ Set.mem_singleton _, ih.1⟩
    have hd₂ : ModalDerives {.box β} (.box α) :=
      prop_SB_ii ⟨[β], fun _ h ↦ (List.mem_singleton.mp h) ▸ Set.mem_singleton _, ih.2⟩
    rcases hd₁ with ⟨Δ₁, hΔ₁, hd₁⟩
    rcases hd₂ with ⟨Δ₂, hΔ₂, hd₂⟩
    exact ⟨hd₁.weaken fun φ hφ ↦ List.mem_singleton.mpr (Set.mem_singleton_iff.mp (hΔ₁ φ hφ)),
      hd₂.weaken fun φ hφ ↦ List.mem_singleton.mpr (Set.mem_singleton_iff.mp (hΔ₂ φ hφ))⟩
  | @allCong m x α β hαβ =>
    have hsz := (ModalAlphaEqN.size_eq hαβ).symm
    refine ⟨.allIntro ({x} ∪ α.allVars ∪ β.allVars) fun z hz ↦ ?_,
      .allIntro ({x} ∪ α.allVars ∪ β.allVars) fun z hz ↦ ?_⟩
    · have hzα : z ∉ α.allVars := fun hm ↦ hz (by simp [hm])
      have hzβ : z ∉ β.allVars := fun hm ↦ hz (by simp [hm])
      rcases (modal_mapVars_swap_alpha_subst x hzα).symm with ⟨_, h₁⟩
      rcases (ModalAlphaEq.mapVars_equiv (Equiv.swap x z) ⟨m, hαβ⟩) with ⟨_, h₂⟩
      rcases (modal_mapVars_swap_alpha_subst x hzβ) with ⟨_, h₃⟩
      have hαz : ModalFinDerives [.all x α] (α.mapVars (Equiv.swap x z)) :=
        (ModalFinDerives.allElim (.hyp List.mem_cons_self)).cut
          (h₁.modalFinDerives_both.1.weakenSingleton List.mem_cons_self)
      have hmid := h₂.modalFinDerives_both.1
      have hβz := h₃.modalFinDerives_both.1
      exact hαz.cut ((hmid.cut (hβz.weakenSingleton List.mem_cons_self)).weakenSingleton
        List.mem_cons_self)
    · have hzα : z ∉ α.allVars := fun hm ↦ hz (by simp [hm])
      have hzβ : z ∉ β.allVars := fun hm ↦ hz (by simp [hm])
      rcases (modal_mapVars_swap_alpha_subst x hzβ).symm with ⟨_, h₁⟩
      rcases (ModalAlphaEq.mapVars_equiv (Equiv.swap x z) ⟨m, hαβ⟩) with ⟨_, h₂⟩
      rcases (modal_mapVars_swap_alpha_subst x hzα) with ⟨_, h₃⟩
      have hβz : ModalFinDerives [.all x β] (β.mapVars (Equiv.swap x z)) :=
        (ModalFinDerives.allElim (.hyp List.mem_cons_self)).cut
          (h₁.modalFinDerives_both.1.weakenSingleton List.mem_cons_self)
      have hmid := h₂.modalFinDerives_both.2
      have hαz := h₃.modalFinDerives_both.1
      exact hβz.cut ((hmid.cut (hαz.weakenSingleton List.mem_cons_self)).weakenSingleton
        List.mem_cons_self)
  | @exCong m x α β hαβ =>
    have hsz := (ModalAlphaEqN.size_eq hαβ).symm
    refine ⟨.exElim ({x} ∪ α.allVars ∪ β.allVars) (.hyp List.mem_cons_self)
        fun z hz ↦ ?_,
      .exElim ({x} ∪ α.allVars ∪ β.allVars) (.hyp List.mem_cons_self)
        fun z hz ↦ ?_⟩
    · have hzα : z ∉ α.allVars := fun hm ↦ hz (by simp [hm])
      have hzβ : z ∉ β.allVars := fun hm ↦ hz (by simp [hm])
      rcases (modal_mapVars_swap_alpha_subst x hzα).symm with ⟨_, h₁⟩
      rcases (ModalAlphaEq.mapVars_equiv (Equiv.swap x z) ⟨m, hαβ⟩) with ⟨_, h₂⟩
      rcases (modal_mapVars_swap_alpha_subst x hzβ) with ⟨_, h₃⟩
      refine .exIntro (x := x) (y := z) ?_
      have hαz := h₁.modalFinDerives_both.1
      have hmid := h₂.modalFinDerives_both.1
      have hβz := h₃.modalFinDerives_both.1
      exact (hαz.cut ((hmid.cut (hβz.weakenSingleton List.mem_cons_self)).weakenSingleton
        List.mem_cons_self)).weakenSingleton List.mem_cons_self
    · have hzα : z ∉ α.allVars := fun hm ↦ hz (by simp [hm])
      have hzβ : z ∉ β.allVars := fun hm ↦ hz (by simp [hm])
      rcases (modal_mapVars_swap_alpha_subst x hzβ).symm with ⟨_, h₁⟩
      rcases (ModalAlphaEq.mapVars_equiv (Equiv.swap x z) ⟨m, hαβ⟩) with ⟨_, h₂⟩
      rcases (modal_mapVars_swap_alpha_subst x hzα) with ⟨_, h₃⟩
      refine .exIntro (x := x) (y := z) ?_
      have hβz := h₁.modalFinDerives_both.1
      have hmid := h₂.modalFinDerives_both.2
      have hαz := h₃.modalFinDerives_both.1
      exact (hβz.cut ((hmid.cut (hαz.weakenSingleton List.mem_cons_self)).weakenSingleton
        List.mem_cons_self)).weakenSingleton List.mem_cons_self
  | @allRename x y α hy =>
    refine ⟨.allIntro ({x, y} ∪ α.allVars) fun z hz ↦ ?_,
      .allIntro ({x, y} ∪ α.allVars) fun z hz ↦ ?_⟩
    · rcases (modal_subst_swap_alpha_subst x hy hz).symm with ⟨_, h₁⟩
      exact (ModalFinDerives.allElim (.hyp List.mem_cons_self)).cut
        (h₁.modalFinDerives_both.1.weakenSingleton List.mem_cons_self)
    · rcases (modal_subst_swap_alpha_subst x hy hz) with ⟨_, h₁⟩
      exact (ModalFinDerives.allElim (.hyp List.mem_cons_self)).cut
        (h₁.modalFinDerives_both.1.weakenSingleton List.mem_cons_self)
  | @exRename x y α hy =>
    refine ⟨.exElim ({x, y} ∪ α.allVars) (.hyp List.mem_cons_self) fun z hz ↦ ?_,
      .exElim ({x, y} ∪ α.allVars) (.hyp List.mem_cons_self) fun z hz ↦ ?_⟩
    · rcases (modal_subst_swap_alpha_subst x hy hz).symm with ⟨_, h₁⟩
      refine .exIntro (x := y) (y := z) ?_
      exact h₁.modalFinDerives_both.1.weakenSingleton List.mem_cons_self
    · rcases (modal_subst_swap_alpha_subst x hy hz) with ⟨_, h₁⟩
      refine .exIntro (x := x) (y := z) ?_
      exact h₁.modalFinDerives_both.1.weakenSingleton List.mem_cons_self
termination_by (φ.size, n)
decreasing_by
  all_goals
    simp_wf
    try rw [hsz]
    simp only [ModalFormula.size_subst, ModalFormula.size_mapVars] at *
    simp_all only [ModalFormula.size]
    first
    | left; omega
    | right; omega

private theorem ModalAlphaEq.modalFinDerives_both {φ ψ : ModalFormula Rel Var}
    (h : ModalAlphaEq φ ψ) : ModalFinDerives [φ] ψ ∧ ModalFinDerives [ψ] φ := by
  rcases h with ⟨_, hn⟩
  exact hn.modalFinDerives_both

private theorem exists_modalAlphaEq_avoiding (φ : ModalFormula Rel Var) (F : Finset Var) :
    ∃ ψ : ModalFormula Rel Var, ModalAlphaEq φ ψ ∧ ∀ v ∈ ψ.allVars, v ∈ φ.freeVars ∨ v ∉ F := by
  induction φ with
  | bot => exact ⟨.bot, .refl _, by simp [ModalFormula.allVars_bot]⟩
  | rel n r args => exact ⟨.rel n r args, .refl _, fun v hv ↦ Or.inl hv⟩
  | and α β ih₁ ih₂ =>
    rcases ih₁ with ⟨α', hα', h₁⟩
    rcases ih₂ with ⟨β', hβ', h₂⟩
    refine ⟨.and α' β', .and hα' hβ', fun v hv ↦ ?_⟩
    simp only [ModalFormula.allVars_and, ModalFormula.freeVars_and, Finset.mem_union] at hv ⊢
    rcases hv with hv | hv
    · exact (h₁ v hv).imp_left Or.inl
    · exact (h₂ v hv).imp_left Or.inr
  | or α β ih₁ ih₂ =>
    rcases ih₁ with ⟨α', hα', h₁⟩
    rcases ih₂ with ⟨β', hβ', h₂⟩
    refine ⟨.or α' β', .or hα' hβ', fun v hv ↦ ?_⟩
    simp only [ModalFormula.allVars_or, ModalFormula.freeVars_or, Finset.mem_union] at hv ⊢
    rcases hv with hv | hv
    · exact (h₁ v hv).imp_left Or.inl
    · exact (h₂ v hv).imp_left Or.inr
  | neg α ih =>
    rcases ih with ⟨α', hα', h₁⟩
    exact ⟨.neg α', .neg hα', h₁⟩
  | box α ih =>
    rcases ih with ⟨α', hα', h₁⟩
    exact ⟨.box α', .box hα', h₁⟩
  | all x α ih =>
    rcases ih with ⟨α', hα', h₁⟩
    set z := freshVar ({x} ∪ α'.allVars ∪ F)
    have hz : z ∉ ({x} ∪ α'.allVars ∪ F) := freshVar_notMem _
    have hzα' : z ∉ α'.allVars := fun hm ↦ hz (by simp [hm])
    have hzF : z ∉ F := fun hm ↦ hz (by simp [hm])
    refine ⟨.all z (α'.mapVars (Equiv.swap x z)), .trans (.allCong hα') (.allRename hzα'), ?_⟩
    intro v hv
    simp only [ModalFormula.allVars_all, ModalFormula.freeVars_all, Finset.mem_insert,
      Finset.mem_erase] at hv ⊢
    rcases hv with rfl | hv
    · exact Or.inr hzF
    · have hu := mem_modalAllVars_mapVars_equiv_iff.mp hv
      by_cases hvz : v = z
      · subst hvz; exact Or.inr hzF
      · by_cases hvx : v = x
        · subst hvx
          rw [Equiv.symm_swap, Equiv.swap_apply_left] at hu
          exact absurd hu hzα'
        · simp only [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hvx hvz] at hu
          exact (h₁ v hu).imp_left fun hm ↦ ⟨hvx, hm⟩
  | ex x α ih =>
    rcases ih with ⟨α', hα', h₁⟩
    set z := freshVar ({x} ∪ α'.allVars ∪ F)
    have hz : z ∉ ({x} ∪ α'.allVars ∪ F) := freshVar_notMem _
    have hzα' : z ∉ α'.allVars := fun hm ↦ hz (by simp [hm])
    have hzF : z ∉ F := fun hm ↦ hz (by simp [hm])
    refine ⟨.ex z (α'.mapVars (Equiv.swap x z)), .trans (.exCong hα') (.exRename hzα'), ?_⟩
    intro v hv
    simp only [ModalFormula.allVars_ex, ModalFormula.freeVars_ex, Finset.mem_insert,
      Finset.mem_erase] at hv ⊢
    rcases hv with rfl | hv
    · exact Or.inr hzF
    · have hu := mem_modalAllVars_mapVars_equiv_iff.mp hv
      by_cases hvz : v = z
      · subst hvz; exact Or.inr hzF
      · by_cases hvx : v = x
        · subst hvx
          rw [Equiv.symm_swap, Equiv.swap_apply_left] at hu
          exact absurd hu hzα'
        · simp only [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hvx hvz] at hu
          exact (h₁ v hu).imp_left fun hm ↦ ⟨hvx, hm⟩

private theorem ModalFormula.mapVars_subst_alpha (σ : Var ≃ Var) (x y : Var)
    (φ : ModalFormula Rel Var) :
    ModalAlphaEq ((φ.mapVars σ).subst (σ x) (σ y)) ((φ.subst x y).mapVars σ) := by
  induction φ using ModalFormula.subst.induct (Rel := Rel) x y generalizing σ with
  | case1 => simp only [ModalFormula.mapVars_bot, ModalFormula.subst_bot]; exact ModalAlphaEq.refl _
  | case2 n r args =>
    simp only [ModalFormula.mapVars_rel, ModalFormula.subst_rel]
    suffices h : (fun i ↦ if σ (args i) = σ x then σ y else σ (args i)) =
        (fun i ↦ σ (if args i = x then y else args i)) by
      rw [h]; exact .refl _
    funext i
    by_cases hix : args i = x
    · simp [hix]
    · simp [hix, σ.injective.ne hix]
  | case3 _ _ ih₁ ih₂ =>
    simp only [ModalFormula.mapVars_and, ModalFormula.subst_and]; exact .and (ih₁ σ) (ih₂ σ)
  | case4 _ _ ih₁ ih₂ =>
    simp only [ModalFormula.mapVars_or, ModalFormula.subst_or]; exact .or (ih₁ σ) (ih₂ σ)
  | case5 _ ih =>
    simp only [ModalFormula.mapVars_neg, ModalFormula.subst_neg]; exact .neg (ih σ)
  | case6 _ ih =>
    simp only [ModalFormula.mapVars_box, ModalFormula.subst_box]; exact .box (ih σ)
  | case7 =>
    simp only [ModalFormula.mapVars_all, ModalFormula.subst, ↓reduceIte]; exact .refl _
  | case8 z α hz hxy _ ih =>
    have hsz : σ z ≠ σ x := σ.injective.ne hz
    have hsxy : σ z = σ y ∧ σ x ∈ (α.mapVars σ).freeVars := by
      refine ⟨congrArg σ hxy.1, ?_⟩
      rw [mem_modalFreeVars_mapVars_equiv_iff, Equiv.symm_apply_apply]
      exact hxy.2
    rw [ModalFormula.mapVars_all, ModalFormula.subst, ite_eq_right hsz, ite_eq_left hsxy,
      ModalFormula.subst, ite_eq_right hz, ite_eq_left hxy, ModalFormula.mapVars_all]
    dsimp only
    set S₁ := ({σ x, σ y} : Finset Var) ∪ (α.mapVars σ).allVars
    set S₂ := ({x, y} : Finset Var) ∪ α.allVars
    set w₁ := freshVar S₁
    set w₂ := freshVar S₂
    have hw₁ : w₁ ∉ S₁ := freshVar_notMem S₁
    have hw₂ : w₂ ∉ S₂ := freshVar_notMem S₂
    set body₁ := ((α.mapVars σ).mapVars (varVariant id (σ z) w₁)).subst (σ x) (σ y)
    set body₂ := ((α.mapVars (varVariant id z w₂)).subst x y).mapVars σ
    set S₃ := ({σ x, σ y, w₁, σ w₂} : Finset Var) ∪ (α.mapVars σ).allVars ∪
      body₁.allVars ∪ body₂.allVars
    set w₃ := freshVar S₃
    have hw₃ : w₃ ∉ S₃ := freshVar_notMem S₃
    have hw₁_all : w₁ ∉ (α.mapVars σ).allVars := fun h ↦ hw₁ (by simp [S₁, h])
    have hw₂_all : w₂ ∉ α.allVars := fun h ↦ hw₂ (by simp [S₂, h])
    have hstep₁ : ModalAlphaEq (.all w₁ body₁) (.all w₃ (body₁.mapVars (Equiv.swap w₁ w₃))) :=
      .allRename (fun h ↦ hw₃ (by simp [S₃, h]))
    have hstep₂ : ModalAlphaEq (.all w₃ (body₂.mapVars (Equiv.swap (σ w₂) w₃)))
        (.all (σ w₂) body₂) :=
      (ModalAlphaEq.allRename (fun h ↦ hw₃ (by simp [S₃, h]))).symm
    rcases exists_modalAlphaEq_avoiding ((α.mapVars (varVariant id z w₂)).subst x y)
      {σ.symm w₁, σ.symm w₃} with ⟨γ, hγ, hγ_avoid⟩
    set σ₁ : Var ≃ Var := σ.trans (Equiv.swap (σ w₂) w₁)
    set σ₂ : Var ≃ Var := σ.trans (Equiv.swap (σ w₂) w₃)
    have hσ₁x : σ₁ x = σ x := by
      have h1 : σ x ≠ σ w₂ := σ.injective.ne (fun h ↦ hw₂ (by simp [S₂, h]))
      have h2 : σ x ≠ w₁ := fun h ↦ hw₁ (by simp [S₁, h])
      simp [σ₁, Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hσ₁y : σ₁ y = σ y := by
      have h1 : σ y ≠ σ w₂ := σ.injective.ne (fun h ↦ hw₂ (by simp [S₂, h]))
      have h2 : σ y ≠ w₁ := fun h ↦ hw₁ (by simp [S₁, h])
      simp [σ₁, Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hbody₁_eq : body₁ =
        ((α.mapVars (varVariant id z w₂)).mapVars σ₁).subst (σ₁ x) (σ₁ y) := by
      rw [hσ₁x, hσ₁y]
      dsimp only [body₁]
      congr 1
      rw [ModalFormula.mapVars_comp, ModalFormula.mapVars_comp]
      apply ModalFormula.mapVars_congr_allVars
      intro v hv
      have hv_ne_w₂ : v ≠ w₂ := fun h ↦ hw₂_all (h ▸ hv)
      have hsv_ne_sw₂ : σ v ≠ σ w₂ := σ.injective.ne hv_ne_w₂
      have hsv_ne_w₁ : σ v ≠ w₁ := fun h ↦ hw₁_all (h ▸
        mem_modalAllVars_mapVars_equiv_iff.mpr (by simpa using hv))
      by_cases hvz : v = z
      · subst hvz; simp [σ₁, varVariant]
      · have hsvz : σ v ≠ σ z := σ.injective.ne hvz
        simp [Function.comp_def, varVariant, hvz, hsvz, σ₁,
          Equiv.swap_apply_of_ne_of_ne hsv_ne_sw₂ hsv_ne_w₁]
    have hmid₁ : ModalAlphaEq (body₁.mapVars (Equiv.swap w₁ w₃))
        ((γ.mapVars σ₁).mapVars (Equiv.swap w₁ w₃)) := by
      rw [hbody₁_eq]
      exact (ModalAlphaEq.trans (ih σ₁) (hγ.mapVars_equiv σ₁)).mapVars_equiv (Equiv.swap w₁ w₃)
    have hmid₂ : ModalAlphaEq (γ.mapVars σ₂) (body₂.mapVars (Equiv.swap (σ w₂) w₃)) := by
      have h2 := (hγ.mapVars_equiv σ₂).symm
      have hcomp_lhs : (((α.mapVars (varVariant id z w₂)).subst x y).mapVars σ₂) =
          body₂.mapVars (Equiv.swap (σ w₂) w₃) := by
        dsimp only [body₂]; rw [ModalFormula.mapVars_comp]; rfl
      rw [hcomp_lhs] at h2
      exact h2
    have hγ_bridge : (γ.mapVars σ₁).mapVars (Equiv.swap w₁ w₃) = γ.mapVars σ₂ := by
      rw [ModalFormula.mapVars_comp]
      apply ModalFormula.mapVars_congr_allVars
      intro v hv
      by_cases hvw₂ : v = w₂
      · subst hvw₂
        simp [Function.comp_def, σ₁, σ₂, Equiv.swap_apply_left]
      · have hsv_ne_sw₂ : σ v ≠ σ w₂ := σ.injective.ne hvw₂
        have hsv_ne_w₁ : σ v ≠ w₁ := by
          rcases hγ_avoid v hv with hfv | hnotF
          · have hsub := ModalFormula.freeVars_subst_subset x y
              (α.mapVars (varVariant id z w₂)) hfv
            simp only [Finset.mem_insert, Finset.mem_erase] at hsub
            intro h; apply hw₁
            simp only [S₁, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
            rcases hsub with rfl | ⟨_, hmap⟩
            · exact Or.inl (Or.inr h.symm)
            · have hm := ModalFormula.freeVars_mapVars_subset (varVariant id z w₂) α hmap
              rcases Finset.mem_image.mp hm with ⟨u, hu, rfl⟩
              by_cases huz : u = z
              · subst huz; simp [varVariant] at hvw₂
              · rw [varVariant_of_ne _ _ huz] at h
                right; exact h ▸ mem_modalAllVars_mapVars_equiv_iff.mpr
                  (by simpa using ModalFormula.freeVars_subset_allVars _ hu)
          · intro h; apply hnotF; simp [← h]
        have hsv_ne_w₃ : σ v ≠ w₃ := by
          rcases hγ_avoid v hv with hfv | hnotF
          · have hsub := ModalFormula.freeVars_subst_subset x y
              (α.mapVars (varVariant id z w₂)) hfv
            simp only [Finset.mem_insert, Finset.mem_erase] at hsub
            intro h; apply hw₃
            simp only [S₃, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
            rcases hsub with rfl | ⟨_, hmap⟩
            · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl h.symm))))
            · have hm := ModalFormula.freeVars_mapVars_subset (varVariant id z w₂) α hmap
              rcases Finset.mem_image.mp hm with ⟨u, hu, rfl⟩
              by_cases huz : u = z
              · subst huz; simp [varVariant] at hvw₂
              · rw [varVariant_of_ne _ _ huz] at h
                left; left; right; exact h ▸ mem_modalAllVars_mapVars_equiv_iff.mpr
                  (by simpa using ModalFormula.freeVars_subset_allVars _ hu)
          · intro h; apply hnotF; simp [← h]
        simp [Function.comp_def, σ₁, σ₂, Equiv.swap_apply_of_ne_of_ne hsv_ne_sw₂ hsv_ne_w₁,
          Equiv.swap_apply_of_ne_of_ne hsv_ne_w₁ hsv_ne_w₃,
          Equiv.swap_apply_of_ne_of_ne hsv_ne_sw₂ hsv_ne_w₃]
    rw [hγ_bridge] at hmid₁
    exact .trans hstep₁ (.trans (.allCong (.trans hmid₁ hmid₂)) hstep₂)
  | case9 z α hz hxy ih =>
    have hsz : σ z ≠ σ x := σ.injective.ne hz
    have hsxy : ¬(σ z = σ y ∧ σ x ∈ (α.mapVars σ).freeVars) := by
      intro ⟨h1, h2⟩
      apply hxy
      refine ⟨σ.injective h1, ?_⟩
      rwa [mem_modalFreeVars_mapVars_equiv_iff, Equiv.symm_apply_apply] at h2
    simp only [ModalFormula.mapVars_all, ModalFormula.subst, ite_eq_right hz, ite_eq_right hxy,
      ite_eq_right hsz, ite_eq_right hsxy]
    exact .allCong (ih σ)
  | case10 =>
    simp only [ModalFormula.mapVars_ex, ModalFormula.subst, ↓reduceIte]; exact .refl _
  | case11 z α hz hxy _ ih =>
    have hsz : σ z ≠ σ x := σ.injective.ne hz
    have hsxy : σ z = σ y ∧ σ x ∈ (α.mapVars σ).freeVars := by
      refine ⟨congrArg σ hxy.1, ?_⟩
      rw [mem_modalFreeVars_mapVars_equiv_iff, Equiv.symm_apply_apply]
      exact hxy.2
    rw [ModalFormula.mapVars_ex, ModalFormula.subst, ite_eq_right hsz, ite_eq_left hsxy,
      ModalFormula.subst, ite_eq_right hz, ite_eq_left hxy, ModalFormula.mapVars_ex]
    dsimp only
    set S₁ := ({σ x, σ y} : Finset Var) ∪ (α.mapVars σ).allVars
    set S₂ := ({x, y} : Finset Var) ∪ α.allVars
    set w₁ := freshVar S₁
    set w₂ := freshVar S₂
    have hw₁ : w₁ ∉ S₁ := freshVar_notMem S₁
    have hw₂ : w₂ ∉ S₂ := freshVar_notMem S₂
    set body₁ := ((α.mapVars σ).mapVars (varVariant id (σ z) w₁)).subst (σ x) (σ y)
    set body₂ := ((α.mapVars (varVariant id z w₂)).subst x y).mapVars σ
    set S₃ := ({σ x, σ y, w₁, σ w₂} : Finset Var) ∪ (α.mapVars σ).allVars ∪
      body₁.allVars ∪ body₂.allVars
    set w₃ := freshVar S₃
    have hw₃ : w₃ ∉ S₃ := freshVar_notMem S₃
    have hw₁_all : w₁ ∉ (α.mapVars σ).allVars := fun h ↦ hw₁ (by simp [S₁, h])
    have hw₂_all : w₂ ∉ α.allVars := fun h ↦ hw₂ (by simp [S₂, h])
    have hstep₁ : ModalAlphaEq (.ex w₁ body₁) (.ex w₃ (body₁.mapVars (Equiv.swap w₁ w₃))) :=
      .exRename (fun h ↦ hw₃ (by simp [S₃, h]))
    have hstep₂ : ModalAlphaEq (.ex w₃ (body₂.mapVars (Equiv.swap (σ w₂) w₃)))
        (.ex (σ w₂) body₂) :=
      (ModalAlphaEq.exRename (fun h ↦ hw₃ (by simp [S₃, h]))).symm
    rcases exists_modalAlphaEq_avoiding ((α.mapVars (varVariant id z w₂)).subst x y)
      {σ.symm w₁, σ.symm w₃} with ⟨γ, hγ, hγ_avoid⟩
    set σ₁ : Var ≃ Var := σ.trans (Equiv.swap (σ w₂) w₁)
    set σ₂ : Var ≃ Var := σ.trans (Equiv.swap (σ w₂) w₃)
    have hσ₁x : σ₁ x = σ x := by
      have h1 : σ x ≠ σ w₂ := σ.injective.ne (fun h ↦ hw₂ (by simp [S₂, h]))
      have h2 : σ x ≠ w₁ := fun h ↦ hw₁ (by simp [S₁, h])
      simp [σ₁, Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hσ₁y : σ₁ y = σ y := by
      have h1 : σ y ≠ σ w₂ := σ.injective.ne (fun h ↦ hw₂ (by simp [S₂, h]))
      have h2 : σ y ≠ w₁ := fun h ↦ hw₁ (by simp [S₁, h])
      simp [σ₁, Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hbody₁_eq : body₁ =
        ((α.mapVars (varVariant id z w₂)).mapVars σ₁).subst (σ₁ x) (σ₁ y) := by
      rw [hσ₁x, hσ₁y]
      dsimp only [body₁]
      congr 1
      rw [ModalFormula.mapVars_comp, ModalFormula.mapVars_comp]
      apply ModalFormula.mapVars_congr_allVars
      intro v hv
      have hv_ne_w₂ : v ≠ w₂ := fun h ↦ hw₂_all (h ▸ hv)
      have hsv_ne_sw₂ : σ v ≠ σ w₂ := σ.injective.ne hv_ne_w₂
      have hsv_ne_w₁ : σ v ≠ w₁ := fun h ↦ hw₁_all (h ▸
        mem_modalAllVars_mapVars_equiv_iff.mpr (by simpa using hv))
      by_cases hvz : v = z
      · subst hvz; simp [σ₁, varVariant]
      · have hsvz : σ v ≠ σ z := σ.injective.ne hvz
        simp [Function.comp_def, varVariant, hvz, hsvz, σ₁,
          Equiv.swap_apply_of_ne_of_ne hsv_ne_sw₂ hsv_ne_w₁]
    have hmid₁ : ModalAlphaEq (body₁.mapVars (Equiv.swap w₁ w₃))
        ((γ.mapVars σ₁).mapVars (Equiv.swap w₁ w₃)) := by
      rw [hbody₁_eq]
      exact (ModalAlphaEq.trans (ih σ₁) (hγ.mapVars_equiv σ₁)).mapVars_equiv (Equiv.swap w₁ w₃)
    have hmid₂ : ModalAlphaEq (γ.mapVars σ₂) (body₂.mapVars (Equiv.swap (σ w₂) w₃)) := by
      have h2 := (hγ.mapVars_equiv σ₂).symm
      have hcomp_lhs : (((α.mapVars (varVariant id z w₂)).subst x y).mapVars σ₂) =
          body₂.mapVars (Equiv.swap (σ w₂) w₃) := by
        dsimp only [body₂]; rw [ModalFormula.mapVars_comp]; rfl
      rw [hcomp_lhs] at h2
      exact h2
    have hγ_bridge : (γ.mapVars σ₁).mapVars (Equiv.swap w₁ w₃) = γ.mapVars σ₂ := by
      rw [ModalFormula.mapVars_comp]
      apply ModalFormula.mapVars_congr_allVars
      intro v hv
      by_cases hvw₂ : v = w₂
      · subst hvw₂
        simp [Function.comp_def, σ₁, σ₂, Equiv.swap_apply_left]
      · have hsv_ne_sw₂ : σ v ≠ σ w₂ := σ.injective.ne hvw₂
        have hsv_ne_w₁ : σ v ≠ w₁ := by
          rcases hγ_avoid v hv with hfv | hnotF
          · have hsub := ModalFormula.freeVars_subst_subset x y
              (α.mapVars (varVariant id z w₂)) hfv
            simp only [Finset.mem_insert, Finset.mem_erase] at hsub
            intro h; apply hw₁
            simp only [S₁, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
            rcases hsub with rfl | ⟨_, hmap⟩
            · exact Or.inl (Or.inr h.symm)
            · have hm := ModalFormula.freeVars_mapVars_subset (varVariant id z w₂) α hmap
              rcases Finset.mem_image.mp hm with ⟨u, hu, rfl⟩
              by_cases huz : u = z
              · subst huz; simp [varVariant] at hvw₂
              · rw [varVariant_of_ne _ _ huz] at h
                right; exact h ▸ mem_modalAllVars_mapVars_equiv_iff.mpr
                  (by simpa using ModalFormula.freeVars_subset_allVars _ hu)
          · intro h; apply hnotF; simp [← h]
        have hsv_ne_w₃ : σ v ≠ w₃ := by
          rcases hγ_avoid v hv with hfv | hnotF
          · have hsub := ModalFormula.freeVars_subst_subset x y
              (α.mapVars (varVariant id z w₂)) hfv
            simp only [Finset.mem_insert, Finset.mem_erase] at hsub
            intro h; apply hw₃
            simp only [S₃, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
            rcases hsub with rfl | ⟨_, hmap⟩
            · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl h.symm))))
            · have hm := ModalFormula.freeVars_mapVars_subset (varVariant id z w₂) α hmap
              rcases Finset.mem_image.mp hm with ⟨u, hu, rfl⟩
              by_cases huz : u = z
              · subst huz; simp [varVariant] at hvw₂
              · rw [varVariant_of_ne _ _ huz] at h
                left; left; right; exact h ▸ mem_modalAllVars_mapVars_equiv_iff.mpr
                  (by simpa using ModalFormula.freeVars_subset_allVars _ hu)
          · intro h; apply hnotF; simp [← h]
        simp [Function.comp_def, σ₁, σ₂, Equiv.swap_apply_of_ne_of_ne hsv_ne_sw₂ hsv_ne_w₁,
          Equiv.swap_apply_of_ne_of_ne hsv_ne_w₁ hsv_ne_w₃,
          Equiv.swap_apply_of_ne_of_ne hsv_ne_sw₂ hsv_ne_w₃]
    rw [hγ_bridge] at hmid₁
    exact .trans hstep₁ (.trans (.exCong (.trans hmid₁ hmid₂)) hstep₂)
  | case12 z α hz hxy ih =>
    have hsz : σ z ≠ σ x := σ.injective.ne hz
    have hsxy : ¬(σ z = σ y ∧ σ x ∈ (α.mapVars σ).freeVars) := by
      intro ⟨h1, h2⟩
      apply hxy
      refine ⟨σ.injective h1, ?_⟩
      rwa [mem_modalFreeVars_mapVars_equiv_iff, Equiv.symm_apply_apply] at h2
    simp only [ModalFormula.mapVars_ex, ModalFormula.subst, ite_eq_right hz, ite_eq_right hxy,
      ite_eq_right hsz, ite_eq_right hsxy]
    exact .exCong (ih σ)

private theorem ModalFinDerives.mapVarsEquiv (σ : Var ≃ Var)
    {Δ : List (ModalFormula Rel Var)} {φ : ModalFormula Rel Var} (h : ModalFinDerives Δ φ) :
    ModalFinDerives (Δ.map (ModalFormula.mapVars σ)) (φ.mapVars σ) := by
  induction h generalizing σ with
  | hyp hm => exact .hyp (List.mem_map_of_mem hm)
  | andIntro _ _ ih₁ ih₂ => exact .andIntro (ih₁ σ) (ih₂ σ)
  | andElimLeft _ ih => exact .andElimLeft (ih σ)
  | andElimRight _ ih => exact .andElimRight (ih σ)
  | orIntroLeft _ ih => exact .orIntroLeft (ih σ)
  | orIntroRight _ ih => exact .orIntroRight (ih σ)
  | orElim _ _ _ ih₁ ih₂ ih₃ => exact .orElim (ih₁ σ) (ih₂ σ) (ih₃ σ)
  | negIntro _ ih => exact .negIntro (ih σ)
  | negElim _ _ ih₁ ih₂ => exact .negElim (ih₁ σ) (ih₂ σ)
  | easq _ ih => exact .easq (ih σ)
  | negBoxIntro => exact .negBoxIntro
  | negBoxElim _ _ ih ih₀ =>
    refine .negBoxElim (ih σ) ?_
    simpa only [List.map_nil, ModalFormula.mapVars_or] using ih₀ σ
  | boxS _ ih => exact .boxS (ih σ)
  | boxCS _ ih => exact .boxCS (ih σ)
  | boxReg _ _ ih₁ ih₂ => exact .boxReg (ih₁ σ) (ih₂ σ)
  | @allIntro Δ x α S _ ih =>
    refine .allIntro (S.image σ) fun y hy ↦ ?_
    have hsy : σ.symm y ∉ S := fun hm ↦
      hy (Finset.mem_image.mpr ⟨σ.symm y, hm, σ.apply_symm_apply y⟩)
    have hbase := ih (σ.symm y) hsy σ
    have halpha : ModalAlphaEq ((α.subst x (σ.symm y)).mapVars σ)
        ((α.mapVars σ).subst (σ x) y) := by
      simpa only [Equiv.apply_symm_apply] using
        (ModalFormula.mapVars_subst_alpha σ x (σ.symm y) α).symm
    exact hbase.cut (halpha.modalFinDerives_both.1.weakenSingleton List.mem_cons_self)
  | @allElim Δ x y α _ ih =>
    have halpha : ModalAlphaEq ((α.mapVars σ).subst (σ x) (σ y)) ((α.subst x y).mapVars σ) :=
      ModalFormula.mapVars_subst_alpha σ x y α
    exact (ModalFinDerives.allElim (ih σ)).cut
      (halpha.modalFinDerives_both.1.weakenSingleton List.mem_cons_self)
  | @exIntro Δ x y α _ ih =>
    have halpha : ModalAlphaEq ((α.subst x y).mapVars σ) ((α.mapVars σ).subst (σ x) (σ y)) :=
      (ModalFormula.mapVars_subst_alpha σ x y α).symm
    exact .exIntro ((ih σ).cut (halpha.modalFinDerives_both.1.weakenSingleton List.mem_cons_self))
  | @exElim Δ x α γ S _ _ ih₁ ih₂ =>
    refine .exElim (S.image σ) (ih₁ σ) fun y hy ↦ ?_
    have hsy : σ.symm y ∉ S := fun hm ↦
      hy (Finset.mem_image.mpr ⟨σ.symm y, hm, σ.apply_symm_apply y⟩)
    have hbase := ih₂ (σ.symm y) hsy σ
    have halpha : ModalAlphaEq ((α.mapVars σ).subst (σ x) y)
        ((α.subst x (σ.symm y)).mapVars σ) := by
      simpa only [Equiv.apply_symm_apply] using
        ModalFormula.mapVars_subst_alpha σ x (σ.symm y) α
    have hcut : ModalFinDerives
        ((α.mapVars σ).subst (σ x) y :: Δ.map (ModalFormula.mapVars σ))
        ((α.subst x (σ.symm y)).mapVars σ) :=
      halpha.modalFinDerives_both.1.weakenSingleton List.mem_cons_self
    exact hcut.cut (hbase.weaken fun ψ hψ ↦ by
      rcases List.mem_cons.mp hψ with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))

/-- Proposition 2(iv) (Section 2.1, line 494): if `α ⊣⊢_□ β` and `δ'` results from
replacing some or all occurrences of `α` by `β` inside `δ`, then `δ' ⊣⊢_□ δ`. -/
theorem prop_SB_iv {α β δ δ' : ModalFormula Rel Var}
    (h : ModalDerives {α} β ∧ ModalDerives {β} α)
    (hrep : ModalFormula.ReplaceSpec α β δ δ') :
    ModalDerives {δ'} δ ∧ ModalDerives {δ} δ' := by
  induction hrep with
  | here => exact ⟨h.2, h.1⟩
  | refl _ =>
    exact ⟨ModalDerives.hyp (Set.mem_singleton _), ModalDerives.hyp (Set.mem_singleton _)⟩
  | and _ _ ih₁ ih₂ =>
    refine ⟨.andIntro
        ((ModalDerives.andElimLeft (ModalDerives.hyp (Set.mem_singleton _))).cut
          (ih₁.1.weaken (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))))
        ((ModalDerives.andElimRight (ModalDerives.hyp (Set.mem_singleton _))).cut
          (ih₂.1.weaken (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))),
      .andIntro
        ((ModalDerives.andElimLeft (ModalDerives.hyp (Set.mem_singleton _))).cut
          (ih₁.2.weaken (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))))
        ((ModalDerives.andElimRight (ModalDerives.hyp (Set.mem_singleton _))).cut
          (ih₂.2.weaken (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))))⟩
  | or _ _ ih₁ ih₂ =>
    refine ⟨.orElim (ModalDerives.hyp (Set.mem_singleton _))
        (.orIntroLeft (ih₁.1.weaken (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))))
        (.orIntroRight (ih₂.1.weaken (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))),
      .orElim (ModalDerives.hyp (Set.mem_singleton _))
        (.orIntroLeft (ih₁.2.weaken (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))))
        (.orIntroRight (ih₂.2.weaken (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))))⟩
  | neg _ ih =>
    refine ⟨.negIntro (.negElim
        (ih.2.weaken (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))
        (.hyp (Set.mem_insert_of_mem _ (Set.mem_singleton _)))),
      .negIntro (.negElim
        (ih.1.weaken (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))
        (.hyp (Set.mem_insert_of_mem _ (Set.mem_singleton _))))⟩
  | box _ ih => exact prop_SB_iii ih
  | @all x γ γ' _ ih =>
    rcases ih.1 with ⟨Δ₁, hΔ₁, hd₁⟩
    rcases ih.2 with ⟨Δ₂, hΔ₂, hd₂⟩
    have hd₁' : ModalFinDerives [γ'] γ := hd₁.weaken fun φ hφ ↦
      List.mem_singleton.mpr (Set.mem_singleton_iff.mp (hΔ₁ φ hφ))
    have hd₂' : ModalFinDerives [γ] γ' := hd₂.weaken fun φ hφ ↦
      List.mem_singleton.mpr (Set.mem_singleton_iff.mp (hΔ₂ φ hφ))
    refine ⟨⟨[.all x γ'], ⟨fun _ h ↦ (List.mem_singleton.mp h) ▸ Set.mem_singleton _,
        .allIntro ({x} ∪ γ.allVars ∪ γ'.allVars) fun y hy ↦ ?_⟩⟩,
      ⟨[.all x γ], ⟨fun _ h ↦ (List.mem_singleton.mp h) ▸ Set.mem_singleton _,
        .allIntro ({x} ∪ γ.allVars ∪ γ'.allVars) fun y hy ↦ ?_⟩⟩⟩
    · have hyγ : y ∉ γ.allVars := fun hm ↦ hy (by simp [hm])
      have hyγ' : y ∉ γ'.allVars := fun hm ↦ hy (by simp [hm])
      have hstep : ModalFinDerives [.all x γ'] (γ'.mapVars (Equiv.swap x y)) :=
        (ModalFinDerives.allElim (.hyp List.mem_cons_self)).cut
          ((modal_mapVars_swap_alpha_subst x hyγ').symm.modalFinDerives_both.1.weakenSingleton
            List.mem_cons_self)
      have hmap := hd₁'.mapVarsEquiv (Equiv.swap x y)
      have hback := (modal_mapVars_swap_alpha_subst x hyγ).modalFinDerives_both.1
      exact hstep.cut ((hmap.cut (hback.weakenSingleton List.mem_cons_self)).weakenSingleton
        List.mem_cons_self)
    · have hyγ : y ∉ γ.allVars := fun hm ↦ hy (by simp [hm])
      have hyγ' : y ∉ γ'.allVars := fun hm ↦ hy (by simp [hm])
      have hstep : ModalFinDerives [.all x γ] (γ.mapVars (Equiv.swap x y)) :=
        (ModalFinDerives.allElim (.hyp List.mem_cons_self)).cut
          ((modal_mapVars_swap_alpha_subst x hyγ).symm.modalFinDerives_both.1.weakenSingleton
            List.mem_cons_self)
      have hmap := hd₂'.mapVarsEquiv (Equiv.swap x y)
      have hback := (modal_mapVars_swap_alpha_subst x hyγ').modalFinDerives_both.1
      exact hstep.cut ((hmap.cut (hback.weakenSingleton List.mem_cons_self)).weakenSingleton
        List.mem_cons_self)
  | @ex x γ γ' _ ih =>
    rcases ih.1 with ⟨Δ₁, hΔ₁, hd₁⟩
    rcases ih.2 with ⟨Δ₂, hΔ₂, hd₂⟩
    have hd₁' : ModalFinDerives [γ'] γ := hd₁.weaken fun φ hφ ↦
      List.mem_singleton.mpr (Set.mem_singleton_iff.mp (hΔ₁ φ hφ))
    have hd₂' : ModalFinDerives [γ] γ' := hd₂.weaken fun φ hφ ↦
      List.mem_singleton.mpr (Set.mem_singleton_iff.mp (hΔ₂ φ hφ))
    refine ⟨⟨[.ex x γ'], ⟨fun _ h ↦ (List.mem_singleton.mp h) ▸ Set.mem_singleton _,
        .exElim ({x} ∪ γ.allVars ∪ γ'.allVars) (.hyp List.mem_cons_self) fun y hy ↦ ?_⟩⟩,
      ⟨[.ex x γ], ⟨fun _ h ↦ (List.mem_singleton.mp h) ▸ Set.mem_singleton _,
        .exElim ({x} ∪ γ.allVars ∪ γ'.allVars) (.hyp List.mem_cons_self) fun y hy ↦ ?_⟩⟩⟩
    · have hyγ : y ∉ γ.allVars := fun hm ↦ hy (by simp [hm])
      have hyγ' : y ∉ γ'.allVars := fun hm ↦ hy (by simp [hm])
      refine .exIntro (x := x) (y := y) ?_
      have h1 := (modal_mapVars_swap_alpha_subst x hyγ').symm.modalFinDerives_both.1
      have hmap := hd₁'.mapVarsEquiv (Equiv.swap x y)
      have h2 := (modal_mapVars_swap_alpha_subst x hyγ).modalFinDerives_both.1
      exact (h1.cut ((hmap.cut (h2.weakenSingleton List.mem_cons_self)).weakenSingleton
        List.mem_cons_self)).weakenSingleton List.mem_cons_self
    · have hyγ : y ∉ γ.allVars := fun hm ↦ hy (by simp [hm])
      have hyγ' : y ∉ γ'.allVars := fun hm ↦ hy (by simp [hm])
      refine .exIntro (x := x) (y := y) ?_
      have h1 := (modal_mapVars_swap_alpha_subst x hyγ).symm.modalFinDerives_both.1
      have hmap := hd₂'.mapVarsEquiv (Equiv.swap x y)
      have h2 := (modal_mapVars_swap_alpha_subst x hyγ').modalFinDerives_both.1
      exact (h1.cut ((hmap.cut (h2.weakenSingleton List.mem_cons_self)).weakenSingleton
        List.mem_cons_self)).weakenSingleton List.mem_cons_self

end IBox3Deduction

end Papers.arxiv_2505_09302
