module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Barroso-Nascimento, Ekaterina
   Piotrovskaya, Elaine Pimentel, "A Sequent Calculus Perspective on Base-Extension Semantics
   (Technical Report)", arXiv:2505.18589 (v1), https://arxiv.org/abs/2505.18589. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Intuitionistic.Lindenbaum
public import Mathlib.Data.Finset.Erase
public import Mathlib.Data.Finset.Union

/-!
# Multiplicative Classical Propositional Sequent Calculus

Set-based multiplicative classical propositional sequent calculus $\mathrm{CLp}$ over the
canonical formula carrier `IntFormula α` (`var`, `bot`, `and`, `or`, `imp`), together with its
cut-extended variant $\mathrm{CLp} + \mathrm{Cut}$, structural weakening, and constructive rule
invertibility for falsum and all binary connectives.

## Main declarations

- `IntFormula.size`, `IntFormula.subformulas`, `IntFormula.mem_subformulas_iff`: syntactic size
  and finite subformula closure of `IntFormula α`.
- `IntFormula.CLpDeriv`, `IntFormula.CLpProves`: cut-free multiplicative classical sequent
  derivations and provability over finite sets of formulas.
- `IntFormula.CLpCutDeriv`, `IntFormula.CLpCutProves`, `IntFormula.CLpDeriv.toCLpCutDeriv`,
  `IntFormula.CLpProves.toCLpCutProves`: multiplicative classical sequent derivations and
  provability with explicit multiplicative cut.
- `IntFormula.CLpDeriv.weaken`, `IntFormula.CLpCutDeriv.weaken`: constructive structural weakening
  on both sides of a sequent.
- `IntFormula.CLpDeriv.invBotR`, `IntFormula.CLpDeriv.invAndL`,
  `IntFormula.CLpDeriv.invAndRLeft`, `IntFormula.CLpDeriv.invAndRRight`,
  `IntFormula.CLpDeriv.invOrLLeft`, `IntFormula.CLpDeriv.invOrLRight`,
  `IntFormula.CLpDeriv.invOrR`, `IntFormula.CLpDeriv.invImpLLeft`,
  `IntFormula.CLpDeriv.invImpLRight`, `IntFormula.CLpDeriv.invImpR`: constructive invertibility of
  all falsum and connective rules in cut-free $\mathrm{CLp}$.
-/

public section

universe u

namespace IntFormula

section SyntaxHelpers

variable {α : Type u}

/-- Syntactic AST size of `φ : IntFormula α` (`1` on atoms and `⊥`, `φ.size + ψ.size + 1` on
binary connectives). -/
def size : IntFormula α → ℕ
  | var _ | bot => 1
  | and φ ψ | or φ ψ | imp φ ψ => φ.size + ψ.size + 1

/-- Syntactic size of a propositional variable is `1`. -/
@[simp, grind =] lemma size_var (a : α) : (var a).size = 1 := by rfl

/-- Syntactic size of `⊥` is `1`. -/
@[simp, grind =] lemma size_bot : (bot : IntFormula α).size = 1 := by rfl

/-- Syntactic size of a conjunction `φ ∧ ψ`. -/
@[simp, grind =] lemma size_and (φ ψ : IntFormula α) : (φ.and ψ).size = φ.size + ψ.size + 1 := by
  rfl

/-- Syntactic size of a disjunction `φ ∨ ψ`. -/
@[simp, grind =] lemma size_or (φ ψ : IntFormula α) : (φ.or ψ).size = φ.size + ψ.size + 1 := by
  rfl

/-- Syntactic size of an implication `φ → ψ`. -/
@[simp, grind =] lemma size_imp (φ ψ : IntFormula α) : (φ.imp ψ).size = φ.size + ψ.size + 1 := by
  rfl

/-- Every formula has strictly positive syntactic size. -/
theorem size_pos (φ : IntFormula α) : 0 < φ.size := by
  cases φ <;> simp

/-- A formula is distinct from its conjunction with a right conjunct. -/
lemma ne_and_left (φ ψ : IntFormula α) : φ ≠ φ.and ψ := by
  intro h; have := congrArg size h; simp at this; omega

/-- A formula is distinct from its conjunction with a left conjunct. -/
lemma ne_and_right (φ ψ : IntFormula α) : ψ ≠ φ.and ψ := by
  intro h; have := congrArg size h; simp at this; omega

/-- A formula is distinct from its disjunction with a right disjunct. -/
lemma ne_or_left (φ ψ : IntFormula α) : φ ≠ φ.or ψ := by
  intro h; have := congrArg size h; simp at this; omega

/-- A formula is distinct from its disjunction with a left disjunct. -/
lemma ne_or_right (φ ψ : IntFormula α) : ψ ≠ φ.or ψ := by
  intro h; have := congrArg size h; simp at this; omega

/-- A formula is distinct from an implication with itself as antecedent. -/
lemma ne_imp_left (φ ψ : IntFormula α) : φ ≠ φ.imp ψ := by
  intro h; have := congrArg size h; simp at this; omega

/-- A formula is distinct from an implication with itself as succedent. -/
lemma ne_imp_right (φ ψ : IntFormula α) : ψ ≠ φ.imp ψ := by
  intro h; have := congrArg size h; simp at this; omega

/-- Finite set of all syntactic subformulas of `φ : IntFormula α`. -/
def subformulas [DecidableEq α] : IntFormula α → Finset (IntFormula α)
  | var a => {var a}
  | bot => {bot}
  | and φ ψ => insert (φ.and ψ) (φ.subformulas ∪ ψ.subformulas)
  | or φ ψ => insert (φ.or ψ) (φ.subformulas ∪ ψ.subformulas)
  | imp φ ψ => insert (φ.imp ψ) (φ.subformulas ∪ ψ.subformulas)

/-- Finite subformula set of a propositional variable. -/
@[simp, grind =] lemma subformulas_var [DecidableEq α] (a : α) :
    (var a).subformulas = {var a} := by rfl

/-- Finite subformula set of `⊥`. -/
@[simp, grind =] lemma subformulas_bot [DecidableEq α] :
    (bot : IntFormula α).subformulas = {bot} := by rfl

/-- Finite subformula set of a conjunction `φ ∧ ψ`. -/
@[simp, grind =] lemma subformulas_and [DecidableEq α] (φ ψ : IntFormula α) :
    (φ.and ψ).subformulas = insert (φ.and ψ) (φ.subformulas ∪ ψ.subformulas) := by rfl

/-- Finite subformula set of a disjunction `φ ∨ ψ`. -/
@[simp, grind =] lemma subformulas_or [DecidableEq α] (φ ψ : IntFormula α) :
    (φ.or ψ).subformulas = insert (φ.or ψ) (φ.subformulas ∪ ψ.subformulas) := by rfl

/-- Finite subformula set of an implication `φ → ψ`. -/
@[simp, grind =] lemma subformulas_imp [DecidableEq α] (φ ψ : IntFormula α) :
    (φ.imp ψ).subformulas = insert (φ.imp ψ) (φ.subformulas ∪ ψ.subformulas) := by rfl

/-- Every formula belongs to its own finite subformula set. -/
theorem mem_subformulas_self [DecidableEq α] (φ : IntFormula α) : φ ∈ φ.subformulas := by
  cases φ <;> simp

/-- Membership in `φ.subformulas` coincides with `IntFormula.IsSubformula`. -/
theorem mem_subformulas_iff [DecidableEq α] {χ φ : IntFormula α} :
    χ ∈ φ.subformulas ↔ IsSubformula χ φ := by
  constructor
  · intro h
    induction φ with
    | var a => simp only [subformulas_var, Finset.mem_singleton] at h; exact h ▸ IsSubformula.refl _
    | bot => simp only [subformulas_bot, Finset.mem_singleton] at h; exact h ▸ IsSubformula.refl _
    | and φ₁ φ₂ ih₁ ih₂ =>
      simp only [subformulas_and, Finset.mem_insert, Finset.mem_union] at h
      rcases h with rfl | h₁ | h₂
      · exact IsSubformula.refl _
      · exact (ih₁ h₁).and_left φ₂
      · exact (ih₂ h₂).and_right φ₁
    | or φ₁ φ₂ ih₁ ih₂ =>
      simp only [subformulas_or, Finset.mem_insert, Finset.mem_union] at h
      rcases h with rfl | h₁ | h₂
      · exact IsSubformula.refl _
      · exact (ih₁ h₁).or_left φ₂
      · exact (ih₂ h₂).or_right φ₁
    | imp φ₁ φ₂ ih₁ ih₂ =>
      simp only [subformulas_imp, Finset.mem_insert, Finset.mem_union] at h
      rcases h with rfl | h₁ | h₂
      · exact IsSubformula.refl _
      · exact (ih₁ h₁).imp_left φ₂
      · exact (ih₂ h₂).imp_right φ₁
  · intro h
    induction h with
    | refl => exact mem_subformulas_self χ
    | @tail θ₁ θ₂ _ hstep ih =>
      cases θ₂ with
      | var _ | bot => simp at hstep
      | and a b =>
        simp only [immediateSubformula_and] at hstep; rcases hstep with rfl | rfl <;> simp [ih]
      | or a b =>
        simp only [immediateSubformula_or] at hstep; rcases hstep with rfl | rfl <;> simp [ih]
      | imp a b =>
        simp only [immediateSubformula_imp] at hstep; rcases hstep with rfl | rfl <;> simp [ih]

end SyntaxHelpers

section Calculi

variable {α : Type u}

/-- Cut-free multiplicative classical propositional sequent calculus $\mathrm{CLp}$ over
finite sets of formulas. -/
inductive CLpDeriv [DecidableEq α] : Finset (IntFormula α) → Finset (IntFormula α) → Type u where
  /-- Initial identity axiom `Γ, φ ⇒ φ, Δ`. -/
  | init (Γ Δ : Finset (IntFormula α)) (φ : IntFormula α) : CLpDeriv (insert φ Γ) (insert φ Δ)
  /-- Left falsum axiom `Γ, ⊥ ⇒ Δ`. -/
  | botL (Γ Δ : Finset (IntFormula α)) : CLpDeriv (insert bot Γ) Δ
  /-- Right falsum weakening rule `Γ ⇒ ⊥, Δ` from `Γ ⇒ Δ`. -/
  | botR {Γ Δ : Finset (IntFormula α)} : CLpDeriv Γ Δ → CLpDeriv Γ (insert bot Δ)
  /-- Left conjunction rule `φ ∧ ψ, Γ ⇒ Δ` from `φ, ψ, Γ ⇒ Δ`. -/
  | andL {Γ Δ : Finset (IntFormula α)} (φ ψ : IntFormula α) :
      CLpDeriv (insert φ (insert ψ Γ)) Δ → CLpDeriv (insert (φ.and ψ) Γ) Δ
  /-- Multiplicative right conjunction rule `Γ, Γ' ⇒ Δ, Δ', φ ∧ ψ`. -/
  | andR {Γ Δ Γ' Δ' : Finset (IntFormula α)} (φ ψ : IntFormula α) :
      CLpDeriv Γ (insert φ Δ) → CLpDeriv Γ' (insert ψ Δ') →
      CLpDeriv (Γ ∪ Γ') (insert (φ.and ψ) (Δ ∪ Δ'))
  /-- Multiplicative left disjunction rule `φ ∨ ψ, Γ, Γ' ⇒ Δ, Δ'`. -/
  | orL {Γ Δ Γ' Δ' : Finset (IntFormula α)} (φ ψ : IntFormula α) :
      CLpDeriv (insert φ Γ) Δ → CLpDeriv (insert ψ Γ') Δ' →
      CLpDeriv (insert (φ.or ψ) (Γ ∪ Γ')) (Δ ∪ Δ')
  /-- Right disjunction rule `Γ ⇒ Δ, φ ∨ ψ` from `Γ ⇒ Δ, φ, ψ`. -/
  | orR {Γ Δ : Finset (IntFormula α)} (φ ψ : IntFormula α) :
      CLpDeriv Γ (insert φ (insert ψ Δ)) → CLpDeriv Γ (insert (φ.or ψ) Δ)
  /-- Multiplicative left implication rule `φ → ψ, Γ, Γ' ⇒ Δ, Δ'`. -/
  | impL {Γ Δ Γ' Δ' : Finset (IntFormula α)} (φ ψ : IntFormula α) :
      CLpDeriv Γ (insert φ Δ) → CLpDeriv (insert ψ Γ') Δ' →
      CLpDeriv (insert (φ.imp ψ) (Γ ∪ Γ')) (Δ ∪ Δ')
  /-- Right implication rule `Γ ⇒ Δ, φ → ψ` from `φ, Γ ⇒ Δ, ψ`. -/
  | impR {Γ Δ : Finset (IntFormula α)} (φ ψ : IntFormula α) :
      CLpDeriv (insert φ Γ) (insert ψ Δ) → CLpDeriv Γ (insert (φ.imp ψ) Δ)

/-- Multiplicative classical propositional sequent calculus $\mathrm{CLp} + \mathrm{Cut}$ with
explicit multiplicative cut. -/
inductive CLpCutDeriv [DecidableEq α] : Finset (IntFormula α) → Finset (IntFormula α) → Type u where
  /-- Initial identity axiom `Γ, φ ⇒ φ, Δ`. -/
  | init (Γ Δ : Finset (IntFormula α)) (φ : IntFormula α) : CLpCutDeriv (insert φ Γ) (insert φ Δ)
  /-- Left falsum axiom `Γ, ⊥ ⇒ Δ`. -/
  | botL (Γ Δ : Finset (IntFormula α)) : CLpCutDeriv (insert bot Γ) Δ
  /-- Right falsum weakening rule `Γ ⇒ ⊥, Δ` from `Γ ⇒ Δ`. -/
  | botR {Γ Δ : Finset (IntFormula α)} : CLpCutDeriv Γ Δ → CLpCutDeriv Γ (insert bot Δ)
  /-- Left conjunction rule `φ ∧ ψ, Γ ⇒ Δ` from `φ, ψ, Γ ⇒ Δ`. -/
  | andL {Γ Δ : Finset (IntFormula α)} (φ ψ : IntFormula α) :
      CLpCutDeriv (insert φ (insert ψ Γ)) Δ → CLpCutDeriv (insert (φ.and ψ) Γ) Δ
  /-- Multiplicative right conjunction rule `Γ, Γ' ⇒ Δ, Δ', φ ∧ ψ`. -/
  | andR {Γ Δ Γ' Δ' : Finset (IntFormula α)} (φ ψ : IntFormula α) :
      CLpCutDeriv Γ (insert φ Δ) → CLpCutDeriv Γ' (insert ψ Δ') →
      CLpCutDeriv (Γ ∪ Γ') (insert (φ.and ψ) (Δ ∪ Δ'))
  /-- Multiplicative left disjunction rule `φ ∨ ψ, Γ, Γ' ⇒ Δ, Δ'`. -/
  | orL {Γ Δ Γ' Δ' : Finset (IntFormula α)} (φ ψ : IntFormula α) :
      CLpCutDeriv (insert φ Γ) Δ → CLpCutDeriv (insert ψ Γ') Δ' →
      CLpCutDeriv (insert (φ.or ψ) (Γ ∪ Γ')) (Δ ∪ Δ')
  /-- Right disjunction rule `Γ ⇒ Δ, φ ∨ ψ` from `Γ ⇒ Δ, φ, ψ`. -/
  | orR {Γ Δ : Finset (IntFormula α)} (φ ψ : IntFormula α) :
      CLpCutDeriv Γ (insert φ (insert ψ Δ)) → CLpCutDeriv Γ (insert (φ.or ψ) Δ)
  /-- Multiplicative left implication rule `φ → ψ, Γ, Γ' ⇒ Δ, Δ'`. -/
  | impL {Γ Δ Γ' Δ' : Finset (IntFormula α)} (φ ψ : IntFormula α) :
      CLpCutDeriv Γ (insert φ Δ) → CLpCutDeriv (insert ψ Γ') Δ' →
      CLpCutDeriv (insert (φ.imp ψ) (Γ ∪ Γ')) (Δ ∪ Δ')
  /-- Right implication rule `Γ ⇒ Δ, φ → ψ` from `φ, Γ ⇒ Δ, ψ`. -/
  | impR {Γ Δ : Finset (IntFormula α)} (φ ψ : IntFormula α) :
      CLpCutDeriv (insert φ Γ) (insert ψ Δ) → CLpCutDeriv Γ (insert (φ.imp ψ) Δ)
  /-- Multiplicative cut rule `Γ, Γ' ⇒ Δ, Δ'` from `Γ ⇒ Δ, χ` and `χ, Γ' ⇒ Δ'`. -/
  | cut {Γ Δ Γ' Δ' : Finset (IntFormula α)} (χ : IntFormula α) :
      CLpCutDeriv Γ (insert χ Δ) → CLpCutDeriv (insert χ Γ') Δ' → CLpCutDeriv (Γ ∪ Γ') (Δ ∪ Δ')

/-- Every cut-free $\mathrm{CLp}$-derivation embeds into $\mathrm{CLp} + \mathrm{Cut}$. -/
def CLpDeriv.toCLpCutDeriv [DecidableEq α] {Γ Δ : Finset (IntFormula α)} :
    CLpDeriv Γ Δ → CLpCutDeriv Γ Δ
  | .init Γ Δ φ => .init Γ Δ φ
  | .botL Γ Δ => .botL Γ Δ
  | .botR d => .botR d.toCLpCutDeriv
  | .andL φ ψ d => .andL φ ψ d.toCLpCutDeriv
  | .andR φ ψ d₁ d₂ => .andR φ ψ d₁.toCLpCutDeriv d₂.toCLpCutDeriv
  | .orL φ ψ d₁ d₂ => .orL φ ψ d₁.toCLpCutDeriv d₂.toCLpCutDeriv
  | .orR φ ψ d => .orR φ ψ d.toCLpCutDeriv
  | .impL φ ψ d₁ d₂ => .impL φ ψ d₁.toCLpCutDeriv d₂.toCLpCutDeriv
  | .impR φ ψ d => .impR φ ψ d.toCLpCutDeriv

/-- Provability of a finite-set sequent `Γ ⇒ Δ` in cut-free $\mathrm{CLp}$. -/
def CLpProves (Γ Δ : Finset (IntFormula α)) : Prop := by
  classical
  exact Nonempty (CLpDeriv Γ Δ)

/-- Definitional unfolding of `IntFormula.CLpProves`. -/
lemma clpProves_def (Γ Δ : Finset (IntFormula α)) :
    CLpProves Γ Δ = by classical exact Nonempty (CLpDeriv Γ Δ) := by rfl

/-- Characterization of `IntFormula.CLpProves` via nonemptiness of `IntFormula.CLpDeriv`. -/
@[simp, grind =]
theorem clpProves_iff [inst : DecidableEq α] {Γ Δ : Finset (IntFormula α)} :
    CLpProves Γ Δ ↔ Nonempty (CLpDeriv Γ Δ) := by
  rw [clpProves_def]
  exact Subsingleton.elim inst _ ▸ Iff.rfl

/-- Provability of a finite-set sequent `Γ ⇒ Δ` in $\mathrm{CLp} + \mathrm{Cut}$. -/
def CLpCutProves (Γ Δ : Finset (IntFormula α)) : Prop := by
  classical
  exact Nonempty (CLpCutDeriv Γ Δ)

/-- Definitional unfolding of `IntFormula.CLpCutProves`. -/
lemma clpCutProves_def (Γ Δ : Finset (IntFormula α)) :
    CLpCutProves Γ Δ = by classical exact Nonempty (CLpCutDeriv Γ Δ) := by rfl

/-- Characterization of `IntFormula.CLpCutProves` via nonemptiness of `IntFormula.CLpCutDeriv`. -/
@[simp, grind =]
theorem clpCutProves_iff [inst : DecidableEq α] {Γ Δ : Finset (IntFormula α)} :
    CLpCutProves Γ Δ ↔ Nonempty (CLpCutDeriv Γ Δ) := by
  rw [clpCutProves_def]
  exact Subsingleton.elim inst _ ▸ Iff.rfl

/-- Every $\mathrm{CLp}$-provable sequent is $(\mathrm{CLp} + \mathrm{Cut})$-provable. -/
theorem CLpProves.toCLpCutProves {Γ Δ : Finset (IntFormula α)} (h : CLpProves Γ Δ) :
    CLpCutProves Γ Δ := by
  classical
  obtain ⟨d⟩ := clpProves_iff.mp h
  exact clpCutProves_iff.mpr ⟨d.toCLpCutDeriv⟩

end Calculi

section WeakeningAndInvertibility

open Finset (insert_eq_of_mem insert_subset insert_subset_insert mem_erase mem_insert
  mem_insert_of_mem mem_insert_self subset_insert subset_union_left subset_union_right
  union_idempotent union_subset erase_subset_erase mem_of_mem_erase ne_of_mem_erase)

variable {α : Type u} [DecidableEq α]

private def clpCast {Γ Γ' Δ Δ' : Finset (IntFormula α)}
    (hΓ : Γ = Γ') (hΔ : Δ = Δ') (d : CLpDeriv Γ Δ) : CLpDeriv Γ' Δ' := hΓ ▸ hΔ ▸ d

private def clpCutCast {Γ Γ' Δ Δ' : Finset (IntFormula α)}
    (hΓ : Γ = Γ') (hΔ : Δ = Δ') (d : CLpCutDeriv Γ Δ) : CLpCutDeriv Γ' Δ' := hΓ ▸ hΔ ▸ d

/-- Admissibility of structural weakening on both sides in cut-free $\mathrm{CLp}$. -/
def CLpDeriv.weaken {Γ Δ : Finset (IntFormula α)} (d : CLpDeriv Γ Δ) :
    ∀ {Γ' Δ' : Finset (IntFormula α)}, Γ ⊆ Γ' → Δ ⊆ Δ' → CLpDeriv Γ' Δ' :=
  match d with
  | .init _ _ φ => fun hΓ hΔ ↦
    clpCast (insert_eq_of_mem (hΓ (mem_insert_self φ _)))
      (insert_eq_of_mem (hΔ (mem_insert_self φ _))) (CLpDeriv.init _ _ φ)
  | .botL _ _ => fun hΓ _ ↦
    clpCast (insert_eq_of_mem (hΓ (mem_insert_self bot _))) rfl (CLpDeriv.botL _ _)
  | .botR d₁ => fun hΓ hΔ ↦
    clpCast rfl (insert_eq_of_mem (hΔ (mem_insert_self bot _)))
      (CLpDeriv.botR (d₁.weaken hΓ ((subset_insert bot _).trans hΔ)))
  | .andL φ ψ d₁ => fun hΓ hΔ ↦
    clpCast (insert_eq_of_mem (hΓ (mem_insert_self (φ.and ψ) _))) rfl
      (CLpDeriv.andL φ ψ (d₁.weaken (insert_subset_insert φ
        (insert_subset_insert ψ ((subset_insert _ _).trans hΓ))) hΔ))
  | .andR φ ψ d₁ d₂ => fun hΓ hΔ ↦
    have hu := (subset_insert (φ.and ψ) _).trans hΔ
    clpCast (union_idempotent _)
      (by rw [union_idempotent, insert_eq_of_mem (hΔ (mem_insert_self (φ.and ψ) _))])
      (CLpDeriv.andR φ ψ
        (d₁.weaken (subset_union_left.trans hΓ)
          (insert_subset_insert φ (subset_union_left.trans hu)))
        (d₂.weaken (subset_union_right.trans hΓ)
          (insert_subset_insert ψ (subset_union_right.trans hu))))
  | .orL φ ψ d₁ d₂ => fun hΓ hΔ ↦
    have hu := (subset_insert (φ.or ψ) _).trans hΓ
    clpCast (by rw [union_idempotent, insert_eq_of_mem (hΓ (mem_insert_self (φ.or ψ) _))])
      (union_idempotent _)
      (CLpDeriv.orL φ ψ
        (d₁.weaken (insert_subset_insert φ (subset_union_left.trans hu))
          (subset_union_left.trans hΔ))
        (d₂.weaken (insert_subset_insert ψ (subset_union_right.trans hu))
          (subset_union_right.trans hΔ)))
  | .orR φ ψ d₁ => fun hΓ hΔ ↦
    clpCast rfl (insert_eq_of_mem (hΔ (mem_insert_self (φ.or ψ) _)))
      (CLpDeriv.orR φ ψ (d₁.weaken hΓ (insert_subset_insert φ
        (insert_subset_insert ψ ((subset_insert _ _).trans hΔ)))))
  | .impL φ ψ d₁ d₂ => fun hΓ hΔ ↦
    have hu := (subset_insert (φ.imp ψ) _).trans hΓ
    clpCast (by rw [union_idempotent, insert_eq_of_mem (hΓ (mem_insert_self (φ.imp ψ) _))])
      (union_idempotent _)
      (CLpDeriv.impL φ ψ
        (d₁.weaken (subset_union_left.trans hu)
          (insert_subset_insert φ (subset_union_left.trans hΔ)))
        (d₂.weaken (insert_subset_insert ψ (subset_union_right.trans hu))
          (subset_union_right.trans hΔ)))
  | .impR φ ψ d₁ => fun hΓ hΔ ↦
    clpCast rfl (insert_eq_of_mem (hΔ (mem_insert_self (φ.imp ψ) _)))
      (CLpDeriv.impR φ ψ (d₁.weaken (insert_subset_insert φ hΓ)
        (insert_subset_insert ψ ((subset_insert _ _).trans hΔ))))

/-- Admissibility of structural weakening on both sides in $\mathrm{CLp} + \mathrm{Cut}$. -/
def CLpCutDeriv.weaken {Γ Δ : Finset (IntFormula α)} (d : CLpCutDeriv Γ Δ) :
    ∀ {Γ' Δ' : Finset (IntFormula α)}, Γ ⊆ Γ' → Δ ⊆ Δ' → CLpCutDeriv Γ' Δ' :=
  match d with
  | .init _ _ φ => fun hΓ hΔ ↦
    clpCutCast (insert_eq_of_mem (hΓ (mem_insert_self φ _)))
      (insert_eq_of_mem (hΔ (mem_insert_self φ _))) (CLpCutDeriv.init _ _ φ)
  | .botL _ _ => fun hΓ _ ↦
    clpCutCast (insert_eq_of_mem (hΓ (mem_insert_self bot _))) rfl (CLpCutDeriv.botL _ _)
  | .botR d₁ => fun hΓ hΔ ↦
    clpCutCast rfl (insert_eq_of_mem (hΔ (mem_insert_self bot _)))
      (CLpCutDeriv.botR (d₁.weaken hΓ ((subset_insert bot _).trans hΔ)))
  | .andL φ ψ d₁ => fun hΓ hΔ ↦
    clpCutCast (insert_eq_of_mem (hΓ (mem_insert_self (φ.and ψ) _))) rfl
      (CLpCutDeriv.andL φ ψ (d₁.weaken (insert_subset_insert φ
        (insert_subset_insert ψ ((subset_insert _ _).trans hΓ))) hΔ))
  | .andR φ ψ d₁ d₂ => fun hΓ hΔ ↦
    have hu := (subset_insert (φ.and ψ) _).trans hΔ
    clpCutCast (union_idempotent _)
      (by rw [union_idempotent, insert_eq_of_mem (hΔ (mem_insert_self (φ.and ψ) _))])
      (CLpCutDeriv.andR φ ψ
        (d₁.weaken (subset_union_left.trans hΓ)
          (insert_subset_insert φ (subset_union_left.trans hu)))
        (d₂.weaken (subset_union_right.trans hΓ)
          (insert_subset_insert ψ (subset_union_right.trans hu))))
  | .orL φ ψ d₁ d₂ => fun hΓ hΔ ↦
    have hu := (subset_insert (φ.or ψ) _).trans hΓ
    clpCutCast (by rw [union_idempotent, insert_eq_of_mem (hΓ (mem_insert_self (φ.or ψ) _))])
      (union_idempotent _)
      (CLpCutDeriv.orL φ ψ
        (d₁.weaken (insert_subset_insert φ (subset_union_left.trans hu))
          (subset_union_left.trans hΔ))
        (d₂.weaken (insert_subset_insert ψ (subset_union_right.trans hu))
          (subset_union_right.trans hΔ)))
  | .orR φ ψ d₁ => fun hΓ hΔ ↦
    clpCutCast rfl (insert_eq_of_mem (hΔ (mem_insert_self (φ.or ψ) _)))
      (CLpCutDeriv.orR φ ψ (d₁.weaken hΓ (insert_subset_insert φ
        (insert_subset_insert ψ ((subset_insert _ _).trans hΔ)))))
  | .impL φ ψ d₁ d₂ => fun hΓ hΔ ↦
    have hu := (subset_insert (φ.imp ψ) _).trans hΓ
    clpCutCast (by rw [union_idempotent, insert_eq_of_mem (hΓ (mem_insert_self (φ.imp ψ) _))])
      (union_idempotent _)
      (CLpCutDeriv.impL φ ψ
        (d₁.weaken (subset_union_left.trans hu)
          (insert_subset_insert φ (subset_union_left.trans hΔ)))
        (d₂.weaken (insert_subset_insert ψ (subset_union_right.trans hu))
          (subset_union_right.trans hΔ)))
  | .impR φ ψ d₁ => fun hΓ hΔ ↦
    clpCutCast rfl (insert_eq_of_mem (hΔ (mem_insert_self (φ.imp ψ) _)))
      (CLpCutDeriv.impR φ ψ (d₁.weaken (insert_subset_insert φ hΓ)
        (insert_subset_insert ψ ((subset_insert _ _).trans hΔ))))
  | .cut χ d₁ d₂ => fun hΓ hΔ ↦
    clpCutCast (union_idempotent _) (union_idempotent _)
      (CLpCutDeriv.cut χ
        (d₁.weaken (subset_union_left.trans hΓ)
          (insert_subset_insert χ (subset_union_left.trans hΔ)))
        (d₂.weaken (insert_subset_insert χ (subset_union_right.trans hΓ))
          (subset_union_right.trans hΔ)))

private def clpInit {Γ Δ : Finset (IntFormula α)} (χ : IntFormula α)
    (hΓ : χ ∈ Γ) (hΔ : χ ∈ Δ) : CLpDeriv Γ Δ :=
  (CLpDeriv.init Γ Δ χ).weaken (insert_subset hΓ le_rfl) (insert_subset hΔ le_rfl)

private def clpBotL {Γ Δ : Finset (IntFormula α)} (hΓ : bot ∈ Γ) : CLpDeriv Γ Δ :=
  (CLpDeriv.botL Γ Δ).weaken (insert_subset hΓ le_rfl) le_rfl

private def clpBotR {Γ Δ Δ₁ : Finset (IntFormula α)} (hΔ : bot ∈ Δ)
    (d : CLpDeriv Γ Δ₁) (hΔ₁ : Δ₁ ⊆ Δ) : CLpDeriv Γ Δ :=
  (CLpDeriv.botR (d.weaken le_rfl hΔ₁)).weaken le_rfl (insert_subset hΔ le_rfl)

private def clpAndL {Γ Δ Γ₁ : Finset (IntFormula α)} (α₁ β₁ : IntFormula α)
    (hΓ : α₁.and β₁ ∈ Γ) (d : CLpDeriv Γ₁ Δ) (hΓ₁ : Γ₁ ⊆ insert α₁ (insert β₁ Γ)) : CLpDeriv Γ Δ :=
  (CLpDeriv.andL α₁ β₁ (d.weaken hΓ₁ le_rfl)).weaken (insert_subset hΓ le_rfl) le_rfl

private def clpAndR {Γ Δ Γ₁ Δ₁ Γ₂ Δ₂ : Finset (IntFormula α)} (α₁ β₁ : IntFormula α)
    (hΔ : α₁.and β₁ ∈ Δ) (d₁ : CLpDeriv Γ₁ Δ₁) (d₂ : CLpDeriv Γ₂ Δ₂) (hΓ₁ : Γ₁ ⊆ Γ)
    (hΓ₂ : Γ₂ ⊆ Γ) (hΔ₁ : Δ₁ ⊆ insert α₁ Δ) (hΔ₂ : Δ₂ ⊆ insert β₁ Δ) : CLpDeriv Γ Δ :=
  (CLpDeriv.andR α₁ β₁ (d₁.weaken hΓ₁ hΔ₁) (d₂.weaken hΓ₂ hΔ₂)).weaken
    (union_subset le_rfl le_rfl) (insert_subset hΔ (union_subset le_rfl le_rfl))

private def clpOrL {Γ Δ Γ₁ Δ₁ Γ₂ Δ₂ : Finset (IntFormula α)} (α₁ β₁ : IntFormula α)
    (hΓ : α₁.or β₁ ∈ Γ) (d₁ : CLpDeriv Γ₁ Δ₁) (d₂ : CLpDeriv Γ₂ Δ₂) (hΓ₁ : Γ₁ ⊆ insert α₁ Γ)
    (hΓ₂ : Γ₂ ⊆ insert β₁ Γ) (hΔ₁ : Δ₁ ⊆ Δ) (hΔ₂ : Δ₂ ⊆ Δ) : CLpDeriv Γ Δ :=
  (CLpDeriv.orL α₁ β₁ (d₁.weaken hΓ₁ hΔ₁) (d₂.weaken hΓ₂ hΔ₂)).weaken
    (insert_subset hΓ (union_subset le_rfl le_rfl)) (union_subset le_rfl le_rfl)

private def clpOrR {Γ Δ Δ₁ : Finset (IntFormula α)} (α₁ β₁ : IntFormula α)
    (hΔ : α₁.or β₁ ∈ Δ) (d : CLpDeriv Γ Δ₁) (hΔ₁ : Δ₁ ⊆ insert α₁ (insert β₁ Δ)) : CLpDeriv Γ Δ :=
  (CLpDeriv.orR α₁ β₁ (d.weaken le_rfl hΔ₁)).weaken le_rfl (insert_subset hΔ le_rfl)

private def clpImpL {Γ Δ Γ₁ Δ₁ Γ₂ Δ₂ : Finset (IntFormula α)} (α₁ β₁ : IntFormula α)
    (hΓ : α₁.imp β₁ ∈ Γ) (d₁ : CLpDeriv Γ₁ Δ₁) (d₂ : CLpDeriv Γ₂ Δ₂) (hΓ₁ : Γ₁ ⊆ Γ)
    (hΓ₂ : Γ₂ ⊆ insert β₁ Γ) (hΔ₁ : Δ₁ ⊆ insert α₁ Δ) (hΔ₂ : Δ₂ ⊆ Δ) : CLpDeriv Γ Δ :=
  (CLpDeriv.impL α₁ β₁ (d₁.weaken hΓ₁ hΔ₁) (d₂.weaken hΓ₂ hΔ₂)).weaken
    (insert_subset hΓ (union_subset le_rfl le_rfl)) (union_subset le_rfl le_rfl)

private def clpImpR {Γ Δ Γ₁ Δ₁ : Finset (IntFormula α)} (α₁ β₁ : IntFormula α)
    (hΔ : α₁.imp β₁ ∈ Δ) (d : CLpDeriv Γ₁ Δ₁)
    (hΓ₁ : Γ₁ ⊆ insert α₁ Γ) (hΔ₁ : Δ₁ ⊆ insert β₁ Δ) : CLpDeriv Γ Δ :=
  (CLpDeriv.impR α₁ β₁ (d.weaken hΓ₁ hΔ₁)).weaken le_rfl (insert_subset hΔ le_rfl)

private lemma erase_ins_sub {β : Type*} [DecidableEq β] (a y : β) {s t : Finset β}
    (h : s ⊆ t) : (insert a s).erase y ⊆ insert a (t.erase y) := by
  intro x hx
  rcases mem_insert.mp (mem_of_mem_erase hx) with rfl | hxs
  · exact mem_insert_self x _
  · exact mem_insert_of_mem (mem_erase.mpr ⟨ne_of_mem_erase hx, h hxs⟩)

private lemma erase_ins2_sub {β : Type*} [DecidableEq β] (a b y : β) {s t : Finset β}
    (h : s ⊆ t) : (insert a (insert b s)).erase y ⊆ insert a (insert b (t.erase y)) :=
  (erase_ins_sub a y le_rfl).trans (insert_subset_insert a (erase_ins_sub b y h))

private lemma ins_erase_mono {β : Type*} [DecidableEq β] (z y : β) {s t : Finset β}
    (h : s ⊆ t) : insert z (s.erase y) ⊆ insert z (t.erase y) :=
  insert_subset_insert z (erase_subset_erase y h)

private lemma ins_erase_ins_sub {β : Type*} [DecidableEq β] (z a y : β) {s t : Finset β}
    (h : s ⊆ t) : insert z ((insert a s).erase y) ⊆ insert a (insert z (t.erase y)) :=
  insert_subset (mem_insert_of_mem (mem_insert_self z _))
    ((erase_ins_sub a y h).trans (insert_subset_insert a (subset_insert z _)))

private lemma ins_erase_self_sub {β : Type*} [DecidableEq β] (z y : β) {s t : Finset β}
    (h : s ⊆ t) : insert z ((insert z s).erase y) ⊆ insert z (t.erase y) :=
  insert_subset (mem_insert_self z _) (erase_ins_sub z y h)

private lemma ins2_erase_mono {β : Type*} [DecidableEq β] (z₁ z₂ y : β) {s t : Finset β}
    (h : s ⊆ t) : insert z₁ (insert z₂ (s.erase y)) ⊆ insert z₁ (insert z₂ (t.erase y)) :=
  insert_subset_insert z₁ (insert_subset_insert z₂ (erase_subset_erase y h))

private lemma ins2_erase_ins_sub {β : Type*} [DecidableEq β] (z₁ z₂ a y : β) {s t : Finset β}
    (h : s ⊆ t) :
    insert z₁ (insert z₂ ((insert a s).erase y)) ⊆
      insert a (insert z₁ (insert z₂ (t.erase y))) := by
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · exact mem_insert_of_mem (mem_insert_self x _)
  · rcases mem_insert.mp (ins_erase_ins_sub z₂ a y h hx) with rfl | hx'
    · exact mem_insert_self x _
    · exact mem_insert_of_mem (mem_insert_of_mem hx')

private lemma ins2_erase_self_sub {β : Type*} [DecidableEq β] (z₁ z₂ y : β) {s t : Finset β}
    (h : s ⊆ t) :
    insert z₁ (insert z₂ ((insert z₁ (insert z₂ s)).erase y)) ⊆ insert z₁ (insert z₂ (t.erase y)) :=
  insert_subset (mem_insert_self z₁ _)
    (insert_subset (mem_insert_of_mem (mem_insert_self z₂ _)) (erase_ins2_sub z₁ z₂ y h))

private lemma ins_ins_sub {β : Type*} [DecidableEq β] (z a : β) {s t : Finset β}
    (h : s ⊆ t) : insert z (insert a s) ⊆ insert a (insert z t) :=
  insert_subset (mem_insert_of_mem (mem_insert_self z _))
    (insert_subset_insert a ((subset_insert z s).trans (insert_subset_insert z h)))

/-- Generic structural recursion scheme for succedent-side rule invertibility in $\mathrm{CLp}$. -/
private def invRight (θ : IntFormula α) (L R : Finset (IntFormula α) → Finset (IntFormula α))
    (hLm : ∀ {s t}, s ⊆ t → L s ⊆ L t) (hLi : ∀ a {s t}, s ⊆ t → L (insert a s) ⊆ insert a (L t))
    (hRm : ∀ {s t}, s ⊆ t → R s ⊆ R t) (hRi : ∀ a {s t}, s ⊆ t → R (insert a s) ⊆ insert a (R t))
    (hLmem : ∀ {x s}, x ∈ s → x ∈ L s) (hRmem : ∀ {x s}, x ≠ θ → x ∈ s → x ∈ R s)
    (hInitEq : ∀ Γ₀ Δ₀ χ, χ = θ → CLpDeriv (L (insert χ Γ₀)) (R (insert χ Δ₀)))
    (hBotREq : ∀ {Γ₀ Δ₀}, CLpDeriv (L Γ₀) (R Δ₀) → bot = θ → CLpDeriv (L Γ₀) (R (insert bot Δ₀)))
    (hAndREq : ∀ {Γ₀ Δ₀ Γ₀' Δ₀'} (α₁ β₁ : IntFormula α),
      CLpDeriv (L Γ₀) (R (insert α₁ Δ₀)) → CLpDeriv (L Γ₀') (R (insert β₁ Δ₀')) →
      α₁.and β₁ = θ → CLpDeriv (L (Γ₀ ∪ Γ₀')) (R (insert (α₁.and β₁) (Δ₀ ∪ Δ₀'))))
    (hOrREq : ∀ {Γ₀ Δ₀} (α₁ β₁ : IntFormula α), CLpDeriv (L Γ₀) (R (insert α₁ (insert β₁ Δ₀))) →
      α₁.or β₁ = θ → CLpDeriv (L Γ₀) (R (insert (α₁.or β₁) Δ₀)))
    (hImpREq : ∀ {Γ₀ Δ₀} (α₁ β₁ : IntFormula α), CLpDeriv (L (insert α₁ Γ₀)) (R (insert β₁ Δ₀)) →
      α₁.imp β₁ = θ → CLpDeriv (L Γ₀) (R (insert (α₁.imp β₁) Δ₀)))
    {Γ Δ : Finset (IntFormula α)} (d : CLpDeriv Γ Δ) : CLpDeriv (L Γ) (R Δ) :=
  let rec go {Γ Δ : Finset (IntFormula α)} (d : CLpDeriv Γ Δ) : CLpDeriv (L Γ) (R Δ) :=
    match d with
    | .init Γ₀ Δ₀ χ =>
      if h : χ = θ then hInitEq Γ₀ Δ₀ χ h
      else clpInit χ (hLmem (mem_insert_self χ Γ₀)) (hRmem h (mem_insert_self χ Δ₀))
    | .botL Γ₀ _ => clpBotL (hLmem (mem_insert_self bot Γ₀))
    | .botR d₁ =>
      if h : bot = θ then hBotREq (go d₁) h
      else clpBotR (hRmem h (mem_insert_self bot _)) (go d₁) (hRm (subset_insert bot _))
    | .andL α₁ β₁ d₁ => clpAndL α₁ β₁ (hLmem (mem_insert_self _ _)) (go d₁)
        ((hLi α₁ le_rfl).trans (insert_subset_insert α₁ (hLi β₁ (subset_insert _ _))))
    | .andR α₁ β₁ d₁ d₂ =>
      if h : α₁.and β₁ = θ then hAndREq α₁ β₁ (go d₁) (go d₂) h
      else clpAndR α₁ β₁ (hRmem h (mem_insert_self _ _)) (go d₁) (go d₂)
        (hLm subset_union_left) (hLm subset_union_right)
        (hRi α₁ (subset_union_left.trans (subset_insert _ _)))
        (hRi β₁ (subset_union_right.trans (subset_insert _ _)))
    | .orL α₁ β₁ d₁ d₂ => clpOrL α₁ β₁ (hLmem (mem_insert_self _ _)) (go d₁) (go d₂)
        (hLi α₁ (subset_union_left.trans (subset_insert _ _)))
        (hLi β₁ (subset_union_right.trans (subset_insert _ _)))
        (hRm subset_union_left) (hRm subset_union_right)
    | .orR α₁ β₁ d₁ =>
      if h : α₁.or β₁ = θ then hOrREq α₁ β₁ (go d₁) h
      else clpOrR α₁ β₁ (hRmem h (mem_insert_self _ _)) (go d₁)
        ((hRi α₁ le_rfl).trans (insert_subset_insert α₁ (hRi β₁ (subset_insert _ _))))
    | .impL α₁ β₁ d₁ d₂ => clpImpL α₁ β₁ (hLmem (mem_insert_self _ _)) (go d₁) (go d₂)
        (hLm (subset_union_left.trans (subset_insert _ _)))
        (hLi β₁ (subset_union_right.trans (subset_insert _ _)))
        (hRi α₁ subset_union_left) (hRm subset_union_right)
    | .impR α₁ β₁ d₁ =>
      if h : α₁.imp β₁ = θ then hImpREq α₁ β₁ (go d₁) h
      else clpImpR α₁ β₁ (hRmem h (mem_insert_self _ _)) (go d₁)
        (hLi α₁ le_rfl) (hRi β₁ (subset_insert _ _))
  go d

/-- Generic structural recursion scheme for antecedent-side rule invertibility in $\mathrm{CLp}$. -/
private def invLeft (θ : IntFormula α) (hBotNe : (bot : IntFormula α) ≠ θ)
    (L R : Finset (IntFormula α) → Finset (IntFormula α))
    (hLm : ∀ {s t}, s ⊆ t → L s ⊆ L t) (hLi : ∀ a {s t}, s ⊆ t → L (insert a s) ⊆ insert a (L t))
    (hRm : ∀ {s t}, s ⊆ t → R s ⊆ R t) (hRi : ∀ a {s t}, s ⊆ t → R (insert a s) ⊆ insert a (R t))
    (hLmem : ∀ {x s}, x ≠ θ → x ∈ s → x ∈ L s) (hRmem : ∀ {x s}, x ∈ s → x ∈ R s)
    (hInitEq : ∀ Γ₀ Δ₀ χ, χ = θ → CLpDeriv (L (insert χ Γ₀)) (R (insert χ Δ₀)))
    (hAndLEq : ∀ {Γ₀ Δ₀} (α₁ β₁ : IntFormula α), CLpDeriv (L (insert α₁ (insert β₁ Γ₀))) (R Δ₀) →
      α₁.and β₁ = θ → CLpDeriv (L (insert (α₁.and β₁) Γ₀)) (R Δ₀))
    (hOrLEq : ∀ {Γ₀ Δ₀ Γ₀' Δ₀'} (α₁ β₁ : IntFormula α),
      CLpDeriv (L (insert α₁ Γ₀)) (R Δ₀) → CLpDeriv (L (insert β₁ Γ₀')) (R Δ₀') →
      α₁.or β₁ = θ → CLpDeriv (L (insert (α₁.or β₁) (Γ₀ ∪ Γ₀'))) (R (Δ₀ ∪ Δ₀')))
    (hImpLEq : ∀ {Γ₀ Δ₀ Γ₀' Δ₀'} (α₁ β₁ : IntFormula α),
      CLpDeriv (L Γ₀) (R (insert α₁ Δ₀)) → CLpDeriv (L (insert β₁ Γ₀')) (R Δ₀') →
      α₁.imp β₁ = θ → CLpDeriv (L (insert (α₁.imp β₁) (Γ₀ ∪ Γ₀'))) (R (Δ₀ ∪ Δ₀')))
    {Γ Δ : Finset (IntFormula α)} (d : CLpDeriv Γ Δ) : CLpDeriv (L Γ) (R Δ) :=
  let rec go {Γ Δ : Finset (IntFormula α)} (d : CLpDeriv Γ Δ) : CLpDeriv (L Γ) (R Δ) :=
    match d with
    | .init Γ₀ Δ₀ χ =>
      if h : χ = θ then hInitEq Γ₀ Δ₀ χ h
      else clpInit χ (hLmem h (mem_insert_self χ Γ₀)) (hRmem (mem_insert_self χ Δ₀))
    | .botL Γ₀ _ => clpBotL (hLmem hBotNe (mem_insert_self bot Γ₀))
    | .botR d₁ => clpBotR (hRmem (mem_insert_self bot _)) (go d₁) (hRm (subset_insert bot _))
    | .andL α₁ β₁ d₁ =>
      if h : α₁.and β₁ = θ then hAndLEq α₁ β₁ (go d₁) h
      else clpAndL α₁ β₁ (hLmem h (mem_insert_self _ _)) (go d₁)
        ((hLi α₁ le_rfl).trans (insert_subset_insert α₁ (hLi β₁ (subset_insert _ _))))
    | .andR α₁ β₁ d₁ d₂ => clpAndR α₁ β₁ (hRmem (mem_insert_self _ _)) (go d₁) (go d₂)
        (hLm subset_union_left) (hLm subset_union_right)
        (hRi α₁ (subset_union_left.trans (subset_insert _ _)))
        (hRi β₁ (subset_union_right.trans (subset_insert _ _)))
    | .orL α₁ β₁ d₁ d₂ =>
      if h : α₁.or β₁ = θ then hOrLEq α₁ β₁ (go d₁) (go d₂) h
      else clpOrL α₁ β₁ (hLmem h (mem_insert_self _ _)) (go d₁) (go d₂)
        (hLi α₁ (subset_union_left.trans (subset_insert _ _)))
        (hLi β₁ (subset_union_right.trans (subset_insert _ _)))
        (hRm subset_union_left) (hRm subset_union_right)
    | .orR α₁ β₁ d₁ => clpOrR α₁ β₁ (hRmem (mem_insert_self _ _)) (go d₁)
        ((hRi α₁ le_rfl).trans (insert_subset_insert α₁ (hRi β₁ (subset_insert _ _))))
    | .impL α₁ β₁ d₁ d₂ =>
      if h : α₁.imp β₁ = θ then hImpLEq α₁ β₁ (go d₁) (go d₂) h
      else clpImpL α₁ β₁ (hLmem h (mem_insert_self _ _)) (go d₁) (go d₂)
        (hLm (subset_union_left.trans (subset_insert _ _)))
        (hLi β₁ (subset_union_right.trans (subset_insert _ _)))
        (hRi α₁ subset_union_left) (hRm subset_union_right)
    | .impR α₁ β₁ d₁ => clpImpR α₁ β₁ (hRmem (mem_insert_self _ _)) (go d₁)
        (hLi α₁ le_rfl) (hRi β₁ (subset_insert _ _))
  go d

/-- Invertibility of the right falsum rule `R⊥`: `⊥` may be erased from the succedent. -/
def CLpDeriv.invBotR {Γ Δ : Finset (IntFormula α)} (d : CLpDeriv Γ Δ) : CLpDeriv Γ (Δ.erase bot) :=
  invRight bot id (·.erase bot) id (fun a _ _ h ↦ insert_subset_insert a h)
    (erase_subset_erase bot) (fun a _ _ h ↦ erase_ins_sub a bot h)
    id (fun h hx ↦ mem_erase.mpr ⟨h, hx⟩) (fun _ _ _ h ↦ clpBotL (mem_insert.mpr (Or.inl h.symm)))
    (fun ih _ ↦ ih.weaken le_rfl (erase_subset_erase bot (subset_insert _ _)))
    (fun _ _ _ _ h ↦ nomatch h) (fun _ _ _ h ↦ nomatch h) (fun _ _ _ h ↦ nomatch h) d

/-- Invertibility of `R∧` (left conjunct): `φ ∧ ψ` on the right decomposes to `φ`. -/
def CLpDeriv.invAndRLeft (φ ψ : IntFormula α) {Γ Δ : Finset (IntFormula α)} (d : CLpDeriv Γ Δ) :
    CLpDeriv Γ (insert φ (Δ.erase (φ.and ψ))) :=
  invRight (φ.and ψ) id (fun s ↦ insert φ (s.erase (φ.and ψ))) id
    (fun a _ _ h ↦ insert_subset_insert a h) (ins_erase_mono φ (φ.and ψ))
    (fun a _ _ h ↦ ins_erase_ins_sub φ a (φ.and ψ) h)
    id (fun h hx ↦ mem_insert_of_mem (mem_erase.mpr ⟨h, hx⟩))
    (fun _ _ _ h ↦ clpAndL φ ψ (mem_insert.mpr (Or.inl h.symm))
      (clpInit φ (mem_insert_self φ _) (mem_insert_self φ _)) le_rfl) (fun _ h ↦ nomatch h)
    (fun _ _ ih₁ _ h ↦ ih₁.weaken subset_union_left (by
      have ⟨rfl, rfl⟩ := and.inj h
      exact ins_erase_self_sub _ _ (subset_union_left.trans (subset_insert _ _))))
    (fun _ _ _ h ↦ nomatch h) (fun _ _ _ h ↦ nomatch h) d

/-- Invertibility of `R∧` (right conjunct): `φ ∧ ψ` on the right decomposes to `ψ`. -/
def CLpDeriv.invAndRRight (φ ψ : IntFormula α) {Γ Δ : Finset (IntFormula α)} (d : CLpDeriv Γ Δ) :
    CLpDeriv Γ (insert ψ (Δ.erase (φ.and ψ))) :=
  invRight (φ.and ψ) id (fun s ↦ insert ψ (s.erase (φ.and ψ))) id
    (fun a _ _ h ↦ insert_subset_insert a h) (ins_erase_mono ψ (φ.and ψ))
    (fun a _ _ h ↦ ins_erase_ins_sub ψ a (φ.and ψ) h)
    id (fun h hx ↦ mem_insert_of_mem (mem_erase.mpr ⟨h, hx⟩))
    (fun _ _ _ h ↦ clpAndL φ ψ (mem_insert.mpr (Or.inl h.symm))
      (clpInit ψ (mem_insert_of_mem (mem_insert_self ψ _)) (mem_insert_self ψ _)) le_rfl)
    (fun _ h ↦ nomatch h) (fun _ _ _ ih₂ h ↦ ih₂.weaken subset_union_right (by
      have ⟨rfl, rfl⟩ := and.inj h
      exact ins_erase_self_sub _ _ (subset_union_right.trans (subset_insert _ _))))
    (fun _ _ _ h ↦ nomatch h) (fun _ _ _ h ↦ nomatch h) d

/-- Invertibility of `L∧`: `φ ∧ ψ` on the left decomposes into `φ, ψ`. -/
def CLpDeriv.invAndL (φ ψ : IntFormula α) {Γ Δ : Finset (IntFormula α)} (d : CLpDeriv Γ Δ) :
    CLpDeriv (insert φ (insert ψ (Γ.erase (φ.and ψ)))) Δ :=
  invLeft (φ.and ψ) (by simp) (fun s ↦ insert φ (insert ψ (s.erase (φ.and ψ)))) id
    (ins2_erase_mono φ ψ (φ.and ψ)) (fun a _ _ h ↦ ins2_erase_ins_sub φ ψ a (φ.and ψ) h)
    id (fun a _ _ h ↦ insert_subset_insert a h)
    (fun h hx ↦ mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨h, hx⟩))) id
    (fun _ _ _ h ↦ clpAndR φ ψ (mem_insert.mpr (Or.inl h.symm))
      (clpInit φ (mem_insert_self φ _) (mem_insert_self φ _))
      (clpInit ψ (mem_insert_of_mem (mem_insert_self ψ _)) (mem_insert_self ψ _))
      le_rfl le_rfl le_rfl le_rfl)
    (fun _ _ ih h ↦ ih.weaken (by
      have ⟨rfl, rfl⟩ := and.inj h; exact ins2_erase_self_sub _ _ _ (subset_insert _ _)) le_rfl)
    (fun _ _ _ _ h ↦ nomatch h) (fun _ _ _ _ h ↦ nomatch h) d

/-- Invertibility of `R∨`: `φ ∨ ψ` on the right decomposes into `φ, ψ`. -/
def CLpDeriv.invOrR (φ ψ : IntFormula α) {Γ Δ : Finset (IntFormula α)} (d : CLpDeriv Γ Δ) :
    CLpDeriv Γ (insert φ (insert ψ (Δ.erase (φ.or ψ)))) :=
  invRight (φ.or ψ) id (fun s ↦ insert φ (insert ψ (s.erase (φ.or ψ)))) id
    (fun a _ _ h ↦ insert_subset_insert a h) (ins2_erase_mono φ ψ (φ.or ψ))
    (fun a _ _ h ↦ ins2_erase_ins_sub φ ψ a (φ.or ψ) h) id
    (fun h hx ↦ mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨h, hx⟩)))
    (fun _ _ _ h ↦ clpOrL φ ψ (mem_insert.mpr (Or.inl h.symm))
      (clpInit φ (mem_insert_self φ _) (mem_insert_self φ _))
      (clpInit ψ (mem_insert_self ψ _) (mem_insert_of_mem (mem_insert_self ψ _)))
      le_rfl le_rfl le_rfl le_rfl) (fun _ h ↦ nomatch h) (fun _ _ _ _ h ↦ nomatch h)
    (fun _ _ ih h ↦ ih.weaken le_rfl (by
      have ⟨rfl, rfl⟩ := or.inj h; exact ins2_erase_self_sub _ _ _ (subset_insert _ _)))
    (fun _ _ _ h ↦ nomatch h) d

/-- Invertibility of `L∨` (left disjunct): `φ ∨ ψ` on the left decomposes to `φ`. -/
def CLpDeriv.invOrLLeft (φ ψ : IntFormula α) {Γ Δ : Finset (IntFormula α)} (d : CLpDeriv Γ Δ) :
    CLpDeriv (insert φ (Γ.erase (φ.or ψ))) Δ :=
  invLeft (φ.or ψ) (by simp) (fun s ↦ insert φ (s.erase (φ.or ψ))) id
    (ins_erase_mono φ (φ.or ψ)) (fun a _ _ h ↦ ins_erase_ins_sub φ a (φ.or ψ) h)
    id (fun a _ _ h ↦ insert_subset_insert a h)
    (fun h hx ↦ mem_insert_of_mem (mem_erase.mpr ⟨h, hx⟩)) id
    (fun _ _ _ h ↦ clpOrR φ ψ (mem_insert.mpr (Or.inl h.symm))
      (clpInit φ (mem_insert_self φ _) (mem_insert_self φ _)) le_rfl) (fun _ _ _ h ↦ nomatch h)
    (fun _ _ ih₁ _ h ↦ ih₁.weaken (by
      have ⟨rfl, rfl⟩ := or.inj h
      exact ins_erase_self_sub _ _ (subset_union_left.trans (subset_insert _ _))) subset_union_left)
    (fun _ _ _ _ h ↦ nomatch h) d

/-- Invertibility of `L∨` (right disjunct): `φ ∨ ψ` on the left decomposes to `ψ`. -/
def CLpDeriv.invOrLRight (φ ψ : IntFormula α) {Γ Δ : Finset (IntFormula α)} (d : CLpDeriv Γ Δ) :
    CLpDeriv (insert ψ (Γ.erase (φ.or ψ))) Δ :=
  invLeft (φ.or ψ) (by simp) (fun s ↦ insert ψ (s.erase (φ.or ψ))) id
    (ins_erase_mono ψ (φ.or ψ)) (fun a _ _ h ↦ ins_erase_ins_sub ψ a (φ.or ψ) h)
    id (fun a _ _ h ↦ insert_subset_insert a h)
    (fun h hx ↦ mem_insert_of_mem (mem_erase.mpr ⟨h, hx⟩)) id
    (fun _ _ _ h ↦ clpOrR φ ψ (mem_insert.mpr (Or.inl h.symm))
      (clpInit ψ (mem_insert_self ψ _) (mem_insert_of_mem (mem_insert_self ψ _))) le_rfl)
    (fun _ _ _ h ↦ nomatch h) (fun _ _ _ ih₂ h ↦ ih₂.weaken (by
      have ⟨rfl, rfl⟩ := or.inj h
      exact ins_erase_self_sub _ _ (subset_union_right.trans (subset_insert _ _)))
      subset_union_right) (fun _ _ _ _ h ↦ nomatch h) d

/-- Invertibility of `R→`: `φ → ψ` on the right moves `φ` to the left and `ψ` to the right. -/
def CLpDeriv.invImpR (φ ψ : IntFormula α) {Γ Δ : Finset (IntFormula α)} (d : CLpDeriv Γ Δ) :
    CLpDeriv (insert φ Γ) (insert ψ (Δ.erase (φ.imp ψ))) :=
  invRight (φ.imp ψ) (insert φ) (fun s ↦ insert ψ (s.erase (φ.imp ψ)))
    (insert_subset_insert φ) (fun a _ _ h ↦ ins_ins_sub φ a h)
    (ins_erase_mono ψ (φ.imp ψ)) (fun a _ _ h ↦ ins_erase_ins_sub ψ a (φ.imp ψ) h)
    mem_insert_of_mem (fun h hx ↦ mem_insert_of_mem (mem_erase.mpr ⟨h, hx⟩))
    (fun _ _ _ h ↦ clpImpL φ ψ (mem_insert_of_mem (mem_insert.mpr (Or.inl h.symm)))
      (clpInit φ (mem_insert_self φ _) (mem_insert_self φ _))
      (clpInit ψ (mem_insert_self ψ _) (mem_insert_self ψ _)) le_rfl le_rfl le_rfl le_rfl)
    (fun _ h ↦ nomatch h) (fun _ _ _ _ h ↦ nomatch h) (fun _ _ _ h ↦ nomatch h)
    (fun _ _ ih h ↦ ih.weaken
      (by have ⟨rfl, rfl⟩ := imp.inj h; exact insert_subset (mem_insert_self _ _) le_rfl)
      (by have ⟨rfl, rfl⟩ := imp.inj h; exact ins_erase_self_sub _ _ (subset_insert _ _))) d

/-- Invertibility of `L→` (antecedent premise): `φ → ψ` on the left yields `φ` on the right. -/
def CLpDeriv.invImpLLeft (φ ψ : IntFormula α) {Γ Δ : Finset (IntFormula α)} (d : CLpDeriv Γ Δ) :
    CLpDeriv (Γ.erase (φ.imp ψ)) (insert φ Δ) :=
  invLeft (φ.imp ψ) (by simp) (·.erase (φ.imp ψ)) (insert φ)
    (erase_subset_erase (φ.imp ψ)) (fun a _ _ h ↦ erase_ins_sub a (φ.imp ψ) h)
    (insert_subset_insert φ) (fun a _ _ h ↦ ins_ins_sub φ a h)
    (fun h hx ↦ mem_erase.mpr ⟨h, hx⟩) mem_insert_of_mem
    (fun _ _ _ h ↦ clpImpR φ ψ (mem_insert_of_mem (mem_insert.mpr (Or.inl h.symm)))
      (clpInit φ (mem_insert_self φ _) (mem_insert_of_mem (mem_insert_self φ _))) le_rfl le_rfl)
    (fun _ _ _ h ↦ nomatch h) (fun _ _ _ _ h ↦ nomatch h)
    (fun _ _ ih₁ _ h ↦ ih₁.weaken
      (erase_subset_erase _ (subset_union_left.trans (subset_insert _ _))) (by
        have ⟨rfl, rfl⟩ := imp.inj h
        exact insert_subset (mem_insert_self _ _) (insert_subset_insert _ subset_union_left))) d

/-- Invertibility of `L→` (succedent premise): `φ → ψ` on the left yields `ψ` on the left. -/
def CLpDeriv.invImpLRight (φ ψ : IntFormula α) {Γ Δ : Finset (IntFormula α)} (d : CLpDeriv Γ Δ) :
    CLpDeriv (insert ψ (Γ.erase (φ.imp ψ))) Δ :=
  invLeft (φ.imp ψ) (by simp) (fun s ↦ insert ψ (s.erase (φ.imp ψ))) id
    (ins_erase_mono ψ (φ.imp ψ)) (fun a _ _ h ↦ ins_erase_ins_sub ψ a (φ.imp ψ) h)
    id (fun a _ _ h ↦ insert_subset_insert a h)
    (fun h hx ↦ mem_insert_of_mem (mem_erase.mpr ⟨h, hx⟩)) id
    (fun _ _ _ h ↦ clpImpR φ ψ (mem_insert.mpr (Or.inl h.symm))
      (clpInit ψ (mem_insert_of_mem (mem_insert_self ψ _)) (mem_insert_self ψ _)) le_rfl le_rfl)
    (fun _ _ _ h ↦ nomatch h) (fun _ _ _ _ h ↦ nomatch h)
    (fun _ _ _ ih₂ h ↦ ih₂.weaken (by
      have ⟨rfl, rfl⟩ := imp.inj h
      exact ins_erase_self_sub _ _ (subset_union_right.trans (subset_insert _ _)))
      subset_union_right) d

end WeakeningAndInvertibility

end IntFormula

end
