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
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Fin

import Mathlib.Data.Set.Basic

/-!
# Sequent-Based Base-Extension Semantics: Atomic Bases, Derivability, and Formula Degree

Foundational syntax, atomic sequent bases, context-weakened atomic derivability, structural and
cut-free bases, and formula complexity measures over `IntFormula At` (`arXiv:2505.18589v2`,
Section 2.1).

## Main declarations

- `AtomicSequent`, `AtomicSequentRule`, `AtomicSequentRule.atomicAxiom`,
  `AtomicSequentRule.IsAxiom`, `SequentBase`, `IsExtension`.
- `AtomicDeduction`, `AtomicDerives`, `ainitRule`, `acutRule`, `IsClosedAinit`, `IsClosedAcut`,
  `hsBase`, `stBase`, `AtomicDerives.ainit`, `AtomicDerives.acut`.
- `atomSet`, `formulaDegree`, `setDegree`, `extractAtoms`, and their algebraic `@[simp]` lemmas.

## Source correspondence

- `Sequent-PtS.tex` (lines 184–208): `AtomicSequent`,
  `AtomicSequentRule`, `AtomicSequentRule.atomicAxiom`, `AtomicSequentRule.IsAxiom`,
  `SequentBase`, `IsExtension`.
- `Sequent-PtS.tex` (`\label{def:derivability}`, lines 256–318): `AtomicDeduction`,
  `AtomicDerives`, `ainitRule`,
  `acutRule`, `IsClosedAinit`, `IsClosedAcut`, `hsBase`, `stBase`, `AtomicDerives.ainit`,
  `AtomicDerives.acut`.
- `Sequent-PtS.tex` (lines 346–352, 445): `atomSet`,
  `formulaDegree`, `setDegree`, `extractAtoms`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_18589

universe u

/-! ### Atomic Sequents, Rules, Bases, and Extensions -/

/-- An atomic sequent `Γ_At ⇒ Δ_At` consisting of finite sets of antecedent and succedent atoms. -/
@[ext] structure AtomicSequent (At : Type u) where
  /-- Finite set of antecedent atoms `Γ_At`. -/
  antecedent : Finset At
  /-- Finite set of succedent atoms `Δ_At`. -/
  succedent : Finset At
  deriving DecidableEq

/-- An atomic sequent inference rule with a finite list of premise sequents and a conclusion. -/
@[ext] structure AtomicSequentRule (At : Type u) where
  /-- Ordered list of premise atomic sequents. -/
  premises : List (AtomicSequent At)
  /-- Conclusion atomic sequent. -/
  conclusion : AtomicSequent At
  deriving DecidableEq

section RulesAndBases
variable {At : Type u}

/-- An atomic axiom rule with empty premise list and conclusion `Γ_At ⇒ Δ_At`. -/
def AtomicSequentRule.atomicAxiom (Γ_At Δ_At : Finset At) : AtomicSequentRule At :=
  ⟨[], ⟨Γ_At, Δ_At⟩⟩
/-- The premise list of `AtomicSequentRule.atomicAxiom Γ_At Δ_At` is empty. -/
@[simp] theorem AtomicSequentRule.atomicAxiom_premises (Γ_At Δ_At : Finset At) :
    (AtomicSequentRule.atomicAxiom Γ_At Δ_At).premises = [] := by rfl
/-- The conclusion of `AtomicSequentRule.atomicAxiom Γ_At Δ_At` is `⟨Γ_At, Δ_At⟩`. -/
@[simp] theorem AtomicSequentRule.atomicAxiom_conclusion (Γ_At Δ_At : Finset At) :
    (AtomicSequentRule.atomicAxiom Γ_At Δ_At).conclusion = ⟨Γ_At, Δ_At⟩ := by rfl
/-- Injectivity of `AtomicSequentRule.atomicAxiom` in both atom-set arguments. -/
@[simp] theorem AtomicSequentRule.atomicAxiom_inj {Γ₁ Δ₁ Γ₂ Δ₂ : Finset At} :
    AtomicSequentRule.atomicAxiom Γ₁ Δ₁ = AtomicSequentRule.atomicAxiom Γ₂ Δ₂ ↔
      Γ₁ = Γ₂ ∧ Δ₁ = Δ₂ := by
  constructor
  · intro h
    have hc := congrArg AtomicSequentRule.conclusion h
    simpa [AtomicSequent.ext_iff] using hc
  · rintro ⟨rfl, rfl⟩; rfl
/-- Predicate expressing that an atomic sequent rule has no premises (an atomic axiom). -/
def AtomicSequentRule.IsAxiom (r : AtomicSequentRule At) : Prop := r.premises = []
/-- Characterization of `AtomicSequentRule.IsAxiom` by empty premise list. -/
@[simp] theorem AtomicSequentRule.isAxiom_iff {r : AtomicSequentRule At} :
    r.IsAxiom ↔ r.premises = [] := by rfl
/-- An atomic rule with no premises equals `AtomicSequentRule.atomicAxiom` on its conclusion. -/
theorem AtomicSequentRule.eq_atomicAxiom_of_isAxiom {r : AtomicSequentRule At} (hr : r.IsAxiom) :
    r = AtomicSequentRule.atomicAxiom r.conclusion.antecedent r.conclusion.succedent := by
  ext <;> simp [AtomicSequentRule.isAxiom_iff.mp hr]

/-- An atomic sequent base is a set of atomic sequent rules over `At`. -/
abbrev SequentBase (At : Type u) : Type u := Set (AtomicSequentRule At)
/-- `IsExtension B C` holds when base `C` extends base `B` (`B ⊆ C`). -/
def IsExtension (B C : SequentBase At) : Prop := B ⊆ C
/-- Definitional unfolding of `IsExtension`. -/
lemma isExtension_def (B C : SequentBase At) : IsExtension B C = (B ⊆ C) := by rfl
/-- Characterization of `IsExtension B C` as set inclusion `B ⊆ C`. -/
@[simp] theorem isExtension_iff {B C : SequentBase At} : IsExtension B C ↔ B ⊆ C := by rfl

/-! ### Atomic Deductions and Derivability -/

/-- Constructive deduction tree for context-weakened atomic derivability in base `B`. -/
inductive AtomicDeduction [DecidableEq At] (B : SequentBase At) :
    Finset At → Finset At → Type u where
  /-- Weakened application of an atomic axiom `Γ_At ⇒ Δ_At` in `B` with contexts `Θ_At, Ω_At`. -/
  | axiomWeaken {Γ_At Δ_At : Finset At} (Θ_At Ω_At : Finset At) :
      AtomicSequentRule.atomicAxiom Γ_At Δ_At ∈ B → AtomicDeduction B (Θ_At ∪ Γ_At) (Δ_At ∪ Ω_At)
  /-- Multiplicative application of a rule `r ∈ B` propagating side contexts `Θ i` and `Ω i`. -/
  | mix (r : AtomicSequentRule At) (Θ Ω : Fin r.premises.length → Finset At) :
      r ∈ B → (∀ i : Fin r.premises.length,
        AtomicDeduction B (Θ i ∪ (r.premises.get i).antecedent)
          ((r.premises.get i).succedent ∪ Ω i)) →
      AtomicDeduction B ((Finset.univ.biUnion Θ) ∪ r.conclusion.antecedent)
        (r.conclusion.succedent ∪ (Finset.univ.biUnion Ω))

/-- Atomic deductions transfer monotonically along base extensions `B ⊆ C`. -/
def AtomicDeduction.mono_base [DecidableEq At] {B C : SequentBase At} {Γ_At Δ_At : Finset At}
    (hBC : B ⊆ C) : AtomicDeduction B Γ_At Δ_At → AtomicDeduction C Γ_At Δ_At
  | .axiomWeaken Θ_At Ω_At hr => .axiomWeaken Θ_At Ω_At (hBC hr)
  | .mix r Θ Ω hr ih => .mix r Θ Ω (hBC hr) fun i ↦ (ih i).mono_base hBC

/-- Atomic deductions admit left and right context weakening `Γ₁ ⊆ Γ₂` and `Δ₁ ⊆ Δ₂`. -/
def AtomicDeduction.weaken [DecidableEq At] {B : SequentBase At} {Γ₁ Γ₂ Δ₁ Δ₂ : Finset At}
    (hΓ : Γ₁ ⊆ Γ₂) (hΔ : Δ₁ ⊆ Δ₂) : AtomicDeduction B Γ₁ Δ₁ → AtomicDeduction B Γ₂ Δ₂
  | .axiomWeaken (Γ_At := Γ₀) (Δ_At := Δ₀) _ _ hr =>
    (Finset.union_eq_left.mpr (Finset.subset_union_right.trans hΓ)) ▸
      (Finset.union_eq_right.mpr (Finset.subset_union_left.trans hΔ)) ▸ .axiomWeaken Γ₂ Δ₂ hr
  | .mix r Θ Ω hr ih =>
    if hlen : r.premises.length = 0 then
      (Finset.union_eq_left.mpr (Finset.subset_union_right.trans hΓ)) ▸
        (Finset.union_eq_right.mpr (Finset.subset_union_left.trans hΔ)) ▸
        .axiomWeaken Γ₂ Δ₂ ((r.eq_atomicAxiom_of_isAxiom (List.eq_nil_of_length_eq_zero hlen)) ▸ hr)
    else
      let i₀ : Fin r.premises.length := ⟨0, Nat.pos_of_ne_zero hlen⟩
      let Θ' : Fin r.premises.length → Finset At := fun i ↦ Γ₂ ∪ Θ i
      let Ω' : Fin r.premises.length → Finset At := fun i ↦ Ω i ∪ Δ₂
      have hΓ' : (Finset.univ.biUnion Θ') ∪ r.conclusion.antecedent = Γ₂ := by
        ext x; have h0 := @hΓ x
        simp only [Θ', Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at h0 ⊢
        exact ⟨by rintro (⟨i, h | h⟩ | h); exacts [h, h0 (Or.inl ⟨i, h⟩), h0 (Or.inr h)],
          fun hx ↦ Or.inl ⟨i₀, Or.inl hx⟩⟩
      have hΔ' : r.conclusion.succedent ∪ (Finset.univ.biUnion Ω') = Δ₂ := by
        ext x; have h0 := @hΔ x
        simp only [Ω', Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at h0 ⊢
        exact ⟨by rintro (h | ⟨i, h | h⟩); exacts [h0 (Or.inl h), h0 (Or.inr ⟨i, h⟩), h],
          fun hx ↦ Or.inr ⟨i₀, Or.inr hx⟩⟩
      hΓ' ▸ hΔ' ▸ .mix r Θ' Ω' hr fun i ↦
        (ih i).weaken (Finset.union_subset_union_left Finset.subset_union_right)
          (Finset.union_subset_union_right Finset.subset_union_left)

/-- Unconditional atomic derivability `⊢_B Γ_At ⇒ Δ_At` in base `B`. -/
def AtomicDerives (B : SequentBase At) (Γ_At Δ_At : Finset At) : Prop := by
  classical exact Nonempty (AtomicDeduction B Γ_At Δ_At)
/-- Definitional unfolding of `AtomicDerives`. -/
lemma atomicDerives_def (B : SequentBase At) (Γ_At Δ_At : Finset At) :
    AtomicDerives B Γ_At Δ_At =
      (let _ := Classical.decEq At; Nonempty (AtomicDeduction B Γ_At Δ_At)) := by rfl
/-- Characterization of `AtomicDerives` as `Nonempty (AtomicDeduction B Γ_At Δ_At)`. -/
@[simp] theorem atomicDerives_iff [inst : DecidableEq At] {B : SequentBase At}
    {Γ_At Δ_At : Finset At} :
    AtomicDerives B Γ_At Δ_At ↔ Nonempty (AtomicDeduction B Γ_At Δ_At) := by
  rw [atomicDerives_def]; exact Subsingleton.elim (Classical.decEq At) inst ▸ Iff.rfl
/-- Weakened atomic axiom clause for `AtomicDerives`. -/
theorem AtomicDerives.axiomWeaken [DecidableEq At] {B : SequentBase At} {Γ_At Δ_At : Finset At}
    (Θ_At Ω_At : Finset At) (hr : AtomicSequentRule.atomicAxiom Γ_At Δ_At ∈ B) :
    AtomicDerives B (Θ_At ∪ Γ_At) (Δ_At ∪ Ω_At) :=
  atomicDerives_iff.mpr ⟨.axiomWeaken Θ_At Ω_At hr⟩
/-- Multiplicative rule application clause (`Mix`) for `AtomicDerives`. -/
theorem AtomicDerives.mix [DecidableEq At] {B : SequentBase At} (r : AtomicSequentRule At)
    (Θ Ω : Fin r.premises.length → Finset At) (hr : r ∈ B)
    (hprem : ∀ i : Fin r.premises.length, AtomicDerives B (Θ i ∪ (r.premises.get i).antecedent)
      ((r.premises.get i).succedent ∪ Ω i)) :
    AtomicDerives B ((Finset.univ.biUnion Θ) ∪ r.conclusion.antecedent)
      (r.conclusion.succedent ∪ (Finset.univ.biUnion Ω)) :=
  atomicDerives_iff.mpr ⟨.mix r Θ Ω hr fun i ↦ (atomicDerives_iff.mp (hprem i)).some⟩
/-- Atomic derivability is monotone along base extensions `B ⊆ C`. -/
theorem AtomicDerives.mono_base {B C : SequentBase At} {Γ_At Δ_At : Finset At} (hBC : B ⊆ C)
    (h : AtomicDerives B Γ_At Δ_At) : AtomicDerives C Γ_At Δ_At := by
  classical rcases atomicDerives_iff.mp h with ⟨d⟩; exact atomicDerives_iff.mpr ⟨d.mono_base hBC⟩
/-- Atomic derivability admits simultaneous left and right weakening. -/
theorem AtomicDerives.weaken {B : SequentBase At} {Γ₁ Γ₂ Δ₁ Δ₂ : Finset At}
    (hΓ : Γ₁ ⊆ Γ₂) (hΔ : Δ₁ ⊆ Δ₂) (h : AtomicDerives B Γ₁ Δ₁) : AtomicDerives B Γ₂ Δ₂ := by
  classical rcases atomicDerives_iff.mp h with ⟨d⟩; exact atomicDerives_iff.mpr ⟨d.weaken hΓ hΔ⟩

/-! ### Atomic Initial and Cut Rules, and Structural and Cut-Free Bases -/

/-- The atomic initial rule `Γ_At, p ⇒ p, Δ_At` (`Ainit`). -/
def ainitRule [DecidableEq At] (p : At) (Γ_At Δ_At : Finset At) : AtomicSequentRule At :=
  AtomicSequentRule.atomicAxiom (insert p Γ_At) (insert p Δ_At)
/-- Definitional unfolding of `ainitRule`. -/
lemma ainitRule_def [DecidableEq At] (p : At) (Γ_At Δ_At : Finset At) :
    ainitRule p Γ_At Δ_At = AtomicSequentRule.atomicAxiom (insert p Γ_At) (insert p Δ_At) := by
  rfl
/-- `ainitRule` has empty premise list. -/
@[simp] theorem ainitRule_premises [DecidableEq At] (p : At) (Γ_At Δ_At : Finset At) :
    (ainitRule p Γ_At Δ_At).premises = [] := by rfl
/-- `ainitRule p Γ_At Δ_At` has conclusion `⟨insert p Γ_At, insert p Δ_At⟩`. -/
@[simp] theorem ainitRule_conclusion [DecidableEq At] (p : At) (Γ_At Δ_At : Finset At) :
    (ainitRule p Γ_At Δ_At).conclusion = ⟨insert p Γ_At, insert p Δ_At⟩ := by rfl

/-- The multiplicative atomic cut rule (`Acut`) on atom `p`. -/
def acutRule [DecidableEq At] (p : At) (Γ₁ Δ₁ Γ₂ Δ₂ : Finset At) : AtomicSequentRule At :=
  ⟨[⟨Γ₁, insert p Δ₁⟩, ⟨insert p Γ₂, Δ₂⟩], ⟨Γ₁ ∪ Γ₂, Δ₁ ∪ Δ₂⟩⟩
/-- Definitional unfolding of `acutRule`. -/
lemma acutRule_def [DecidableEq At] (p : At) (Γ₁ Δ₁ Γ₂ Δ₂ : Finset At) :
    acutRule p Γ₁ Δ₁ Γ₂ Δ₂ =
      ⟨[⟨Γ₁, insert p Δ₁⟩, ⟨insert p Γ₂, Δ₂⟩], ⟨Γ₁ ∪ Γ₂, Δ₁ ∪ Δ₂⟩⟩ := by rfl
/-- The premise list of `acutRule p Γ₁ Δ₁ Γ₂ Δ₂`. -/
@[simp] theorem acutRule_premises [DecidableEq At] (p : At) (Γ₁ Δ₁ Γ₂ Δ₂ : Finset At) :
    (acutRule p Γ₁ Δ₁ Γ₂ Δ₂).premises = [⟨Γ₁, insert p Δ₁⟩, ⟨insert p Γ₂, Δ₂⟩] := by rfl
/-- The conclusion of `acutRule p Γ₁ Δ₁ Γ₂ Δ₂` is `⟨Γ₁ ∪ Γ₂, Δ₁ ∪ Δ₂⟩`. -/
@[simp] theorem acutRule_conclusion [DecidableEq At] (p : At) (Γ₁ Δ₁ Γ₂ Δ₂ : Finset At) :
    (acutRule p Γ₁ Δ₁ Γ₂ Δ₂).conclusion = ⟨Γ₁ ∪ Γ₂, Δ₁ ∪ Δ₂⟩ := by rfl

/-- Predicate expressing that base `B` contains all instances of `ainitRule`. -/
def IsClosedAinit (B : SequentBase At) : Prop := by
  classical exact ∀ (p : At) (Γ_At Δ_At : Finset At), ainitRule p Γ_At Δ_At ∈ B
/-- Characterization of `IsClosedAinit B` under `[DecidableEq At]`. -/
@[simp] theorem isClosedAinit_iff [inst : DecidableEq At] {B : SequentBase At} :
    IsClosedAinit B ↔ ∀ (p : At) (Γ_At Δ_At : Finset At), ainitRule p Γ_At Δ_At ∈ B := by
  unfold IsClosedAinit; exact Subsingleton.elim (Classical.decEq At) inst ▸ Iff.rfl
/-- Predicate expressing that base `B` contains all instances of `acutRule`. -/
def IsClosedAcut (B : SequentBase At) : Prop := by
  classical exact ∀ (p : At) (Γ₁ Δ₁ Γ₂ Δ₂ : Finset At), acutRule p Γ₁ Δ₁ Γ₂ Δ₂ ∈ B
/-- Characterization of `IsClosedAcut B` under `[DecidableEq At]`. -/
@[simp] theorem isClosedAcut_iff [inst : DecidableEq At] {B : SequentBase At} :
    IsClosedAcut B ↔ ∀ (p : At) (Γ₁ Δ₁ Γ₂ Δ₂ : Finset At), acutRule p Γ₁ Δ₁ Γ₂ Δ₂ ∈ B := by
  unfold IsClosedAcut; exact Subsingleton.elim (Classical.decEq At) inst ▸ Iff.rfl

/-- The cut-free base `HS`, defined as the smallest atomic base closed under `ainitRule`. -/
def hsBase : SequentBase At := ⋂₀ {B : SequentBase At | IsClosedAinit B}
/-- The structural base `ST`, defined as the smallest base closed under `ainitRule`/`acutRule`. -/
def stBase : SequentBase At := ⋂₀ {B : SequentBase At | IsClosedAinit B ∧ IsClosedAcut B}

/-- Membership in the cut-free base `hsBase` characterizes `ainitRule` instances. -/
@[simp] theorem mem_hsBase_iff [DecidableEq At] {r : AtomicSequentRule At} :
    r ∈ (hsBase : SequentBase At) ↔
      ∃ (p : At) (Γ_At Δ_At : Finset At), r = ainitRule p Γ_At Δ_At := by
  unfold hsBase; rw [Set.mem_sInter]
  refine ⟨fun hr ↦ hr {r' | ∃ p Γ Δ, r' = ainitRule p Γ Δ} ?_,
    fun ⟨p, Γ, Δ, h⟩ B hB ↦ h ▸ isClosedAinit_iff.mp hB p Γ Δ⟩
  rw [Set.mem_ofPred_eq, isClosedAinit_iff]; exact fun p Γ Δ ↦ ⟨p, Γ, Δ, rfl⟩

/-- Membership in the structural base `stBase` characterizes `ainitRule` and `acutRule`. -/
@[simp] theorem mem_stBase_iff [DecidableEq At] {r : AtomicSequentRule At} :
    r ∈ (stBase : SequentBase At) ↔
      (∃ (p : At) (Γ_At Δ_At : Finset At), r = ainitRule p Γ_At Δ_At) ∨
        (∃ (p : At) (Γ₁ Δ₁ Γ₂ Δ₂ : Finset At), r = acutRule p Γ₁ Δ₁ Γ₂ Δ₂) := by
  unfold stBase; rw [Set.mem_sInter]
  refine ⟨fun hr ↦ hr {r' | (∃ p Γ Δ, r' = ainitRule p Γ Δ) ∨
      (∃ p Γ₁ Δ₁ Γ₂ Δ₂, r' = acutRule p Γ₁ Δ₁ Γ₂ Δ₂)} ?_, ?_⟩
  · rw [Set.mem_ofPred_eq, isClosedAinit_iff, isClosedAcut_iff]
    exact ⟨fun p Γ Δ ↦ Or.inl ⟨p, Γ, Δ, rfl⟩, fun p Γ₁ Δ₁ Γ₂ Δ₂ ↦ Or.inr ⟨p, Γ₁, Δ₁, Γ₂, Δ₂, rfl⟩⟩
  · rintro (⟨p, Γ, Δ, rfl⟩ | ⟨p, Γ₁, Δ₁, Γ₂, Δ₂, rfl⟩) B ⟨hi, hc⟩
    exacts [isClosedAinit_iff.mp hi p Γ Δ, isClosedAcut_iff.mp hc p Γ₁ Δ₁ Γ₂ Δ₂]

/-- The cut-free base `hsBase` is contained in `stBase`. -/
theorem hsBase_subset_stBase : (hsBase : SequentBase At) ⊆ stBase :=
  Set.sInter_subset_sInter fun _ h ↦ h.1
/-- A base `B` extends `hsBase` if and only if `B` is closed under `ainitRule`. -/
theorem hsBase_subset_iff {B : SequentBase At} : hsBase ⊆ B ↔ IsClosedAinit B := by
  classical
  unfold hsBase
  exact ⟨fun hB ↦ isClosedAinit_iff.mpr fun p Γ Δ ↦ hB (mem_hsBase_iff.mpr ⟨p, Γ, Δ, rfl⟩),
    fun hB ↦ Set.sInter_subset_of_mem hB⟩
/-- A base `B` extends `stBase` if and only if `B` is closed under `ainitRule` and `acutRule`. -/
theorem stBase_subset_iff {B : SequentBase At} :
    stBase ⊆ B ↔ IsClosedAinit B ∧ IsClosedAcut B := by
  classical
  unfold stBase
  exact ⟨fun hB ↦ ⟨isClosedAinit_iff.mpr fun p Γ Δ ↦
      hB (mem_stBase_iff.mpr (Or.inl ⟨p, Γ, Δ, rfl⟩)),
    isClosedAcut_iff.mpr fun p Γ₁ Δ₁ Γ₂ Δ₂ ↦
      hB (mem_stBase_iff.mpr (Or.inr ⟨p, Γ₁, Δ₁, Γ₂, Δ₂, rfl⟩))⟩,
    fun hB ↦ Set.sInter_subset_of_mem hB⟩

/-- Initial atomic sequents sharing an atom `p` are derivable in any extension of `hsBase`. -/
theorem AtomicDerives.ainit {B : SequentBase At} {p : At} {Γ_At Δ_At : Finset At}
    (hB : hsBase ⊆ B) (hpΓ : p ∈ Γ_At) (hpΔ : p ∈ Δ_At) : AtomicDerives B Γ_At Δ_At := by
  classical
  have hr := isClosedAinit_iff.mp (hsBase_subset_iff.mp hB) p Γ_At Δ_At
  simpa [Finset.insert_eq_of_mem hpΓ, Finset.insert_eq_of_mem hpΔ] using
    AtomicDerives.axiomWeaken (B := B) ∅ ∅ hr

/-- Multiplicative atomic cut on `p` is admissible in any extension of `stBase`. -/
theorem AtomicDerives.acut [DecidableEq At] {B : SequentBase At} {p : At}
    {Γ₁ Δ₁ Γ₂ Δ₂ : Finset At} (hB : stBase ⊆ B)
    (h₁ : AtomicDerives B Γ₁ (insert p Δ₁)) (h₂ : AtomicDerives B (insert p Γ₂) Δ₂) :
    AtomicDerives B (Γ₁ ∪ Γ₂) (Δ₁ ∪ Δ₂) := by
  have hr := isClosedAcut_iff.mp (stBase_subset_iff.mp hB).2 p Γ₁ Δ₁ Γ₂ Δ₂
  have hmix := AtomicDerives.mix (acutRule p Γ₁ Δ₁ Γ₂ Δ₂) (fun _ ↦ ∅) (fun _ ↦ ∅) hr fun i ↦ by
    rcases i with ⟨_ | _ | n, hi⟩
    · simpa [acutRule] using h₁
    · simpa [acutRule] using h₂
    · simp only [acutRule_premises, List.length_cons, List.length_nil] at hi; omega
  simpa using hmix

/-! ### Atomic Formula Embeddings, Formula Degree, and Atom Extraction -/

/-- Embeds a finite set of atoms `Γ_At : Finset At` into `Finset (IntFormula At)`. -/
def atomSet (Γ_At : Finset At) : Finset (IntFormula At) :=
  Γ_At.map ⟨IntFormula.var, fun _ _ h ↦ IntFormula.var.inj h⟩
/-- Membership in `atomSet Γ_At` characterizes atomic formulas from `Γ_At`. -/
@[simp] theorem mem_atomSet_iff {Γ_At : Finset At} {φ : IntFormula At} :
    φ ∈ atomSet Γ_At ↔ ∃ p ∈ Γ_At, IntFormula.var p = φ := by
  unfold atomSet; rw [Finset.mem_map]; rfl
/-- Embedding the empty atom set yields the empty formula set. -/
@[simp] theorem atomSet_empty : atomSet (∅ : Finset At) = ∅ := by rfl
/-- Embedding a singleton atom set `{p}` yields `{IntFormula.var p}`. -/
@[simp] theorem atomSet_singleton (p : At) : atomSet ({p} : Finset At) = {IntFormula.var p} := by
  ext φ; simp [eq_comm]
/-- `atomSet` commutes with `insert`. -/
@[simp] theorem atomSet_insert [DecidableEq At] (p : At) (Γ_At : Finset At) :
    atomSet (insert p Γ_At) = insert (IntFormula.var p) (atomSet Γ_At) := by
  ext φ; simp [or_and_right, exists_or, eq_comm]
/-- `atomSet` commutes with binary union `∪`. -/
@[simp] theorem atomSet_union [DecidableEq At] (Γ_At Δ_At : Finset At) :
    atomSet (Γ_At ∪ Δ_At) = atomSet Γ_At ∪ atomSet Δ_At := by ext φ; simp [or_and_right, exists_or]
/-- `atomSet` is injective on `Finset At`. -/
theorem atomSet_injective : Function.Injective (atomSet (At := At)) := fun _ _ h ↦ by
  ext p; simpa using congrArg (IntFormula.var p ∈ ·) h
/-- Injectivity `@[simp]` equivalence for `atomSet`. -/
@[simp] theorem atomSet_inj {Γ_At Δ_At : Finset At} :
    atomSet Γ_At = atomSet Δ_At ↔ Γ_At = Δ_At := atomSet_injective.eq_iff

/-- Connective count degree of a propositional formula (`0` on atoms, `1` on `bot`). -/
def formulaDegree : IntFormula At → ℕ
  | .var _ => 0
  | .bot => 1
  | .and φ ψ | .or φ ψ | .imp φ ψ => formulaDegree φ + formulaDegree ψ + 1
/-- Atomic formulas have degree `0`. -/
@[simp] theorem formulaDegree_var (p : At) : formulaDegree (IntFormula.var p) = 0 := by rfl
/-- Falsum `bot` has degree `1`. -/
@[simp] theorem formulaDegree_bot : formulaDegree (IntFormula.bot : IntFormula At) = 1 := by rfl
/-- Degree of a conjunction `φ.and ψ`. -/
@[simp] theorem formulaDegree_and (φ ψ : IntFormula At) :
    formulaDegree (φ.and ψ) = formulaDegree φ + formulaDegree ψ + 1 := by rfl
/-- Degree of a disjunction `φ.or ψ`. -/
@[simp] theorem formulaDegree_or (φ ψ : IntFormula At) :
    formulaDegree (φ.or ψ) = formulaDegree φ + formulaDegree ψ + 1 := by rfl
/-- Degree of an implication `φ.imp ψ`. -/
@[simp] theorem formulaDegree_imp (φ ψ : IntFormula At) :
    formulaDegree (φ.imp ψ) = formulaDegree φ + formulaDegree ψ + 1 := by rfl

/-- Total degree of a finite set of formulas, defined as the sum of formula degrees. -/
def setDegree (Δ : Finset (IntFormula At)) : ℕ := ∑ φ ∈ Δ, formulaDegree φ
/-- Definitional unfolding of `setDegree`. -/
lemma setDegree_def (Δ : Finset (IntFormula At)) : setDegree Δ = ∑ φ ∈ Δ, formulaDegree φ := by rfl
/-- The empty formula set has degree `0`. -/
@[simp] theorem setDegree_empty : setDegree (∅ : Finset (IntFormula At)) = 0 := by rfl
/-- Any embedded atom set `atomSet Γ_At` has degree `0`. -/
@[simp] theorem setDegree_atomSet (Γ_At : Finset At) : setDegree (atomSet Γ_At) = 0 :=
  Finset.sum_eq_zero fun _ hφ ↦ by rcases mem_atomSet_iff.mp hφ with ⟨_, -, rfl⟩; simp
/-- Taking the union with `atomSet Γ_At` leaves `setDegree` unchanged. -/
@[simp] theorem setDegree_atomSet_union [DecidableEq At] (Γ_At : Finset At)
    (Δ : Finset (IntFormula At)) : setDegree (atomSet Γ_At ∪ Δ) = setDegree Δ :=
  (Finset.sum_subset Finset.subset_union_right fun _ hφ hnot ↦
    (Finset.mem_union.mp hφ).elim (fun h ↦ by rcases mem_atomSet_iff.mp h with ⟨_, -, rfl⟩; simp)
      fun h ↦ absurd h hnot).symm
/-- Degree of `insert φ Δ` when `φ ∉ Δ`. -/
theorem setDegree_insert_of_notMem [DecidableEq At] {φ : IntFormula At}
    {Δ : Finset (IntFormula At)} (hφ : φ ∉ Δ) :
    setDegree (insert φ Δ) = formulaDegree φ + setDegree Δ := Finset.sum_insert hφ
/-- Upper bound on the degree of `insert φ Δ`. -/
theorem setDegree_insert_le [DecidableEq At] (φ : IntFormula At)
    (Δ : Finset (IntFormula At)) : setDegree (insert φ Δ) ≤ formulaDegree φ + setDegree Δ := by
  by_cases hφ : φ ∈ Δ <;> simp [hφ, Finset.insert_eq_of_mem, setDegree_insert_of_notMem]
/-- Decomposing `setDegree Δ` by erasing a member `φ ∈ Δ`. -/
theorem add_setDegree_erase [DecidableEq At] {φ : IntFormula At}
    {Δ : Finset (IntFormula At)} (hφ : φ ∈ Δ) :
    formulaDegree φ + setDegree (Δ.erase φ) = setDegree Δ := Finset.add_sum_erase Δ formulaDegree hφ
/-- A formula set of nonzero `setDegree` contains a compound formula of positive degree. -/
theorem exists_pos_formulaDegree_of_setDegree_ne_zero {Δ : Finset (IntFormula At)}
    (h : setDegree Δ ≠ 0) : ∃ φ ∈ Δ, 0 < formulaDegree φ := by
  by_contra! hall
  exact h (Finset.sum_eq_zero fun φ hφ ↦ Nat.eq_zero_of_le_zero (hall φ hφ))

/-- Extracts the finite set of atoms `p` occurring directly as `IntFormula.var p ∈ Δ`. -/
def extractAtoms (Δ : Finset (IntFormula At)) : Finset At :=
  Δ.filterMap (fun φ : IntFormula At ↦ match φ with | .var p => some p | _ => none)
    (fun a a' _ hb hb' ↦ by cases a <;> cases a' <;> simp_all)
/-- Membership in `extractAtoms Δ` characterizes atomic formulas `IntFormula.var p ∈ Δ`. -/
@[simp] theorem mem_extractAtoms_iff {Δ : Finset (IntFormula At)} {p : At} :
    p ∈ extractAtoms Δ ↔ IntFormula.var p ∈ Δ :=
  (Finset.mem_filterMap ..).trans
    ⟨fun ⟨a, _, _⟩ ↦ by cases a <;> simp_all, fun h ↦ ⟨.var p, h, rfl⟩⟩
/-- Extracting atoms from `atomSet Γ_At` recovers `Γ_At`. -/
@[simp] theorem extractAtoms_atomSet (Γ_At : Finset At) : extractAtoms (atomSet Γ_At) = Γ_At := by
  ext p; simp
/-- Every formula set of degree `0` equals `atomSet` of its extracted atoms. -/
theorem atomSet_extractAtoms_of_setDegree_eq_zero {Δ : Finset (IntFormula At)}
    (h : setDegree Δ = 0) : atomSet (extractAtoms Δ) = Δ := by
  ext φ
  simp only [mem_atomSet_iff, mem_extractAtoms_iff]
  refine ⟨fun ⟨p, hp, hEq⟩ ↦ hEq ▸ hp, fun hφ ↦ ?_⟩
  cases φ with
  | var p => exact ⟨p, hφ, rfl⟩
  | bot | and _ _ | or _ _ | imp _ _ =>
    exfalso; classical
    have hle := add_setDegree_erase hφ
    simp at hle; omega

end RulesAndBases

end Papers.arxiv_2505_18589
