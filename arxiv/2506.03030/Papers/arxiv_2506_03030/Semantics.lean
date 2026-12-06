module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Bártek, Ahmed Bhayat, Robin
   Coutelier, Márton Hajdu, Matthias Hetzenberger, Petra Hozzová, Laura Kovács, Jakob Rath,
   Michael Rawson, Giles Reger, Martin Suda, Johannes Schoisswohl, Andrei Voronkov, "The Vampire
   Diary", arXiv:2506.03030, https://arxiv.org/abs/2506.03030. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF.Simplification
public import CslibFrontier.Logics.Propositional.Resolution
public import Mathlib.ModelTheory.Satisfiability
import Mathlib.Data.Fin.Basic
import Mathlib.ModelTheory.Substructures
import Mathlib.Tactic.NormNum

/-!
# Refutation Semantics, SZS Statuses, AVATAR Splitting, Redundancy, and Preprocessing

This module formalizes the semantic properties underlying Vampire's proof-search architecture
described in Section 2 (`main.tex:303-337`) and Section 5 (`main.tex:559-577`) of *The Vampire
Diary* (`arXiv:2506.03030`), stated on canonical `Mathlib.ModelTheory` and `CslibFrontier`
propositional CNF/resolution carriers.

## Main definitions

* `szsSatisfiable`, `szsUnsatisfiable`, `szsCounterSatisfiable`, `szsTheorem`: First-order
  semantic characterizations of the SZS statuses reported by Vampire (`main.tex:330-337`).
* `IsRedundant`: First-order semantic redundancy of a sentence relative to strictly smaller
  sentences in a theory (`main.tex:571`).
* `IsTautology` and `IsBlockedOn`: Tautological clauses and blocked clauses on a literal in
  propositional CNF (`main.tex:560`).
* `FOLiteral`, `FOClause`, `FOCNF`, `FOIsGroundRedundant`, `FOIsBlockedOn`: Lifted first-order
  clausal formulas, ground-instance redundancy, and lifted blocked clause predicate
  (`main.tex:560, 571-575`).

## Main results

* `szsTheorem_iff_models`, `szsCounterSatisfiable_iff_not_models`,
  `szsTheorem_of_unsatisfiable`, `szs_model_satisfiable`, and `szs_countermodel_not_models`:
  Refutation soundness/completeness and SZS ontology relations (`main.tex:303-337, 568`).
* `avatar_split_satisfiable_iff` and `avatar_split_unsatisfiable_iff`: Soundness and completeness
  of AVATAR clause splitting on closed components (`main.tex:566`).
* `isSatisfiable_diff_singleton_of_isRedundant`, `isSatisfiable_diff_of_wellFounded_redundant`,
  `models_diff_of_wellFounded_redundant`, and `not_isSatisfiable_diff_without_wellFounded`:
  Preservation of satisfiability and entailment under well-founded semantic redundancy elimination
  and strict-order sharpness of well-foundedness (`main.tex:571, 574`).
* `propositional_dedup_satisfiable_iff`, `propositional_reduce_satisfiable_iff`,
  `propositional_subsumption_sound`, and `blocked_clause_elim_satisfiable_iff`: Propositional
  CNF simplification, subsumption, and blocked clause elimination (`main.tex:560, 573, 575`).
* `fo_dedup_satisfiable_iff`, `fo_tautology_elim_satisfiable_iff`, `fo_subsumption_sound`,
  `fo_subsumed_elim_satisfiable_iff`, `fo_ground_redundant_elim_satisfiable_iff`, and
  `fo_blocked_clause_elim_satisfiable_iff`: Lifted first-order duplicate elimination, tautology
  elimination, subsumption, well-founded ground-instance redundancy elimination, and lifted
  first-order Blocked Clause Elimination (`main.tex:560, 571-575`).
-/

public section

namespace Papers.arxiv_2506_03030

open FirstOrder Language Cslib.Logic.PL

universe u v

section SZSAndRefutation

variable {L : Language.{u, v}}

/-- SZS `Satisfiable` status (`main.tex:332`): an axiom theory without conjecture is
satisfiable. -/
@[nolint defsWithUnderscore, expose]
def szsSatisfiable (T : L.Theory) : Prop :=
  T.IsSatisfiable

/-- SZS `Unsatisfiable` / `ContradictoryAxioms` status (`main.tex:333, 336`): the axiom theory
alone is unsatisfiable. -/
@[nolint defsWithUnderscore, expose]
def szsUnsatisfiable (T : L.Theory) : Prop :=
  ¬ T.IsSatisfiable

/-- SZS `CounterSatisfiable` status (`main.tex:334`): after negating the conjecture `φ`, the
combined theory `T ∪ {φ.not}` is satisfiable. -/
@[nolint defsWithUnderscore, expose]
def szsCounterSatisfiable (T : L.Theory) (φ : L.Sentence) : Prop :=
  (T ∪ {φ.not}).IsSatisfiable

/-- SZS `Theorem` status (`main.tex:303, 335`): after negating the conjecture `φ`, the combined
theory `T ∪ {φ.not}` is unsatisfiable. -/
@[nolint defsWithUnderscore, expose]
def szsTheorem (T : L.Theory) (φ : L.Sentence) : Prop :=
  ¬ (T ∪ {φ.not}).IsSatisfiable

/-- Refutation completeness for SZS `Theorem` (`main.tex:303, 335`): `T ∪ {φ.not}` is unsatisfiable
if and only if `T` semantically entails `φ`. -/
theorem szsTheorem_iff_models (T : L.Theory) (φ : L.Sentence) :
    szsTheorem T φ ↔ T ⊨ᵇ φ :=
  (Theory.models_iff_not_satisfiable φ).symm

/-- Semantic characterization of SZS `CounterSatisfiable` (`main.tex:334`): `T ∪ {φ.not}` is
satisfiable if and only if `T` does not entail `φ`. -/
theorem szsCounterSatisfiable_iff_not_models (T : L.Theory) (φ : L.Sentence) :
    szsCounterSatisfiable T φ ↔ ¬ T ⊨ᵇ φ := by
  rw [szsCounterSatisfiable, Theory.models_iff_not_satisfiable, not_not]

/-- Relationship between `ContradictoryAxioms` and `Theorem` (`main.tex:335-336`): if the axiom
theory `T` alone is unsatisfiable, then every conjecture `φ` satisfies SZS `Theorem` (and
`T ⊨ᵇ φ`). -/
theorem szsTheorem_of_unsatisfiable {T : L.Theory} (hUnsat : szsUnsatisfiable T)
    (φ : L.Sentence) : szsTheorem T φ := by
  intro hSat
  exact hUnsat (hSat.mono Set.subset_union_left)

/-- Exhaustiveness of `Theorem` and `CounterSatisfiable` (`main.tex:334-335`). -/
theorem szsTheorem_or_counterSatisfiable (T : L.Theory) (φ : L.Sentence) :
    szsTheorem T φ ∨ szsCounterSatisfiable T φ :=
  em' (szsCounterSatisfiable T φ)

/-- Mutual exclusivity of `Theorem` and `CounterSatisfiable` (`main.tex:334-335`). -/
theorem not_szsTheorem_and_counterSatisfiable (T : L.Theory) (φ : L.Sentence) :
    ¬ (szsTheorem T φ ∧ szsCounterSatisfiable T φ) :=
  fun ⟨hThm, hCS⟩ ↦ hThm hCS

/-- Model-building soundness (`main.tex:305, 568`): any nonempty `L`-structure `M` modeling `T`
witnesses `szsSatisfiable T`. -/
theorem szs_model_satisfiable {T : L.Theory} (M : Type*) [Nonempty M] [L.Structure M]
    [M ⊨ T] : szsSatisfiable T :=
  Theory.Model.isSatisfiable M

/-- Counter-model soundness (`main.tex:305, 334, 568`): any nonempty `L`-structure `M` modeling
`T` and falsifying `φ` witnesses `szsCounterSatisfiable T φ` and refutes `T ⊨ᵇ φ`. -/
theorem szs_countermodel_not_models {T : L.Theory} {φ : L.Sentence} (M : Type*)
    [Nonempty M] [L.Structure M] [M ⊨ T] (hNot : ¬ (M ⊨ φ)) :
    szsCounterSatisfiable T φ ∧ ¬ (T ⊨ᵇ φ) := by
  have hModUnion : M ⊨ (T ∪ {φ.not}) := by
    rw [Theory.model_union_iff, Theory.model_singleton_iff, Sentence.realize_not]
    exact ⟨inferInstance, hNot⟩
  have hCS : szsCounterSatisfiable T φ := Theory.Model.isSatisfiable M
  exact ⟨hCS, (szsCounterSatisfiable_iff_not_models T φ).mp hCS⟩

end SZSAndRefutation

section AvatarSplitting

variable {L : Language.{u, v}}

/-- Soundness and completeness of AVATAR clause splitting on closed components (`main.tex:566`):
`T ∪ {φ₁ ⊔ φ₂}` is satisfiable if and only if at least one branch `T ∪ {φ₁}` or `T ∪ {φ₂}` is
satisfiable. -/
theorem avatar_split_satisfiable_iff (T : L.Theory) (φ₁ φ₂ : L.Sentence) :
    (T ∪ {φ₁ ⊔ φ₂}).IsSatisfiable ↔
      (T ∪ {φ₁}).IsSatisfiable ∨ (T ∪ {φ₂}).IsSatisfiable := by
  constructor
  · rintro ⟨M⟩
    have hUnion : M ⊨ (T ∪ {φ₁ ⊔ φ₂}) := inferInstance
    rw [Theory.model_union_iff, Theory.model_singleton_iff, Sentence.realize_sup] at hUnion
    rcases hUnion with ⟨hT, h1 | h2⟩
    · left
      have hM1 : M ⊨ (T ∪ {φ₁}) := by
        rw [Theory.model_union_iff, Theory.model_singleton_iff]
        exact ⟨hT, h1⟩
      exact Theory.Model.isSatisfiable M
    · right
      have hM2 : M ⊨ (T ∪ {φ₂}) := by
        rw [Theory.model_union_iff, Theory.model_singleton_iff]
        exact ⟨hT, h2⟩
      exact Theory.Model.isSatisfiable M
  · rintro (h | h)
    · obtain ⟨M⟩ := h
      have hUnion : M ⊨ (T ∪ {φ₁}) := inferInstance
      rw [Theory.model_union_iff, Theory.model_singleton_iff] at hUnion
      have hSup : M ⊨ (T ∪ {φ₁ ⊔ φ₂}) := by
        rw [Theory.model_union_iff, Theory.model_singleton_iff, Sentence.realize_sup]
        exact ⟨hUnion.1, Or.inl hUnion.2⟩
      exact Theory.Model.isSatisfiable M
    · obtain ⟨M⟩ := h
      have hUnion : M ⊨ (T ∪ {φ₂}) := inferInstance
      rw [Theory.model_union_iff, Theory.model_singleton_iff] at hUnion
      have hSup : M ⊨ (T ∪ {φ₁ ⊔ φ₂}) := by
        rw [Theory.model_union_iff, Theory.model_singleton_iff, Sentence.realize_sup]
        exact ⟨hUnion.1, Or.inr hUnion.2⟩
      exact Theory.Model.isSatisfiable M

/-- Refutation form of AVATAR clause splitting (`main.tex:566`): `T ∪ {φ₁ ⊔ φ₂}` is unsatisfiable
if and only if both split branches `T ∪ {φ₁}` and `T ∪ {φ₂}` are unsatisfiable. -/
theorem avatar_split_unsatisfiable_iff (T : L.Theory) (φ₁ φ₂ : L.Sentence) :
    ¬ (T ∪ {φ₁ ⊔ φ₂}).IsSatisfiable ↔
      ¬ (T ∪ {φ₁}).IsSatisfiable ∧ ¬ (T ∪ {φ₂}).IsSatisfiable := by
  rw [avatar_split_satisfiable_iff, not_or]

end AvatarSplitting

section SemanticRedundancy

variable {L : Language.{u, v}}

/-- First-order semantic redundancy (`main.tex:571`): a sentence `φ` is redundant in `T` with
respect to a strict ordering `lt` if `φ` is a logical consequence of the strictly smaller
sentences in `T`. -/
@[nolint defsWithUnderscore, expose]
def IsRedundant (lt : L.Sentence → L.Sentence → Prop) (T : L.Theory)
    (φ : L.Sentence) : Prop :=
  ({ψ ∈ T | lt ψ φ} : L.Theory) ⊨ᵇ φ

/-- Eliminating a single redundant sentence under an irreflexive ordering preserves
satisfiability (`main.tex:571`). -/
theorem isSatisfiable_diff_singleton_of_isRedundant {lt : L.Sentence → L.Sentence → Prop}
    {T : L.Theory} {φ : L.Sentence} (hIrrefl : ¬ lt φ φ) (hRed : IsRedundant lt T φ) :
    (T \ {φ}).IsSatisfiable ↔ T.IsSatisfiable := by
  constructor
  · rintro ⟨M⟩
    have hSmall : M ⊨ ({ψ ∈ T | lt ψ φ} : L.Theory) := by
      refine ⟨fun ψ hψ ↦ ?_⟩
      have hNe : ψ ≠ φ := fun hEq ↦ hIrrefl (hEq ▸ hψ.2)
      exact Theory.realize_sentence_of_mem (T \ {φ}) ⟨hψ.1, hNe⟩
    have hPhi : M ⊨ φ := hRed.realize_sentence M
    have hAll : M ⊨ T := by
      refine ⟨fun ψ hψ ↦ ?_⟩
      classical
      by_cases hEq : ψ = φ
      · exact hEq ▸ hPhi
      · exact Theory.realize_sentence_of_mem (T \ {φ}) ⟨hψ, hEq⟩
    exact Theory.Model.isSatisfiable M
  · exact fun hSat ↦ hSat.mono Set.sdiff_subset

/-- Model lifting for well-founded semantic redundancy elimination (`main.tex:571, 574`): if `lt`
is well-founded and every sentence in `R` is redundant in `T`, then any nonempty model of `T \ R`
automatically models all of `T`. -/
theorem model_of_model_diff_of_wellFounded_redundant {lt : L.Sentence → L.Sentence → Prop}
    (hwf : WellFounded lt) {T R : L.Theory} (hRed : ∀ φ ∈ R, IsRedundant lt T φ)
    (M : Type*) [Nonempty M] [L.Structure M] [M ⊨ (T \ R)] : M ⊨ T := by
  have hPoint : ∀ φ : L.Sentence, φ ∈ T → M ⊨ φ := by
    intro φ
    refine hwf.induction (C := fun ψ ↦ ψ ∈ T → M ⊨ ψ) φ (fun ψ ih hψT ↦ ?_)
    classical
    by_cases hψR : ψ ∈ R
    · have hSmall : M ⊨ ({χ ∈ T | lt χ ψ} : L.Theory) :=
        ⟨fun χ hχ ↦ ih χ hχ.2 hχ.1⟩
      exact (hRed ψ hψR).realize_sentence M
    · exact Theory.realize_sentence_of_mem (T \ R) ⟨hψT, hψR⟩
  exact ⟨hPoint⟩

/-- Well-founded semantic redundancy elimination preserves satisfiability (`main.tex:571, 574`):
removing any (possibly infinite) set `R` of sentences that are each entailed by strictly smaller
sentences in `T` preserves satisfiability. -/
theorem isSatisfiable_diff_of_wellFounded_redundant {lt : L.Sentence → L.Sentence → Prop}
    (hwf : WellFounded lt) {T R : L.Theory} (hRed : ∀ φ ∈ R, IsRedundant lt T φ) :
    (T \ R).IsSatisfiable ↔ T.IsSatisfiable := by
  constructor
  · rintro ⟨M⟩
    have hM : M ⊨ T := model_of_model_diff_of_wellFounded_redundant hwf hRed M
    exact Theory.Model.isSatisfiable M
  · exact fun hSat ↦ hSat.mono Set.sdiff_subset

/-- Well-founded semantic redundancy elimination preserves all logical consequences
(`main.tex:571, 574`). -/
theorem models_diff_of_wellFounded_redundant {lt : L.Sentence → L.Sentence → Prop}
    (hwf : WellFounded lt) {T R : L.Theory} (hRed : ∀ φ ∈ R, IsRedundant lt T φ)
    (χ : L.Sentence) : (T \ R) ⊨ᵇ χ ↔ T ⊨ᵇ χ := by
  constructor
  · intro hMod
    rw [Theory.models_sentence_iff]
    intro M
    have hDiff : M ⊨ (T \ R) := Theory.Model.mono (Theory.ModelType.is_model M) Set.sdiff_subset
    exact hMod.realize_sentence M
  · intro hMod
    rw [Theory.models_sentence_iff]
    intro M
    have hFull : M ⊨ T := model_of_model_diff_of_wellFounded_redundant hwf hRed M
    exact hMod.realize_sentence M

/-- Sharpness of well-foundedness in `isSatisfiable_diff_of_wellFounded_redundant`: even when
`lt` is a genuine strict order (irreflexive and transitive) and every sentence in `T` is
individually satisfiable, without well-foundedness an infinite descending chain of redundant
sentences can turn an unsatisfiable theory `T` into a satisfiable theory `T \ R`. -/
theorem not_isSatisfiable_diff_without_wellFounded :
    ∃ (lt : Language.empty.Sentence → Language.empty.Sentence → Prop)
      (T R : Language.empty.Theory),
      (∀ x, ¬ lt x x) ∧ (∀ x y z, lt x y → lt y z → lt x z) ∧
      (∀ φ ∈ R, IsRedundant lt T φ) ∧ (T \ R).IsSatisfiable ∧ ¬ T.IsSatisfiable := by
  let ψ : ℕ → Language.empty.Sentence := fun n ↦ Sentence.cardGe Language.empty (n + 2)
  let φ₀ : Language.empty.Sentence := ∼ (Sentence.cardGe Language.empty 2)
  let lt : Language.empty.Sentence → Language.empty.Sentence → Prop :=
    fun a b ↦ ∃ m n : ℕ, a = ψ m ∧ b = ψ n ∧ n < m
  let T : Language.empty.Theory := insert φ₀ (Set.range ψ)
  let R : Language.empty.Theory := Set.range ψ
  have hψInj : ∀ {m n : ℕ}, ψ m = ψ n → m = n := by
    intro m n hEq
    have hLe1 : m + 2 ≤ n + 2 := by
      let _ : Language.empty.Structure (Fin (n + 2)) :=
        ⟨fun f ↦ Empty.elim f, fun r ↦ Empty.elim r⟩
      have hn : (Fin (n + 2)) ⊨ ψ n := by
        rw [Sentence.realize_cardGe]
        simp
      rw [← hEq, Sentence.realize_cardGe] at hn
      simp only [Cardinal.mk_fintype, Fintype.card_fin] at hn
      exact_mod_cast hn
    have hLe2 : n + 2 ≤ m + 2 := by
      let _ : Language.empty.Structure (Fin (m + 2)) :=
        ⟨fun f ↦ Empty.elim f, fun r ↦ Empty.elim r⟩
      have hm : (Fin (m + 2)) ⊨ ψ m := by
        rw [Sentence.realize_cardGe]
        simp
      rw [hEq, Sentence.realize_cardGe] at hm
      simp only [Cardinal.mk_fintype, Fintype.card_fin] at hm
      exact_mod_cast hm
    omega
  refine ⟨lt, T, R, ?_, ?_, ?_, ?_, ?_⟩
  · rintro a ⟨m, n, rfl, hEq, hlt⟩
    have := hψInj hEq
    omega
  · rintro a b c ⟨m, n, rfl, rfl, hnm⟩ ⟨n', k, hEq, rfl, hkn⟩
    have hn : n = n' := hψInj hEq
    subst hn
    exact ⟨m, k, rfl, rfl, lt_trans hkn hnm⟩
  · rintro _ ⟨n, rfl⟩
    rw [IsRedundant, Theory.models_sentence_iff]
    intro M
    have hMem : ψ (n + 1) ∈ {χ ∈ T | lt χ (ψ n)} :=
      ⟨Set.mem_insert_of_mem _ ⟨n + 1, rfl⟩, n + 1, n, rfl, rfl, Nat.lt_succ_self n⟩
    have hSucc : M ⊨ ψ (n + 1) := Theory.realize_sentence_of_mem _ hMem
    rw [Sentence.realize_cardGe] at hSucc ⊢
    exact le_trans (by exact_mod_cast Nat.le_succ (n + 2)) hSucc
  · let _ : Language.empty.Structure (Fin 1) := ⟨fun f ↦ Empty.elim f, fun r ↦ Empty.elim r⟩
    have hNotFin1 : ∀ n : ℕ, ¬ ((Fin 1) ⊨ ψ n) := by
      intro n hSat
      rw [Sentence.realize_cardGe] at hSat
      simp only [Cardinal.mk_fintype, Fintype.card_fin, Nat.cast_one] at hSat
      have : n + 2 ≤ 1 := by exact_mod_cast hSat
      omega
    have hFin1Phi0 : (Fin 1) ⊨ φ₀ := by
      rw [Sentence.realize_not]
      exact hNotFin1 0
    have hModDiff : (Fin 1) ⊨ (T \ R) := by
      refine ⟨fun χ hχ ↦ ?_⟩
      rcases hχ.1 with rfl | hInR
      · exact hFin1Phi0
      · exact absurd hInR hχ.2
    exact Theory.Model.isSatisfiable (Fin 1)
  · rintro ⟨M⟩
    have h0 : M ⊨ φ₀ := Theory.realize_sentence_of_mem T (Set.mem_insert φ₀ R)
    have h2 : M ⊨ ψ 0 :=
      Theory.realize_sentence_of_mem T (Set.mem_insert_of_mem φ₀ ⟨0, rfl⟩)
    rw [Sentence.realize_not] at h0
    exact h0 h2

/-- Concrete non-degenerate joint witness for `szsTheorem`, `szsCounterSatisfiable`, and
`IsRedundant` over `Language.empty` using the two-element structure `Fin 2`. -/
theorem semantics_nonvacuity_fin2 :
    WellFounded (fun ψ₁ ψ₂ : Language.empty.Sentence ↦
      ψ₁ = Sentence.cardGe Language.empty 3 ∧ ψ₂ = Sentence.cardGe Language.empty 2) ∧
    IsRedundant (fun ψ₁ ψ₂ : Language.empty.Sentence ↦
      ψ₁ = Sentence.cardGe Language.empty 3 ∧ ψ₂ = Sentence.cardGe Language.empty 2)
      {Sentence.cardGe Language.empty 2, Sentence.cardGe Language.empty 3}
      (Sentence.cardGe Language.empty 2) ∧
    szsCounterSatisfiable {Sentence.cardGe Language.empty 2} (Sentence.cardGe Language.empty 3) ∧
    szsTheorem {Sentence.cardGe Language.empty 3} (Sentence.cardGe Language.empty 2) := by
  set φ2 : Language.empty.Sentence := Sentence.cardGe Language.empty 2
  set φ3 : Language.empty.Sentence := Sentence.cardGe Language.empty 3
  set T : Language.empty.Theory := {φ2, φ3}
  set lt : Language.empty.Sentence → Language.empty.Sentence → Prop :=
    fun ψ₁ ψ₂ ↦ ψ₁ = φ3 ∧ ψ₂ = φ2
  let _ : Language.empty.Structure (Fin 2) := ⟨fun f ↦ Empty.elim f, fun r ↦ Empty.elim r⟩
  have hCard2 : (Fin 2) ⊨ φ2 := by
    rw [Sentence.realize_cardGe]
    simp
  have hNotCard3 : ¬ ((Fin 2) ⊨ φ3) := by
    rw [Sentence.realize_cardGe]
    simp only [Cardinal.mk_fintype, Fintype.card_fin, Nat.cast_ofNat, not_le]
    norm_num
  have hNe : φ3 ≠ φ2 := fun hEq ↦ hNotCard3 (hEq ▸ hCard2)
  have hWf : WellFounded lt := by
    refine ⟨fun x ↦ Acc.intro x (fun y hy ↦ Acc.intro y (fun z hz ↦ ?_))⟩
    exact absurd (hy.1.symm.trans hz.2) hNe
  have hEntails : ({φ3} : Language.empty.Theory) ⊨ᵇ φ2 := by
    rw [Theory.models_sentence_iff]
    intro M
    have h3 : M ⊨ φ3 := Theory.realize_sentence_of_mem {φ3} (Set.mem_singleton φ3)
    rw [Sentence.realize_cardGe] at h3 ⊢
    exact le_trans (by norm_num) h3
  have hRed : IsRedundant lt T φ2 := by
    have hSub : ({φ3} : Language.empty.Theory) ⊆ {ψ ∈ T | lt ψ φ2} := by
      intro ψ hψ
      rw [Set.mem_singleton_iff] at hψ
      subst hψ
      exact ⟨Set.mem_insert_of_mem _ (Set.mem_singleton _), rfl, rfl⟩
    rw [IsRedundant, Theory.models_sentence_iff]
    intro M
    have h3 : M ⊨ ({φ3} : Language.empty.Theory) :=
      Theory.Model.mono (Theory.ModelType.is_model M) hSub
    exact hEntails.realize_sentence M
  have hM2 : (Fin 2) ⊨ ({φ2} : Language.empty.Theory) := by
    rw [Theory.model_singleton_iff]
    exact hCard2
  refine ⟨hWf, hRed, (szs_countermodel_not_models (Fin 2) hNotCard3).1, ?_⟩
  exact (szsTheorem_iff_models {φ3} φ2).mpr hEntails

end SemanticRedundancy

section PropositionalPreprocessing

/-- Duplicate clause elimination preserves propositional satisfiability (`main.tex:573`),
directly recalling `Cslib.Logic.PL.CNF.Sparsification.satisfiable_dedupClauses_iff`. -/
theorem propositional_dedup_satisfiable_iff {V : Type*} [DecidableEq V] (φ : CNF V) :
    (CNF.Sparsification.dedupClauses φ).Satisfiable ↔ φ.Satisfiable :=
  CNF.Sparsification.satisfiable_dedupClauses_iff φ

/-- Propositional CNF simplification/reduction preserves satisfiability (`main.tex:560, 573`),
directly recalling `Cslib.Logic.PL.CNF.Sparsification.satisfiable_reduce_iff`. -/
theorem propositional_reduce_satisfiable_iff {V : Type*} [DecidableEq V] (φ : CNF V) :
    (CNF.Sparsification.reduce φ).Satisfiable ↔ φ.Satisfiable :=
  CNF.Sparsification.satisfiable_reduce_iff φ

/-- Propositional clause subsumption soundness (`main.tex:575`), directly recalling
`Cslib.Logic.PL.Clause.eval_eq_true_of_subclause`. -/
theorem propositional_subsumption_sound {V : Type*} [DecidableEq V] {c d : Clause V}
    (hsub : CNF.Sparsification.subclause c d = true) {σ : V → Bool}
    (hc : c.eval σ = true) : d.eval σ = true :=
  Clause.eval_eq_true_of_subclause hsub hc

/-- A propositional clause is a tautology if it contains both polarities of some variable. -/
@[nolint defsWithUnderscore, expose]
def IsTautology {V : Type*} (c : Clause V) : Prop :=
  ∃ v : V, (v, true) ∈ c ∧ (v, false) ∈ c

/-- Every tautological clause evaluates to `true` under every truth assignment. -/
theorem eval_eq_true_of_isTautology {V : Type*} {c : Clause V} (ht : IsTautology c)
    (σ : V → Bool) : c.eval σ = true := by
  obtain ⟨v, htMem, hfMem⟩ := ht
  rw [Clause.eval_eq_true_iff]
  cases hσ : σ v
  · exact ⟨(v, false), hfMem, hσ⟩
  · exact ⟨(v, true), htMem, hσ⟩

/-- Blocked clause predicate for SAT preprocessing (`main.tex:560`): clause `c` is blocked on
literal `l ∈ c` with respect to CNF `φ` if every resolution of `c` on `l` against a clause
`d ∈ φ` containing the complementary literal `(l.1, !l.2)` produces a tautology. -/
@[nolint defsWithUnderscore, expose]
def IsBlockedOn {V : Type*} [DecidableEq V] (c : Clause V) (l : Literal V)
    (φ : CNF V) : Prop :=
  l ∈ c ∧ ∀ d ∈ φ, (l.1, !l.2) ∈ d →
    IsTautology (if l.2 then c.resolvent d l.1 else d.resolvent c l.1)

/-- Soundness and completeness of Blocked Clause Elimination (BCE, `main.tex:560`): eliminating a
blocked clause `c` from `c :: φ` preserves satisfiability. -/
theorem blocked_clause_elim_satisfiable_iff {V : Type*} [DecidableEq V] {c : Clause V}
    {l : Literal V} {φ : CNF V} (hBlk : IsBlockedOn c l φ) :
    CNF.Satisfiable (c :: φ) ↔ φ.Satisfiable := by
  rcases l with ⟨u, b₀⟩
  constructor
  · rintro ⟨σ, hσ⟩
    rw [CNF.eval_cons, Bool.and_eq_true] at hσ
    exact ⟨σ, hσ.2⟩
  · rintro ⟨σ, hσ⟩
    by_cases hc : c.eval σ = true
    · refine ⟨σ, ?_⟩
      rw [CNF.eval_cons, Bool.and_eq_true]
      exact ⟨hc, hσ⟩
    · have hcFalse : ∀ x ∈ c, σ x.1 ≠ x.2 := by
        intro x hx hEq
        exact hc ((Clause.eval_eq_true_iff σ c).mpr ⟨x, hx, hEq⟩)
      let σ' : V → Bool := Function.update σ u b₀
      refine ⟨σ', ?_⟩
      rw [CNF.eval_cons, Bool.and_eq_true]
      constructor
      · rw [Clause.eval_eq_true_iff]
        exact ⟨(u, b₀), hBlk.1, Function.update_self u b₀ σ⟩
      · rw [CNF.eval_eq_true_iff]
        intro d hd
        by_cases hComp : (u, !b₀) ∈ d
        · obtain ⟨v, hvT, hvF⟩ := hBlk.2 d hd hComp
          have hMem : ∀ b : Bool, (v, b) ∈
              (if b₀ then c.resolvent d u else d.resolvent c u) →
              ((v, b) ∈ c ∧ (v, b) ≠ (u, b₀)) ∨ ((v, b) ∈ d ∧ (v, b) ≠ (u, !b₀)) := by
            intro b hIn
            cases b₀
            · simp only [Bool.false_eq_true, ↓reduceIte, Clause.mem_resolvent, Bool.not_false]
                at hIn ⊢
              exact hIn.symm
            · simp only [↓reduceIte, Clause.mem_resolvent, Bool.not_true] at hIn ⊢
              exact hIn
          rcases hMem true hvT with ⟨hcT, hNeT⟩ | ⟨hdT, _⟩ <;>
            rcases hMem false hvF with ⟨hcF, hNeF⟩ | ⟨hdF, _⟩
          · exact absurd (eval_eq_true_of_isTautology ⟨v, hcT, hcF⟩ σ) hc
          · have hvNe : v ≠ u := by
              intro hEq
              subst hEq
              cases b₀
              · exact absurd (eval_eq_true_of_isTautology ⟨v, hcT, hBlk.1⟩ σ) hc
              · exact hNeT rfl
            have hσv : σ v = false := by
              have hNe : σ v ≠ true := hcFalse (v, true) hcT
              cases h : σ v <;> simp_all
            rw [Clause.eval_eq_true_iff]
            exact ⟨(v, false), hdF, by simp [σ', Function.update_of_ne hvNe, hσv]⟩
          · have hvNe : v ≠ u := by
              intro hEq
              subst hEq
              cases b₀
              · exact hNeF rfl
              · exact absurd (eval_eq_true_of_isTautology ⟨v, hBlk.1, hcF⟩ σ) hc
            have hσv : σ v = true := by
              have hNe : σ v ≠ false := hcFalse (v, false) hcF
              cases h : σ v <;> simp_all
            rw [Clause.eval_eq_true_iff]
            exact ⟨(v, true), hdT, by simp [σ', Function.update_of_ne hvNe, hσv]⟩
          · exact eval_eq_true_of_isTautology ⟨v, hdT, hdF⟩ σ'
        · have hdSat : d.eval σ = true := (CNF.eval_eq_true_iff σ φ).mp hσ d hd
          obtain ⟨⟨w, bw⟩, hmD, hmEq⟩ := (Clause.eval_eq_true_iff σ d).mp hdSat
          rw [Clause.eval_eq_true_iff]
          refine ⟨(w, bw), hmD, ?_⟩
          by_cases hwu : w = u
          · subst hwu
            have hbw : bw = b₀ := by
              cases bw <;> cases b₀
              · rfl
              · exact absurd hmD hComp
              · exact absurd hmD hComp
              · rfl
            simp [σ', hbw]
          · simpa [σ', Function.update_of_ne hwu] using hmEq

/-- Concrete non-degenerate joint non-vacuity witness for Blocked Clause Elimination
(`main.tex:560`): on `Fin 2`, the non-tautological clause `[(0, true), (1, false)]` is blocked on
`(0, true)` with respect to `[ [(0, false), (1, true)] ]` and both CNFs are satisfiable. -/
theorem blocked_clause_elim_nonvacuity :
    ¬ IsTautology ([(0, true), (1, false)] : Clause (Fin 2)) ∧
    IsBlockedOn ([(0, true), (1, false)] : Clause (Fin 2)) (0, true)
      ([ [(0, false), (1, true)] ] : CNF (Fin 2)) ∧
    CNF.Satisfiable ([(0, true), (1, false)] :: ([ [(0, false), (1, true)] ] : CNF (Fin 2))) ∧
    CNF.Satisfiable ([ [(0, false), (1, true)] ] : CNF (Fin 2)) := by
  set c : Clause (Fin 2) := [(0, true), (1, false)]
  set φ : CNF (Fin 2) := [ [(0, false), (1, true)] ]
  have hNotTaut : ¬ IsTautology c := by
    rintro ⟨v, hT, hF⟩
    match v with
    | ⟨0, _⟩ => simp [c] at hF
    | ⟨1, _⟩ => simp [c] at hT
  have hBlk : IsBlockedOn c (0, true) φ := by
    refine ⟨by simp [c], ?_⟩
    intro d hd _
    simp only [φ, List.mem_singleton] at hd
    subst hd
    refine ⟨1, ?_, ?_⟩ <;> decide
  have hSatPhi : φ.Satisfiable := ⟨fun _ ↦ true, by decide⟩
  exact ⟨hNotTaut, hBlk, (blocked_clause_elim_satisfiable_iff hBlk).mpr hSatPhi, hSatPhi⟩

end PropositionalPreprocessing

section FirstOrderClauses

/-- A first-order clausal literal over `L` with free variables `V` (`main.tex:560, 571-575`):
either a signed relational atom `(±) R(t₁, ..., tₖ)` or a signed equality `(±) t₁ = t₂`. -/
inductive FOLiteral (L : Language.{u, v}) (V : Type*) where
  | rel {k : ℕ} (polarity : Bool) (R : L.Relations k) (args : Fin k → L.Term V)
  | eq (polarity : Bool) (lhs rhs : L.Term V)

/-- Tarskian realization of a first-order literal in an `L`-structure `M` under valuation `ρ`. -/
@[nolint defsWithUnderscore, expose]
def FOLiteral.Realize {L : Language.{u, v}} {V : Type*} {M : Type*} [L.Structure M]
    (ρ : V → M) : FOLiteral L V → Prop
  | .rel true R args => Structure.RelMap R (fun i ↦ (args i).realize ρ)
  | .rel false R args => ¬ Structure.RelMap R (fun i ↦ (args i).realize ρ)
  | .eq true lhs rhs => lhs.realize ρ = rhs.realize ρ
  | .eq false lhs rhs => lhs.realize ρ ≠ rhs.realize ρ

/-- Substitution on a first-order literal (`V → L.Term W`). -/
@[nolint defsWithUnderscore, expose]
def FOLiteral.subst {L : Language.{u, v}} {V W : Type*} (σ : V → L.Term W) :
    FOLiteral L V → FOLiteral L W
  | .rel b R args => .rel b R (fun i ↦ (args i).subst σ)
  | .eq b lhs rhs => .eq b (lhs.subst σ) (rhs.subst σ)

/-- Polarity negation of a first-order literal. -/
@[nolint defsWithUnderscore, expose]
def FOLiteral.negate {L : Language.{u, v}} {V : Type*} :
    FOLiteral L V → FOLiteral L V
  | .rel b R args => .rel (!b) R args
  | .eq b lhs rhs => .eq (!b) lhs rhs

/-- Predicate testing whether a first-order literal is relational (not an equality literal). -/
@[nolint defsWithUnderscore, expose]
def FOLiteral.IsRelational {L : Language.{u, v}} {V : Type*} : FOLiteral L V → Bool
  | .rel _ _ _ => true
  | .eq _ _ _ => false

private theorem foLiteral_realize_subst {L : Language.{u, v}} {V W : Type*} {M : Type*}
    [L.Structure M] (σ : V → L.Term W) (ρ : W → M) (l : FOLiteral L V) :
    (l.subst σ).Realize ρ ↔ l.Realize (fun v ↦ (σ v).realize ρ) := by
  cases l with
  | rel b R args =>
    cases b <;>
      simp [FOLiteral.subst, FOLiteral.Realize, Term.realize_subst]
  | eq b lhs rhs =>
    cases b <;>
      simp [FOLiteral.subst, FOLiteral.Realize, Term.realize_subst]

private theorem foLiteral_realize_negate {L : Language.{u, v}} {V : Type*} {M : Type*}
    [L.Structure M] (ρ : V → M) (l : FOLiteral L V) :
    l.negate.Realize ρ ↔ ¬ l.Realize ρ := by
  cases l with
  | rel b R args =>
    cases b <;> simp [FOLiteral.negate, FOLiteral.Realize]
  | eq b lhs rhs =>
    cases b <;> simp [FOLiteral.negate, FOLiteral.Realize]

/-- A first-order clause is a disjunction (list) of first-order literals, implicitly universally
quantified over its free variables `V`. -/
@[nolint defsWithUnderscore]
abbrev FOClause (L : Language.{u, v}) (V : Type*) : Type _ := List (FOLiteral L V)

/-- Disjunctive realization of `C : FOClause L V` under assignment `ρ : V → M`. -/
@[nolint defsWithUnderscore, expose]
def FOClause.Realize {L : Language.{u, v}} {V : Type*} {M : Type*} [L.Structure M]
    (ρ : V → M) (C : FOClause L V) : Prop :=
  ∃ l ∈ C, l.Realize ρ

/-- Universal satisfaction `M ⊨ᶜ C` (`∀ ρ : V → M, C.Realize ρ`). -/
@[nolint defsWithUnderscore, expose]
def FOClause.Models {L : Language.{u, v}} {V : Type*} (M : Type*) [L.Structure M]
    (C : FOClause L V) : Prop :=
  ∀ ρ : V → M, C.Realize ρ

/-- Substitution on a first-order clause. -/
@[nolint defsWithUnderscore, expose]
def FOClause.subst {L : Language.{u, v}} {V W : Type*} (σ : V → L.Term W)
    (C : FOClause L V) : FOClause L W :=
  C.map (FOLiteral.subst σ)

private theorem foClause_realize_subst {L : Language.{u, v}} {V W : Type*} {M : Type*}
    [L.Structure M] (σ : V → L.Term W) (ρ : W → M) (C : FOClause L V) :
    (C.subst σ).Realize ρ ↔ C.Realize (fun v ↦ (σ v).realize ρ) := by
  simp only [FOClause.Realize, FOClause.subst, List.mem_map]
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, hReal⟩
    exact ⟨l, hl, (foLiteral_realize_subst σ ρ l).mp hReal⟩
  · rintro ⟨l, hl, hReal⟩
    exact ⟨l.subst σ, ⟨l, hl, rfl⟩, (foLiteral_realize_subst σ ρ l).mpr hReal⟩

private theorem foClause_models_subst {L : Language.{u, v}} {V W : Type*} {M : Type*}
    [L.Structure M] {C : FOClause L V} (hC : C.Models M) (σ : V → L.Term W) :
    (C.subst σ).Models M := by
  intro ρ
  exact (foClause_realize_subst σ ρ C).mpr (hC _)

/-- A first-order CNF formula is a list of first-order clauses. -/
@[nolint defsWithUnderscore]
abbrev FOCNF (L : Language.{u, v}) (V : Type*) : Type _ := List (FOClause L V)

/-- Satisfiability of a first-order CNF `Φ : FOCNF L V` (`∃ M [Nonempty M] [L.Structure M],
∀ C ∈ Φ, C.Models M`). -/
@[nolint defsWithUnderscore, expose]
def FOCNF.IsSatisfiable {L : Language.{u, v}} {V : Type*} (Φ : FOCNF L V) : Prop :=
  ∃ (M : Type (max u v)) (_ : Nonempty M) (_ : L.Structure M), ∀ C ∈ Φ, C.Models M

/-- Satisfiability of an arbitrary set of first-order clauses `Φ : Set (FOClause L V)`. -/
@[nolint defsWithUnderscore, expose]
def FOTheory.IsSatisfiable {L : Language.{u, v}} {V : Type*}
    (Φ : Set (FOClause L V)) : Prop :=
  ∃ (M : Type (max u v)) (_ : Nonempty M) (_ : L.Structure M), ∀ C ∈ Φ, C.Models M

/-- Lifted first-order duplicate clause elimination (`main.tex:573`): `Φ.dedup` is
equisatisfiable with `Φ`. -/
theorem fo_dedup_satisfiable_iff {L : Language.{u, v}} {V : Type*}
    [DecidableEq (FOClause L V)] (Φ : FOCNF L V) :
    FOCNF.IsSatisfiable Φ.dedup ↔ FOCNF.IsSatisfiable Φ := by
  constructor <;> rintro ⟨M, hN, hS, hMod⟩ <;> refine ⟨M, hN, hS, fun C hC ↦ hMod C ?_⟩
  · exact List.mem_dedup.mpr hC
  · exact List.mem_dedup.mp hC

/-- A first-order clause is a tautology if it contains a literal and its negation. -/
@[nolint defsWithUnderscore, expose]
def FOClause.IsTautology {L : Language.{u, v}} {V : Type*}
    (C : FOClause L V) : Prop :=
  ∃ l ∈ C, l.negate ∈ C

/-- Every first-order tautological clause is valid in every `L`-structure. -/
theorem fo_tautology_models {L : Language.{u, v}} {V : Type*} {C : FOClause L V}
    (hTaut : C.IsTautology) (M : Type*) [L.Structure M] : C.Models M := by
  intro ρ
  obtain ⟨l, hl, hlNeg⟩ := hTaut
  by_cases h : l.Realize ρ
  · exact ⟨l, hl, h⟩
  · exact ⟨l.negate, hlNeg, (foLiteral_realize_negate ρ l).mpr h⟩

/-- Lifted first-order tautology elimination (`main.tex:571`): removing a tautological clause
preserves satisfiability. -/
theorem fo_tautology_elim_satisfiable_iff {L : Language.{u, v}} {V : Type*}
    {C : FOClause L V} (hTaut : C.IsTautology) (Φ : FOCNF L V) :
    FOCNF.IsSatisfiable (C :: Φ) ↔ FOCNF.IsSatisfiable Φ := by
  constructor
  · rintro ⟨M, hN, hS, hMod⟩
    exact ⟨M, hN, hS, fun D hD ↦ hMod D (List.mem_cons_of_mem C hD)⟩
  · rintro ⟨M, hN, hS, hMod⟩
    refine ⟨M, hN, hS, fun D hD ↦ ?_⟩
    rcases List.mem_cons.mp hD with rfl | hMem
    · exact fo_tautology_models hTaut M
    · exact hMod D hMem

/-- Lifted first-order clause subsumption (`main.tex:571, 575`): `C` subsumes `D` if there is
a substitution `σ : V → L.Term V` mapping every literal of `C` into `D`. -/
@[nolint defsWithUnderscore, expose]
def FOClause.Subsumes {L : Language.{u, v}} {V : Type*}
    (C D : FOClause L V) : Prop :=
  ∃ σ : V → L.Term V, ∀ l ∈ C, l.subst σ ∈ D

/-- Soundness of lifted first-order clause subsumption (`main.tex:571, 575`): if `C` subsumes
`D` and `M ⊨ᶜ C`, then `M ⊨ᶜ D`. -/
theorem fo_subsumption_sound {L : Language.{u, v}} {V : Type*} {C D : FOClause L V}
    (hSub : C.Subsumes D) {M : Type*} [L.Structure M] (hC : C.Models M) : D.Models M := by
  obtain ⟨σ, hσ⟩ := hSub
  intro ρ
  obtain ⟨l, hlC, hlReal⟩ := hC (fun v ↦ (σ v).realize ρ)
  exact ⟨l.subst σ, hσ l hlC, (foLiteral_realize_subst σ ρ l).mpr hlReal⟩

/-- Eliminating a subsumed first-order clause preserves satisfiability (`main.tex:571, 575`). -/
theorem fo_subsumed_elim_satisfiable_iff {L : Language.{u, v}} {V : Type*}
    {D : FOClause L V} {Φ : FOCNF L V} (hSub : ∃ C ∈ Φ, C.Subsumes D) :
    FOCNF.IsSatisfiable (D :: Φ) ↔ FOCNF.IsSatisfiable Φ := by
  constructor
  · rintro ⟨M, hN, hS, hMod⟩
    exact ⟨M, hN, hS, fun E hE ↦ hMod E (List.mem_cons_of_mem D hE)⟩
  · rintro ⟨M, hN, hS, hMod⟩
    obtain ⟨C, hC, hCD⟩ := hSub
    refine ⟨M, hN, hS, fun E hE ↦ ?_⟩
    rcases List.mem_cons.mp hE with rfl | hMem
    · exact fo_subsumption_sound hCD (hMod C hC)
    · exact hMod E hMem

/-- Ground-instance semantic consequence on ground first-order clauses `FOClause L Empty`. -/
@[nolint defsWithUnderscore, expose]
def FOGroundConsequence {L : Language.{u, v}} (S : Set (FOClause L Empty))
    (G : FOClause L Empty) : Prop :=
  ∀ (M : Type (max u v)) [Nonempty M] [L.Structure M], (∀ H ∈ S, H.Models M) → G.Models M

/-- Ground-instance semantic redundancy for first-order clauses (`main.tex:571, 574`): a
clause `C : FOClause L V` is redundant in `Φ` with respect to a ground clause ordering `lt` if
every ground instance `C.subst θ` is a logical consequence of strictly `lt`-smaller ground
instances of clauses in `Φ`. -/
@[nolint defsWithUnderscore, expose]
def FOIsGroundRedundant {L : Language.{u, v}} {V : Type*}
    (lt : FOClause L Empty → FOClause L Empty → Prop)
    (Φ : Set (FOClause L V)) (C : FOClause L V) : Prop :=
  ∀ θ : V → L.Term Empty,
    FOGroundConsequence
      {G | ∃ D ∈ Φ, ∃ σ : V → L.Term Empty, G = D.subst σ ∧ lt G (C.subst θ)}
      (C.subst θ)

private theorem subtype_realize_term {L : Language.{u, v}} {M : Type*} [L.Structure M]
    (S : L.Substructure M) {V : Type*} (ρ : V → S) (t : L.Term V) :
    ((t.realize ρ : S) : M) = t.realize (fun v ↦ (ρ v : M)) := by
  induction t with
  | var v => rfl
  | func f ts ih =>
    change S.subtype (Structure.funMap f fun i ↦ (ts i).realize ρ) =
      Structure.funMap f fun i ↦ (ts i).realize (fun v ↦ (ρ v : M))
    rw [HomClass.map_fun]
    congr 1
    funext i
    exact ih i

private theorem foClause_models_substructure {L : Language.{u, v}} {V : Type*} {M : Type*}
    [L.Structure M] (S : L.Substructure M) {C : FOClause L V} (hC : C.Models M) :
    C.Models S := by
  intro ρ
  obtain ⟨l, hlC, hlReal⟩ := hC (fun v ↦ (ρ v : M))
  refine ⟨l, hlC, ?_⟩
  cases l with
  | rel b R args =>
    have hEq : (⇑S.subtype ∘ fun i ↦ (args i).realize ρ) =
        fun i ↦ (args i).realize (fun v ↦ (ρ v : M)) := by
      funext i
      exact subtype_realize_term S ρ (args i)
    have hSub := S.subtype.map_rel R (fun i ↦ (args i).realize ρ)
    rw [hEq] at hSub
    cases b <;> simp only [FOLiteral.Realize] at hlReal ⊢ <;> rwa [← hSub]
  | eq b lhs rhs =>
    have hL := subtype_realize_term S ρ lhs
    have hR := subtype_realize_term S ρ rhs
    cases b <;> simp only [FOLiteral.Realize] at hlReal ⊢
    · exact fun hEq ↦ hlReal (by rw [← hL, ← hR, hEq])
    · exact Subtype.ext (by rw [hL, hR, hlReal])

/-- Well-founded ground-instance semantic redundancy elimination (`main.tex:571, 574`):
removing any set `R` of ground-instance redundant clauses from `Φ` under a well-founded ground
clause ordering `lt` preserves first-order satisfiability (over languages with a constant
symbol). -/
theorem fo_ground_redundant_elim_satisfiable_iff {L : Language.{u, v}} {V : Type*}
    [Nonempty L.Constants] {lt : FOClause L Empty → FOClause L Empty → Prop}
    (hwf : WellFounded lt) {Φ R : Set (FOClause L V)}
    (hRed : ∀ C ∈ R, FOIsGroundRedundant lt Φ C) :
    FOTheory.IsSatisfiable (Φ \ R) ↔ FOTheory.IsSatisfiable Φ := by
  classical
  constructor
  · rintro ⟨M, hNonempty, hStruct, hModDiff⟩
    let S : L.Substructure M := Substructure.closure L (∅ : Set M)
    let c₀ : L.Constants := Classical.arbitrary L.Constants
    have hc₀Mem : (Constants.term c₀ : L.Term Empty).realize Empty.elim ∈ S := by
      rw [Constants.term, Term.realize_func]
      exact S.fun_mem c₀ _ (fun i : Fin 0 ↦ i.elim0)
    have hNonemptyS : Nonempty S := ⟨⟨_, hc₀Mem⟩⟩
    have hGroundS :
        ∀ G : FOClause L Empty, (∃ D ∈ Φ, ∃ σ : V → L.Term Empty, G = D.subst σ) →
          G.Models S := by
      intro G
      refine hwf.induction (C := fun H ↦
        (∃ D ∈ Φ, ∃ σ : V → L.Term Empty, H = D.subst σ) → H.Models S) G ?_
      rintro H ih ⟨D, hDPhi, σ, rfl⟩
      by_cases hDR : D ∈ R
      · have hSmall : ∀ K ∈ {G | ∃ E ∈ Φ, ∃ τ : V → L.Term Empty,
            G = E.subst τ ∧ lt G (D.subst σ)}, K.Models S := by
          rintro K ⟨E, hEPhi, τ, rfl, hlt⟩
          exact ih (E.subst τ) hlt ⟨E, hEPhi, τ, rfl⟩
        exact hRed D hDR σ (↥S) hSmall
      · exact foClause_models_substructure S (foClause_models_subst (hModDiff D ⟨hDPhi, hDR⟩) σ)
    refine ⟨↥S, hNonemptyS, inferInstance, fun C hCPhi ρ ↦ ?_⟩
    have hTermSurj : ∀ s : S, ∃ t : L.Term Empty, t.realize Empty.elim = (s : M) := by
      rintro ⟨x, hx⟩
      exact Substructure.closure_induction
        (p := fun w ↦ ∃ t : L.Term Empty, t.realize Empty.elim = w) hx
        (fun _ hEmp ↦ False.elim hEmp)
        (fun {m} f ts hts ↦ by
          choose tf htf using hts
          refine ⟨Term.func f tf, ?_⟩
          simp only [Term.realize_func]
          congr 1
          funext i
          exact htf i)
    choose θ hθ using fun v : V ↦ hTermSurj (ρ v)
    have hGroundC : (C.subst θ).Models S := hGroundS (C.subst θ) ⟨C, hCPhi, θ, rfl⟩
    have hInst := hGroundC Empty.elim
    rw [foClause_realize_subst] at hInst
    have hEqVal : (fun v ↦ (θ v).realize (Empty.elim : Empty → S)) = ρ := by
      funext v
      apply Subtype.ext
      rw [subtype_realize_term S Empty.elim (θ v)]
      have hEmptyFun : (fun x : Empty ↦ ((Empty.elim x : S) : M)) = Empty.elim := by
        funext x; exact Empty.elim x
      rw [hEmptyFun]
      exact hθ v
    rwa [hEqVal] at hInst
  · rintro ⟨M, hNonempty, hStruct, hMod⟩
    exact ⟨M, hNonempty, hStruct, fun C hC ↦ hMod C hC.1⟩

/-- Ground relational atom over `L` with Herbrand terms `L.Term PUnit.{1}`. -/
structure GroundAtom (L : Language.{u, v}) : Type (max u v) where
  /-- Predicate arity. -/
  arity : ℕ
  /-- Predicate symbol. -/
  rel : L.Relations arity
  /-- Tuple of Herbrand terms. -/
  args : Fin arity → L.Term PUnit.{1}

attribute [nolint defsWithUnderscore]
  GroundAtom.arity GroundAtom.rel GroundAtom.args

/-- Projects a relational first-order literal under a Herbrand substitution
`ρ : V → L.Term PUnit.{1}` to a propositional literal over `GroundAtom L`. -/
@[nolint defsWithUnderscore, expose]
def FOLiteral.toGroundLiteral {L : Language.{u, v}} {V : Type*}
    (ρ : V → L.Term PUnit.{1}) : FOLiteral L V → Option (Literal (GroundAtom L))
  | .rel b R args => some (⟨_, R, fun i ↦ (args i).subst ρ⟩, b)
  | .eq _ _ _ => none

/-- Projects a first-order clause under a Herbrand substitution `ρ : V → L.Term PUnit.{1}` to a
propositional clause over `GroundAtom L`. -/
@[nolint defsWithUnderscore, expose]
def FOClause.toGroundClause {L : Language.{u, v}} {V : Type*}
    (ρ : V → L.Term PUnit.{1}) (C : FOClause L V) : Clause (GroundAtom L) :=
  C.filterMap (FOLiteral.toGroundLiteral ρ)

/-- Predicate asserting that every literal of a first-order clause is relational. -/
@[nolint defsWithUnderscore, expose]
def FOClause.IsRelational {L : Language.{u, v}} {V : Type*}
    (C : FOClause L V) : Prop :=
  ∀ l ∈ C, l.IsRelational = true

/-- Syntactic tautology predicate on the lifted resolvent of two ground-instantiated clauses on
atom `atom` with polarity `b₀`. -/
@[nolint defsWithUnderscore, expose]
def IsGroundResolventTautology {L : Language.{u, v}}
    (c₁ c₂ : Clause (GroundAtom L)) (atom : GroundAtom L) (b₀ : Bool) : Prop :=
  ∃ a : GroundAtom L,
    (((a, true) ∈ c₁ ∧ (a, true) ≠ (atom, b₀)) ∨
      ((a, true) ∈ c₂ ∧ (a, true) ≠ (atom, !b₀))) ∧
    (((a, false) ∈ c₁ ∧ (a, false) ≠ (atom, b₀)) ∨
      ((a, false) ∈ c₂ ∧ (a, false) ≠ (atom, !b₀)))

/-- Lifted first-order Blocked Clause predicate (`main.tex:560`): a relational clause `C` is
blocked on relational literal `l = .rel b₀ R args` with respect to `Φ` if for every `D ∈ C :: Φ`
and every complementary literal `.rel (!b₀) R args' ∈ D`, every ground unifier `(ρ, σ)` into
Herbrand terms `L.Term PUnit.{1}` produces a tautological resolvent. -/
@[nolint defsWithUnderscore, expose]
def FOIsBlockedOn {L : Language.{u, v}} {V : Type*}
    (C : FOClause L V) (l : FOLiteral L V) (Φ : FOCNF L V) : Prop :=
  C.IsRelational ∧ (∀ D ∈ Φ, D.IsRelational) ∧ l ∈ C ∧
  ∃ (k : ℕ) (b₀ : Bool) (R : L.Relations k) (args : Fin k → L.Term V),
    l = .rel b₀ R args ∧
    ∀ D ∈ (C :: Φ), ∀ (args' : Fin k → L.Term V), .rel (!b₀) R args' ∈ D →
      ∀ (ρ σ : V → L.Term PUnit.{1}),
        (∀ i : Fin k, (args i).subst ρ = (args' i).subst σ) →
        IsGroundResolventTautology (C.toGroundClause ρ) (D.toGroundClause σ)
          ⟨k, R, fun i ↦ (args i).subst ρ⟩ b₀

private def AtomLang (L : Language.{u, v}) : Language.{0, max u v} where
  Functions := fun _ ↦ PEmpty
  Relations := fun _ ↦ GroundAtom L

private def groundClauseToAtomSentence {L : Language.{u, v}} :
    Clause (GroundAtom L) → (AtomLang L).Sentence
  | [] => ⊥
  | (a, true) :: cs =>
    Relations.boundedFormula (L := AtomLang L) a Fin.elim0 ⊔ groundClauseToAtomSentence cs
  | (a, false) :: cs =>
    ∼ (Relations.boundedFormula (L := AtomLang L) a Fin.elim0) ⊔ groundClauseToAtomSentence cs

private theorem realize_groundClauseToAtomSentence {L : Language.{u, v}}
    (M : Type*) [(AtomLang L).Structure M] (c : Clause (GroundAtom L)) :
    M ⊨ groundClauseToAtomSentence c ↔
      c.eval (fun a ↦ by
        classical
        exact decide
          (Structure.RelMap (L := AtomLang L) (M := M) (n := 0) a Fin.elim0)) = true := by
  classical
  induction c with
  | nil =>
    simp [groundClauseToAtomSentence, Clause.eval, Sentence.Realize, Formula.Realize]
  | cons lit cs ih =>
    rcases lit with ⟨a, b⟩
    have hRelIff :
        (BoundedFormula.Realize (M := M)
          (Relations.boundedFormula (L := AtomLang L) (α := Empty) a Fin.elim0)
          default (default : Fin 0 → M) : Prop) ↔
          Structure.RelMap (L := AtomLang L) (M := M) (n := 0) a Fin.elim0 := by
      erw [BoundedFormula.realize_rel]
      exact iff_of_eq (congrArg (Structure.RelMap (L := AtomLang L) (M := M) (n := 0) a)
        (funext fun i ↦ i.elim0))
    simp only [Sentence.Realize, Formula.Realize] at ih
    cases b <;>
      simp only [groundClauseToAtomSentence, Clause.eval_cons, Bool.or_eq_true, Literal.eval,
        Sentence.Realize, Formula.Realize, BoundedFormula.realize_sup, BoundedFormula.realize_not]
    · rw [hRelIff, ih]
      simp [decide_eq_false_iff_not]
    · rw [hRelIff, ih]
      simp

@[instance_reducible]
private def herbrandTermStruct {L : Language.{u, v}} (rel : GroundAtom L → Bool) :
    L.Structure (ULift.{v} (L.Term PUnit.{1})) where
  funMap f ts := ULift.up (Term.func f (fun i ↦ (ts i).down))
  RelMap R ts := rel ⟨_, R, fun i ↦ (ts i).down⟩ = true

private theorem herbrand_realize_term {L : Language.{u, v}} {V : Type*}
    (rel : GroundAtom L → Bool) (ρ : V → L.Term PUnit.{1}) (t : L.Term V) :
    let _ : L.Structure (ULift.{v} (L.Term PUnit.{1})) := herbrandTermStruct rel
    t.realize (fun v ↦ ULift.up (ρ v)) = ULift.up (t.subst ρ) := by
  let _ : L.Structure (ULift.{v} (L.Term PUnit.{1})) := herbrandTermStruct rel
  induction t with
  | var v => rfl
  | func f ts ih =>
    simp only [Term.realize_func]
    have hArgs : (fun i ↦ (ts i).realize (fun v ↦ ULift.up (ρ v))) =
        fun i ↦ ULift.up ((ts i).subst ρ) := funext ih
    rw [hArgs]
    rfl

private theorem herbrand_realize_clause_iff {L : Language.{u, v}} {V : Type*}
    (rel : GroundAtom L → Bool) (C : FOClause L V) (hRel : C.IsRelational)
    (ρ : V → L.Term PUnit.{1}) :
    let _ : L.Structure (ULift.{v} (L.Term PUnit.{1})) := herbrandTermStruct rel
    C.Realize (fun v ↦ ULift.up (ρ v)) ↔
      (C.toGroundClause ρ).eval rel = true := by
  let _ : L.Structure (ULift.{v} (L.Term PUnit.{1})) := herbrandTermStruct rel
  simp only [FOClause.Realize, Clause.eval_eq_true_iff, FOClause.toGroundClause,
    List.mem_filterMap]
  constructor
  · rintro ⟨l, hlC, hlReal⟩
    have hlIsRel := hRel l hlC
    cases l with
    | eq _ _ _ => simp [FOLiteral.IsRelational] at hlIsRel
    | rel b R args =>
      refine ⟨(⟨_, R, fun i ↦ (args i).subst ρ⟩, b), ⟨_, hlC, rfl⟩, ?_⟩
      have hArgs : (fun i ↦ (args i).realize (fun v ↦ ULift.up (ρ v))) =
          fun i ↦ ULift.up ((args i).subst ρ) :=
        funext fun i ↦ herbrand_realize_term rel ρ (args i)
      cases b <;> simp only [FOLiteral.Realize, hArgs] at hlReal
      · change ¬ (rel ⟨_, R, fun i ↦ (args i).subst ρ⟩ = true) at hlReal
        cases h : rel ⟨_, R, fun i ↦ (args i).subst ρ⟩ <;> simp_all
      · change rel ⟨_, R, fun i ↦ (args i).subst ρ⟩ = true at hlReal
        exact hlReal
  · rintro ⟨⟨a, b⟩, ⟨l, hlC, hlEq⟩, ha⟩
    cases l with
    | eq _ _ _ => simp [FOLiteral.toGroundLiteral] at hlEq
    | rel b' R args =>
      simp only [FOLiteral.toGroundLiteral, Option.some.injEq, Prod.mk.injEq] at hlEq
      rcases hlEq with ⟨rfl, rfl⟩
      refine ⟨.rel b' R args, hlC, ?_⟩
      have hArgs : (fun i ↦ (args i).realize (fun v ↦ ULift.up (ρ v))) =
          fun i ↦ ULift.up ((args i).subst ρ) :=
        funext fun i ↦ herbrand_realize_term rel ρ (args i)
      cases b' <;> simp only [FOLiteral.Realize, hArgs]
      · change ¬ (rel ⟨_, R, fun i ↦ (args i).subst ρ⟩ = true)
        simp [ha]
      · change rel ⟨_, R, fun i ↦ (args i).subst ρ⟩ = true
        exact ha

private theorem mem_rel_of_groundAtom_eq {L : Language.{u, v}} {V : Type*}
    {b : Bool} {k₁ k₂ : ℕ} {R₁ : L.Relations k₁} {R₂ : L.Relations k₂}
    {args₁ : Fin k₁ → L.Term V} {t₂ : Fin k₂ → L.Term PUnit.{1}}
    {D : FOClause L V} {σ : V → L.Term PUnit.{1}}
    (hMem : FOLiteral.rel b R₁ args₁ ∈ D)
    (hEq : (⟨k₁, R₁, fun i ↦ (args₁ i).subst σ⟩ : GroundAtom L) = ⟨k₂, R₂, t₂⟩) :
    ∃ args₂ : Fin k₂ → L.Term V,
      FOLiteral.rel b R₂ args₂ ∈ D ∧ ∀ i : Fin k₂, (args₂ i).subst σ = t₂ i :=
  @Eq.subst (GroundAtom L)
    (fun a ↦ ∃ args₂ : Fin a.arity → L.Term V,
      FOLiteral.rel b a.rel args₂ ∈ D ∧ ∀ i : Fin a.arity, (args₂ i).subst σ = a.args i)
    _ _ hEq ⟨args₁, hMem, fun _ ↦ rfl⟩

/-- Lifted first-order Blocked Clause Elimination (`main.tex:560`): eliminating a blocked
relational clause `C` from `C :: Φ` preserves first-order satisfiability. -/
theorem fo_blocked_clause_elim_satisfiable_iff {L : Language.{u, v}} {V : Type*}
    {C : FOClause L V} {l : FOLiteral L V} {Φ : FOCNF L V}
    (hBlk : FOIsBlockedOn C l Φ) :
    FOCNF.IsSatisfiable (C :: Φ) ↔ FOCNF.IsSatisfiable Φ := by
  classical
  constructor
  · rintro ⟨M, hN, hS, hMod⟩
    exact ⟨M, hN, hS, fun D hD ↦ hMod D (List.mem_cons_of_mem C hD)⟩
  · rintro ⟨M, hN, hStruct, hModPhi⟩
    obtain ⟨hCRel, hPhiRel, hlC, k, b₀, R, args, rfl, hBlkCond⟩ := hBlk
    let σ₀ : GroundAtom L → Bool := fun a ↦
      decide (Structure.RelMap (M := M) a.rel
        (fun i ↦ (a.args i).realize (fun _ ↦ Classical.arbitrary M)))
    have hSigma0 : ∀ D ∈ Φ, ∀ ρ : V → L.Term PUnit.{1},
        (D.toGroundClause ρ).eval σ₀ = true := by
      intro D hD ρ
      have hDMod := hModPhi D hD (fun v ↦ (ρ v).realize (fun _ ↦ Classical.arbitrary M))
      obtain ⟨m, hmD, hmReal⟩ := hDMod
      have hmRel := hPhiRel D hD m hmD
      cases m with
      | eq _ _ _ => simp [FOLiteral.IsRelational] at hmRel
      | rel bm Rm argsm =>
        rw [Clause.eval_eq_true_iff]
        refine ⟨(⟨_, Rm, fun i ↦ (argsm i).subst ρ⟩, bm), ?_, ?_⟩
        · simp only [FOClause.toGroundClause, List.mem_filterMap]
          exact ⟨.rel bm Rm argsm, hmD, rfl⟩
        · simp only [FOLiteral.Realize] at hmReal
          cases bm <;>
            simp only [σ₀, decide_eq_true_iff, decide_eq_false_iff_not, Term.realize_subst]
          · exact hmReal
          · exact hmReal
    let AtomTheory : (AtomLang L).Theory :=
      {s | ∃ D ∈ (C :: Φ), ∃ ρ : V → L.Term PUnit.{1},
        s = groundClauseToAtomSentence (D.toGroundClause ρ)}
    have hFinSat : AtomTheory.IsFinitelySatisfiable := by
      intro F hFSub
      let listF := F.toList
      let SList : List (Clause (GroundAtom L)) :=
        listF.filterMap fun s ↦
          if h : ∃ ρ : V → L.Term PUnit.{1}, s = groundClauseToAtomSentence (C.toGroundClause ρ)
          then some (C.toGroundClause h.choose) else none
      let PList : List (Clause (GroundAtom L)) :=
        listF.filterMap fun s ↦
          if h : ∃ D ∈ Φ, ∃ ρ : V → L.Term PUnit.{1},
              s = groundClauseToAtomSentence (D.toGroundClause ρ)
          then some (h.choose.toGroundClause h.choose_spec.2.choose) else none
      have hPListSat : CNF.Satisfiable PList := by
        refine ⟨σ₀, (CNF.eval_eq_true_iff σ₀ PList).mpr ?_⟩
        intro c hc
        simp only [PList, List.mem_filterMap] at hc
        rcases hc with ⟨s, _, hs⟩
        split_ifs at hs with hEx
        · obtain ⟨rfl⟩ := Option.some.inj hs
          exact hSigma0 hEx.choose hEx.choose_spec.1 hEx.choose_spec.2.choose
      have hSElim : ∀ (S : List (Clause (GroundAtom L))),
          (∀ c ∈ S, ∃ ρ : V → L.Term PUnit.{1}, c = C.toGroundClause ρ) →
          CNF.Satisfiable PList → CNF.Satisfiable (S ++ PList) := by
        intro S
        induction S with
        | nil => exact fun _ hP ↦ hP
        | cons c₁ S' ih =>
          intro hS hP
          have hRest := ih (fun c hc ↦ hS c (List.mem_cons_of_mem c₁ hc)) hP
          obtain ⟨ρ₁, rfl⟩ := hS c₁ (List.mem_cons_self)
          by_cases hTaut : IsTautology (C.toGroundClause ρ₁)
          · obtain ⟨σ, hσ⟩ := hRest
            exact ⟨σ, by simp [CNF.eval_cons, eval_eq_true_of_isTautology hTaut σ, hσ]⟩
          · let atom : GroundAtom L := ⟨k, R, fun i ↦ (args i).subst ρ₁⟩
            have hBlkProp : IsBlockedOn (C.toGroundClause ρ₁) (atom, b₀) (S' ++ PList) := by
              refine ⟨?_, ?_⟩
              · simp only [FOClause.toGroundClause, List.mem_filterMap]
                exact ⟨.rel b₀ R args, hlC, rfl⟩
              · intro d hdMem hdComp
                have hdSrc : ∃ D ∈ (C :: Φ), ∃ σ : V → L.Term PUnit.{1},
                    d = D.toGroundClause σ := by
                  rcases List.mem_append.mp hdMem with hdS | hdP
                  · obtain ⟨σ, hσ⟩ := hS d (List.mem_cons_of_mem _ hdS)
                    exact ⟨C, List.mem_cons_self, σ, hσ⟩
                  · simp only [PList, List.mem_filterMap] at hdP
                    rcases hdP with ⟨s, _, hs⟩
                    split_ifs at hs with hEx
                    obtain ⟨rfl⟩ := Option.some.inj hs
                    exact ⟨hEx.choose, List.mem_cons_of_mem C hEx.choose_spec.1,
                      hEx.choose_spec.2.choose, rfl⟩
                obtain ⟨D, hDMem, σ, rfl⟩ := hdSrc
                simp only [FOClause.toGroundClause, List.mem_filterMap] at hdComp
                rcases hdComp with ⟨l', hl'D, hl'Eq⟩
                cases l' with
                | eq _ _ _ => simp [FOLiteral.toGroundLiteral] at hl'Eq
                | rel b' R' args' =>
                  simp only [FOLiteral.toGroundLiteral, Option.some.injEq,
                    Prod.mk.injEq] at hl'Eq
                  rcases hl'Eq with ⟨hAtomEq, hbEq⟩
                  subst hbEq
                  obtain ⟨args'', hl''D, hArgsEq⟩ := mem_rel_of_groundAtom_eq hl'D hAtomEq
                  obtain ⟨a, haT, haF⟩ :=
                    hBlkCond D hDMem args'' hl''D ρ₁ σ (fun i ↦ (hArgsEq i).symm)
                  refine ⟨a, ?_, ?_⟩
                  · cases b₀ <;>
                      simp only [Bool.false_eq_true, ↓reduceIte, Clause.mem_resolvent]
                    · exact haT.symm
                    · exact haT
                  · cases b₀ <;>
                      simp only [Bool.false_eq_true, ↓reduceIte, Clause.mem_resolvent]
                    · exact haF.symm
                    · exact haF
            exact (blocked_clause_elim_satisfiable_iff hBlkProp).mpr hRest
      have hSP : CNF.Satisfiable (SList ++ PList) := by
        refine hSElim SList ?_ hPListSat
        intro c hc
        simp only [SList, List.mem_filterMap] at hc
        rcases hc with ⟨s, _, hs⟩
        split_ifs at hs with hEx
        obtain ⟨rfl⟩ := Option.some.inj hs
        exact ⟨hEx.choose, rfl⟩
      obtain ⟨σ, hσ⟩ := hSP
      let structF : (AtomLang L).Structure (ULift.{max u v} PUnit.{1}) :=
        ⟨fun f ↦ PEmpty.elim f, fun a _ ↦ σ a = true⟩
      let _ := structF
      have hEqEval :
          (fun a ↦ by
            classical
            exact decide (Structure.RelMap (L := AtomLang L)
              (M := ULift.{max u v} PUnit.{1}) (n := 0) a Fin.elim0)) = σ := by
        funext a
        cases hσa : σ a
        · exact decide_eq_false (by change ¬ (σ a = true); simp [hσa])
        · exact decide_eq_true (by change σ a = true; simp [hσa])
      have hModF : (ULift.{max u v} PUnit.{1}) ⊨ (F : (AtomLang L).Theory) := by
        rw [Theory.model_iff]
        intro s hsF
        have hsMem : s ∈ listF := Finset.mem_toList.mpr hsF
        rcases hFSub hsF with ⟨D, hDMem, ρ, rfl⟩
        rcases List.mem_cons.mp hDMem with hDC | hDPhi
        · rw [hDC] at hsMem ⊢
          have hEx : ∃ ρ' : V → L.Term PUnit.{1},
              groundClauseToAtomSentence (C.toGroundClause ρ) =
                groundClauseToAtomSentence (C.toGroundClause ρ') := ⟨ρ, rfl⟩
          have hcMem : C.toGroundClause hEx.choose ∈ SList := by
            simp only [SList, List.mem_filterMap]
            refine ⟨_, hsMem, ?_⟩
            simp only [hEx, ↓reduceDIte]
          have hEval := (CNF.eval_eq_true_iff σ (SList ++ PList)).mp hσ _
            (List.mem_append_left PList hcMem)
          rw [hEx.choose_spec, realize_groundClauseToAtomSentence]
          simpa [hEqEval] using hEval
        · have hEx : ∃ D' ∈ Φ, ∃ ρ' : V → L.Term PUnit.{1},
              groundClauseToAtomSentence (D.toGroundClause ρ) =
                groundClauseToAtomSentence (D'.toGroundClause ρ') := ⟨D, hDPhi, ρ, rfl⟩
          have hcMem : hEx.choose.toGroundClause hEx.choose_spec.2.choose ∈ PList := by
            simp only [PList, List.mem_filterMap]
            refine ⟨_, hsMem, ?_⟩
            simp only [hEx, ↓reduceDIte]
          have hEval := (CNF.eval_eq_true_iff σ (SList ++ PList)).mp hσ _
            (List.mem_append_right SList hcMem)
          rw [hEx.choose_spec.2.choose_spec, realize_groundClauseToAtomSentence]
          simpa [hEqEval] using hEval
      exact Theory.Model.isSatisfiable (ULift.{max u v} PUnit.{1})
    obtain ⟨MAtom⟩ := Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr hFinSat
    let relAll : GroundAtom L → Bool := fun a ↦
      decide (Structure.RelMap (L := AtomLang L) (M := MAtom) (n := 0) a Fin.elim0)
    let _ : L.Structure (ULift.{v} (L.Term PUnit.{1})) := herbrandTermStruct relAll
    refine ⟨ULift.{v} (L.Term PUnit.{1}), ⟨ULift.up (Term.var PUnit.unit)⟩, inferInstance, ?_⟩
    intro D hD ρ
    have hDAtom : groundClauseToAtomSentence (D.toGroundClause (fun v ↦ (ρ v).down)) ∈
        AtomTheory := ⟨D, hD, fun v ↦ (ρ v).down, rfl⟩
    have hSatAtom := Theory.realize_sentence_of_mem AtomTheory hDAtom (M := MAtom)
    rw [realize_groundClauseToAtomSentence] at hSatAtom
    have hDRel : D.IsRelational := by
      rcases List.mem_cons.mp hD with rfl | hPhi
      · exact hCRel
      · exact hPhiRel D hPhi
    have hR := (herbrand_realize_clause_iff relAll D hDRel (fun v ↦ (ρ v).down)).mpr hSatAtom
    have hEqρ : (fun v ↦ ULift.up (ρ v).down) = ρ := rfl
    rwa [hEqρ] at hR

/-- Concrete non-degenerate joint witness for lifted first-order Blocked Clause Elimination
(`main.tex:560`): over a first-order language with unary function `f` and unary predicates `P, Q`,
`C = [P(f(x)), Q(x)]` is non-tautological and syntactically blocked on `P(f(x))` against
`Φ = [[¬ P(f(x)), ¬ Q(x)]]`, and both `C :: Φ` and `Φ` are satisfiable. -/
theorem fo_blocked_clause_elim_nonvacuity :
    let L : Language.{0, 0} :=
      { Functions := fun k ↦ match k with | 1 => Fin 1 | _ => Empty
        Relations := fun k ↦ match k with | 1 => Fin 2 | _ => Empty }
    let fSym : L.Functions 1 := (0 : Fin 1)
    let pSym : L.Relations 1 := (0 : Fin 2)
    let qSym : L.Relations 1 := (1 : Fin 2)
    let fx : L.Term ℕ := Term.func fSym (fun _ ↦ Term.var 0)
    let xVar : L.Term ℕ := Term.var 0
    let litP : FOLiteral L ℕ := .rel true pSym (fun _ ↦ fx)
    let C : FOClause L ℕ := [litP, .rel true qSym (fun _ ↦ xVar)]
    let Φ : FOCNF L ℕ :=
      [ [.rel false pSym (fun _ ↦ fx), .rel false qSym (fun _ ↦ xVar)] ]
    ¬ C.IsTautology ∧
    FOIsBlockedOn C litP Φ ∧
    FOCNF.IsSatisfiable (C :: Φ) ∧
    FOCNF.IsSatisfiable Φ := by
  dsimp
  let L : Language.{0, 0} :=
    { Functions := fun k ↦ match k with | 1 => Fin 1 | _ => Empty
      Relations := fun k ↦ match k with | 1 => Fin 2 | _ => Empty }
  let fSym : L.Functions 1 := (0 : Fin 1)
  let pSym : L.Relations 1 := (0 : Fin 2)
  let qSym : L.Relations 1 := (1 : Fin 2)
  let fx : L.Term ℕ := Term.func fSym (fun _ ↦ Term.var 0)
  let xVar : L.Term ℕ := Term.var 0
  let litP : FOLiteral L ℕ := .rel true pSym (fun _ ↦ fx)
  let C : FOClause L ℕ := [litP, .rel true qSym (fun _ ↦ xVar)]
  let Φ : FOCNF L ℕ :=
    [ [.rel false pSym (fun _ ↦ fx), .rel false qSym (fun _ ↦ xVar)] ]
  have hNotTaut : ¬ C.IsTautology := by
    rintro ⟨l, hl, hlNeg⟩
    simp only [C, litP, List.mem_cons, List.not_mem_nil, or_false] at hl hlNeg
    rcases hl with rfl | rfl <;> rcases hlNeg with h | h <;>
      simp [FOLiteral.negate] at h
  have hBlk : FOIsBlockedOn C litP Φ := by
    refine ⟨?_, ?_, by simp [C], 1, true, pSym, (fun _ ↦ fx), rfl, ?_⟩
    · intro l hl
      simp only [C, litP, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> rfl
    · intro D hD l hl
      simp only [Φ, List.mem_singleton] at hD
      subst hD
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> rfl
    · intro D hD args' hlD ρ σ hUnif
      simp only [Φ, List.mem_cons, List.not_mem_nil, or_false] at hD
      rcases hD with rfl | rfl
      · simp only [C, litP, List.mem_cons, List.not_mem_nil, or_false] at hlD
        rcases hlD with h | h <;> cases h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlD
        rcases hlD with h1 | h2
        · have hArgsEq : args' = fun _ ↦ fx := by
            have := FOLiteral.rel.inj h1
            exact eq_of_heq (by simpa using this.2.2)
          subst hArgsEq
          have hSubFx : (fx.subst ρ) = (fx.subst σ) := hUnif 0
          dsimp only [fx, Term.subst] at hSubFx
          have hVarEq : ρ 0 = σ 0 :=
            congrFun (eq_of_heq (Term.func.inj hSubFx).2.2) 0
          refine ⟨⟨1, qSym, fun _ ↦ σ 0⟩, ?_, ?_⟩
          · left
            refine ⟨?_, ?_⟩
            · simp only [C, litP, xVar, FOClause.toGroundClause, List.filterMap_cons,
                List.filterMap_nil, FOLiteral.toGroundLiteral, Term.subst, List.mem_cons,
                List.not_mem_nil, or_false]
              right
              simp [hVarEq]
            · intro hEq
              have hAtom := (Prod.mk.inj hEq).1
              have h01 : (1 : Fin 2) = (0 : Fin 2) :=
                eq_of_heq (GroundAtom.mk.inj hAtom).2.1
              exact absurd h01 (by decide)
          · right
            refine ⟨?_, ?_⟩
            · simp only [xVar, FOClause.toGroundClause, List.filterMap_cons,
                List.filterMap_nil, FOLiteral.toGroundLiteral, Term.subst, List.mem_cons,
                List.not_mem_nil, or_false]
              right
              trivial
            · intro hEq
              have hAtom := (Prod.mk.inj hEq).1
              have h01 : (1 : Fin 2) = (0 : Fin 2) :=
                eq_of_heq (GroundAtom.mk.inj hAtom).2.1
              exact absurd h01 (by decide)
        · have hGr := congrArg (FOLiteral.toGroundLiteral ρ) h2
          simp only [FOLiteral.toGroundLiteral, Option.some.injEq, Prod.mk.injEq] at hGr
          have h01 : (0 : Fin 2) = (1 : Fin 2) :=
            eq_of_heq (GroundAtom.mk.inj hGr.1).2.1
          exact absurd h01 (by decide)
  have hSatPhi : FOCNF.IsSatisfiable Φ := by
    let SFin2 : L.Structure (Fin 2) := ⟨fun _ _ ↦ 0, fun _ _ ↦ False⟩
    let _ := SFin2
    refine ⟨Fin 2, ⟨0⟩, inferInstance, fun D hD ρ ↦ ?_⟩
    simp only [Φ, List.mem_singleton] at hD
    subst hD
    refine ⟨.rel false pSym (fun _ ↦ fx), by simp, ?_⟩
    simp only [FOLiteral.Realize]
    exact not_false
  exact ⟨hNotTaut, hBlk, (fo_blocked_clause_elim_satisfiable_iff hBlk).mpr hSatPhi, hSatPhi⟩

end FirstOrderClauses

end Papers.arxiv_2506_03030

end
