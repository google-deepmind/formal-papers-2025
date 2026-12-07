module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohimenul Kabir, Kuldeep S Meel, "A Simple
   and Effective ASP-Based Tool for Enumerating Minimal Hitting Sets", arXiv:2507.09194,
   https://arxiv.org/abs/2507.09194v3, DOI: https://doi.org/10.4204/EPTCS.439.17. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_09194.Extensions

import Mathlib.Tactic.NormNum

/-!
# Concrete Running Example and Sharpness Witnesses for HS2ASP

This module formalizes the running example `S = {{1, 2}, {3}, {2, 3, 4}}` from Kabir and Meel
(arXiv:2507.09194), computing its universe, instance size, average disjunction size, exact
minimal hitting sets, `HS2ASP` rules, answer sets, head-cycle freeness, disjunctiveness,
cardinality, specified-size answer sets, required-item integrity constraints, normal-program
shifting and quadratic literal-count blowup, brave/cautious consequences, and optimal weighted
answer sets, together with an injectivity sharpness counterwitness and empty-set / empty-family
witnesses.

## Main declarations

* `exampleFamily`, `exampleUniverse`, `example_instanceSize`, `example_avgDisjunctionSize`:
  the running family `S = {{1, 2}, {3}, {2, 3, 4}}`, its universe `{1, 2, 3, 4}`, size `3`, and
  average disjunction size `2`.
* `isHittingSet_exampleFamily_iff`, `minimalHittingSets_exampleFamily`: exact computation
  `MHS(S) = {{1, 3}, {2, 3}}`.
* `hs2asp_exampleFamily_rules`, `answerSets_hs2asp_exampleFamily`,
  `answerSets_hs2asp_map_exampleFamily`, `isHeadCycleFree_hs2asp_exampleFamily`,
  `isDisjunctive_hs2asp_exampleFamily`, `isDisjunctive_hs2asp_id_exampleFamily`,
  `not_isNormal_hs2asp_id_exampleFamily`, `ncard_answerSets_exampleFamily`: rules, answer sets,
  head-cycle freeness, non-normal disjunctiveness, and count for `HS2ASP(S)`.
* `answerSets_ncard_two_exampleFamily`, `answerSets_ncard_one_exampleFamily`: specified-size
  answer-set witnesses on `exampleFamily` for cardinalities `2` and `1`.
* `answerSets_hs2aspWithRequired_one_exampleFamily`: ASP integrity-constraint required-item
  witness on `exampleFamily`.
* `isNormal_shiftHs2asp_exampleFamily`, `answerSets_shiftHs2asp_exampleFamily`,
  `sum_ruleSize_shiftFactRules_three`: normal-program shifting translation and quadratic
  literal-count blowup (`9 = 3 ^ 2` vs. `3`) witnesses on `exampleFamily`.
* `brave_one_exampleFamily`, `not_brave_four_exampleFamily`, `cautious_three_exampleFamily`,
  `not_cautious_one_exampleFamily`, `isOptimalAnswerSet_exampleFamily`: concrete witnesses for
  brave, cautious, and optimal weighted hitting-set reasoning on `exampleFamily`.
* `not_mhstoasp_of_not_injOn`: sharpness counterwitness showing universe injectivity cannot be
  omitted from `mhstoasp_part_one`.
* `emptyMemberFamily`, `minimalHittingSets_emptyMemberFamily`,
  `emptyFactRule_mem_hs2asp_emptyMemberFamily`, `answerSets_hs2asp_emptyMemberFamily`,
  `minimalHittingSets_emptyFamily`, `answerSets_hs2asp_emptyFamily`: witnesses for an
  unsatisfiable integrity-constraint rule `⊥ ← ⊤` and the empty family.

## Source correspondence

* Section 3 (`section/methods.tex`, running `example` environment, `lemma:mhstoaspproof`, and
  normal-program shifting): `exampleFamily`, `minimalHittingSets_exampleFamily`,
  `hs2asp_exampleFamily_rules`, `answerSets_hs2asp_exampleFamily`,
  `answerSets_hs2asp_map_exampleFamily`, `isHeadCycleFree_hs2asp_exampleFamily`,
  `isDisjunctive_hs2asp_exampleFamily`, `isNormal_shiftHs2asp_exampleFamily`,
  `answerSets_shiftHs2asp_exampleFamily`, `sum_ruleSize_shiftFactRules_three`,
  `not_mhstoasp_of_not_injOn`.
* Section 4 (`section/experiment.tex`): `example_instanceSize`, `example_avgDisjunctionSize`.
* Section 5 (`section/conclusion.tex`): `ncard_answerSets_exampleFamily`,
  `answerSets_ncard_two_exampleFamily`, `answerSets_ncard_one_exampleFamily`,
  `answerSets_hs2aspWithRequired_one_exampleFamily`, `brave_one_exampleFamily`,
  `cautious_three_exampleFamily`, `isOptimalAnswerSet_exampleFamily`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_09194

section RunningExample

/-- The running example family `S = {{1, 2}, {3}, {2, 3, 4}}` on `ℕ`. -/
def exampleFamily : Finset (Finset ℕ) :=
  {{1, 2}, {3}, {2, 3, 4}}

/-- Definitional unfolding of `exampleFamily`. -/
theorem exampleFamily_def : exampleFamily = {{1, 2}, {3}, {2, 3, 4}} := by
  rfl

/-- Membership characterization for `exampleFamily`. -/
@[simp, grind =]
theorem mem_exampleFamily_iff {s : Finset ℕ} :
    s ∈ exampleFamily ↔ s = {1, 2} ∨ s = {3} ∨ s = {2, 3, 4} := by
  rw [exampleFamily_def]
  simp only [Finset.mem_insert, Finset.mem_singleton]

/-- The universe of `exampleFamily` is `{1, 2, 3, 4}`. -/
theorem exampleUniverse :
    setUniverse (coeFamily (exampleFamily : Set (Finset ℕ))) = ({1, 2, 3, 4} : Set ℕ) := by
  ext x
  rw [mem_setUniverse_coeFamily_iff]
  simp only [Finset.mem_coe, mem_exampleFamily_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨s, rfl | rfl | rfl, hx⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp
    · simp only [Finset.mem_singleton] at hx
      subst hx
      simp
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨{1, 2}, Or.inl rfl, by simp⟩
    · exact ⟨{1, 2}, Or.inl rfl, by simp⟩
    · exact ⟨{3}, Or.inr (Or.inl rfl), by simp⟩
    · exact ⟨{2, 3, 4}, Or.inr (Or.inr rfl), by simp⟩

/-- The `finsetUniverse` of `exampleFamily` is `{1, 2, 3, 4}`. -/
theorem finsetUniverse_exampleFamily :
    finsetUniverse exampleFamily = ({1, 2, 3, 4} : Set ℕ) := by
  rw [finsetUniverse_def, finsetSetFamily_def]
  exact exampleUniverse

/-- The instance size `|S|` of `exampleFamily` is `3`. -/
theorem example_instanceSize : instanceSize exampleFamily = 3 := by
  rw [instanceSize_eq_card, exampleFamily_def]
  decide

/-- The average disjunction size `dis` of `exampleFamily` is `(2 + 1 + 3) / 3 = 2`. -/
theorem example_avgDisjunctionSize : avgDisjunctionSize exampleFamily = 2 := by
  rw [avgDisjunctionSize_def, exampleFamily_def]
  have h12 : ({1, 2} : Finset ℕ) ∉ ({({3} : Finset ℕ), {2, 3, 4}} : Finset (Finset ℕ)) := by
    decide
  have h3 : ({3} : Finset ℕ) ∉ ({({2, 3, 4} : Finset ℕ)} : Finset (Finset ℕ)) := by
    decide
  have hcard : ({{1, 2}, {3}, {2, 3, 4}} : Finset (Finset ℕ)).card = 3 := by
    decide
  rw [Finset.sum_insert h12, Finset.sum_insert h3, Finset.sum_singleton, hcard]
  have hc1 : ({1, 2} : Finset ℕ).card = 2 := by decide
  have hc2 : ({3} : Finset ℕ).card = 1 := by decide
  have hc3 : ({2, 3, 4} : Finset ℕ).card = 3 := by decide
  rw [hc1, hc2, hc3]
  norm_num

/-- Hitting-set characterization for `exampleFamily`: `h` hits `exampleFamily` if and only if
`1 ∈ h ∨ 2 ∈ h` and `3 ∈ h`. -/
theorem isHittingSet_exampleFamily_iff {h : Set ℕ} :
    IsHittingSet (coeFamily (exampleFamily : Set (Finset ℕ))) h ↔
      (1 ∈ h ∨ 2 ∈ h) ∧ 3 ∈ h := by
  rw [isHittingSet_coeFamily_iff]
  simp only [Finset.mem_coe, mem_exampleFamily_iff]
  constructor
  · intro hh
    obtain ⟨x, hx12, hxh⟩ := hh {1, 2} (Or.inl rfl)
    obtain ⟨y, hy3, hyh⟩ := hh {3} (Or.inr (Or.inl rfl))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx12 hy3
    subst hy3
    refine ⟨?_, hyh⟩
    rcases hx12 with rfl | rfl
    · exact Or.inl hxh
    · exact Or.inr hxh
  · rintro ⟨h12, h3⟩ s (rfl | rfl | rfl)
    · rcases h12 with h1 | h2
      · exact ⟨1, by simp, h1⟩
      · exact ⟨2, by simp, h2⟩
    · exact ⟨3, by simp, h3⟩
    · exact ⟨3, by simp, h3⟩

private theorem isMinimalHittingSet_pair_one_three :
    IsMinimalHittingSet (coeFamily (exampleFamily : Set (Finset ℕ))) {1, 3} := by
  rw [isMinimalHittingSet_iff_forall_subset, isHittingSet_exampleFamily_iff]
  refine ⟨⟨Or.inl (by simp), by simp⟩, fun h' hsub hh' ↦ ?_⟩
  rw [isHittingSet_exampleFamily_iff] at hh'
  obtain ⟨h12, h3⟩ := hh'
  have h2not : (2 : ℕ) ∉ h' := fun h2 ↦ by
    have hmem : (2 : ℕ) ∈ ({1, 3} : Set ℕ) := hsub h2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    omega
  have h1 : (1 : ℕ) ∈ h' := h12.resolve_right h2not
  refine Set.Subset.antisymm hsub fun x hx ↦ ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl <;> assumption

private theorem isMinimalHittingSet_pair_two_three :
    IsMinimalHittingSet (coeFamily (exampleFamily : Set (Finset ℕ))) {2, 3} := by
  rw [isMinimalHittingSet_iff_forall_subset, isHittingSet_exampleFamily_iff]
  refine ⟨⟨Or.inr (by simp), by simp⟩, fun h' hsub hh' ↦ ?_⟩
  rw [isHittingSet_exampleFamily_iff] at hh'
  obtain ⟨h12, h3⟩ := hh'
  have h1not : (1 : ℕ) ∉ h' := fun h1 ↦ by
    have hmem : (1 : ℕ) ∈ ({2, 3} : Set ℕ) := hsub h1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    omega
  have h2 : (2 : ℕ) ∈ h' := h12.resolve_left h1not
  refine Set.Subset.antisymm hsub fun x hx ↦ ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl <;> assumption

/-- Exact computation of minimal hitting sets for `exampleFamily`:
`minimalHittingSets (coeFamily exampleFamily) = {{1, 3}, {2, 3}}`. -/
theorem minimalHittingSets_exampleFamily :
    minimalHittingSets (coeFamily (exampleFamily : Set (Finset ℕ))) = {{1, 3}, {2, 3}} := by
  ext h
  rw [mem_minimalHittingSets_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hh
    obtain ⟨h12, h3⟩ := isHittingSet_exampleFamily_iff.mp hh.isHittingSet
    rcases h12 with h1 | h2
    · have hsub : ({1, 3} : Set ℕ) ⊆ h := fun x hx ↦ by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl <;> assumption
      exact Or.inl (isMinimalHittingSet_pair_one_three.eq_of_subset hh hsub).symm
    · have hsub : ({2, 3} : Set ℕ) ⊆ h := fun x hx ↦ by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl <;> assumption
      exact Or.inr (isMinimalHittingSet_pair_two_three.eq_of_subset hh hsub).symm
  · rintro (rfl | rfl)
    · exact isMinimalHittingSet_pair_one_three
    · exact isMinimalHittingSet_pair_two_three

/-- Explicit rule-set characterization of `hs2asp id exampleFamily`: its rules are precisely
`1 ∨ 2 ← ⊤`, `3 ← ⊤`, and `2 ∨ 3 ∨ 4 ← ⊤`. -/
theorem hs2asp_exampleFamily_rules :
    (hs2asp id (exampleFamily : Set (Finset ℕ))).rules =
      {factRule {1, 2}, factRule {3}, factRule {2, 3, 4}} := by
  ext r
  rw [mem_rules_hs2asp_iff]
  simp only [Finset.mem_coe, mem_exampleFamily_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨s, rfl | rfl | rfl, rfl⟩
    · exact Or.inl (hs2aspRule_id _)
    · exact Or.inr (Or.inl (hs2aspRule_id _))
    · exact Or.inr (Or.inr (hs2aspRule_id _))
  · rintro (rfl | rfl | rfl)
    · exact ⟨{1, 2}, Or.inl rfl, hs2aspRule_id _⟩
    · exact ⟨{3}, Or.inr (Or.inl rfl), hs2aspRule_id _⟩
    · exact ⟨{2, 3, 4}, Or.inr (Or.inr rfl), hs2aspRule_id _⟩

/-- Exact answer-set computation for `hs2asp id exampleFamily`: its answer sets are `{1, 3}`
and `{2, 3}`. -/
theorem answerSets_hs2asp_exampleFamily :
    (hs2asp id (exampleFamily : Set (Finset ℕ))).answerSets = {{1, 3}, {2, 3}} := by
  rw [answerSets_hs2asp_id, minimalHittingSets_exampleFamily]

/-- Parametric answer-set computation for `hs2asp g exampleFamily`: for any `g : ℕ → β`
injective on `{1, 2, 3, 4}`, the answer sets are `{g 1, g 3}` and `{g 2, g 3}`. -/
theorem answerSets_hs2asp_map_exampleFamily {β : Type*} {g : ℕ → β}
    (hg : Set.InjOn g ({1, 2, 3, 4} : Set ℕ)) :
    (hs2asp g (exampleFamily : Set (Finset ℕ))).answerSets = {{g 1, g 3}, {g 2, g 3}} := by
  have hInj : Set.InjOn g (setUniverse (coeFamily (exampleFamily : Set (Finset ℕ)))) := by
    rwa [exampleUniverse]
  rw [answerSets_hs2asp_eq_image hInj, minimalHittingSets_exampleFamily]
  ext M
  simp

/-- `hs2asp g exampleFamily` is head-cycle-free for any atom map `g : ℕ → β`. -/
theorem isHeadCycleFree_hs2asp_exampleFamily {β : Type*} (g : ℕ → β) :
    (hs2asp g (exampleFamily : Set (Finset ℕ))).IsHeadCycleFree :=
  isHeadCycleFree_hs2asp g (exampleFamily : Set (Finset ℕ))

/-- For any `g : ℕ → β` injective on `{1, 2, 3, 4}`, `hs2asp g exampleFamily` is properly
disjunctive. -/
theorem isDisjunctive_hs2asp_exampleFamily {β : Type*} {g : ℕ → β}
    (hg : Set.InjOn g ({1, 2, 3, 4} : Set ℕ)) :
    (hs2asp g (exampleFamily : Set (Finset ℕ))).IsDisjunctive := by
  have hInj : Set.InjOn g (setUniverse (coeFamily (exampleFamily : Set (Finset ℕ)))) := by
    rwa [exampleUniverse]
  rw [isDisjunctive_hs2asp_iff hInj]
  refine ⟨{1, 2}, ?_, by decide⟩
  rw [Finset.mem_coe, mem_exampleFamily_iff]
  exact Or.inl rfl

/-- `hs2asp id exampleFamily` is properly disjunctive. -/
theorem isDisjunctive_hs2asp_id_exampleFamily :
    (hs2asp id (exampleFamily : Set (Finset ℕ))).IsDisjunctive :=
  isDisjunctive_hs2asp_exampleFamily Function.injective_id.injOn

/-- `hs2asp id exampleFamily` is not a normal ASP program. -/
theorem not_isNormal_hs2asp_id_exampleFamily :
    ¬ (hs2asp id (exampleFamily : Set (Finset ℕ))).IsNormal :=
  AnswerSet.Program.isDisjunctive_iff_not_isNormal.mp isDisjunctive_hs2asp_id_exampleFamily

/-- `hs2asp g exampleFamily` has exactly `2` answer sets whenever `g` is injective on
`{1, 2, 3, 4}`. -/
theorem ncard_answerSets_exampleFamily {β : Type*} {g : ℕ → β}
    (hg : Set.InjOn g ({1, 2, 3, 4} : Set ℕ)) :
    (hs2asp g (exampleFamily : Set (Finset ℕ))).answerSets.ncard = 2 := by
  rw [answerSets_hs2asp_map_exampleFamily hg, Set.ncard_pair]
  intro heq
  have hg1 : g 1 ∈ ({g 2, g 3} : Set β) := by
    rw [← heq]
    simp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg1
  rcases hg1 with h12 | h13
  · have : (1 : ℕ) = 2 := hg (by simp) (by simp) h12
    omega
  · have : (1 : ℕ) = 3 := hg (by simp) (by simp) h13
    omega

/-- Brave reasoning witness: `g 1` belongs to some answer set of `hs2asp g exampleFamily`. -/
theorem brave_one_exampleFamily {β : Type*} {g : ℕ → β}
    (hg : Set.InjOn g ({1, 2, 3, 4} : Set ℕ)) :
    ∃ M ∈ (hs2asp g (exampleFamily : Set (Finset ℕ))).answerSets, g 1 ∈ M := by
  have hInj : Set.InjOn g (setUniverse (coeFamily (exampleFamily : Set (Finset ℕ)))) := by
    rwa [exampleUniverse]
  have h1U : (1 : ℕ) ∈ setUniverse (coeFamily (exampleFamily : Set (Finset ℕ))) := by
    rw [exampleUniverse]
    simp
  rw [← mem_sUnion_minimalHittingSets_iff hInj h1U, minimalHittingSets_exampleFamily]
  exact ⟨{1, 3}, Or.inl rfl, by simp⟩

/-- Brave reasoning counterwitness: `g 4` belongs to no answer set of `hs2asp g exampleFamily`. -/
theorem not_brave_four_exampleFamily {β : Type*} {g : ℕ → β}
    (hg : Set.InjOn g ({1, 2, 3, 4} : Set ℕ)) :
    ¬ ∃ M ∈ (hs2asp g (exampleFamily : Set (Finset ℕ))).answerSets, g 4 ∈ M := by
  have hInj : Set.InjOn g (setUniverse (coeFamily (exampleFamily : Set (Finset ℕ)))) := by
    rwa [exampleUniverse]
  have h4U : (4 : ℕ) ∈ setUniverse (coeFamily (exampleFamily : Set (Finset ℕ))) := by
    rw [exampleUniverse]
    simp
  rw [← mem_sUnion_minimalHittingSets_iff hInj h4U, minimalHittingSets_exampleFamily]
  rintro ⟨h, rfl | rfl, h4⟩ <;> simp at h4

/-- Cautious reasoning witness: `g 3` belongs to every answer set of `hs2asp g exampleFamily`. -/
theorem cautious_three_exampleFamily {β : Type*} {g : ℕ → β}
    (hg : Set.InjOn g ({1, 2, 3, 4} : Set ℕ)) :
    ∀ M ∈ (hs2asp g (exampleFamily : Set (Finset ℕ))).answerSets, g 3 ∈ M := by
  have hInj : Set.InjOn g (setUniverse (coeFamily (exampleFamily : Set (Finset ℕ)))) := by
    rwa [exampleUniverse]
  have h3U : (3 : ℕ) ∈ setUniverse (coeFamily (exampleFamily : Set (Finset ℕ))) := by
    rw [exampleUniverse]
    simp
  rw [← forall_mem_minimalHittingSets_iff hInj h3U, minimalHittingSets_exampleFamily]
  rintro h (rfl | rfl) <;> simp

/-- Cautious reasoning counterwitness: `g 1` fails to belong to every answer set of
`hs2asp g exampleFamily`. -/
theorem not_cautious_one_exampleFamily {β : Type*} {g : ℕ → β}
    (hg : Set.InjOn g ({1, 2, 3, 4} : Set ℕ)) :
    ¬ ∀ M ∈ (hs2asp g (exampleFamily : Set (Finset ℕ))).answerSets, g 1 ∈ M := by
  have hInj : Set.InjOn g (setUniverse (coeFamily (exampleFamily : Set (Finset ℕ)))) := by
    rwa [exampleUniverse]
  have h1U : (1 : ℕ) ∈ setUniverse (coeFamily (exampleFamily : Set (Finset ℕ))) := by
    rw [exampleUniverse]
    simp
  rw [← forall_mem_minimalHittingSets_iff hInj h1U, minimalHittingSets_exampleFamily]
  intro hall
  have h1 : (1 : ℕ) ∈ ({2, 3} : Set ℕ) := hall {2, 3} (Or.inr rfl)
  simp at h1

/-- Optimal weighted answer-set witness: for identity weights `w n = n` on `ℕ`, `{1, 3}` (weight
`4`) is optimal while `{2, 3}` (weight `5`) is not. -/
theorem isOptimalAnswerSet_exampleFamily :
    IsOptimalAnswerSet (hs2asp id (exampleFamily : Set (Finset ℕ))) (fun n : ℕ ↦ n) {1, 3} ∧
      ¬ IsOptimalAnswerSet (hs2asp id (exampleFamily : Set (Finset ℕ)))
        (fun n : ℕ ↦ n) {2, 3} := by
  have hw13 : setWeight (fun n : ℕ ↦ n) ({1, 3} : Set ℕ) = 4 := by
    have hfin : ({1, 3} : Set ℕ).Finite := Set.toFinite _
    rw [setWeight_of_finite _ hfin]
    have htf : hfin.toFinset = {1, 3} := by
      ext x
      simp
    rw [htf]
    decide
  have hw23 : setWeight (fun n : ℕ ↦ n) ({2, 3} : Set ℕ) = 5 := by
    have hfin : ({2, 3} : Set ℕ).Finite := Set.toFinite _
    rw [setWeight_of_finite _ hfin]
    have htf : hfin.toFinset = {2, 3} := by
      ext x
      simp
    rw [htf]
    decide
  refine ⟨?_, ?_⟩
  · rw [isOptimalAnswerSet_iff, answerSets_hs2asp_exampleFamily]
    refine ⟨Or.inl rfl, fun M' hM' ↦ ?_⟩
    rcases hM' with rfl | rfl
    · exact le_rfl
    · rw [hw13, hw23]
      decide
  · rw [isOptimalAnswerSet_iff, answerSets_hs2asp_exampleFamily]
    rintro ⟨_, hopt⟩
    have hle := hopt {1, 3} (Or.inl rfl)
    rw [hw13, hw23] at hle
    omega

/-- Specified-size answer-set witness: for `g` injective on `{1, 2, 3, 4}`, the answer sets of
`hs2asp g exampleFamily` of cardinality `2` are `{g 1, g 3}` and `{g 2, g 3}`. -/
theorem answerSets_ncard_two_exampleFamily {β : Type*} {g : ℕ → β}
    (hg : Set.InjOn g ({1, 2, 3, 4} : Set ℕ)) :
    {M ∈ (hs2asp g (exampleFamily : Set (Finset ℕ))).answerSets | M.ncard = 2} =
      {{g 1, g 3}, {g 2, g 3}} := by
  have hInj : Set.InjOn g (setUniverse (coeFamily (exampleFamily : Set (Finset ℕ)))) := by
    rwa [exampleUniverse]
  rw [answerSets_hs2asp_ncard_eq_image hInj 2, minimalHittingSets_exampleFamily]
  have hc13 : ({1, 3} : Set ℕ).ncard = 2 := Set.ncard_pair (by decide)
  have hc23 : ({2, 3} : Set ℕ).ncard = 2 := Set.ncard_pair (by decide)
  have hsep :
      {h ∈ ({({1, 3} : Set ℕ), {2, 3}} : Set (Set ℕ)) | h.ncard = 2} = {{1, 3}, {2, 3}} := by
    ext h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hmem, _⟩
      exact hmem
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, hc13⟩
      · exact ⟨Or.inr rfl, hc23⟩
  rw [hsep]
  ext M
  simp

/-- Specified-size answer-set witness: for `g` injective on `{1, 2, 3, 4}`, `hs2asp g exampleFamily`
has no answer sets of cardinality `1`. -/
theorem answerSets_ncard_one_exampleFamily {β : Type*} {g : ℕ → β}
    (hg : Set.InjOn g ({1, 2, 3, 4} : Set ℕ)) :
    {M ∈ (hs2asp g (exampleFamily : Set (Finset ℕ))).answerSets | M.ncard = 1} = ∅ := by
  have hInj : Set.InjOn g (setUniverse (coeFamily (exampleFamily : Set (Finset ℕ)))) := by
    rwa [exampleUniverse]
  rw [answerSets_hs2asp_ncard_eq_image hInj 1, minimalHittingSets_exampleFamily]
  have hc13 : ({1, 3} : Set ℕ).ncard = 2 := Set.ncard_pair (by decide)
  have hc23 : ({2, 3} : Set ℕ).ncard = 2 := Set.ncard_pair (by decide)
  have hsep : {h ∈ ({({1, 3} : Set ℕ), {2, 3}} : Set (Set ℕ)) | h.ncard = 1} = ∅ := by
    ext h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    rintro (rfl | rfl) <;> omega
  rw [hsep, Set.image_empty]

/-- Required-item integrity-constraint witness: requiring atom `1` in `hs2aspWithRequired`
selects the unique answer set `{g 1, g 3}`. -/
theorem answerSets_hs2aspWithRequired_one_exampleFamily {β : Type*} {g : ℕ → β}
    (hg : Set.InjOn g ({1, 2, 3, 4} : Set ℕ)) :
    (hs2aspWithRequired g (exampleFamily : Set (Finset ℕ)) {1}).answerSets = {{g 1, g 3}} := by
  have hInj : Set.InjOn g (setUniverse (coeFamily (exampleFamily : Set (Finset ℕ)))) := by
    rwa [exampleUniverse]
  have hK : ({1} : Set ℕ) ⊆ setUniverse (coeFamily (exampleFamily : Set (Finset ℕ))) := by
    rw [exampleUniverse]
    simp
  rw [answerSets_hs2aspWithRequired_eq_image hInj hK, minimalHittingSets_exampleFamily]
  have hsep :
      {h ∈ ({({1, 3} : Set ℕ), {2, 3}} : Set (Set ℕ)) | ({1} : Set ℕ) ⊆ h} = {{1, 3}} := by
    ext h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl, hsub⟩
      · rfl
      · have hmem : (1 : ℕ) ∈ ({2, 3} : Set ℕ) := hsub (Set.mem_singleton 1)
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
        omega
    · rintro rfl
      exact ⟨Or.inl rfl, Set.singleton_subset_iff.mpr (Or.inl rfl)⟩
  rw [hsep]
  ext M
  simp

/-- The shifted ASP program `shiftHs2asp g exampleFamily` is a normal ASP program. -/
theorem isNormal_shiftHs2asp_exampleFamily {β : Type*} (g : ℕ → β) :
    (shiftHs2asp g (exampleFamily : Set (Finset ℕ))).IsNormal :=
  isNormal_shiftHs2asp g (exampleFamily : Set (Finset ℕ))

/-- Parametric answer-set computation for `shiftHs2asp g exampleFamily`: for any `g : ℕ → β`
injective on `{1, 2, 3, 4}`, the answer sets are `{g 1, g 3}` and `{g 2, g 3}`. -/
theorem answerSets_shiftHs2asp_exampleFamily {β : Type*} {g : ℕ → β}
    (hg : Set.InjOn g ({1, 2, 3, 4} : Set ℕ)) :
    (shiftHs2asp g (exampleFamily : Set (Finset ℕ))).answerSets = {{g 1, g 3}, {g 2, g 3}} := by
  rw [answerSets_shiftHs2asp, answerSets_hs2asp_map_exampleFamily hg]

/-- Quadratic literal-count blowup witness on `{2, 3, 4} ∈ exampleFamily`: shifting produces total
rule size `9 = 3 ^ 2`, compared to `3` for the original disjunctive fact rule. -/
theorem sum_ruleSize_shiftFactRules_three :
    ∑ r ∈ shiftFactRules ({2, 3, 4} : Finset ℕ), ruleSize r = 9 ∧
      ruleSize (factRule ({2, 3, 4} : Finset ℕ)) = 3 := by
  refine ⟨?_, ?_⟩
  · rw [sum_ruleSize_shiftFactRules ⟨2, by simp⟩]
    decide
  · rw [ruleSize_factRule]
    decide

end RunningExample

section SharpnessWitnesses

/-- Injectivity sharpness counterwitness: `Set.InjOn g (setUniverse (coeFamily S))` cannot be
omitted from `mhstoasp_part_one`. For `S = {{1, 3}, {2}}` and `g n = if n = 3 then 1 else 0`,
`{2, 3}` is a minimal hitting set of `S`, yet `g '' {2, 3} = {0, 1}` is not an answer set of
`hs2asp g S` because `{0}` is a strictly smaller classical model. -/
theorem not_mhstoasp_of_not_injOn :
    ∃ (S : Set (Finset ℕ)) (g : ℕ → ℕ) (h : Set ℕ),
      h ∈ minimalHittingSets (coeFamily S) ∧ g '' h ∉ (hs2asp g S).answerSets := by
  let S : Set (Finset ℕ) := {{1, 3}, {2}}
  let g : ℕ → ℕ := fun n ↦ if n = 3 then 1 else 0
  let h : Set ℕ := {2, 3}
  refine ⟨S, g, h, ?_, ?_⟩
  · rw [mem_minimalHittingSets_iff, isMinimalHittingSet_iff_forall_subset,
      isHittingSet_coeFamily_iff]
    refine ⟨?_, fun h' hsub hh' ↦ ?_⟩
    · intro s hs
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl
      · exact ⟨3, by simp, Or.inr rfl⟩
      · exact ⟨2, by simp, Or.inl rfl⟩
    · rw [isHittingSet_coeFamily_iff] at hh'
      obtain ⟨x, hx13, hxh'⟩ := hh' {1, 3} (Or.inl rfl)
      obtain ⟨y, hy2, hyh'⟩ := hh' {2} (Or.inr rfl)
      have hy_eq : y = 2 := Finset.mem_singleton.mp hy2
      subst hy_eq
      have hx3 : x = 3 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx13
        rcases hx13 with rfl | rfl
        · have hmem : (1 : ℕ) ∈ ({2, 3} : Set ℕ) := hsub hxh'
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
          omega
        · rfl
      subst hx3
      refine Set.Subset.antisymm hsub fun z hz ↦ ?_
      simp only [h, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl <;> assumption
  · intro hAns
    rw [AnswerSet.Program.mem_answerSets_iff,
      AnswerSet.Program.isAnswerSet_iff_minimal_of_isPositive (isPositive_hs2asp g S),
      Set.minimal_iff_forall_ssubset] at hAns
    have hmod0 : (hs2asp g S).IsModel ({0} : Set ℕ) := by
      rw [isModel_hs2asp_iff, isHittingSet_coeFamily_iff]
      intro s hs
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl
      · exact ⟨1, by simp, by simp [g]⟩
      · exact ⟨2, by simp, by simp [g]⟩
    have hss : ({0} : Set ℕ) ⊂ g '' h := by
      rw [ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro x hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨2, Or.inl rfl, by simp [g]⟩
      · intro heq
        have h1 : (1 : ℕ) ∈ g '' h := ⟨3, Or.inr rfl, by simp [g]⟩
        rw [← heq, Set.mem_singleton_iff] at h1
        omega
    exact hAns.2 hss hmod0

end SharpnessWitnesses

section BoundaryWitnesses

/-- Boundary family containing the empty set: `S = {∅, {1}}`. -/
def emptyMemberFamily : Finset (Finset ℕ) :=
  {∅, {1}}

/-- Definitional unfolding of `emptyMemberFamily`. -/
theorem emptyMemberFamily_def : emptyMemberFamily = {∅, {1}} := by
  rfl

/-- Because `∅ ∈ coeFamily emptyMemberFamily`, `emptyMemberFamily` has no minimal hitting
sets. -/
theorem minimalHittingSets_emptyMemberFamily :
    minimalHittingSets (coeFamily (emptyMemberFamily : Set (Finset ℕ))) = ∅ := by
  rw [minimalHittingSets_def]
  apply Set.blocker_eq_empty_of_empty_mem
  rw [mem_coeFamily_iff]
  refine ⟨∅, ?_, Finset.coe_empty⟩
  rw [Finset.mem_coe, emptyMemberFamily_def]
  simp

/-- In `hs2asp g emptyMemberFamily`, the empty set maps to the unsatisfiable integrity constraint
`⊥ ← ⊤` (`factRule ∅`). -/
theorem emptyFactRule_mem_hs2asp_emptyMemberFamily {β : Type*} (g : ℕ → β) :
    factRule (∅ : Finset β) ∈ hs2asp g (emptyMemberFamily : Set (Finset ℕ)) := by
  rw [mem_hs2asp_iff]
  refine ⟨∅, ?_, ?_⟩
  · rw [Finset.mem_coe, emptyMemberFamily_def]
    simp
  · apply AnswerSet.Rule.ext
    · ext b
      rw [mem_head_hs2aspRule_iff, head_factRule]
      simp
    · rw [posBody_hs2aspRule, posBody_factRule]
    · rw [negBody_hs2aspRule, negBody_factRule]

/-- Because `hs2asp g emptyMemberFamily` contains `factRule ∅` (`⊥ ← ⊤`), it has no answer
sets for any `g : ℕ → β`. -/
theorem answerSets_hs2asp_emptyMemberFamily {β : Type*} (g : ℕ → β) :
    (hs2asp g (emptyMemberFamily : Set (Finset ℕ))).answerSets = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro M hM
  have hmod := (AnswerSet.Program.mem_answerSets_iff.mp hM).isModel
  have hsat := AnswerSet.Program.isModel_iff.mp hmod (factRule (∅ : Finset β))
    (AnswerSet.Program.mem_iff.mp (emptyFactRule_mem_hs2asp_emptyMemberFamily g))
  rw [satisfies_factRule_iff] at hsat
  obtain ⟨_, ha, _⟩ := hsat
  exact Finset.notMem_empty _ ha

/-- The empty family of finite sets has `{∅}` as its unique minimal hitting set. -/
theorem minimalHittingSets_emptyFamily :
    minimalHittingSets (coeFamily (∅ : Set (Finset ℕ))) = {∅} := by
  rw [minimalHittingSets_def]
  have hcoe : coeFamily (∅ : Set (Finset ℕ)) = (∅ : Set (Set ℕ)) := by
    ext s
    rw [mem_coeFamily_iff]
    simp
  rw [hcoe, Set.blocker_empty]

/-- For the empty family, `hs2asp g ∅` has `{∅}` as its unique answer set. -/
theorem answerSets_hs2asp_emptyFamily {β : Type*} (g : ℕ → β) :
    (hs2asp g (∅ : Set (Finset ℕ))).answerSets = {∅} := by
  have hInj : Set.InjOn g (setUniverse (coeFamily (∅ : Set (Finset ℕ)))) := by
    intro a ha
    rw [mem_setUniverse_coeFamily_iff] at ha
    obtain ⟨s, hs, _⟩ := ha
    exact absurd hs (Set.notMem_empty s)
  rw [answerSets_hs2asp_eq_image hInj, minimalHittingSets_emptyFamily]
  simp

end BoundaryWitnesses

end Papers.arxiv_2507_09194
