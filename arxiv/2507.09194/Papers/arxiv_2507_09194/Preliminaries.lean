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

public import PaperLib.Combinatorics.Additive.HypergraphBlocker
public import PaperLib.Logic.AnswerSet.Basic
public import PaperLib.Logic.AnswerSet.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Tactic.Positivity

/-!
# Preliminaries on Hitting Sets, Minimal Hitting Sets, and ASP Facts

This module establishes the hitting-set and ASP preliminaries used throughout the formalization
of Kabir and Meel ("A Simple and Effective ASP-Based Tool for Enumerating Minimal Hitting Sets",
arXiv:2507.09194).

## Main declarations

* `setUniverse`, `mem_setUniverse_iff`, `subset_setUniverse_of_mem`: the universe `⋃ s ∈ S, s`
  of a set family `S : Set (Set α)`.
* `IsHittingSet`, `isHittingSet_iff`, `isHittingSet_setUniverse`, `isHittingSet_inter_setUniverse`:
  hitting sets of `S` and restriction to the universe.
* `minimalHittingSets`, `IsMinimalHittingSet`, `mem_minimalHittingSets_iff`,
  `isMinimalHittingSet_iff`, `isAntichain_minimalHittingSets`,
  `IsMinimalHittingSet.subset_setUniverse`: minimal hitting sets (`MHS(S)`), matching
  `Set.blocker S`, together with universe containment for minimal hitting sets.
* `coeFamily`, `finsetSetFamily`, `finsetUniverse`, `IsMinimalHittingSet.finite_of_finite`,
  `hasMinimalHittingSets_coeFamily_of_finite`: finite-set families `S : Set (Finset α)` and
  `S : Finset (Finset α)`, finiteness of minimal hitting sets for finite families, and existence
  of minimal hitting sets inside arbitrary hitting sets.
* `instanceSize`, `avgDisjunctionSize`: instance size `|S|` and average disjunction size `dis`.
* `factRule`, `isFact_factRule`, `satisfies_factRule_iff`: positive empty-body disjunctive ASP
  rules `h ← ⊤`.

## Source correspondence

* Section 1 (`section/introduction.tex`) and paper notation definitions: `setUniverse`,
  `IsHittingSet`, `minimalHittingSets`, `IsMinimalHittingSet`.
* Section 2 (`section/preliminaries.tex`): `AnswerSet.Rule`, `AnswerSet.Program`, `factRule`,
  `satisfies_factRule_iff`.
* Section 4 (`section/experiment.tex`): `instanceSize`, `avgDisjunctionSize`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_09194

section HittingSets

variable {α : Type*}

/-- The universe `⋃ s ∈ S, s` of all elements appearing in at least one member of `S`. -/
def setUniverse (S : Set (Set α)) : Set α :=
  ⋃ s ∈ S, s

/-- Definitional unfolding of `setUniverse`. -/
theorem setUniverse_def (S : Set (Set α)) : setUniverse S = ⋃ s ∈ S, s :=
  rfl

/-- Membership characterization for `setUniverse`. -/
@[simp, grind =]
theorem mem_setUniverse_iff {S : Set (Set α)} {x : α} :
    x ∈ setUniverse S ↔ ∃ s ∈ S, x ∈ s := by
  simp [setUniverse_def]

/-- Every member of `S` is a subset of `setUniverse S`. -/
theorem subset_setUniverse_of_mem {S : Set (Set α)} {s : Set α} (hs : s ∈ S) :
    s ⊆ setUniverse S :=
  fun _ hx ↦ mem_setUniverse_iff.mpr ⟨s, hs, hx⟩

/-- A subset `h : Set α` is a hitting set of `S : Set (Set α)` if `h` meets every `s ∈ S`. -/
def IsHittingSet (S : Set (Set α)) (h : Set α) : Prop :=
  Set.IsHittingSet S h

/-- Definitional unfolding of `IsHittingSet`. -/
theorem isHittingSet_def (S : Set (Set α)) (h : Set α) :
    IsHittingSet S h = Set.IsHittingSet S h :=
  rfl

/-- Equality of `IsHittingSet S` and `Set.IsHittingSet S` as predicates. -/
theorem isHittingSet_eq_set_isHittingSet (S : Set (Set α)) :
    IsHittingSet S = Set.IsHittingSet S :=
  rfl

/-- Equivalence between `IsHittingSet` and `Set.IsHittingSet`. -/
theorem isHittingSet_iff_set {S : Set (Set α)} {h : Set α} :
    IsHittingSet S h ↔ Set.IsHittingSet S h :=
  Iff.rfl

/-- Logical characterization of `IsHittingSet`. -/
@[simp, grind =]
theorem isHittingSet_iff {S : Set (Set α)} {h : Set α} :
    IsHittingSet S h ↔ ∀ s ∈ S, (s ∩ h).Nonempty :=
  Set.isHittingSet_iff

/-- Monotonicity of hitting sets under superset inclusion. -/
theorem IsHittingSet.mono {S : Set (Set α)} {h₁ h₂ : Set α}
    (h1 : IsHittingSet S h₁) (hsub : h₁ ⊆ h₂) : IsHittingSet S h₂ :=
  (isHittingSet_iff_set.mp h1).mono hsub

/-- If `∅ ∉ S`, then `setUniverse S` is itself a hitting set of `S`. -/
theorem isHittingSet_setUniverse {S : Set (Set α)} (hne : ∅ ∉ S) :
    IsHittingSet S (setUniverse S) := by
  rw [isHittingSet_iff]
  intro s hs
  have hsne : s.Nonempty := Set.nonempty_iff_ne_empty.mpr fun heq ↦ hne (heq ▸ hs)
  obtain ⟨x, hx⟩ := hsne
  exact ⟨x, hx, subset_setUniverse_of_mem hs hx⟩

/-- Intersecting any hitting set of `S` with `setUniverse S` yields a hitting set of `S`. -/
theorem isHittingSet_inter_setUniverse {S : Set (Set α)} {h : Set α} (hh : IsHittingSet S h) :
    IsHittingSet S (h ∩ setUniverse S) := by
  rw [isHittingSet_iff] at hh ⊢
  intro s hs
  obtain ⟨x, hxs, hxh⟩ := hh s hs
  exact ⟨x, hxs, hxh, subset_setUniverse_of_mem hs hxs⟩

/-- The family of all minimal hitting sets `MHS(S)` of `S`, equal to `Set.blocker S`. -/
def minimalHittingSets (S : Set (Set α)) : Set (Set α) :=
  Set.blocker S

/-- Definitional unfolding of `minimalHittingSets`. -/
theorem minimalHittingSets_def (S : Set (Set α)) :
    minimalHittingSets S = Set.blocker S :=
  rfl

/-- Predicate expressing that `h` is an inclusion-minimal hitting set of `S`. -/
def IsMinimalHittingSet (S : Set (Set α)) (h : Set α) : Prop :=
  Minimal (Set.IsHittingSet S) h

/-- Definitional unfolding of `IsMinimalHittingSet`. -/
theorem isMinimalHittingSet_def (S : Set (Set α)) (h : Set α) :
    IsMinimalHittingSet S h = Minimal (Set.IsHittingSet S) h :=
  rfl

/-- Equivalence between `IsMinimalHittingSet` and membership in `Set.blocker`. -/
theorem isMinimalHittingSet_iff_set_blocker {S : Set (Set α)} {h : Set α} :
    IsMinimalHittingSet S h ↔ h ∈ Set.blocker S := by
  rw [isMinimalHittingSet_def, Set.mem_blocker_iff]

/-- Membership characterization for `minimalHittingSets`. -/
@[simp, grind =]
theorem mem_minimalHittingSets_iff {S : Set (Set α)} {h : Set α} :
    h ∈ minimalHittingSets S ↔ IsMinimalHittingSet S h := by
  rw [minimalHittingSets_def, Set.mem_blocker_iff, isMinimalHittingSet_def]

/-- Logical characterization of minimal hitting sets: `h` is a hitting set of `S` and no proper
subset of `h` is a hitting set of `S`. -/
theorem isMinimalHittingSet_iff {S : Set (Set α)} {h : Set α} :
    IsMinimalHittingSet S h ↔ IsHittingSet S h ∧ ∀ h' : Set α, h' ⊂ h → ¬ IsHittingSet S h' := by
  rw [isMinimalHittingSet_def, Set.minimal_iff_forall_ssubset]
  simp only [isHittingSet_iff_set]

/-- Alternative subset characterization of minimal hitting sets. -/
theorem isMinimalHittingSet_iff_forall_subset {S : Set (Set α)} {h : Set α} :
    IsMinimalHittingSet S h ↔
      IsHittingSet S h ∧ ∀ h' : Set α, h' ⊆ h → IsHittingSet S h' → h' = h := by
  rw [isMinimalHittingSet_iff]
  constructor
  · rintro ⟨hh, hmin⟩
    refine ⟨hh, fun h' hsub hh' ↦ ?_⟩
    by_contra hne
    exact hmin h' (ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩) hh'
  · rintro ⟨hh, hmin⟩
    refine ⟨hh, fun h' hss hh' ↦ hss.ne (hmin h' hss.subset hh')⟩

/-- Every minimal hitting set of `S` is a hitting set of `S`. -/
theorem IsMinimalHittingSet.isHittingSet {S : Set (Set α)} {h : Set α}
    (hh : IsMinimalHittingSet S h) : IsHittingSet S h :=
  (isMinimalHittingSet_iff.mp hh).1

/-- No proper subset of a minimal hitting set of `S` is a hitting set of `S`. -/
theorem IsMinimalHittingSet.not_isHittingSet_of_ssubset {S : Set (Set α)} {h h' : Set α}
    (hh : IsMinimalHittingSet S h) (hsub : h' ⊂ h) : ¬ IsHittingSet S h' :=
  (isMinimalHittingSet_iff.mp hh).2 h' hsub

/-- Nested minimal hitting sets are equal. -/
theorem IsMinimalHittingSet.eq_of_subset {S : Set (Set α)} {h₁ h₂ : Set α}
    (h1 : IsMinimalHittingSet S h₁) (h2 : IsMinimalHittingSet S h₂) (hsub : h₁ ⊆ h₂) :
    h₁ = h₂ := by
  by_contra hne
  exact h2.not_isHittingSet_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩) h1.isHittingSet

/-- The family `minimalHittingSets S` is an antichain under set inclusion. -/
theorem isAntichain_minimalHittingSets (S : Set (Set α)) :
    IsAntichain (· ⊆ ·) (minimalHittingSets S) := by
  rw [minimalHittingSets_def]
  exact Set.isAntichain_blocker S

/-- Every minimal hitting set of `S` is contained in `setUniverse S`. -/
theorem IsMinimalHittingSet.subset_setUniverse {S : Set (Set α)} {h : Set α}
    (hh : IsMinimalHittingSet S h) : h ⊆ setUniverse S := by
  by_contra hnot
  have hne : h ∩ setUniverse S ≠ h := fun heq ↦ hnot (heq ▸ Set.inter_subset_right)
  have hss : h ∩ setUniverse S ⊂ h := ssubset_iff_subset_ne.mpr ⟨Set.inter_subset_left, hne⟩
  exact hh.not_isHittingSet_of_ssubset hss (isHittingSet_inter_setUniverse hh.isHittingSet)

/-- Every member of `minimalHittingSets S` is contained in `setUniverse S`. -/
theorem subset_setUniverse_of_mem_minimalHittingSets {S : Set (Set α)} {h : Set α}
    (hh : h ∈ minimalHittingSets S) : h ⊆ setUniverse S :=
  (mem_minimalHittingSets_iff.mp hh).subset_setUniverse

end HittingSets

section FiniteFamilies

variable {α : Type*}

/-- Embed a collection `S : Set (Finset α)` of finite sets as a set family `Set (Set α)`. -/
def coeFamily (S : Set (Finset α)) : Set (Set α) :=
  (fun s : Finset α ↦ (s : Set α)) '' S

/-- Definitional unfolding of `coeFamily`. -/
theorem coeFamily_def (S : Set (Finset α)) :
    coeFamily S = (fun s : Finset α ↦ (s : Set α)) '' S :=
  rfl

/-- Membership characterization for `coeFamily`. -/
@[simp, grind =]
theorem mem_coeFamily_iff {S : Set (Finset α)} {t : Set α} :
    t ∈ coeFamily S ↔ ∃ s ∈ S, (s : Set α) = t :=
  Iff.rfl

/-- Coercion of any `s ∈ S` belongs to `coeFamily S`. -/
theorem coe_mem_coeFamily {S : Set (Finset α)} {s : Finset α} (hs : s ∈ S) :
    (s : Set α) ∈ coeFamily S :=
  mem_coeFamily_iff.mpr ⟨s, hs, rfl⟩

/-- Membership characterization for the universe of `coeFamily S`. -/
theorem mem_setUniverse_coeFamily_iff {S : Set (Finset α)} {x : α} :
    x ∈ setUniverse (coeFamily S) ↔ ∃ s ∈ S, x ∈ s := by
  simp only [mem_setUniverse_iff, mem_coeFamily_iff]
  constructor
  · rintro ⟨t, ⟨s, hs, rfl⟩, hx⟩
    exact ⟨s, hs, hx⟩
  · rintro ⟨s, hs, hx⟩
    exact ⟨(s : Set α), ⟨s, hs, rfl⟩, hx⟩

/-- Hitting-set characterization for a family of finite sets `S : Set (Finset α)`. -/
theorem isHittingSet_coeFamily_iff {S : Set (Finset α)} {h : Set α} :
    IsHittingSet (coeFamily S) h ↔ ∀ s ∈ S, ∃ x ∈ s, x ∈ h := by
  rw [isHittingSet_iff]
  constructor
  · intro hh s hs
    obtain ⟨x, hxs, hxh⟩ := hh (s : Set α) (coe_mem_coeFamily hs)
    exact ⟨x, hxs, hxh⟩
  · rintro hh t ⟨s, hs, rfl⟩
    obtain ⟨x, hxs, hxh⟩ := hh s hs
    exact ⟨x, hxs, hxh⟩

/-- Embed a `Finset (Finset α)` as a set family `Set (Set α)`. -/
def finsetSetFamily (S : Finset (Finset α)) : Set (Set α) :=
  coeFamily (S : Set (Finset α))

/-- Definitional unfolding of `finsetSetFamily`. -/
theorem finsetSetFamily_def (S : Finset (Finset α)) :
    finsetSetFamily S = coeFamily (S : Set (Finset α)) :=
  rfl

/-- Membership characterization for `finsetSetFamily`. -/
@[simp, grind =]
theorem mem_finsetSetFamily_iff {S : Finset (Finset α)} {t : Set α} :
    t ∈ finsetSetFamily S ↔ ∃ s ∈ S, (s : Set α) = t := by
  rw [finsetSetFamily_def, mem_coeFamily_iff]
  rfl

/-- The universe of a finite family of finite sets `S : Finset (Finset α)`. -/
def finsetUniverse (S : Finset (Finset α)) : Set α :=
  setUniverse (finsetSetFamily S)

/-- Definitional unfolding of `finsetUniverse`. -/
theorem finsetUniverse_def (S : Finset (Finset α)) :
    finsetUniverse S = setUniverse (finsetSetFamily S) :=
  rfl

/-- Membership characterization for `finsetUniverse`. -/
@[simp, grind =]
theorem mem_finsetUniverse_iff {S : Finset (Finset α)} {x : α} :
    x ∈ finsetUniverse S ↔ ∃ s ∈ S, x ∈ s := by
  rw [finsetUniverse_def, finsetSetFamily_def, mem_setUniverse_coeFamily_iff]
  rfl

/-- If `S : Set (Finset α)` is finite, then `setUniverse (coeFamily S)` is finite. -/
theorem finite_setUniverse_coeFamily_of_finite {S : Set (Finset α)} (hS : S.Finite) :
    (setUniverse (coeFamily S)).Finite := by
  have huniv : setUniverse (coeFamily S) = ⋃ s ∈ S, (s : Set α) := by
    ext x
    simp only [mem_setUniverse_coeFamily_iff, Set.mem_iUnion, Finset.mem_coe, exists_prop]
  rw [huniv]
  exact hS.biUnion fun s _ ↦ s.finite_toSet

private theorem exists_finset_hittingSet_subset {S : Set (Finset α)} (hS : S.Finite)
    {h : Set α} (hh : IsHittingSet (coeFamily S) h) :
    ∃ B : Finset α, (B : Set α) ⊆ h ∧ IsHittingSet (coeFamily S) (B : Set α) := by
  classical
  let F : Finset (Finset α) := hS.toFinset
  have hwit : ∀ s : {s : Finset α // s ∈ F}, ∃ x : α, x ∈ s.1 ∧ x ∈ h := fun s ↦
    isHittingSet_coeFamily_iff.mp hh s.1 (hS.mem_toFinset.mp s.2)
  let pick : {s : Finset α // s ∈ F} → α := fun s ↦ Classical.choose (hwit s)
  let B : Finset α := F.attach.image pick
  refine ⟨B, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    obtain ⟨s, _, rfl⟩ := hx
    exact (Classical.choose_spec (hwit s)).2
  · rw [isHittingSet_coeFamily_iff]
    intro s hs
    have hsF : s ∈ F := hS.mem_toFinset.mpr hs
    refine ⟨pick ⟨s, hsF⟩, (Classical.choose_spec (hwit ⟨s, hsF⟩)).1, ?_⟩
    rw [Finset.mem_coe]
    exact Finset.mem_image_of_mem pick (Finset.mem_attach F ⟨s, hsF⟩)

/-- Every minimal hitting set of a finite family of finite sets is finite. -/
theorem IsMinimalHittingSet.finite_of_finite {S : Set (Finset α)} (hS : S.Finite)
    {h : Set α} (hh : IsMinimalHittingSet (coeFamily S) h) : h.Finite := by
  obtain ⟨B, hBh, hBhit⟩ := exists_finset_hittingSet_subset hS hh.isHittingSet
  have hEq : (B : Set α) = h :=
    (isMinimalHittingSet_iff_forall_subset.mp hh).2 (B : Set α) hBh hBhit
  rw [← hEq]
  exact B.finite_toSet

/-- Every finite family of finite sets on any ground type admits minimal hitting sets. -/
theorem hasMinimalHittingSets_coeFamily_of_finite {S : Set (Finset α)} (hS : S.Finite) :
    Set.HasMinimalHittingSets (coeFamily S) := by
  classical
  rw [Set.hasMinimalHittingSets_iff]
  intro T hT
  have hThit : IsHittingSet (coeFamily S) T := isHittingSet_iff_set.mpr hT
  obtain ⟨B₀, hB₀T, hB₀hit⟩ := exists_finset_hittingSet_subset hS hThit
  let P : ℕ → Prop := fun n ↦
    ∃ B : Finset α, B.card = n ∧ IsHittingSet (coeFamily S) (B : Set α) ∧ (B : Set α) ⊆ T
  have hP : ∃ n, P n := ⟨B₀.card, B₀, rfl, hB₀hit, hB₀T⟩
  obtain ⟨B, hBcard, hBhit, hBT⟩ := Nat.find_spec hP
  refine ⟨(B : Set α), ?_, hBT⟩
  rw [Set.mem_blocker_iff, ← isMinimalHittingSet_def, isMinimalHittingSet_iff_forall_subset]
  refine ⟨hBhit, fun H hHB hHhit ↦ ?_⟩
  have hHfin : H.Finite := B.finite_toSet.subset hHB
  have hHcard : Nat.find hP ≤ hHfin.toFinset.card := by
    refine Nat.find_min' hP ⟨hHfin.toFinset, rfl, ?_, ?_⟩
    · simpa only [Set.Finite.coe_toFinset] using hHhit
    · simpa only [Set.Finite.coe_toFinset] using hHB.trans hBT
  have hsub : hHfin.toFinset ⊆ B := fun x hx ↦ hHB (hHfin.mem_toFinset.mp hx)
  have heq : hHfin.toFinset = B := Finset.eq_of_subset_of_card_le hsub (hBcard ▸ hHcard)
  ext x
  rw [← hHfin.mem_toFinset, heq, Finset.mem_coe]

/-- When `S : Set (Finset α)` is finite, the collection `minimalHittingSets (coeFamily S)` is
finite. -/
theorem finite_minimalHittingSets_of_finite {S : Set (Finset α)} (hS : S.Finite) :
    (minimalHittingSets (coeFamily S)).Finite := by
  have huniv : (setUniverse (coeFamily S)).Finite :=
    finite_setUniverse_coeFamily_of_finite hS
  have hsub : minimalHittingSets (coeFamily S) ⊆ Set.powerset (setUniverse (coeFamily S)) :=
    fun _ hh ↦ Set.mem_powerset (subset_setUniverse_of_mem_minimalHittingSets hh)
  exact huniv.powerset.subset hsub

end FiniteFamilies

section Metrics

variable {α : Type*}

/-- Instance size `|S|` of a finite set family `S : Finset (Finset α)`. -/
def instanceSize (S : Finset (Finset α)) : ℕ :=
  S.card

/-- Definitional unfolding of `instanceSize`. -/
theorem instanceSize_def (S : Finset (Finset α)) : instanceSize S = S.card :=
  rfl

/-- Characterization of `instanceSize` as `S.card`. -/
@[simp, grind =]
theorem instanceSize_eq_card (S : Finset (Finset α)) : instanceSize S = S.card :=
  rfl

/-- Average disjunction size `dis = (∑ s ∈ S, |s|) / |S|` of a finite set family `S`. -/
noncomputable def avgDisjunctionSize (S : Finset (Finset α)) : ℝ :=
  (∑ s ∈ S, (s.card : ℝ)) / (S.card : ℝ)

/-- Definitional unfolding of `avgDisjunctionSize`. -/
theorem avgDisjunctionSize_def (S : Finset (Finset α)) :
    avgDisjunctionSize S = (∑ s ∈ S, (s.card : ℝ)) / (S.card : ℝ) :=
  rfl

/-- The average disjunction size of the empty family is `0` by totalized division. -/
@[simp, grind =]
theorem avgDisjunctionSize_empty : avgDisjunctionSize (∅ : Finset (Finset α)) = 0 := by
  simp [avgDisjunctionSize_def]

/-- The average disjunction size of any finite set family is non-negative. -/
theorem avgDisjunctionSize_nonneg (S : Finset (Finset α)) : 0 ≤ avgDisjunctionSize S := by
  rw [avgDisjunctionSize_def]
  positivity

/-- If `S` is nonempty and every set in `S` has cardinality at least `k`, then
`k ≤ avgDisjunctionSize S`. -/
theorem min_card_le_avgDisjunctionSize {S : Finset (Finset α)} (hne : S.Nonempty)
    {k : ℕ} (hk : ∀ s ∈ S, k ≤ s.card) :
    (k : ℝ) ≤ avgDisjunctionSize S := by
  rw [avgDisjunctionSize_def]
  have hpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  rw [le_div_iff₀ hpos]
  calc
    (k : ℝ) * (S.card : ℝ) = ∑ _s ∈ S, (k : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ s ∈ S, (s.card : ℝ) := by
      refine Finset.sum_le_sum fun s hs ↦ Nat.cast_le.mpr (hk s hs)

/-- If `S` is nonempty and every set in `S` has cardinality at most `k`, then
`avgDisjunctionSize S ≤ k`. -/
theorem avgDisjunctionSize_le_max_card {S : Finset (Finset α)} (hne : S.Nonempty)
    {k : ℕ} (hk : ∀ s ∈ S, s.card ≤ k) :
    avgDisjunctionSize S ≤ (k : ℝ) := by
  rw [avgDisjunctionSize_def]
  have hpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  rw [div_le_iff₀ hpos]
  calc
    ∑ s ∈ S, (s.card : ℝ) ≤ ∑ _s ∈ S, (k : ℝ) := by
      refine Finset.sum_le_sum fun s hs ↦ Nat.cast_le.mpr (hk s hs)
    _ = (k : ℝ) * (S.card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

end Metrics

section FactRules

variable {α : Type*}

/-- Disjunctive ASP fact rule `a₁ ∨ … ∨ aₗ ← ⊤` with head `h` and empty positive/negative
bodies. -/
def factRule (h : Finset α) : AnswerSet.Rule α :=
  ⟨h, ∅, ∅⟩

/-- Definitional unfolding of `factRule`. -/
theorem factRule_def (h : Finset α) : factRule h = ⟨h, ∅, ∅⟩ :=
  rfl

/-- The head of `factRule h` is `h`. -/
@[simp, grind =]
theorem head_factRule (h : Finset α) : (factRule h).head = h :=
  rfl

/-- The positive body of `factRule h` is empty. -/
@[simp, grind =]
theorem posBody_factRule (h : Finset α) : (factRule h).posBody = ∅ :=
  rfl

/-- The negative body of `factRule h` is empty. -/
@[simp, grind =]
theorem negBody_factRule (h : Finset α) : (factRule h).negBody = ∅ :=
  rfl

/-- Every `factRule h` is a fact in the sense of `AnswerSet.Rule.IsFact`. -/
theorem isFact_factRule (h : Finset α) : (factRule h).IsFact := by
  rw [AnswerSet.Rule.isFact_iff]
  exact ⟨rfl, rfl⟩

/-- Every `factRule h` is a positive rule. -/
theorem isPositive_factRule (h : Finset α) : (factRule h).IsPositive :=
  (isFact_factRule h).isPositive

/-- The positive reduct of `factRule h` equals `factRule h`. -/
@[simp, grind =]
theorem reduct_factRule (h : Finset α) : (factRule h).reduct = factRule h :=
  AnswerSet.Rule.reduct_eq_self_of_isPositive (isPositive_factRule h)

/-- The atom set of `factRule h` is `(h : Set α)`. -/
@[simp, grind =]
theorem atoms_factRule (h : Finset α) : (factRule h).atoms = (h : Set α) := by
  ext a
  rw [AnswerSet.Rule.mem_atoms_iff, head_factRule, posBody_factRule, negBody_factRule]
  simp

/-- Classical satisfaction of `factRule h`: `M` satisfies `factRule h` if and only if some atom
of `h` belongs to `M`. -/
theorem satisfies_factRule_iff {h : Finset α} {M : Set α} :
    (factRule h).Satisfies M ↔ ∃ a ∈ h, a ∈ M := by
  rw [AnswerSet.Rule.satisfies_of_isFact (isFact_factRule h), head_factRule]

end FactRules

end Papers.arxiv_2507_09194
