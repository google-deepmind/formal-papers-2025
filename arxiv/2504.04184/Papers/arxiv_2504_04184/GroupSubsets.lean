module

/- Source paper attribution (adapted work):
Tatsuhiko Yagasaki, "Note on the induced metric on power sets of groups",
arXiv:2504.04184 (2025-04-05), https://arxiv.org/abs/2504.04184.
Original paper copyright (c) 2025 Tatsuhiko Yagasaki, licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases

/-!
# Operations on Subsets of a Group

This module formalizes basic operations, subset families, equivalence quotients, and homomorphism
image/preimage identities for subsets of a group `G`, following Tatsuhiko Yagasaki's
*Note on the induced metric on power sets of groups* (`arXiv:2504.04184`).

## Main declarations

- `Group.IsGroupNorm`, `Group.IsConjInvariantFn`: extended-valued norms and conjugation-invariant
  functions on a group.
- `Group.setPowLe`, `Group.setPowInf`: finite cumulative powers `S^{\le n}` and submonoid union
  `S^\infty`.
- `Group.conjSet`, `Group.leftConjSet`, `Group.symmClosure`, `Group.conjClosure`,
  `Group.symmConjClosure`: right/left set conjugation, symmetrization, conjugation closure, and
  symmetrized conjugation closure.
- `Group.IsSymmSet`, `Group.IsConjInvSet`, `Group.IsGenSet`, `Group.IsFinConjSet`,
  `Group.IsSymmConjSet`, `Group.IsFGSet`, `Group.IsNGSet`, `Group.IsNFGSet`: subset families.
- `Group.IsNonTrivSubset`, `Group.subsetsWithoutOne`, `Group.subsetsWithOne`,
  `Group.oneEquivSetoid`, `Group.QuotSubsets`, `Group.subsetsWithoutOneEquivWithOne`,
  `Group.subsetsWithoutOneEquivQuot`, `Group.subsetsWithOneEquivQuot`: identity-element
  subfamilies, quotient modulo insertion of `1`, and canonical bijections.
- Subset algebra formulas: `Group.union_pow_eq_iUnion`, `Group.union_pow_of_commute`,
  `Group.mul_pow_of_commute`, `Group.union_normalSubgroup_pow`, `Group.iUnion_mul_iUnion`,
  `Group.setPowLe_mul`, `Group.setPowLe_setPowLe_subset`, `Group.setPowLe_eq_pow_of_one_mem`,
  `Group.insert_one_pow`, `Group.setPowInf_eq_submonoidClosure`,
  `Group.subgroupClosure_eq_setPowInf_symmClosure`,
  `Group.normalClosure_eq_setPowInf_symmConjClosure`, and all conjugation/symmetry identities.
- Homomorphism image and preimage formulas: `Group.image_conjSet`, `Group.image_setPowLe`,
  `Group.image_setPowInf`, `Group.image_symmConjClosure_of_surjective`,
  `Group.preimage_mul_of_surjective`, `Group.preimage_list_prod_of_surjective`,
  `Group.preimage_mul_ker`, `Group.preimage_pow_of_surjective`,
  `Group.preimage_setPowLe_of_surjective`, `Group.preimage_mul_setPowLe_of_surjective`,
  `Group.preimage_setPowInf_of_surjective`, and preservation of subset families under surjective
  homomorphisms.

## Source correspondence

- `\label{def_norm}`: `Group.IsGroupNorm`, `Group.IsConjInvariantFn`.
- Section 3.1 notations (`\label{not_S_p}` and preceding notations): `Group.setPowLe`,
  `Group.setPowInf`, `Group.conjSet`, `Group.leftConjSet`, `Group.symmClosure`,
  `Group.conjClosure`, `Group.symmConjClosure`, `Group.IsSymmSet`, `Group.IsConjInvSet`,
  `Group.IsGenSet`, `Group.IsFinConjSet`, `Group.IsSymmConjSet`, `Group.IsFGSet`, `Group.IsNGSet`,
  `Group.IsNFGSet`, `Group.IsNonTrivSubset`, `Group.subsetsWithoutOne`, `Group.subsetsWithOne`,
  `Group.oneEquivSetoid`, `Group.QuotSubsets`, and the canonical equivalences.
- `\label{fact_formula}`: all eight numbered parts of the subset algebra fact.
- `\label{fact_f+f^{-1}}`: all parts [I](1)–(3) and [II](1)–(2) for group homomorphisms.
-/

@[expose] public section

open scoped Pointwise ENNReal

namespace Papers.arxiv_2504_04184

namespace Group

section GroupNorms

variable {G : Type*} [Group G]

/-- An extended-valued norm on a group `G`: positive-definite at `1`, symmetric under inversion,
and subadditive under multiplication. -/
def IsGroupNorm (ν : G → ℝ≥0∞) : Prop :=
  (∀ x, ν x = 0 ↔ x = 1) ∧ (∀ x, ν x⁻¹ = ν x) ∧ (∀ x y, ν (x * y) ≤ ν x + ν y)

theorem isGroupNorm_def (ν : G → ℝ≥0∞) :
    IsGroupNorm ν ↔
      (∀ x, ν x = 0 ↔ x = 1) ∧ (∀ x, ν x⁻¹ = ν x) ∧ (∀ x y, ν (x * y) ≤ ν x + ν y) := Iff.rfl

@[simp, grind =]
theorem isGroupNorm_iff {ν : G → ℝ≥0∞} :
    IsGroupNorm ν ↔
      (∀ x, ν x = 0 ↔ x = 1) ∧ (∀ x, ν x⁻¹ = ν x) ∧ (∀ x y, ν (x * y) ≤ ν x + ν y) := Iff.rfl

/-- Conjugation-invariance of an extended-valued function on a group `G`. -/
def IsConjInvariantFn (ν : G → ℝ≥0∞) : Prop :=
  ∀ x a : G, ν (a * x * a⁻¹) = ν x

theorem isConjInvariantFn_def (ν : G → ℝ≥0∞) :
    IsConjInvariantFn ν ↔ ∀ x a : G, ν (a * x * a⁻¹) = ν x := Iff.rfl

@[simp, grind =]
theorem isConjInvariantFn_iff {ν : G → ℝ≥0∞} :
    IsConjInvariantFn ν ↔ ∀ x a : G, ν (a * x * a⁻¹) = ν x := Iff.rfl

/-- Conjugation-invariance expressed with right conjugation `a⁻¹ * x * a`. -/
theorem isConjInvariantFn_iff_right {ν : G → ℝ≥0∞} :
    IsConjInvariantFn ν ↔ ∀ x a : G, ν (a⁻¹ * x * a) = ν x :=
  ⟨fun h x a ↦ by simpa [inv_inv] using h x a⁻¹, fun h x a ↦ by simpa [inv_inv] using h x a⁻¹⟩

end GroupNorms

section BasicOperations

variable {G : Type*} [Group G]

/-- The union `S^{\le n} = ⋃_{k ≤ n} S ^ k` of pointwise powers of `S` up to exponent `n`. -/
def setPowLe (S : Set G) (n : ℕ) : Set G := ⋃ k ≤ n, S ^ k

theorem setPowLe_def (S : Set G) (n : ℕ) : setPowLe S n = ⋃ k ≤ n, S ^ k := rfl

@[simp, grind =]
theorem mem_setPowLe {S : Set G} {n : ℕ} {x : G} :
    x ∈ setPowLe S n ↔ ∃ k ≤ n, x ∈ S ^ k := by simp [setPowLe]

/-- The union `S^\infty = ⋃_{n : ℕ} S ^ n` of all non-negative pointwise powers of `S`. -/
def setPowInf (S : Set G) : Set G := ⋃ n : ℕ, S ^ n

theorem setPowInf_def (S : Set G) : setPowInf S = ⋃ n : ℕ, S ^ n := rfl

@[simp, grind =]
theorem mem_setPowInf {S : Set G} {x : G} :
    x ∈ setPowInf S ↔ ∃ n : ℕ, x ∈ S ^ n := by simp [setPowInf]

/-- Right set conjugation `S^A = {a⁻¹ * x * a | x ∈ S, a ∈ A}`. -/
def conjSet (S A : Set G) : Set G := {y | ∃ x ∈ S, ∃ a ∈ A, a⁻¹ * x * a = y}

theorem conjSet_def (S A : Set G) :
    conjSet S A = {y | ∃ x ∈ S, ∃ a ∈ A, a⁻¹ * x * a = y} := rfl

@[simp, grind =]
theorem mem_conjSet {S A : Set G} {y : G} :
    y ∈ conjSet S A ↔ ∃ x ∈ S, ∃ a ∈ A, a⁻¹ * x * a = y := Iff.rfl

/-- Left set conjugation `{}^A S = {a * x * a⁻¹ | a ∈ A, x ∈ S}`. -/
def leftConjSet (A S : Set G) : Set G := {y | ∃ a ∈ A, ∃ x ∈ S, a * x * a⁻¹ = y}

theorem leftConjSet_def (A S : Set G) :
    leftConjSet A S = {y | ∃ a ∈ A, ∃ x ∈ S, a * x * a⁻¹ = y} := rfl

@[simp, grind =]
theorem mem_leftConjSet {A S : Set G} {y : G} :
    y ∈ leftConjSet A S ↔ ∃ a ∈ A, ∃ x ∈ S, a * x * a⁻¹ = y := Iff.rfl

/-- Symmetrization `S^\pm = S ∪ S⁻¹` of a subset `S` of `G`. -/
def symmClosure (S : Set G) : Set G := S ∪ S⁻¹

theorem symmClosure_def (S : Set G) : symmClosure S = S ∪ S⁻¹ := rfl

@[simp, grind =]
theorem mem_symmClosure {S : Set G} {x : G} : x ∈ symmClosure S ↔ x ∈ S ∨ x⁻¹ ∈ S := Iff.rfl

/-- Conjugation closure `C(S) = S^G` of a subset `S` of `G`. -/
def conjClosure (S : Set G) : Set G := conjSet S Set.univ

theorem conjClosure_def (S : Set G) : conjClosure S = conjSet S Set.univ := rfl

@[simp, grind =]
theorem mem_conjClosure {S : Set G} {y : G} :
    y ∈ conjClosure S ↔ ∃ x ∈ S, ∃ a : G, a⁻¹ * x * a = y := by simp [conjClosure]

/-- Symmetrized conjugation closure `C_S = (S^\pm)^G` of a subset `S` of `G`. -/
def symmConjClosure (S : Set G) : Set G := conjClosure (symmClosure S)

theorem symmConjClosure_def (S : Set G) : symmConjClosure S = conjClosure (symmClosure S) := rfl

@[simp, grind =]
theorem mem_symmConjClosure {S : Set G} {y : G} :
    y ∈ symmConjClosure S ↔ ∃ x, (x ∈ S ∨ x⁻¹ ∈ S) ∧ ∃ a : G, a⁻¹ * x * a = y := by
  simp [symmConjClosure]

/-- A subset `S` of `G` is symmetric if `S⁻¹ = S`. -/
def IsSymmSet (S : Set G) : Prop := S⁻¹ = S

theorem isSymmSet_def (S : Set G) : IsSymmSet S ↔ S⁻¹ = S := Iff.rfl

@[simp, grind =]
theorem isSymmSet_iff {S : Set G} : IsSymmSet S ↔ S⁻¹ = S := Iff.rfl

/-- A subset `S` of `G` is conjugation-invariant if `S^{a} ⊆ S` for all `a : G`. -/
def IsConjInvSet (S : Set G) : Prop := ∀ a : G, conjSet S {a} ⊆ S

theorem isConjInvSet_def (S : Set G) : IsConjInvSet S ↔ ∀ a : G, conjSet S {a} ⊆ S := Iff.rfl

@[simp, grind =]
theorem isConjInvSet_iff {S : Set G} : IsConjInvSet S ↔ ∀ a : G, conjSet S {a} ⊆ S := Iff.rfl

/-- Elementwise characterization of conjugation-invariance. -/
theorem isConjInvSet_iff_forall_mem {S : Set G} :
    IsConjInvSet S ↔ ∀ x ∈ S, ∀ a : G, a⁻¹ * x * a ∈ S :=
  ⟨fun h x hx a ↦ h a ⟨x, hx, a, rfl, rfl⟩, fun h a _ ⟨x, hx, b, hb, hy⟩ ↦ by
    subst hb; subst hy; exact h x hx b⟩

/-- A subset is conjugation-invariant iff every singleton right conjugate equals itself. -/
theorem isConjInvSet_iff_conjSet_singleton_eq {S : Set G} :
    IsConjInvSet S ↔ ∀ a : G, conjSet S {a} = S := by
  refine ⟨fun h a ↦ Set.Subset.antisymm (h a) fun x hx ↦ ?_, fun h a ↦ (h a).subset⟩
  exact ⟨a * x * a⁻¹, by simpa [inv_inv] using isConjInvSet_iff_forall_mem.mp h x hx a⁻¹,
    a, rfl, by group⟩

/-- A subset is conjugation-invariant iff it equals its conjugation closure. -/
theorem isConjInvSet_iff_conjClosure_eq {S : Set G} :
    IsConjInvSet S ↔ conjClosure S = S := by
  constructor
  · intro h
    refine Set.Subset.antisymm ?_ fun x hx ↦ ⟨x, hx, 1, Set.mem_univ 1, by simp⟩
    rintro y ⟨x, hx, a, -, rfl⟩
    exact isConjInvSet_iff_forall_mem.mp h x hx a
  · intro h
    rw [isConjInvSet_iff_forall_mem]
    intro x hx a
    rw [← h]
    exact ⟨x, hx, a, Set.mem_univ a, rfl⟩

/-- A subset is conjugation-invariant iff it is the conjugation closure of some subset. -/
theorem isConjInvSet_iff_exists_conjClosure {S : Set G} :
    IsConjInvSet S ↔ ∃ A : Set G, S = conjClosure A := by
  refine ⟨fun h ↦ ⟨S, (isConjInvSet_iff_conjClosure_eq.mp h).symm⟩, ?_⟩
  rintro ⟨A, rfl⟩
  rw [isConjInvSet_iff_forall_mem]
  rintro _ ⟨x, hx, b, -, rfl⟩ a
  exact ⟨x, hx, b * a, Set.mem_univ _, by group⟩

/-- Symmetrized conjugation closure commutes with symmetrization: `C_S = (S^G)^\pm`. -/
theorem symmConjClosure_eq_symmClosure_conjClosure (S : Set G) :
    symmConjClosure S = symmClosure (conjClosure S) := by
  ext y
  simp only [mem_symmConjClosure, mem_symmClosure, mem_conjClosure]
  constructor
  · rintro ⟨x, hx | hx, a, rfl⟩
    · exact Or.inl ⟨x, hx, a, rfl⟩
    · exact Or.inr ⟨x⁻¹, hx, a, by group⟩
  · rintro (⟨x, hx, a, rfl⟩ | ⟨x, hx, a, h⟩)
    · exact ⟨x, Or.inl hx, a, rfl⟩
    · refine ⟨x⁻¹, Or.inr (by simpa using hx), a, ?_⟩
      have hy : y = (a⁻¹ * x * a)⁻¹ := by rw [h, inv_inv]
      rw [hy]; group

end BasicOperations

section SubsetFamilies

variable {G : Type*} [Group G]

/-- Condition `g`: `S` generates `G` as a monoid (`S^\infty = univ`). -/
def IsGenSet (S : Set G) : Prop := setPowInf S = Set.univ

theorem isGenSet_def (S : Set G) : IsGenSet S ↔ setPowInf S = Set.univ := Iff.rfl

@[simp, grind =]
theorem isGenSet_iff {S : Set G} : IsGenSet S ↔ setPowInf S = Set.univ := Iff.rfl

/-- Condition `fc`: `S` is the conjugation closure of a finite subset of `G`. -/
def IsFinConjSet (S : Set G) : Prop := ∃ A : Set G, A.Finite ∧ S = conjClosure A

theorem isFinConjSet_def (S : Set G) :
    IsFinConjSet S ↔ ∃ A : Set G, A.Finite ∧ S = conjClosure A := Iff.rfl

@[simp, grind =]
theorem isFinConjSet_iff {S : Set G} :
    IsFinConjSet S ↔ ∃ A : Set G, A.Finite ∧ S = conjClosure A := Iff.rfl

/-- Condition `s, c`: `S` is both symmetric and conjugation-invariant. -/
def IsSymmConjSet (S : Set G) : Prop := IsSymmSet S ∧ IsConjInvSet S

theorem isSymmConjSet_def (S : Set G) :
    IsSymmConjSet S ↔ IsSymmSet S ∧ IsConjInvSet S := Iff.rfl

@[simp, grind =]
theorem isSymmConjSet_iff {S : Set G} :
    IsSymmConjSet S ↔ IsSymmSet S ∧ IsConjInvSet S := Iff.rfl

/-- A subset is symmetric and conjugation-invariant iff it equals `C_A` for some subset `A`. -/
theorem isSymmConjSet_iff_exists_symmConjClosure {S : Set G} :
    IsSymmConjSet S ↔ ∃ A : Set G, S = symmConjClosure A := by
  constructor
  · rintro ⟨hs, hc⟩
    refine ⟨S, ?_⟩
    rw [symmConjClosure_def, symmClosure_def, hs, Set.union_self]
    exact (isConjInvSet_iff_conjClosure_eq.mp hc).symm
  · rintro ⟨A, rfl⟩
    refine ⟨?_, isConjInvSet_iff_exists_conjClosure.mpr ⟨symmClosure A, rfl⟩⟩
    rw [isSymmSet_iff, symmConjClosure_eq_symmClosure_conjClosure]
    ext x; simp [symmClosure, or_comm]

/-- Condition `fg`: `S` is finite, symmetric, and generates `G` (`g + s + f`). -/
def IsFGSet (S : Set G) : Prop := IsGenSet S ∧ IsSymmSet S ∧ S.Finite

theorem isFGSet_def (S : Set G) : IsFGSet S ↔ IsGenSet S ∧ IsSymmSet S ∧ S.Finite := Iff.rfl

@[simp, grind =]
theorem isFGSet_iff {S : Set G} : IsFGSet S ↔ IsGenSet S ∧ IsSymmSet S ∧ S.Finite := Iff.rfl

/-- Condition `ng`: `S` is symmetric, conjugation-invariant, and generates `G` (`g + s + c`). -/
def IsNGSet (S : Set G) : Prop := IsGenSet S ∧ IsSymmSet S ∧ IsConjInvSet S

theorem isNGSet_def (S : Set G) : IsNGSet S ↔ IsGenSet S ∧ IsSymmSet S ∧ IsConjInvSet S := Iff.rfl

@[simp, grind =]
theorem isNGSet_iff {S : Set G} : IsNGSet S ↔ IsGenSet S ∧ IsSymmSet S ∧ IsConjInvSet S := Iff.rfl

/-- Condition `nfg`: `S` is symmetric, finitely normally generated (`fc`), and generates `G`
(`g + s + fc`). -/
def IsNFGSet (S : Set G) : Prop := IsGenSet S ∧ IsSymmSet S ∧ IsFinConjSet S

theorem isNFGSet_def (S : Set G) :
    IsNFGSet S ↔ IsGenSet S ∧ IsSymmSet S ∧ IsFinConjSet S := Iff.rfl

@[simp, grind =]
theorem isNFGSet_iff {S : Set G} :
    IsNFGSet S ↔ IsGenSet S ∧ IsSymmSet S ∧ IsFinConjSet S := Iff.rfl

/-- Condition `nfg` is equivalent to generating `G` and equaling `C_A` for some finite set `A`. -/
theorem isNFGSet_iff_exists_finite_symmConjClosure {S : Set G} :
    IsNFGSet S ↔ IsGenSet S ∧ ∃ A : Set G, A.Finite ∧ S = symmConjClosure A := by
  constructor
  · rintro ⟨hg, hs, A, hA, rfl⟩
    refine ⟨hg, A, hA, ?_⟩
    rw [symmConjClosure_eq_symmClosure_conjClosure, symmClosure_def, hs, Set.union_self]
  · rintro ⟨hg, A, hA, rfl⟩
    have hAinv : A⁻¹.Finite := by rw [← Set.image_inv_eq_inv]; exact hA.image _
    exact ⟨hg, (isSymmConjSet_iff_exists_symmConjClosure.mpr ⟨A, rfl⟩).1,
      symmClosure A, hA.union hAinv, rfl⟩

end SubsetFamilies

section IdentityQuotient

/-- A subset `S` of `G` is non-trivial (`S ∈ S(G)^*`) if `S ≠ ∅` and `S ≠ {1}`. -/
def IsNonTrivSubset {G : Type*} [Group G] (S : Set G) : Prop := S ≠ ∅ ∧ S ≠ {1}

theorem isNonTrivSubset_def {G : Type*} [Group G] (S : Set G) :
    IsNonTrivSubset S ↔ S ≠ ∅ ∧ S ≠ {1} := Iff.rfl

@[simp, grind =]
theorem isNonTrivSubset_iff {G : Type*} [Group G] {S : Set G} :
    IsNonTrivSubset S ↔ S ≠ ∅ ∧ S ≠ {1} := Iff.rfl

/-- `S` is non-trivial iff `¬ S ⊆ {1}`. -/
theorem isNonTrivSubset_iff_not_subset_singleton_one {G : Type*} [Group G] {S : Set G} :
    IsNonTrivSubset S ↔ ¬ S ⊆ {1} := by
  rw [isNonTrivSubset_iff, Set.subset_singleton_iff_eq]; push Not; rfl

/-- `S` is non-trivial iff `S \ {1}` is nonempty. -/
theorem isNonTrivSubset_iff_diff_nonempty {G : Type*} [Group G] {S : Set G} :
    IsNonTrivSubset S ↔ (S \ {1}).Nonempty := by
  rw [isNonTrivSubset_iff_not_subset_singleton_one, Set.not_subset]; simp [Set.Nonempty]

/-- The family `S'(G) = {S : Set G | 1 ∉ S}` of subsets not containing `1`. -/
def subsetsWithoutOne (G : Type*) [Group G] : Set (Set G) := {S : Set G | (1 : G) ∉ S}

theorem subsetsWithoutOne_def (G : Type*) [Group G] :
    subsetsWithoutOne G = {S : Set G | (1 : G) ∉ S} := rfl

@[simp, grind =]
theorem mem_subsetsWithoutOne {G : Type*} [Group G] {S : Set G} :
    S ∈ subsetsWithoutOne G ↔ (1 : G) ∉ S := Iff.rfl

/-- The family `S''(G) = {S : Set G | 1 ∈ S}` of subsets containing `1`. -/
def subsetsWithOne (G : Type*) [Group G] : Set (Set G) := {S : Set G | (1 : G) ∈ S}

theorem subsetsWithOne_def (G : Type*) [Group G] :
    subsetsWithOne G = {S : Set G | (1 : G) ∈ S} := rfl

@[simp, grind =]
theorem mem_subsetsWithOne {G : Type*} [Group G] {S : Set G} :
    S ∈ subsetsWithOne G ↔ (1 : G) ∈ S := Iff.rfl

/-- `S'(G)` and `S''(G)` partition the power set of `G`. -/
theorem subsetsWithoutOne_union_withOne (G : Type*) [Group G] :
    subsetsWithoutOne G ∪ subsetsWithOne G = Set.univ := by
  ext S
  simp only [Set.mem_union, mem_subsetsWithoutOne, mem_subsetsWithOne, Set.mem_univ, iff_true]
  exact (Classical.em _).symm

/-- `S'(G)` and `S''(G)` are disjoint. -/
theorem disjoint_subsetsWithoutOne_withOne (G : Type*) [Group G] :
    Disjoint (subsetsWithoutOne G) (subsetsWithOne G) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ h1 h2

/-- Equivalence relation on `Set G` identifying subsets that agree outside `{1}`:
`S ≈ T ↔ S \ {1} = T \ {1}`. -/
def oneEquivSetoid (G : Type*) [Group G] : Setoid (Set G) where
  r S T := S \ {1} = T \ {1}
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩

theorem oneEquivSetoid_r_def {G : Type*} [Group G] (S T : Set G) :
    (oneEquivSetoid G).r S T ↔ S \ {1} = T \ {1} := Iff.rfl

@[simp, grind =]
theorem oneEquivSetoid_r_iff {G : Type*} [Group G] {S T : Set G} :
    (oneEquivSetoid G).r S T ↔ S \ {1} = T \ {1} := Iff.rfl

/-- `oneEquivSetoid` coincides with the equivalence relation generated by `S ~ insert 1 S`. -/
theorem oneEquivSetoid_eq_eqvGen {G : Type*} [Group G] (S T : Set G) :
    (oneEquivSetoid G).r S T ↔ Relation.EqvGen (fun A B : Set G ↦ B = insert 1 A) S T := by
  constructor
  · intro h
    have h1 := Relation.EqvGen.rel (r := fun A B : Set G ↦ B = insert 1 A) S (insert 1 S) rfl
    have h2 := Relation.EqvGen.rel (r := fun A B : Set G ↦ B = insert 1 A) T (insert 1 T) rfl
    have hEq : insert (1 : G) S = insert (1 : G) T := by
      ext x; by_cases hx : x = 1
      · simp [hx]
      · simpa [hx] using Set.ext_iff.mp h x
    rw [hEq] at h1
    exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ h2)
  · intro h
    induction h with
    | rel A B hAB => subst hAB; ext x; simp
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- The quotient `S~(G) = Set G / ~` of subsets of `G` modulo insertion of `1`. -/
abbrev QuotSubsets (G : Type*) [Group G] : Type _ := Quotient (oneEquivSetoid G)

/-- Canonical bijection `S'(G) ≃ S''(G)` sending `S` to `insert 1 S` and `T` to `T \ {1}`. -/
def subsetsWithoutOneEquivWithOne (G : Type*) [Group G] :
    subsetsWithoutOne G ≃ subsetsWithOne G where
  toFun S := ⟨insert 1 S.1, Set.mem_insert 1 S.1⟩
  invFun T := ⟨T.1 \ {1}, fun h ↦ h.2 rfl⟩
  left_inv S := by
    ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_left hne, fun hx ↦ ⟨Or.inr hx, fun h1 ↦ S.2 (h1 ▸ hx)⟩⟩
  right_inv T := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨fun h ↦ h.elim (fun h1 ↦ h1 ▸ T.2) And.left, fun hx ↦ ?_⟩
    by_cases h1 : x = 1
    · exact Or.inl h1
    · exact Or.inr ⟨hx, h1⟩

@[simp, grind =]
theorem subsetsWithoutOneEquivWithOne_apply {G : Type*} [Group G] (S : subsetsWithoutOne G) :
    (subsetsWithoutOneEquivWithOne G S : Set G) = insert 1 (S : Set G) := rfl

@[simp, grind =]
theorem subsetsWithoutOneEquivWithOne_symm_apply {G : Type*} [Group G] (T : subsetsWithOne G) :
    ((subsetsWithoutOneEquivWithOne G).symm T : Set G) = (T : Set G) \ {1} := rfl

/-- Canonical bijection `S'(G) ≃ S~(G)` sending `S` to `[S]` and `[T]` to `T \ {1}`. -/
def subsetsWithoutOneEquivQuot (G : Type*) [Group G] :
    subsetsWithoutOne G ≃ QuotSubsets G where
  toFun S := Quotient.mk (oneEquivSetoid G) S.1
  invFun q := Quotient.liftOn q (fun T ↦ ⟨T \ {1}, fun h ↦ h.2 rfl⟩) fun _ _ h ↦ Subtype.ext h
  left_inv S := by
    ext x; simp only [Quotient.liftOn_mk, Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨And.left, fun hx ↦ ⟨hx, fun h1 ↦ S.2 (h1 ▸ hx)⟩⟩
  right_inv q := by
    induction q using Quotient.inductionOn with
    | h T => apply Quotient.sound; ext x; simp

@[simp, grind =]
theorem subsetsWithoutOneEquivQuot_apply {G : Type*} [Group G] (S : subsetsWithoutOne G) :
    subsetsWithoutOneEquivQuot G S = Quotient.mk (oneEquivSetoid G) (S : Set G) := rfl

@[simp, grind =]
theorem subsetsWithoutOneEquivQuot_symm_mk {G : Type*} [Group G] (T : Set G) :
    ((subsetsWithoutOneEquivQuot G).symm (Quotient.mk (oneEquivSetoid G) T) : Set G) =
      T \ {1} := rfl

/-- Canonical bijection `S''(G) ≃ S~(G)` sending `T` to `[T]` and `[S]` to `insert 1 S`. -/
def subsetsWithOneEquivQuot (G : Type*) [Group G] :
    subsetsWithOne G ≃ QuotSubsets G where
  toFun T := Quotient.mk (oneEquivSetoid G) T.1
  invFun q :=
    Quotient.liftOn q (fun S ↦ ⟨insert 1 S, Set.mem_insert 1 S⟩) fun A B h ↦ by
      apply Subtype.ext; ext x
      by_cases hx : x = 1
      · simp [hx]
      · simpa [hx] using Set.ext_iff.mp h x
  left_inv T := by
    ext x; simp only [Quotient.liftOn_mk, Set.mem_insert_iff]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ h1 ▸ T.2) id, Or.inr⟩
  right_inv q := by
    induction q using Quotient.inductionOn with
    | h S => apply Quotient.sound; ext x; simp

@[simp, grind =]
theorem subsetsWithOneEquivQuot_apply {G : Type*} [Group G] (T : subsetsWithOne G) :
    subsetsWithOneEquivQuot G T = Quotient.mk (oneEquivSetoid G) (T : Set G) := rfl

@[simp, grind =]
theorem subsetsWithOneEquivQuot_symm_mk {G : Type*} [Group G] (S : Set G) :
    ((subsetsWithOneEquivQuot G).symm (Quotient.mk (oneEquivSetoid G) S) : Set G) =
      insert 1 S := rfl

/-- The canonical equivalence triangle `S'(G) ≃ S''(G) ≃ S~(G)` commutes. -/
theorem subsetsWithOneEquivQuot_comp_withoutOne {G : Type*} [Group G] (S : subsetsWithoutOne G) :
    subsetsWithOneEquivQuot G (subsetsWithoutOneEquivWithOne G S) =
      subsetsWithoutOneEquivQuot G S := by
  apply Quotient.sound; ext x; simp

end IdentityQuotient

section FactFormula

variable {G : Type*} [Group G]

/-! ### Basic product and conjugation identities (Part 1) -/

/-- Monotonicity of right set conjugation. -/
theorem conjSet_subset_conjSet {S₁ S₂ T₁ T₂ : Set G} (hS : S₁ ⊆ S₂) (hT : T₁ ⊆ T₂) :
    conjSet S₁ T₁ ⊆ conjSet S₂ T₂ :=
  fun _ ⟨x, hx, a, ha, h⟩ ↦ ⟨x, hS hx, a, hT ha, h⟩

/-- Monotonicity of left set conjugation. -/
theorem leftConjSet_subset_leftConjSet {A₁ A₂ S₁ S₂ : Set G} (hA : A₁ ⊆ A₂) (hS : S₁ ⊆ S₂) :
    leftConjSet A₁ S₁ ⊆ leftConjSet A₂ S₂ :=
  fun _ ⟨a, ha, x, hx, h⟩ ↦ ⟨a, hA ha, x, hS hx, h⟩

/-- Nested right set conjugation satisfies `(S^T)^U = S^{TU}`. -/
theorem conjSet_conjSet (S T U : Set G) : conjSet (conjSet S T) U = conjSet S (T * U) := by
  ext y; simp only [mem_conjSet, Set.mem_mul]
  constructor
  · rintro ⟨_, ⟨x, hx, a, ha, rfl⟩, b, hb, rfl⟩
    exact ⟨x, hx, a * b, ⟨a, ha, b, hb, rfl⟩, by group⟩
  · rintro ⟨x, hx, _, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨a⁻¹ * x * a, ⟨x, hx, a, ha, rfl⟩, b, hb, by group⟩

/-- Inversion commutes with right set conjugation: `(S^T)⁻¹ = (S⁻¹)^T`. -/
theorem conjSet_inv (S T : Set G) : (conjSet S T)⁻¹ = conjSet S⁻¹ T := by
  ext y; simp only [Set.mem_inv, mem_conjSet]
  constructor
  · rintro ⟨x, hx, a, ha, h⟩
    refine ⟨x⁻¹, by simpa using hx, a, ha, ?_⟩
    have hy : y = (a⁻¹ * x * a)⁻¹ := by rw [h, inv_inv]
    rw [hy]; group
  · rintro ⟨x, hx, a, ha, rfl⟩
    exact ⟨x⁻¹, hx, a, ha, by group⟩

/-- If `T * U ∪ T * U⁻¹ ⊆ T`, then `S^T` commutes with `U`: `S^T * U = U * S^T`. -/
theorem conjSet_mul_comm_of_mul_union_inv_subset {S T U : Set G}
    (h : T * U ∪ T * U⁻¹ ⊆ T) : conjSet S T * U = U * conjSet S T := by
  ext z; simp only [Set.mem_mul, mem_conjSet]
  constructor
  · rintro ⟨_, ⟨x, hx, a, ha, rfl⟩, y, hy, rfl⟩
    exact ⟨y, hy, (a * y)⁻¹ * x * (a * y),
      ⟨x, hx, a * y, h (Or.inl ⟨a, ha, y, hy, rfl⟩), rfl⟩, by group⟩
  · rintro ⟨y, hy, _, ⟨x, hx, a, ha, rfl⟩, rfl⟩
    exact ⟨(a * y⁻¹)⁻¹ * x * (a * y⁻¹),
      ⟨x, hx, a * y⁻¹, h (Or.inr ⟨a, ha, y⁻¹, by simpa using hy, rfl⟩), rfl⟩, y, hy, by group⟩

/-! ### Expansion of powers of unions (Part 2) -/

/-- Auxiliary binary-choice product `X_0 * ... * X_{n-1}` where `X_i = S` if `f i` else `T`. -/
def unionWordProd (S T : Set G) : {n : ℕ} → (Fin n → Bool) → Set G
  | 0, _ => 1
  | n + 1, f => unionWordProd S T (fun i : Fin n ↦ f i.castSucc) * if f (Fin.last n) then S else T

theorem unionWordProd_def_zero (S T : Set G) (f : Fin 0 → Bool) : unionWordProd S T f = 1 := rfl

theorem unionWordProd_def_succ (S T : Set G) {n : ℕ} (f : Fin (n + 1) → Bool) :
    unionWordProd S T f =
      unionWordProd S T (fun i : Fin n ↦ f i.castSucc) * if f (Fin.last n) then S else T := rfl

/-- General non-commutative binomial expansion `(S ∪ T)^n = ⋃_{f : Fin n → Bool} X_0 ⋯ X_{n-1}`. -/
theorem union_pow_eq_iUnion (S T : Set G) :
    ∀ n : ℕ, (S ∪ T) ^ n = ⋃ f : Fin n → Bool, unionWordProd S T f
  | 0 => by ext x; simp [unionWordProd]
  | n + 1 => by
    rw [pow_succ, union_pow_eq_iUnion S T n, Set.iUnion_mul]
    ext x; simp only [Set.mem_iUnion, Set.mem_mul, Set.mem_union]
    constructor
    · rintro ⟨f, y, hy, z, hz | hz, rfl⟩
      · exact ⟨Fin.snoc f true, y, by simpa [Fin.snoc_castSucc] using hy, z,
          by simpa using hz, rfl⟩
      · exact ⟨Fin.snoc f false, y, by simpa [Fin.snoc_castSucc] using hy, z,
          by simpa using hz, rfl⟩
    · rintro ⟨f, y, hy, z, hz, rfl⟩
      refine ⟨fun i ↦ f i.castSucc, y, hy, z, ?_, rfl⟩
      cases hfl : f (Fin.last n) <;> rw [hfl] at hz
      · exact Or.inr (by simpa using hz)
      · exact Or.inl (by simpa using hz)

/-- Commuting sets satisfy `(S ∪ T)^n = ⋃_{k + l = n} S^k * T^l`. -/
theorem union_pow_of_commute {S T : Set G} (h : S * T = T * S) :
    ∀ n : ℕ, (S ∪ T) ^ n = ⋃ k ≤ n, S ^ k * T ^ (n - k)
  | 0 => by ext x; simp
  | n + 1 => by
    have hpow : ∀ m : ℕ, T ^ m * S = S * T ^ m := by
      intro m; induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, mul_assoc, h.symm, ← mul_assoc, ih, mul_assoc]
    rw [pow_succ, union_pow_of_commute h n, Set.mul_union, Set.iUnion₂_mul, Set.iUnion₂_mul]
    ext x; simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (⟨k, hk, hx⟩ | ⟨k, hk, hx⟩)
      · refine ⟨k + 1, Nat.succ_le_succ hk, ?_⟩
        rw [Nat.succ_sub_succ]
        rwa [mul_assoc, hpow (n - k), ← mul_assoc, ← pow_succ] at hx
      · refine ⟨k, Nat.le_succ_of_le hk, ?_⟩
        rw [Nat.succ_sub hk, pow_succ, ← mul_assoc]; exact hx
    · rintro ⟨k, hk, hx⟩
      cases k with
      | zero => exact Or.inr ⟨0, Nat.zero_le n, by simpa [pow_succ, mul_assoc] using hx⟩
      | succ k =>
        refine Or.inl ⟨k, Nat.le_of_succ_le_succ hk, ?_⟩
        rw [Nat.succ_sub_succ] at hx
        rwa [mul_assoc, hpow (n - k), ← mul_assoc, ← pow_succ]

/-- Commuting sets satisfy `(S * T)^n = S^n * T^n`. -/
theorem mul_pow_of_commute {S T : Set G} (h : S * T = T * S) (n : ℕ) :
    (S * T) ^ n = S ^ n * T ^ n := Commute.mul_pow h n

/-- A normal subgroup `N` commutes pointwise with every subset `S`. -/
theorem mul_normalSubgroup_comm (S : Set G) (N : Subgroup G) [hN : N.Normal] :
    S * (N : Set G) = (N : Set G) * S := by
  ext z; simp only [Set.mem_mul, SetLike.mem_coe]
  constructor
  · rintro ⟨x, hx, n, hn, rfl⟩
    exact ⟨x * n * x⁻¹, hN.conj_mem n hn x, x, hx, by group⟩
  · rintro ⟨n, hn, x, hx, rfl⟩
    exact ⟨x, hx, x⁻¹ * n * x, by simpa [inv_inv] using hN.conj_mem n hn x⁻¹, by group⟩

/-- For a normal subgroup `N` and `n ≥ 1`, `(S ∪ N)^n = S^n ∪ S^{\le n-1} * N`. -/
theorem union_normalSubgroup_pow (S : Set G) (N : Subgroup G) [N.Normal] :
    ∀ {n : ℕ}, 1 ≤ n → (S ∪ (N : Set G)) ^ n = S ^ n ∪ setPowLe S (n - 1) * (N : Set G) := by
  intro n hn
  rw [union_pow_of_commute (mul_normalSubgroup_comm S N) n]
  ext x; simp only [Set.mem_iUnion, Set.mem_union, Set.mem_mul, mem_setPowLe]
  constructor
  · rintro ⟨k, hk, a, ha, b, hb, rfl⟩
    by_cases hkn : k = n
    · subst hkn; simp only [Nat.sub_self, pow_zero, Set.mem_one] at hb
      subst hb; exact Or.inl (by simpa using ha)
    · have hne : n - k ≠ 0 := Nat.sub_ne_zero_of_lt (lt_of_le_of_ne hk hkn)
      rw [coe_set_pow hne N] at hb
      exact Or.inr ⟨a, ⟨k, by omega, ha⟩, b, hb, rfl⟩
  · rintro (hx | ⟨a, ⟨k, hk, ha⟩, b, hb, rfl⟩)
    · exact ⟨n, le_rfl, x, hx, 1, by simp, mul_one x⟩
    · have hkn : k < n := by omega
      exact ⟨k, le_of_lt hkn, a, ha, b, by rwa [coe_set_pow (Nat.sub_ne_zero_of_lt hkn) N], rfl⟩

/-! ### Unions and intersections under multiplication, conjugation, and inversion (Part 3) -/

/-- Pointwise multiplication distributes over indexed unions in both arguments. -/
theorem iUnion_mul_iUnion {ι κ : Type*} (S : ι → Set G) (T : κ → Set G) :
    (⋃ i, S i) * (⋃ j, T j) = ⋃ p : ι × κ, S p.1 * T p.2 := by
  rw [Set.iUnion_mul]; ext x; simp [Set.mul_iUnion]

/-- Right set conjugation distributes over indexed unions in both arguments. -/
theorem conjSet_iUnion {ι κ : Type*} (S : ι → Set G) (T : κ → Set G) :
    conjSet (⋃ i, S i) (⋃ j, T j) = ⋃ p : ι × κ, conjSet (S p.1) (T p.2) := by
  ext y; simp only [mem_conjSet, Set.mem_iUnion, Prod.exists]
  exact ⟨fun ⟨x, ⟨i, hi⟩, a, ⟨j, hj⟩, h⟩ ↦ ⟨i, j, x, hi, a, hj, h⟩,
    fun ⟨i, j, x, hi, a, hj, h⟩ ↦ ⟨x, ⟨i, hi⟩, a, ⟨j, hj⟩, h⟩⟩

/-- Right set conjugation of an indexed intersection is contained in the intersection of
conjugates. -/
theorem conjSet_iInter_subset {ι : Type*} (S : ι → Set G) (T : Set G) :
    conjSet (⋂ i, S i) T ⊆ ⋂ i, conjSet (S i) T := by
  rintro _ ⟨x, hx, a, ha, rfl⟩; rw [Set.mem_iInter] at hx ⊢
  exact fun i ↦ ⟨x, hx i, a, ha, rfl⟩

/-! ### Identities for powers, cumulative powers, and conjugation (Part 4) -/

/-- `S^\infty * S^\infty = S^\infty`. -/
theorem setPowInf_mul_self (S : Set G) : setPowInf S * setPowInf S = setPowInf S := by
  ext z; simp only [Set.mem_mul, mem_setPowInf]
  exact ⟨fun ⟨_, ⟨k, hk⟩, _, ⟨l, hl⟩, hz⟩ ↦
      ⟨k + l, by rw [pow_add, ← hz]; exact Set.mul_mem_mul hk hl⟩,
    fun ⟨n, hn⟩ ↦ ⟨z, ⟨n, hn⟩, 1, ⟨0, by simp⟩, mul_one z⟩⟩

/-- Inversion commutes with finite powers: `(S^n)⁻¹ = (S⁻¹)^n`. -/
theorem set_pow_inv (S : Set G) (n : ℕ) : (S ^ n)⁻¹ = S⁻¹ ^ n := (inv_pow S n).symm

/-- Inversion commutes with cumulative powers: `(S^{\le n})⁻¹ = (S⁻¹)^{\le n}`. -/
theorem setPowLe_inv (S : Set G) (n : ℕ) : (setPowLe S n)⁻¹ = setPowLe S⁻¹ n := by
  ext x; simp [setPowLe, inv_pow]

/-- Inversion commutes with infinite powers: `(S^\infty)⁻¹ = (S⁻¹)^\infty`. -/
theorem setPowInf_inv (S : Set G) : (setPowInf S)⁻¹ = setPowInf S⁻¹ := by
  ext x; simp [setPowInf, inv_pow]

/-- Monotonicity of `setPowLe` in the set argument. -/
theorem setPowLe_mono_left {S T : Set G} (h : S ⊆ T) (n : ℕ) : setPowLe S n ⊆ setPowLe T n :=
  fun _ hx ↦ let ⟨k, hk, hxk⟩ := mem_setPowLe.mp hx
    mem_setPowLe.mpr ⟨k, hk, Set.pow_subset_pow_left h hxk⟩

/-- Monotonicity of `setPowLe` in the exponent argument. -/
theorem setPowLe_mono_right (S : Set G) {m n : ℕ} (h : m ≤ n) : setPowLe S m ⊆ setPowLe S n :=
  fun _ hx ↦ let ⟨k, hk, hxk⟩ := mem_setPowLe.mp hx
    mem_setPowLe.mpr ⟨k, le_trans hk h, hxk⟩

/-- `S^{\le 0} = {1}`. -/
@[simp, grind =]
theorem setPowLe_zero (S : Set G) : setPowLe S 0 = {1} := by ext x; simp [setPowLe]

/-- `1 ∈ S^{\le n}` for all `n`. -/
theorem one_mem_setPowLe (S : Set G) (n : ℕ) : (1 : G) ∈ setPowLe S n :=
  mem_setPowLe.mpr ⟨0, Nat.zero_le n, by simp⟩

/-- `S^k ⊆ S^{\le n}` whenever `k ≤ n`. -/
theorem pow_subset_setPowLe {S : Set G} {k n : ℕ} (h : k ≤ n) : S ^ k ⊆ setPowLe S n :=
  fun _ hx ↦ mem_setPowLe.mpr ⟨k, h, hx⟩

/-- `S^{\le m} * S^{\le n} = S^{\le m + n}`. -/
theorem setPowLe_mul (S : Set G) (m n : ℕ) :
    setPowLe S m * setPowLe S n = setPowLe S (m + n) := by
  ext z; simp only [Set.mem_mul, mem_setPowLe]
  constructor
  · rintro ⟨x, ⟨k, hk, hxk⟩, y, ⟨l, hl, hyl⟩, rfl⟩
    exact ⟨k + l, Nat.add_le_add hk hl, by rw [pow_add]; exact Set.mul_mem_mul hxk hyl⟩
  · rintro ⟨r, hr, hxr⟩
    by_cases hrm : r ≤ m
    · exact ⟨z, ⟨r, hrm, hxr⟩, 1, ⟨0, Nat.zero_le n, by simp⟩, mul_one z⟩
    · rw [← Nat.add_sub_cancel' (le_of_not_ge hrm), pow_add] at hxr
      rcases Set.mem_mul.mp hxr with ⟨x, hx, y, hy, rfl⟩
      exact ⟨x, ⟨m, le_rfl, hx⟩, y, ⟨r - m, by omega, hy⟩, rfl⟩

/-- `(S^{\le m})^n = S^{\le m * n}`. -/
theorem setPowLe_pow (S : Set G) (m : ℕ) : ∀ n : ℕ, (setPowLe S m) ^ n = setPowLe S (m * n)
  | 0 => by simp [Set.singleton_one]
  | n + 1 => by rw [pow_succ, setPowLe_pow S m n, setPowLe_mul, Nat.mul_succ]

/-- `(S^{\le m})^{\le n} ⊆ S^{\le m * n}`. -/
theorem setPowLe_setPowLe_subset (S : Set G) (m n : ℕ) :
    setPowLe (setPowLe S m) n ⊆ setPowLe S (m * n) := by
  intro x hx; rcases mem_setPowLe.mp hx with ⟨k, hk, hxk⟩
  rw [setPowLe_pow] at hxk
  exact setPowLe_mono_right S (Nat.mul_le_mul_left m hk) hxk

/-- If `1 ∈ S`, then `S^n = S^{\le n}` for every `n : ℕ`. -/
theorem setPowLe_eq_pow_of_one_mem {S : Set G} (h1 : (1 : G) ∈ S) (n : ℕ) :
    setPowLe S n = S ^ n := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (pow_subset_setPowLe le_rfl)
  rcases mem_setPowLe.mp hx with ⟨k, hk, hxk⟩
  exact Set.pow_subset_pow_right h1 hk hxk

/-- `(S ∪ {1})^n = S^{\le n}` for every `n : ℕ`. -/
theorem insert_one_pow (S : Set G) : ∀ n : ℕ, (insert (1 : G) S) ^ n = setPowLe S n
  | 0 => by simp [Set.singleton_one]
  | n + 1 => by
    have hEq : insert (1 : G) S = setPowLe S 1 := by
      ext x; simp only [Set.mem_insert_iff, mem_setPowLe]
      constructor
      · rintro (rfl | hx)
        · exact ⟨0, Nat.zero_le 1, by simp⟩
        · exact ⟨1, le_rfl, by simpa using hx⟩
      · rintro ⟨k, hk, hxk⟩
        interval_cases k
        · exact Or.inl (by simpa using hxk)
        · exact Or.inr (by simpa using hxk)
    rw [hEq, setPowLe_pow, one_mul]

/-- `(S ∪ {1})^{\le n} = S^{\le n}` for every `n : ℕ`. -/
theorem setPowLe_insert_one (S : Set G) (n : ℕ) :
    setPowLe (insert (1 : G) S) n = setPowLe S n := by
  rw [setPowLe_eq_pow_of_one_mem (Set.mem_insert 1 S), insert_one_pow]

/-- Singleton conjugation of a union distributes: `(S ∪ T)^{a} = S^{a} ∪ T^{a}`. -/
theorem conjSet_union_singleton (S T : Set G) (a : G) :
    conjSet (S ∪ T) {a} = conjSet S {a} ∪ conjSet T {a} := by
  ext y; simp only [mem_conjSet, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, hx | hx, b, rfl, rfl⟩
    · exact Or.inl ⟨x, hx, b, rfl, rfl⟩
    · exact Or.inr ⟨x, hx, b, rfl, rfl⟩
  · rintro (⟨x, hx, b, rfl, rfl⟩ | ⟨x, hx, b, rfl, rfl⟩)
    · exact ⟨x, Or.inl hx, b, rfl, rfl⟩
    · exact ⟨x, Or.inr hx, b, rfl, rfl⟩

/-- Singleton conjugation of an intersection distributes: `(S ∩ T)^{a} = S^{a} ∩ T^{a}`. -/
theorem conjSet_inter_singleton (S T : Set G) (a : G) :
    conjSet (S ∩ T) {a} = conjSet S {a} ∩ conjSet T {a} := by
  ext y; simp only [mem_conjSet, Set.mem_inter_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, ⟨hxS, hxT⟩, b, rfl, rfl⟩
    exact ⟨⟨x, hxS, b, rfl, rfl⟩, ⟨x, hxT, b, rfl, rfl⟩⟩
  · rintro ⟨⟨x, hxS, b, hb, h1⟩, ⟨x', hxT, b', hb', h2⟩⟩
    subst hb; subst hb'
    have hxx : x = x' := mul_left_cancel (mul_right_cancel (h1.trans h2.symm))
    subst hxx; exact ⟨x, ⟨hxS, hxT⟩, b', rfl, h1⟩

/-- Singleton conjugation distributes over pointwise products: `(S * T)^{a} = S^{a} * T^{a}`. -/
theorem conjSet_mul_singleton (S T : Set G) (a : G) :
    conjSet (S * T) {a} = conjSet S {a} * conjSet T {a} := by
  ext z; simp only [mem_conjSet, Set.mem_mul, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, b, hb, rfl⟩
    subst hb
    exact ⟨b⁻¹ * x * b, ⟨x, hx, b, rfl, rfl⟩, b⁻¹ * y * b, ⟨y, hy, b, rfl, rfl⟩, by group⟩
  · rintro ⟨_, ⟨x, hx, b, hb, rfl⟩, _, ⟨y, hy, c, hc, rfl⟩, rfl⟩
    subst hb; subst hc
    exact ⟨x * y, ⟨x, hx, y, hy, rfl⟩, c, rfl, by group⟩

/-- Nested singleton conjugation: `(S^{a})^{b} = S^{a * b}`. -/
theorem conjSet_singleton_singleton (S : Set G) (a b : G) :
    conjSet (conjSet S {a}) {b} = conjSet S {a * b} := by
  rw [conjSet_conjSet, Set.singleton_mul_singleton]

/-- Singleton conjugation commutes with finite powers: `(S^n)^{a} = (S^{a})^n`. -/
theorem conjSet_pow_singleton (S : Set G) (a : G) :
    ∀ n : ℕ, conjSet (S ^ n) {a} = (conjSet S {a}) ^ n
  | 0 => by ext y; simp [mem_conjSet, eq_comm]
  | n + 1 => by rw [pow_succ, conjSet_mul_singleton, conjSet_pow_singleton S a n, pow_succ]

/-- Singleton conjugation commutes with cumulative powers: `(S^{\le n})^{a} = (S^{a})^{\le n}`. -/
theorem conjSet_setPowLe_singleton (S : Set G) (a : G) (n : ℕ) :
    conjSet (setPowLe S n) {a} = setPowLe (conjSet S {a}) n := by
  ext y; simp only [mem_conjSet, mem_setPowLe, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, ⟨k, hk, hxk⟩, b, hb, rfl⟩
    subst hb; exact ⟨k, hk, by rw [← conjSet_pow_singleton]; exact ⟨x, hxk, b, rfl, rfl⟩⟩
  · rintro ⟨k, hk, hy⟩
    rw [← conjSet_pow_singleton] at hy
    rcases hy with ⟨x, hxk, b, hb, rfl⟩
    subst hb; exact ⟨x, ⟨k, hk, hxk⟩, b, rfl, rfl⟩

/-- Singleton conjugation commutes with infinite powers: `(S^\infty)^{a} = (S^{a})^\infty`. -/
theorem conjSet_setPowInf_singleton (S : Set G) (a : G) :
    conjSet (setPowInf S) {a} = setPowInf (conjSet S {a}) := by
  ext y; simp only [mem_conjSet, mem_setPowInf, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, ⟨n, hxn⟩, b, hb, rfl⟩
    subst hb; exact ⟨n, by rw [← conjSet_pow_singleton]; exact ⟨x, hxn, b, rfl, rfl⟩⟩
  · rintro ⟨n, hy⟩
    rw [← conjSet_pow_singleton] at hy
    rcases hy with ⟨x, hxn, b, hb, rfl⟩
    subst hb; exact ⟨x, ⟨n, hxn⟩, b, rfl, rfl⟩

/-- `(S^{\le n})^T ⊆ (S^T)^{\le n}` for every `n : ℕ`. -/
theorem conjSet_setPowLe_subset (S T : Set G) (n : ℕ) :
    conjSet (setPowLe S n) T ⊆ setPowLe (conjSet S T) n := by
  rintro _ ⟨x, hx, a, ha, rfl⟩
  have h1 : a⁻¹ * x * a ∈ conjSet (setPowLe S n) {a} := ⟨x, hx, a, rfl, rfl⟩
  rw [conjSet_setPowLe_singleton] at h1
  exact setPowLe_mono_left
    (conjSet_subset_conjSet Set.Subset.rfl (Set.singleton_subset_iff.mpr ha)) n h1

/-- `(S^\infty)^T ⊆ (S^T)^\infty`. -/
theorem conjSet_setPowInf_subset (S T : Set G) :
    conjSet (setPowInf S) T ⊆ setPowInf (conjSet S T) := by
  rintro _ ⟨x, hx, a, ha, rfl⟩
  rcases mem_setPowInf.mp hx with ⟨n, hxn⟩
  have h1 : a⁻¹ * x * a ∈ setPowLe (conjSet S T) n :=
    conjSet_setPowLe_subset S T n ⟨x, mem_setPowLe.mpr ⟨n, le_rfl, hxn⟩, a, ha, rfl⟩
  rcases mem_setPowLe.mp h1 with ⟨k, -, hxk⟩
  exact mem_setPowInf.mpr ⟨k, hxk⟩

/-! ### Symmetry preservation (Part 5) -/

/-- `S^\pm` is symmetric. -/
theorem isSymmSet_symmClosure (S : Set G) : IsSymmSet (symmClosure S) := by
  rw [isSymmSet_iff, symmClosure_def, Set.union_inv, inv_inv, Set.union_comm]

/-- Symmetrization distributes over binary union: `(S ∪ T)^\pm = S^\pm ∪ T^\pm`. -/
theorem symmClosure_union (S T : Set G) :
    symmClosure (S ∪ T) = symmClosure S ∪ symmClosure T := by
  ext x; simp only [mem_symmClosure, Set.mem_union]; tauto

/-- Inverse of a symmetric set is symmetric. -/
theorem IsSymmSet.inv {S : Set G} (hS : IsSymmSet S) : IsSymmSet S⁻¹ := by
  rw [isSymmSet_iff, inv_inv, hS]

/-- Union of symmetric sets is symmetric. -/
theorem IsSymmSet.union {S T : Set G} (hS : IsSymmSet S) (hT : IsSymmSet T) :
    IsSymmSet (S ∪ T) := by rw [isSymmSet_iff, Set.union_inv, hS, hT]

/-- Intersection of symmetric sets is symmetric. -/
theorem IsSymmSet.inter {S T : Set G} (hS : IsSymmSet S) (hT : IsSymmSet T) :
    IsSymmSet (S ∩ T) := by rw [isSymmSet_iff, Set.inter_inv, hS, hT]

/-- Product of symmetric sets satisfies `(S * T)⁻¹ = T * S`. -/
theorem IsSymmSet.mul_inv {S T : Set G} (hS : IsSymmSet S) (hT : IsSymmSet T) :
    (S * T)⁻¹ = T * S := by rw [mul_inv_rev, hS, hT]

/-- Indexed intersection of symmetric sets is symmetric. -/
theorem isSymmSet_iInter {ι : Type*} {S : ι → Set G} (h : ∀ i, IsSymmSet (S i)) :
    IsSymmSet (⋂ i, S i) := by rw [isSymmSet_iff, Set.iInter_inv]; exact Set.iInter_congr h

/-! ### Conjugation-invariance preservation (Part 6) -/

/-- Left conjugation equals right conjugation by the inverted set: `{}^T S = S^{T⁻¹}`. -/
theorem leftConjSet_eq_conjSet_inv (T S : Set G) : leftConjSet T S = conjSet S T⁻¹ := by
  ext y; simp only [mem_leftConjSet, mem_conjSet, Set.mem_inv]
  exact ⟨fun ⟨a, ha, x, hx, h⟩ ↦ ⟨x, hx, a⁻¹, by simpa using ha, by rw [← h]; group⟩,
    fun ⟨x, hx, a, ha, h⟩ ↦ ⟨a⁻¹, ha, x, hx, by rw [← h]; group⟩⟩

/-- `S * T ⊆ T * S^T`. -/
theorem mul_subset_mul_conjSet (S T : Set G) : S * T ⊆ T * conjSet S T := by
  rintro _ ⟨x, hx, a, ha, rfl⟩
  exact ⟨a, ha, a⁻¹ * x * a, ⟨x, hx, a, ha, rfl⟩, by group⟩

/-- `T * S ⊆ ({}^T S) * T`. -/
theorem mul_subset_leftConjSet_mul (T S : Set G) : T * S ⊆ leftConjSet T S * T := by
  rintro _ ⟨a, ha, x, hx, rfl⟩
  exact ⟨a * x * a⁻¹, ⟨a, ha, x, hx, rfl⟩, a, ha, by group⟩

/-- `T * S ⊆ S^{T⁻¹} * T`. -/
theorem mul_subset_conjSet_inv_mul (T S : Set G) : T * S ⊆ conjSet S T⁻¹ * T := by
  rw [← leftConjSet_eq_conjSet_inv]; exact mul_subset_leftConjSet_mul T S

/-- A conjugation-invariant set `S` satisfies `S^T = S` for every nonempty `T`. -/
theorem IsConjInvSet.conjSet_eq {S T : Set G} (hS : IsConjInvSet S) (hT : T.Nonempty) :
    conjSet S T = S := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, a, -, rfl⟩; exact isConjInvSet_iff_forall_mem.mp hS x hx a
  · intro x hx; rcases hT with ⟨a, ha⟩
    exact ⟨a * x * a⁻¹, by simpa [inv_inv] using isConjInvSet_iff_forall_mem.mp hS x hx a⁻¹,
      a, ha, by group⟩

/-- A conjugation-invariant set `S` satisfies `{}^T S = S` for every nonempty `T`. -/
theorem IsConjInvSet.leftConjSet_eq {S T : Set G} (hS : IsConjInvSet S) (hT : T.Nonempty) :
    leftConjSet T S = S := by rw [leftConjSet_eq_conjSet_inv]; exact hS.conjSet_eq hT.inv

/-- A conjugation-invariant set `S` commutes pointwise with every subset `T`. -/
theorem IsConjInvSet.mul_comm {S : Set G} (hS : IsConjInvSet S) (T : Set G) : S * T = T * S := by
  by_cases hT : T.Nonempty
  · refine Set.Subset.antisymm
      ((mul_subset_mul_conjSet S T).trans (by rw [hS.conjSet_eq hT]))
      ((mul_subset_leftConjSet_mul T S).trans (by rw [hS.leftConjSet_eq hT]))
  · rw [Set.not_nonempty_iff_eq_empty.mp hT]; simp

/-- Inverse of a conjugation-invariant set is conjugation-invariant. -/
theorem IsConjInvSet.inv {S : Set G} (hS : IsConjInvSet S) : IsConjInvSet S⁻¹ := by
  rw [isConjInvSet_iff_conjClosure_eq, conjClosure_def, ← conjSet_inv, ← conjClosure_def,
    isConjInvSet_iff_conjClosure_eq.mp hS]

/-- Union of conjugation-invariant sets is conjugation-invariant. -/
theorem IsConjInvSet.union {S T : Set G} (hS : IsConjInvSet S) (hT : IsConjInvSet T) :
    IsConjInvSet (S ∪ T) := fun a ↦ by
  rw [conjSet_union_singleton]; exact Set.union_subset_union (hS a) (hT a)

/-- Intersection of conjugation-invariant sets is conjugation-invariant. -/
theorem IsConjInvSet.inter {S T : Set G} (hS : IsConjInvSet S) (hT : IsConjInvSet T) :
    IsConjInvSet (S ∩ T) := fun a ↦ by
  rw [conjSet_inter_singleton]; exact Set.inter_subset_inter (hS a) (hT a)

/-- Product of conjugation-invariant sets is conjugation-invariant. -/
theorem IsConjInvSet.mul {S T : Set G} (hS : IsConjInvSet S) (hT : IsConjInvSet T) :
    IsConjInvSet (S * T) := fun a ↦ by
  rw [conjSet_mul_singleton]; exact Set.mul_subset_mul (hS a) (hT a)

/-- Indexed intersection of conjugation-invariant sets is conjugation-invariant. -/
theorem isConjInvSet_iInter {ι : Type*} {S : ι → Set G} (h : ∀ i, IsConjInvSet (S i)) :
    IsConjInvSet (⋂ i, S i) := fun a ↦
  (conjSet_iInter_subset S {a}).trans (Set.iInter_mono fun i ↦ h i a)

/-- Inverse of a symmetric conjugation-invariant set is symmetric and conjugation-invariant. -/
theorem IsSymmConjSet.inv {S : Set G} (hS : IsSymmConjSet S) : IsSymmConjSet S⁻¹ :=
  ⟨hS.1.inv, hS.2.inv⟩

/-- Union of symmetric conjugation-invariant sets is symmetric and conjugation-invariant. -/
theorem IsSymmConjSet.union {S T : Set G} (hS : IsSymmConjSet S) (hT : IsSymmConjSet T) :
    IsSymmConjSet (S ∪ T) := ⟨hS.1.union hT.1, hS.2.union hT.2⟩

/-- Product of symmetric conjugation-invariant sets is symmetric and conjugation-invariant. -/
theorem IsSymmConjSet.mul {S T : Set G} (hS : IsSymmConjSet S) (hT : IsSymmConjSet T) :
    IsSymmConjSet (S * T) :=
  ⟨by rw [isSymmSet_iff, hS.1.mul_inv hT.1, hS.2.mul_comm T], hS.2.mul hT.2⟩

/-! ### Conjugation closure properties (Part 7) -/

/-- `C(S)` is conjugation-invariant. -/
theorem isConjInvSet_conjClosure (S : Set G) : IsConjInvSet (conjClosure S) :=
  isConjInvSet_iff_exists_conjClosure.mpr ⟨S, rfl⟩

/-- `C_S` is symmetric and conjugation-invariant. -/
theorem isSymmConjSet_symmConjClosure (S : Set G) : IsSymmConjSet (symmConjClosure S) :=
  isSymmConjSet_iff_exists_symmConjClosure.mpr ⟨S, rfl⟩

/-- `C_{S ∪ T} = C_S ∪ C_T`. -/
theorem symmConjClosure_union (S T : Set G) :
    symmConjClosure (S ∪ T) = symmConjClosure S ∪ symmConjClosure T := by
  ext y; simp only [mem_symmConjClosure, Set.mem_union]
  constructor
  · rintro ⟨x, (hx | hx) | (hx | hx), a, rfl⟩
    · exact Or.inl ⟨x, Or.inl hx, a, rfl⟩
    · exact Or.inr ⟨x, Or.inl hx, a, rfl⟩
    · exact Or.inl ⟨x, Or.inr hx, a, rfl⟩
    · exact Or.inr ⟨x, Or.inr hx, a, rfl⟩
  · rintro (⟨x, hx | hx, a, rfl⟩ | ⟨x, hx | hx, a, rfl⟩)
    · exact ⟨x, Or.inl (Or.inl hx), a, rfl⟩
    · exact ⟨x, Or.inr (Or.inl hx), a, rfl⟩
    · exact ⟨x, Or.inl (Or.inr hx), a, rfl⟩
    · exact ⟨x, Or.inr (Or.inr hx), a, rfl⟩

/-- `C_{S ∪ {1}} = C_S ∪ {1}`. -/
theorem symmConjClosure_insert_one (S : Set G) :
    symmConjClosure (insert (1 : G) S) = insert (1 : G) (symmConjClosure S) := by
  rw [Set.insert_eq, symmConjClosure_union, Set.insert_eq]
  congr 1; ext y; simp [symmConjClosure, eq_comm]

/-- If `1 ∉ S`, then `1 ∉ C_S` (equivalently `S ⊆ G \ {1} → C_S ⊆ G \ {1}`). -/
theorem one_notMem_symmConjClosure {S : Set G} (h : (1 : G) ∉ S) :
    (1 : G) ∉ symmConjClosure S := by
  rw [mem_symmConjClosure]
  rintro ⟨x, hx | hx, a, hxa⟩
  · have hx1 : x = 1 := by
      calc x = a * (a⁻¹ * x * a) * a⁻¹ := by group
        _ = a * 1 * a⁻¹ := by rw [hxa]
        _ = 1 := by group
    exact h (hx1 ▸ hx)
  · have hx1 : x = 1 := by
      calc x = a * (a⁻¹ * x * a) * a⁻¹ := by group
        _ = a * 1 * a⁻¹ := by rw [hxa]
        _ = 1 := by group
    exact h (by simpa [hx1] using hx)

/-- `S ⊆ (Set.univ \ {1}) → symmConjClosure S ⊆ (Set.univ \ {1})`. -/
theorem symmConjClosure_subset_compl_one {S : Set G} (h : S ⊆ Set.univ \ {1}) :
    symmConjClosure S ⊆ Set.univ \ {1} :=
  fun y hy ↦ ⟨Set.mem_univ y, fun hy1 ↦
    one_notMem_symmConjClosure (fun hm ↦ (h hm).2 rfl) (hy1 ▸ hy)⟩

/-! ### Submonoid, subgroup, and normal subgroup generation (Part 8) -/

/-- `S^\infty` is the carrier of the submonoid generated by `S`. -/
theorem setPowInf_eq_submonoidClosure (S : Set G) :
    setPowInf S = (Submonoid.closure S : Set G) := by
  apply Set.Subset.antisymm
  · intro x hx; rcases mem_setPowInf.mp hx with ⟨n, hxn⟩
    exact Submonoid.pow_subset Submonoid.subset_closure hxn
  · intro x hx
    refine Submonoid.closure_induction (fun y hy ↦ mem_setPowInf.mpr ⟨1, by simpa using hy⟩)
      (mem_setPowInf.mpr ⟨0, by simp⟩) (fun y z _ _ ihy ihz ↦ ?_) hx
    rw [← setPowInf_mul_self S]; exact Set.mul_mem_mul ihy ihz

/-- `Subgroup.closure S = Subgroup.closure (S^\pm)`. -/
theorem subgroupClosure_eq_symmClosure (S : Set G) :
    Subgroup.closure S = Subgroup.closure (symmClosure S) := by
  refine le_antisymm (Subgroup.closure_mono Set.subset_union_left) ?_
  rw [Subgroup.closure_le, symmClosure_def, Set.union_subset_iff]
  exact ⟨Subgroup.subset_closure, Subgroup.inv_subset_closure S⟩

/-- `(Subgroup.closure S : Set G) = (S^\pm)^\infty`. -/
theorem subgroupClosure_eq_setPowInf_symmClosure (S : Set G) :
    (Subgroup.closure S : Set G) = setPowInf (symmClosure S) := by
  rw [setPowInf_eq_submonoidClosure, symmClosure_def, ← Subgroup.closure_toSubmonoid,
    Subgroup.coe_toSubmonoid]

/-- `conjClosure S` coincides with Mathlib's `conjugatesOfSet S`. -/
theorem conjClosure_eq_conjugatesOfSet (S : Set G) :
    conjClosure S = _root_.Group.conjugatesOfSet S := by
  ext y; simp only [mem_conjClosure, _root_.Group.mem_conjugatesOfSet_iff, isConj_iff]
  exact ⟨fun ⟨x, hx, a, h⟩ ↦ ⟨x, hx, a⁻¹, by rw [← h]; group⟩,
    fun ⟨x, hx, a, h⟩ ↦ ⟨x, hx, a⁻¹, by rw [← h]; group⟩⟩

/-- `Subgroup.normalClosure S = Subgroup.closure (C(S))`. -/
theorem normalClosure_eq_closure_conjClosure (S : Set G) :
    Subgroup.normalClosure S = Subgroup.closure (conjClosure S) := by
  rw [conjClosure_eq_conjugatesOfSet]; rfl

/-- `(Subgroup.normalClosure S : Set G) = (C_S)^\infty`. -/
theorem normalClosure_eq_setPowInf_symmConjClosure (S : Set G) :
    (Subgroup.normalClosure S : Set G) = setPowInf (symmConjClosure S) := by
  rw [normalClosure_eq_closure_conjClosure, subgroupClosure_eq_setPowInf_symmClosure,
    symmConjClosure_eq_symmClosure_conjClosure]

/-- Empty-set degeneracies: `∅^0 = ∅^\infty = ⟨∅⟩ = ⟨⟨∅⟩⟩ = {1}`. -/
theorem empty_pow_zero_eq_setPowInf_eq_closures :
    (∅ : Set G) ^ 0 = {1} ∧ setPowInf (∅ : Set G) = {1} ∧
      (Subgroup.closure (∅ : Set G) : Set G) = {1} ∧
      (Subgroup.normalClosure (∅ : Set G) : Set G) = {1} := by
  refine ⟨by simp [Set.singleton_one], ?_, by simp, by simp⟩
  ext x; simp only [mem_setPowInf, Set.mem_singleton_iff]
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun h ↦ ⟨0, by simp [h]⟩⟩
  cases n with
  | zero => simpa using hn
  | succ n => simp [Set.empty_pow] at hn

end FactFormula

section HomomorphismIdentities

variable {G H : Type*} [Group G] [Group H]

/-! ### Direct image identities under group homomorphisms (Fact 4.1 [I]) -/

/-- Direct image of right set conjugation under a group homomorphism. -/
theorem image_conjSet (f : G →* H) (A B : Set G) :
    f '' conjSet A B = conjSet (f '' A) (f '' B) := by
  ext y; simp only [Set.mem_image, mem_conjSet]
  constructor
  · rintro ⟨_, ⟨x, hx, a, ha, rfl⟩, rfl⟩
    exact ⟨f x, ⟨x, hx, rfl⟩, f a, ⟨a, ha, rfl⟩, by simp⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a⁻¹ * x * a, ⟨x, hx, a, ha, rfl⟩, by simp⟩

/-- Direct image of cumulative powers under a homomorphism:
`f '' S^{\le n} = (f '' S)^{\le n}`. -/
theorem image_setPowLe (f : G →* H) (S : Set G) (n : ℕ) :
    f '' setPowLe S n = setPowLe (f '' S) n := by
  ext y; simp only [Set.mem_image, mem_setPowLe]
  constructor
  · rintro ⟨x, ⟨k, hk, hxk⟩, rfl⟩
    exact ⟨k, hk, by rw [← Set.image_pow]; exact ⟨x, hxk, rfl⟩⟩
  · rintro ⟨k, hk, hy⟩
    rw [← Set.image_pow] at hy; rcases hy with ⟨x, hxk, rfl⟩
    exact ⟨x, ⟨k, hk, hxk⟩, rfl⟩

/-- Direct image of infinite powers under a homomorphism:
`f '' S^\infty = (f '' S)^\infty`. -/
theorem image_setPowInf (f : G →* H) (S : Set G) : f '' setPowInf S = setPowInf (f '' S) := by
  ext y; simp only [Set.mem_image, mem_setPowInf]
  constructor
  · rintro ⟨x, ⟨n, hxn⟩, rfl⟩
    exact ⟨n, by rw [← Set.image_pow]; exact ⟨x, hxn, rfl⟩⟩
  · rintro ⟨n, hy⟩
    rw [← Set.image_pow] at hy; rcases hy with ⟨x, hxn, rfl⟩
    exact ⟨x, ⟨n, hxn⟩, rfl⟩

/-- Direct image of symmetrization under a group homomorphism. -/
theorem image_symmClosure (f : G →* H) (A : Set G) :
    f '' symmClosure A = symmClosure (f '' A) := by
  rw [symmClosure_def, Set.image_union, Set.image_inv, symmClosure_def]

/-- Direct image of conjugation closure under a surjective group homomorphism. -/
theorem image_conjClosure_of_surjective {f : G →* H} (hf : Function.Surjective f) (A : Set G) :
    f '' conjClosure A = conjClosure (f '' A) := by
  rw [conjClosure_def, image_conjSet, Set.image_univ, hf.range_eq, conjClosure_def]

/-- Direct image of symmetrized conjugation closure under a surjective group homomorphism. -/
theorem image_symmConjClosure_of_surjective {f : G →* H} (hf : Function.Surjective f)
    (A : Set G) : f '' symmConjClosure A = symmConjClosure (f '' A) := by
  rw [symmConjClosure_def, image_conjClosure_of_surjective hf, image_symmClosure,
    symmConjClosure_def]

/-- Homomorphism preserves membership in `S''(G)`. -/
theorem image_mem_subsetsWithOne {f : G →* H} {S : Set G} (hS : S ∈ subsetsWithOne G) :
    f '' S ∈ subsetsWithOne H := ⟨1, hS, map_one f⟩

/-- Surjective homomorphism preserves generating sets (`g`). -/
theorem image_isGenSet_of_surjective {f : G →* H} (hf : Function.Surjective f) {S : Set G}
    (hS : IsGenSet S) : IsGenSet (f '' S) := by
  rw [isGenSet_iff, ← image_setPowInf, hS, Set.image_univ, hf.range_eq]

/-- Group homomorphism preserves symmetric sets (`s`). -/
theorem image_isSymmSet (f : G →* H) {S : Set G} (hS : IsSymmSet S) : IsSymmSet (f '' S) := by
  rw [isSymmSet_iff, ← Set.image_inv, hS]

/-- Surjective homomorphism preserves conjugation-invariant sets (`c`). -/
theorem image_isConjInvSet_of_surjective {f : G →* H} (hf : Function.Surjective f) {S : Set G}
    (hS : IsConjInvSet S) : IsConjInvSet (f '' S) := by
  rw [isConjInvSet_iff_conjClosure_eq, ← image_conjClosure_of_surjective hf,
    isConjInvSet_iff_conjClosure_eq.mp hS]

/-- Surjective homomorphism preserves finitely normally generated conjugation sets (`fc`). -/
theorem image_isFinConjSet_of_surjective {f : G →* H} (hf : Function.Surjective f) {S : Set G}
    (hS : IsFinConjSet S) : IsFinConjSet (f '' S) := by
  rcases hS with ⟨A, hA, rfl⟩
  exact ⟨f '' A, hA.image f, image_conjClosure_of_surjective hf A⟩

/-- Surjective homomorphism preserves `fg` sets. -/
theorem image_isFGSet_of_surjective {f : G →* H} (hf : Function.Surjective f) {S : Set G}
    (hS : IsFGSet S) : IsFGSet (f '' S) :=
  ⟨image_isGenSet_of_surjective hf hS.1, image_isSymmSet f hS.2.1, hS.2.2.image f⟩

/-- Surjective homomorphism preserves `ng` sets. -/
theorem image_isNGSet_of_surjective {f : G →* H} (hf : Function.Surjective f) {S : Set G}
    (hS : IsNGSet S) : IsNGSet (f '' S) :=
  ⟨image_isGenSet_of_surjective hf hS.1, image_isSymmSet f hS.2.1,
    image_isConjInvSet_of_surjective hf hS.2.2⟩

/-- Surjective homomorphism preserves `nfg` sets. -/
theorem image_isNFGSet_of_surjective {f : G →* H} (hf : Function.Surjective f) {S : Set G}
    (hS : IsNFGSet S) : IsNFGSet (f '' S) :=
  ⟨image_isGenSet_of_surjective hf hS.1, image_isSymmSet f hS.2.1,
    image_isFinConjSet_of_surjective hf hS.2.2⟩

/-! ### Preimage identities under surjective group homomorphisms (Fact 4.1 [II]) -/

/-- `f⁻¹'(A) * ker f = f⁻¹'(A)` for any homomorphism `f` and subset `A ⊆ H`. -/
theorem preimage_mul_ker (f : G →* H) (A : Set H) : (f ⁻¹' A) * (f.ker : Set G) = f ⁻¹' A := by
  ext z; simp only [Set.mem_mul, Set.mem_preimage, SetLike.mem_coe, MonoidHom.mem_ker]
  exact ⟨fun ⟨_, hx, _, hk, hz⟩ ↦ by simpa [← hz, map_mul, hk] using hx,
    fun hz ↦ ⟨z, hz, 1, map_one f, mul_one z⟩⟩

/-- For a surjective homomorphism `f`, `f⁻¹'(A * B) = f⁻¹'(A) * f⁻¹'(B)`. -/
theorem preimage_mul_of_surjective {f : G →* H} (hf : Function.Surjective f) (A B : Set H) :
    f ⁻¹' (A * B) = (f ⁻¹' A) * (f ⁻¹' B) := by
  apply Set.Subset.antisymm _ (Set.preimage_mul_preimage_subset f)
  rintro z ⟨a, ha, b, hb, hfab⟩
  rcases hf a with ⟨x, rfl⟩
  refine ⟨x, ha, x⁻¹ * z, ?_, mul_inv_cancel_left x z⟩
  change f (x⁻¹ * z) ∈ B
  have hfz : f (x⁻¹ * z) = b := by rw [map_mul, map_inv, ← hfab]; group
  rwa [hfz]

/-- For a surjective homomorphism `f` and a nonempty list `L`,
`f⁻¹'(L.prod) = (L.map (f ⁻¹' ·)).prod`. -/
theorem preimage_list_prod_of_surjective {f : G →* H} (hf : Function.Surjective f) :
    ∀ {L : List (Set H)}, L ≠ [] → f ⁻¹' L.prod = (L.map (fun A ↦ f ⁻¹' A)).prod
  | [], h => (h rfl).elim
  | [A], _ => by simp
  | A :: B :: L, _ => by
    rw [List.prod_cons, preimage_mul_of_surjective hf,
      preimage_list_prod_of_surjective hf (List.cons_ne_nil B L)]
    simp

/-- For a surjective homomorphism `f` and `n ≥ 1`, `f⁻¹'(S^n) = (f⁻¹'(S))^n`. -/
theorem preimage_pow_of_surjective {f : G →* H} (hf : Function.Surjective f) (S : Set H) :
    ∀ {n : ℕ}, 1 ≤ n → f ⁻¹' (S ^ n) = (f ⁻¹' S) ^ n := by
  intro n hn; induction n with
  | zero => exact (Nat.not_succ_le_zero 0 hn).elim
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      rw [pow_succ, preimage_mul_of_surjective hf, ih (Nat.succ_le_succ (Nat.zero_le m)),
        ← pow_succ]

/-- For a surjective homomorphism `f` and `n : ℕ`, `f⁻¹'(S^{\le n}) = (f⁻¹'(S))^{\le n} ∪ ker f`. -/
theorem preimage_setPowLe_of_surjective {f : G →* H} (hf : Function.Surjective f)
    (S : Set H) (n : ℕ) : f ⁻¹' setPowLe S n = setPowLe (f ⁻¹' S) n ∪ (f.ker : Set G) := by
  ext x
  simp only [Set.mem_preimage, mem_setPowLe, Set.mem_union, SetLike.mem_coe, MonoidHom.mem_ker]
  constructor
  · rintro ⟨k, hk, hxk⟩
    cases k with
    | zero => exact Or.inr (by simpa using hxk)
    | succ m =>
      refine Or.inl ⟨m + 1, hk, ?_⟩
      rwa [← preimage_pow_of_surjective hf S (Nat.succ_le_succ (Nat.zero_le m))]
  · rintro (⟨k, hk, hxk⟩ | hk)
    · exact ⟨k, hk, Set.preimage_pow_subset f S k hxk⟩
    · exact ⟨0, Nat.zero_le n, by simpa using hk⟩

/-- At `n = 0`, `f⁻¹'(S^{\le 0}) = ker f`. -/
theorem preimage_setPowLe_zero (f : G →* H) (S : Set H) :
    f ⁻¹' setPowLe S 0 = (f.ker : Set G) := by ext x; simp [MonoidHom.mem_ker]

/-- For a surjective homomorphism `f` and `n ≥ 1`,
`f⁻¹'(S^{\le n}) = (f⁻¹'(S) ∪ ker f)^{\le n}`. -/
theorem preimage_setPowLe_eq_union_ker_of_surjective {f : G →* H} (hf : Function.Surjective f)
    (S : Set H) {n : ℕ} (hn : 1 ≤ n) :
    f ⁻¹' setPowLe S n = setPowLe (f ⁻¹' S ∪ (f.ker : Set G)) n := by
  rw [preimage_setPowLe_of_surjective hf S n]
  have h1 : (1 : G) ∈ f ⁻¹' S ∪ (f.ker : Set G) := Or.inr f.ker.one_mem
  rw [setPowLe_eq_pow_of_one_mem h1, union_normalSubgroup_pow (f ⁻¹' S) f.ker hn]
  ext x; simp only [Set.mem_union, mem_setPowLe, Set.mem_mul, SetLike.mem_coe, MonoidHom.mem_ker]
  constructor
  · rintro (⟨k, hk, hxk⟩ | hx)
    · by_cases hkn : k = n
      · subst hkn; exact Or.inl hxk
      · exact Or.inr ⟨x, ⟨k, by omega, hxk⟩, 1, map_one f, mul_one x⟩
    · exact Or.inr ⟨1, ⟨0, Nat.zero_le _, by simp⟩, x, hx, one_mul x⟩
  · rintro (hx | ⟨a, ⟨k, hk, hak⟩, b, hb, rfl⟩)
    · exact Or.inl ⟨n, le_rfl, hx⟩
    · cases k with
      | zero =>
        simp only [pow_zero, Set.mem_one] at hak; subst hak
        exact Or.inr (by simpa using hb)
      | succ m =>
        refine Or.inl ⟨m + 1, by omega, ?_⟩
        rw [← preimage_pow_of_surjective hf S (Nat.succ_le_succ (Nat.zero_le m))]
        have ha' : f a ∈ S ^ (m + 1) := Set.preimage_pow_subset f S (m + 1) hak
        change f (a * b) ∈ S ^ (m + 1)
        simpa [map_mul, hb] using ha'

/-- For a surjective homomorphism `f` and any `n : ℕ`,
`f⁻¹'(A * S^{\le n}) = f⁻¹'(A) * (f⁻¹'(S))^{\le n}`. -/
theorem preimage_mul_setPowLe_of_surjective {f : G →* H} (hf : Function.Surjective f)
    (A S : Set H) (n : ℕ) :
    f ⁻¹' (A * setPowLe S n) = (f ⁻¹' A) * setPowLe (f ⁻¹' S) n := by
  rw [preimage_mul_of_surjective hf, preimage_setPowLe_of_surjective hf, Set.mul_union,
    preimage_mul_ker]
  exact Set.union_eq_left.mpr (Set.subset_mul_left (f ⁻¹' A) (one_mem_setPowLe (f ⁻¹' S) n))

/-- Preimage commutes with inversion for any group homomorphism: `f⁻¹'(S⁻¹) = (f⁻¹'(S))⁻¹`. -/
theorem preimage_inv (f : G →* H) (S : Set H) : f ⁻¹' S⁻¹ = (f ⁻¹' S)⁻¹ := by ext x; simp

/-- For a surjective homomorphism `f`, `f⁻¹'(S^\infty) = (f⁻¹'(S))^\infty ∪ ker f`. -/
theorem preimage_setPowInf_of_surjective {f : G →* H} (hf : Function.Surjective f) (S : Set H) :
    f ⁻¹' setPowInf S = setPowInf (f ⁻¹' S) ∪ (f.ker : Set G) := by
  ext x
  simp only [Set.mem_preimage, mem_setPowInf, Set.mem_union, SetLike.mem_coe, MonoidHom.mem_ker]
  constructor
  · rintro ⟨n, hxn⟩
    cases n with
    | zero => exact Or.inr (by simpa using hxn)
    | succ m =>
      refine Or.inl ⟨m + 1, ?_⟩
      rwa [← preimage_pow_of_surjective hf S (Nat.succ_le_succ (Nat.zero_le m))]
  · rintro (⟨n, hxn⟩ | hx)
    · exact ⟨n, Set.preimage_pow_subset f S n hxn⟩
    · exact ⟨0, by simpa using hx⟩

end HomomorphismIdentities

end Group

end Papers.arxiv_2504_04184
