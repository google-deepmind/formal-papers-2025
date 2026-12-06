module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongyuan. Li, Yanlei. Gong, Lei. Yu, Yue.
   Cao, Bo. Yin, "Optional Intervals Event and Two n-ary Finitary Operations: An Algebraic
   Framework for Unifying Parallel-Serial Execution and Axiomatizing Simultaneity from an
   Epistemological Perspective", arXiv:2504.09471 (v8), https://arxiv.org/abs/2504.09471.
   Original paper copyright (c) 2025-2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.WithOne.Basic
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Set.Defs
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.NormNum

/-!
# Finite Commutative Semigroups with Absorbing Element, Reflexive Absorption, and Cayley Tables

This module formalizes finite commutative semigroups with an absorbing element `0` and reflexive
absorption `a * a = 0`, cumulative subset products `subsetProd`, the non-degeneracy cardinality
characterization `card_eq_two_pow_of_nonzero` / `card_eq_two_pow_iff_nonzero` (with necessity
witnesses `Erratum2Counterexample` and `ModUnivDisjointUnion`), the canonical free model
`DisjointUnionSemigroup n` (with extensionality `DisjointUnionSemigroup.elem_inj`), Newton's
binomial layer enumeration, and Cayley table / singleton-subtable counts
(`card_singletonTable_total`, etc.) under standard Lean axioms.

## Source correspondence

- `sections/8fullCsaDiagram/8_1_1semigroup.tex` (arXiv:2504.09471v8): Conditions 1–7 (including
  Condition 7, Non-degeneracy, formalized via `HasNonzeroSubsetProds`), cardinality `|S| = 2 ^ n`,
  Algorithm 1 (`alg:algo`), Full CSA Diagram layer counts, and singleton-subtable counts. See
  Formalization Note 2 in `README.md` regarding `Erratum2Counterexample` and
  `ModUnivDisjointUnion n`, which demonstrate the necessity of Condition 7 (added in v8).
-/

public section

namespace Papers.arxiv_2504_09471

universe u

section SemigroupAxioms

/-- A commutative semigroup with an absorbing element `0` satisfying `a * a = 0`. -/
class ReflexiveAbsorbingSemigroup (S : Type u) extends
    CommSemigroup S, SemigroupWithZero S where
  /-- Every element composed with itself yields `0`. -/
  mul_self (a : S) : a * a = 0

attribute [local simp] ReflexiveAbsorbingSemigroup.mul_self

/-- Cumulative product of `v` over `A : Finset ι`, yielding `0` on `∅` and the semigroup
product on nonempty `A`. -/
def subsetProd {S : Type u} {ι : Type*} [ReflexiveAbsorbingSemigroup S]
    (v : ι → S) (A : Finset ι) : S :=
  WithOne.unoneD 0 (∏ i ∈ A, (v i : WithOne S))

/-- Definitional unfolding of `subsetProd`. -/
theorem subsetProd_def {S : Type u} {ι : Type*} [ReflexiveAbsorbingSemigroup S]
    (v : ι → S) (A : Finset ι) :
    subsetProd v A = WithOne.unoneD 0 (∏ i ∈ A, (v i : WithOne S)) := by rfl

private theorem exists_coe_prod_withOne {S : Type u} {ι : Type*}
    [ReflexiveAbsorbingSemigroup S] (v : ι → S) :
    ∀ A : Finset ι, A.Nonempty → ∃ s : S, (∏ i ∈ A, (v i : WithOne S)) = (s : WithOne S) := by
  classical
  intro A hA
  induction A using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hA)
  | insert a s ha ih =>
      by_cases hs : s.Nonempty
      · obtain ⟨b, hb⟩ := ih hs
        exact ⟨v a * b, by rw [Finset.prod_insert ha, hb, WithOne.coe_mul]⟩
      · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        subst hse; exact ⟨v a, by simp⟩

/-- On nonempty `A`, `subsetProd v A` coerces to the `WithOne` product over `A`. -/
theorem coe_subsetProd_of_nonempty {S : Type u} {ι : Type*} [ReflexiveAbsorbingSemigroup S]
    (v : ι → S) {A : Finset ι} (hA : A.Nonempty) :
    ((subsetProd v A : S) : WithOne S) = ∏ i ∈ A, (v i : WithOne S) := by
  obtain ⟨s, hs⟩ := exists_coe_prod_withOne v A hA
  rw [subsetProd_def, hs, WithOne.unoneD_coe]

/-- The cumulative product over `∅` is `0`. -/
@[simp]
theorem subsetProd_empty {S : Type u} {ι : Type*} [ReflexiveAbsorbingSemigroup S]
    (v : ι → S) : subsetProd v ∅ = 0 := by simp [subsetProd_def]

/-- The cumulative product over `{a}` is `v a`. -/
@[simp]
theorem subsetProd_singleton {S : Type u} {ι : Type*} [ReflexiveAbsorbingSemigroup S]
    (v : ι → S) (a : ι) : subsetProd v {a} = v a := by simp [subsetProd_def]

/-- For disjoint nonempty `A` and `B`, `subsetProd v (A ∪ B) = subsetProd v A * subsetProd v B`. -/
theorem subsetProd_union_disjoint {S : Type u} {ι : Type*} [DecidableEq ι]
    [ReflexiveAbsorbingSemigroup S] (v : ι → S) {A B : Finset ι}
    (hdisj : Disjoint A B) (hA : A.Nonempty) (hB : B.Nonempty) :
    subsetProd v (A ∪ B) = subsetProd v A * subsetProd v B := by
  apply WithOne.coe_injective
  rw [coe_subsetProd_of_nonempty v (Finset.Nonempty.inl hA), Finset.prod_union hdisj,
    WithOne.coe_mul, coe_subsetProd_of_nonempty v hA, coe_subsetProd_of_nonempty v hB]

/-- Inserting `a ∉ A` into nonempty `A` multiplies `subsetProd` by `v a`. -/
theorem subsetProd_insert {S : Type u} {ι : Type*} [DecidableEq ι]
    [ReflexiveAbsorbingSemigroup S] (v : ι → S) {a : ι} {A : Finset ι}
    (ha : a ∉ A) (hA : A.Nonempty) :
    subsetProd v (insert a A) = v a * subsetProd v A := by
  have hdisj : Disjoint ({a} : Finset ι) A := Finset.disjoint_singleton_left.mpr ha
  rw [← Finset.singleton_union,
    subsetProd_union_disjoint v hdisj (Finset.singleton_nonempty a) hA, subsetProd_singleton]

/-- Whenever `A` and `B` are not disjoint, `subsetProd v A * subsetProd v B = 0`. -/
theorem subsetProd_mul_self_eq_zero_of_not_disjoint {S : Type u} {ι : Type*}
    [ReflexiveAbsorbingSemigroup S] (v : ι → S) {A B : Finset ι} (h : ¬ Disjoint A B) :
    subsetProd v A * subsetProd v B = 0 := by
  classical
  rw [Finset.disjoint_left] at h
  push Not at h
  obtain ⟨x, hxA, hxB⟩ := h
  apply WithOne.coe_injective
  rw [WithOne.coe_mul, coe_subsetProd_of_nonempty v ⟨x, hxA⟩,
    coe_subsetProd_of_nonempty v ⟨x, hxB⟩,
    ← Finset.mul_prod_erase A (fun i ↦ (v i : WithOne S)) hxA,
    ← Finset.mul_prod_erase B (fun i ↦ (v i : WithOne S)) hxB,
    mul_assoc (v x : WithOne S), mul_left_comm _ (v x : WithOne S),
    ← mul_assoc (v x : WithOne S) (v x : WithOne S),
    ← WithOne.coe_mul, ReflexiveAbsorbingSemigroup.mul_self]
  generalize (∏ i ∈ A.erase x, (v i : WithOne S)) *
      (∏ i ∈ B.erase x, (v i : WithOne S)) = r
  induction r using WithOne.cases_on with
  | one => simp
  | coe b => simp [← WithOne.coe_mul]

/-- Complete multiplication formula for `subsetProd v A * subsetProd v B`. -/
theorem subsetProd_mul_eq {S : Type u} {ι : Type*} [DecidableEq ι]
    [ReflexiveAbsorbingSemigroup S] (v : ι → S) (A B : Finset ι)
    [Decidable (Disjoint A B)] [Decidable (A.Nonempty ∧ B.Nonempty)] :
    subsetProd v A * subsetProd v B =
      if Disjoint A B then (if A.Nonempty ∧ B.Nonempty then subsetProd v (A ∪ B) else 0)
      else 0 := by
  split_ifs with hdisj hAB
  · exact (subsetProd_union_disjoint v hdisj hAB.1 hAB.2).symm
  · rw [not_and_or] at hAB
    rcases hAB with hA | hB
    · rw [Finset.not_nonempty_iff_eq_empty.mp hA, subsetProd_empty, zero_mul]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hB, subsetProd_empty, mul_zero]
  · exact subsetProd_mul_self_eq_zero_of_not_disjoint v hdisj

/-- A multiplicative map between `ReflexiveAbsorbingSemigroup`s commutes with `subsetProd` on
nonempty subsets. -/
theorem map_subsetProd_of_nonempty {S₁ S₂ : Type*}
    [ReflexiveAbsorbingSemigroup S₁] [ReflexiveAbsorbingSemigroup S₂]
    (f : S₁ → S₂) (hf : ∀ x y, f (x * y) = f x * f y) {ι : Type*}
    (v : ι → S₁) {A : Finset ι} (hA : A.Nonempty) :
    f (subsetProd v A) = subsetProd (f ∘ v) A := by
  classical
  induction A using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hA)
  | insert a s ha ih =>
      by_cases hs : s.Nonempty
      · rw [subsetProd_insert v ha hs, hf, ih hs, subsetProd_insert (f ∘ v) ha hs,
          Function.comp_apply]
      · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        subst hse; simp

/-- Every element of `S` is `0` or `subsetProd v A` for some nonempty `A : Finset (Fin n)`. -/
@[expose] def IsGeneratedBy {S : Type u} [ReflexiveAbsorbingSemigroup S] (n : ℕ)
    (v : Fin n → S) : Prop :=
  ∀ s : S, s = 0 ∨ ∃ A : Finset (Fin n), A.Nonempty ∧ subsetProd v A = s

/-- Definitional characterization of `IsGeneratedBy`. -/
theorem isGeneratedBy_iff {S : Type u} [ReflexiveAbsorbingSemigroup S] (n : ℕ) (v : Fin n → S) :
    IsGeneratedBy n v ↔
      ∀ s : S, s = 0 ∨ ∃ A : Finset (Fin n), A.Nonempty ∧ subsetProd v A = s := Iff.rfl

/-- `subsetProd v` is injective on nonempty subsets of `Fin n`. -/
@[expose] def HasSubsetUniqueness {S : Type u} [ReflexiveAbsorbingSemigroup S]
    (n : ℕ) (v : Fin n → S) : Prop :=
  Set.InjOn (subsetProd v) { A : Finset (Fin n) | A.Nonempty }

/-- Definitional characterization of `HasSubsetUniqueness`. -/
theorem hasSubsetUniqueness_iff {S : Type u} [ReflexiveAbsorbingSemigroup S]
    (n : ℕ) (v : Fin n → S) :
    HasSubsetUniqueness n v ↔
      ∀ ⦃A B : Finset (Fin n)⦄, A.Nonempty → B.Nonempty →
        subsetProd v A = subsetProd v B → A = B :=
  ⟨fun h _ _ hA hB hab ↦ h hA hB hab, fun h _ hA _ hB hab ↦ h hA hB hab⟩

/-- Every nonempty subset `A : Finset (Fin n)` has nonzero `subsetProd v A`. -/
@[expose] def HasNonzeroSubsetProds {S : Type u} [ReflexiveAbsorbingSemigroup S]
    (n : ℕ) (v : Fin n → S) : Prop :=
  ∀ A : Finset (Fin n), A.Nonempty → subsetProd v A ≠ 0

/-- Definitional characterization of `HasNonzeroSubsetProds`. -/
theorem hasNonzeroSubsetProds_iff {S : Type u} [ReflexiveAbsorbingSemigroup S]
    (n : ℕ) (v : Fin n → S) :
    HasNonzeroSubsetProds n v ↔ ∀ A : Finset (Fin n), A.Nonempty → subsetProd v A ≠ 0 := Iff.rfl

/-- All nonempty subset products are nonzero iff the full subset product is nonzero (`0 < n`). -/
theorem hasNonzeroSubsetProds_iff_univ_ne_zero {S : Type u} [ReflexiveAbsorbingSemigroup S]
    {n : ℕ} (v : Fin n → S) :
    HasNonzeroSubsetProds n v ↔ (0 < n → subsetProd v Finset.univ ≠ 0) := by
  refine ⟨fun h hn ↦ by have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; exact h _ Finset.univ_nonempty, ?_⟩
  intro h A hA
  have ⟨i, _⟩ := hA
  have hnz : subsetProd v Finset.univ ≠ 0 := h (Nat.zero_lt_of_lt i.isLt)
  by_cases hAu : A = Finset.univ
  · rwa [hAu]
  · have hAc : (Finset.univ \ A).Nonempty := Finset.sdiff_nonempty.mpr fun hsu ↦
      hAu (Finset.Subset.antisymm (Finset.subset_univ A) hsu)
    intro hzero; apply hnz
    rw [← Finset.union_sdiff_of_subset (Finset.subset_univ A),
      subsetProd_union_disjoint v disjoint_sdiff_self_right hA hAc, hzero, zero_mul]

end SemigroupAxioms

section Erratum2AndCardinality

/-- Three-element `ReflexiveAbsorbingSemigroup` counterexample (`|S| = 3 ≠ 2 ^ 2`) to `|S| = 2 ^ n`
under `IsGeneratedBy` and `HasSubsetUniqueness` alone. -/
inductive Erratum2Counterexample : Type
  | zero
  | v1
  | v2
  deriving DecidableEq

namespace Erratum2Counterexample

/-- Equivalence identifying `Erratum2Counterexample` with `Fin 3`. -/
def equivFin3 : Erratum2Counterexample ≃ Fin 3 where
  toFun | .zero => 0 | .v1 => 1 | .v2 => 2
  invFun i := match i.1 with | 0 => .zero | 1 => .v1 | _ => .v2
  left_inv x := by cases x <;> rfl
  right_inv i := by rcases i with ⟨_ | _ | _ | _, hi⟩ <;> first | rfl | omega

instance instFintype : Fintype Erratum2Counterexample := Fintype.ofEquiv (Fin 3) equivFin3.symm

/-- Exact cardinality `3` of `Erratum2Counterexample`. -/
theorem card_eq : Fintype.card Erratum2Counterexample = 3 := by
  rw [Fintype.card_congr equivFin3, Fintype.card_fin]

instance instZero : Zero Erratum2Counterexample := ⟨.zero⟩
instance instMul : Mul Erratum2Counterexample := ⟨fun _ _ ↦ .zero⟩

@[simp] theorem zero_def : (0 : Erratum2Counterexample) = .zero := rfl
@[simp] theorem mul_def (a b : Erratum2Counterexample) : a * b = .zero := rfl

instance instReflexiveAbsorbingSemigroup :
    ReflexiveAbsorbingSemigroup Erratum2Counterexample where
  mul_assoc _ _ _ := rfl
  mul_comm _ _ := rfl
  zero_mul _ := rfl
  mul_zero _ := rfl
  mul_self _ := rfl

end Erratum2Counterexample

/-- Two canonical generators of `Erratum2Counterexample`. -/
def gen2 : Fin 2 → Erratum2Counterexample | 0 => .v1 | 1 => .v2

@[simp] theorem gen2_zero : gen2 0 = .v1 := by rfl
@[simp] theorem gen2_one : gen2 1 = .v2 := by rfl

/-- `Erratum2Counterexample` is generated by `gen2`. -/
theorem erratum2_generated : IsGeneratedBy 2 gen2 := fun s ↦ by
  cases s with
  | zero => exact Or.inl rfl
  | v1 => exact Or.inr ⟨{0}, Finset.singleton_nonempty 0, by simp⟩
  | v2 => exact Or.inr ⟨{1}, Finset.singleton_nonempty 1, by simp⟩

private theorem nonempty_fin2_cases (A : Finset (Fin 2)) (hA : A.Nonempty) :
    A = {0} ∨ A = {1} ∨ A = {0, 1} := by
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by
    rcases x with ⟨_ | _ | _, _⟩ <;> [exact Or.inl rfl; exact Or.inr rfl; omega]
  by_cases h0 : (0 : Fin 2) ∈ A <;> by_cases h1 : (1 : Fin 2) ∈ A
  · right; right; ext x; rcases hfin2 x with rfl | rfl <;> simp [h0, h1]
  · left; ext x; rcases hfin2 x with rfl | rfl <;> simp [h0, h1]
  · right; left; ext x; rcases hfin2 x with rfl | rfl <;> simp [h0, h1]
  · exfalso; obtain ⟨x, hx⟩ := hA; rcases hfin2 x with rfl | rfl <;> contradiction

private theorem subsetProd_gen2_pair : subsetProd gen2 {0, 1} = 0 := by
  have hdisj : Disjoint ({0} : Finset (Fin 2)) {1} := by simp
  have hunion : ({0, 1} : Finset (Fin 2)) = {0} ∪ {1} := by
    ext x; rcases x with ⟨_ | _ | _, _⟩ <;> [simp; simp; omega]
  rw [hunion, subsetProd_union_disjoint gen2 hdisj (Finset.singleton_nonempty 0)
    (Finset.singleton_nonempty 1)]; rfl

/-- `gen2` satisfies `HasSubsetUniqueness` on `{0}`, `{1}`, and `{0, 1}`. -/
theorem erratum2_unique : HasSubsetUniqueness 2 gen2 := by
  intro A hA B hB hab
  rcases nonempty_fin2_cases A hA with rfl | rfl | rfl <;>
    rcases nonempty_fin2_cases B hB with rfl | rfl | rfl <;>
    simp only [subsetProd_singleton, gen2_zero, gen2_one, subsetProd_gen2_pair,
      Erratum2Counterexample.zero_def] at hab <;> first | rfl | cases hab

/-- `Erratum2Counterexample` does not have cardinality `2 ^ 2 = 4`. -/
theorem erratum2_card_ne : Fintype.card Erratum2Counterexample ≠ 2 ^ 2 := by
  rw [Erratum2Counterexample.card_eq]; norm_num

/-- Every semigroup generated by `n` elements has cardinality at most `2 ^ n`. -/
theorem card_le_two_pow_of_generated {S : Type u} [Fintype S] [ReflexiveAbsorbingSemigroup S]
    {n : ℕ} (v : Fin n → S) (hgen : IsGeneratedBy n v) : Fintype.card S ≤ 2 ^ n := by
  have hsurj : Function.Surjective (subsetProd v) := fun s ↦ by
    rcases hgen s with rfl | ⟨A, _, hA⟩
    · exact ⟨∅, subsetProd_empty v⟩
    · exact ⟨A, hA⟩
  calc Fintype.card S ≤ Fintype.card (Finset (Fin n)) := Fintype.card_le_of_surjective _ hsurj
    _ = 2 ^ n := by rw [Fintype.card_finset, Fintype.card_fin]

/-- If `IsGeneratedBy n v` holds and some nonempty subset product vanishes, then
`Fintype.card S < 2 ^ n`. -/
theorem card_lt_two_pow_of_not_nonzero {S : Type u} [Fintype S] [ReflexiveAbsorbingSemigroup S]
    {n : ℕ} (v : Fin n → S) (hgen : IsGeneratedBy n v) (hnz : ¬ HasNonzeroSubsetProds n v) :
    Fintype.card S < 2 ^ n := by
  rw [HasNonzeroSubsetProds] at hnz; push Not at hnz
  obtain ⟨A, hAne, hA0⟩ := hnz
  have hAne_empty : (∅ : Finset (Fin n)) ≠ A := fun h ↦ Finset.not_nonempty_empty (h ▸ hAne)
  have hsurj : Function.Surjective
      (fun B : { B : Finset (Fin n) // B ≠ A } ↦ subsetProd v B.1) := fun s ↦ by
    rcases hgen s with rfl | ⟨B, _, hB⟩
    · exact ⟨⟨∅, hAne_empty⟩, subsetProd_empty v⟩
    · by_cases hBA : B = A
      · subst hBA; exact ⟨⟨∅, hAne_empty⟩, by dsimp only; rw [subsetProd_empty, ← hA0, hB]⟩
      · exact ⟨⟨B, hBA⟩, hB⟩
  have hcard_sub : Fintype.card { B : Finset (Fin n) // B ≠ A } = 2 ^ n - 1 := by
    classical
    rw [Fintype.card_subtype_compl (p := fun B : Finset (Fin n) ↦ B = A),
      Fintype.card_subtype_eq, Fintype.card_finset, Fintype.card_fin]
  have hle : Fintype.card S ≤ 2 ^ n - 1 := by
    rw [← hcard_sub]; exact Fintype.card_le_of_surjective _ hsurj
  have hpos : 0 < 2 ^ n := pow_pos (by norm_num) n
  omega

/-- Sharp repaired cardinality theorem: under generation, subset uniqueness, and nonzero nonempty
subset products, `Fintype.card S = 2 ^ n`. -/
theorem card_eq_two_pow_of_nonzero {S : Type u} [Fintype S] [ReflexiveAbsorbingSemigroup S]
    {n : ℕ} (v : Fin n → S) (hgen : IsGeneratedBy n v)
    (huniq : HasSubsetUniqueness n v) (hnz : HasNonzeroSubsetProds n v) :
    Fintype.card S = 2 ^ n := by
  have hinj : Function.Injective (subsetProd v) := fun A B hab ↦ by
    by_cases hA : A.Nonempty <;> by_cases hB : B.Nonempty
    · exact huniq hA hB hab
    · rw [Finset.not_nonempty_iff_eq_empty.mp hB, subsetProd_empty] at hab
      exact False.elim (hnz A hA hab)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hA, subsetProd_empty] at hab
      exact False.elim (hnz B hB hab.symm)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hA, Finset.not_nonempty_iff_eq_empty.mp hB]
  have hsurj : Function.Surjective (subsetProd v) := fun s ↦ by
    rcases hgen s with rfl | ⟨A, _, hA⟩
    · exact ⟨∅, subsetProd_empty v⟩
    · exact ⟨A, hA⟩
  rw [← Fintype.card_congr (Equiv.ofBijective (subsetProd v) ⟨hinj, hsurj⟩),
    Fintype.card_finset, Fintype.card_fin]

/-- Under `IsGeneratedBy n v` and `HasSubsetUniqueness n v`, `Fintype.card S = 2 ^ n` holds iff
`HasNonzeroSubsetProds n v` holds. -/
theorem card_eq_two_pow_iff_nonzero {S : Type u} [Fintype S] [ReflexiveAbsorbingSemigroup S]
    {n : ℕ} (v : Fin n → S) (hgen : IsGeneratedBy n v) (huniq : HasSubsetUniqueness n v) :
    Fintype.card S = 2 ^ n ↔ HasNonzeroSubsetProds n v :=
  ⟨fun hcard ↦ by_contra fun hnz ↦ by have := card_lt_two_pow_of_not_nonzero v hgen hnz; omega,
   fun hnz ↦ card_eq_two_pow_of_nonzero v hgen huniq hnz⟩

end Erratum2AndCardinality

section CanonicalModel

/-- The canonical free `2 ^ n`-element `ReflexiveAbsorbingSemigroup` on subsets of `Fin n`. -/
inductive DisjointUnionSemigroup (n : ℕ) : Type
  | zero
  | elem (A : Finset (Fin n)) (hA : A.Nonempty)
  deriving DecidableEq

namespace DisjointUnionSemigroup

/-- Equivalence identifying `DisjointUnionSemigroup n` with `Finset (Fin n)`. -/
def equivFinset (n : ℕ) : DisjointUnionSemigroup n ≃ Finset (Fin n) where
  toFun | .zero => ∅ | .elem A _ => A
  invFun A := if h : A ≠ ∅ then .elem A (Finset.nonempty_iff_ne_empty.mpr h) else .zero
  left_inv x := by
    cases x with | zero => simp | elem A hA => simp [Finset.nonempty_iff_ne_empty.mp hA]
  right_inv A := by by_cases h : A = ∅ <;> simp [h]

instance instFintype (n : ℕ) : Fintype (DisjointUnionSemigroup n) :=
  Fintype.ofEquiv (Finset (Fin n)) (equivFinset n).symm

/-- `DisjointUnionSemigroup n` has cardinality `2 ^ n`. -/
theorem card_eq (n : ℕ) : Fintype.card (DisjointUnionSemigroup n) = 2 ^ n := by
  rw [Fintype.card_congr (equivFinset n), Fintype.card_finset, Fintype.card_fin]

instance instZero (n : ℕ) : Zero (DisjointUnionSemigroup n) := ⟨.zero⟩
@[simp] theorem zero_def (n : ℕ) : (0 : DisjointUnionSemigroup n) = .zero := rfl

/-- Disjoint-union multiplication on `DisjointUnionSemigroup n`. -/
@[expose] def mul {n : ℕ} :
    DisjointUnionSemigroup n → DisjointUnionSemigroup n → DisjointUnionSemigroup n
  | .zero, _ => .zero
  | _, .zero => .zero
  | .elem A hA, .elem B _ =>
      if Disjoint A B then .elem (A ∪ B) (Finset.Nonempty.inl hA) else .zero

instance instMul (n : ℕ) : Mul (DisjointUnionSemigroup n) := ⟨mul⟩

@[simp] theorem mul_zero_left {n : ℕ} (x : DisjointUnionSemigroup n) : .zero * x = .zero := by
  cases x <;> rfl

@[simp] theorem mul_zero_right {n : ℕ} (x : DisjointUnionSemigroup n) : x * .zero = .zero := by
  cases x <;> rfl

@[simp] theorem elem_mul_elem {n : ℕ} {A B : Finset (Fin n)} (hA : A.Nonempty)
    (hB : B.Nonempty) :
    elem A hA * elem B hB =
      if Disjoint A B then elem (A ∪ B) (Finset.Nonempty.inl hA) else .zero := by rfl

/-- Extensional equality on `elem` constructors. -/
theorem elem_inj {n : ℕ} {A B : Finset (Fin n)} {hA : A.Nonempty} {hB : B.Nonempty} :
    elem A hA = elem B hB ↔ A = B := by simp

instance instReflexiveAbsorbingSemigroup (n : ℕ) :
    ReflexiveAbsorbingSemigroup (DisjointUnionSemigroup n) where
  mul_assoc a b c := by
    cases a with | zero => simp | elem A hA => cases b with | zero => simp | elem B hB =>
      cases c with | zero => simp | elem C hC =>
        by_cases hab : Disjoint A B <;> by_cases hbc : Disjoint B C <;>
          by_cases hac : Disjoint A C <;> simp [hab, hbc, hac, Finset.union_assoc]
  mul_comm a b := by
    cases a with | zero => simp | elem A hA => cases b with | zero => simp | elem B hB =>
      by_cases hab : Disjoint A B
      · simp [hab, hab.symm, Finset.union_comm]
      · have hba : ¬ Disjoint B A := fun h ↦ hab h.symm; simp [hab, hba]
  zero_mul := mul_zero_left
  mul_zero := mul_zero_right
  mul_self a := by
    cases a with | zero => rfl | elem A hA =>
      have hnd : ¬ Disjoint A A := fun h ↦ by
        obtain ⟨x, hx⟩ := hA; exact Finset.disjoint_left.mp h hx hx
      rw [elem_mul_elem, zero_def]; simp only [hnd, ↓reduceIte]

end DisjointUnionSemigroup

/-- Canonical singleton generator `i ↦ elem {i}` in `DisjointUnionSemigroup n`. -/
@[expose] def duGen (n : ℕ) (i : Fin n) : DisjointUnionSemigroup n :=
  .elem {i} (Finset.singleton_nonempty i)

/-- On nonempty `A`, `subsetProd (duGen n) A = .elem A hA`. -/
theorem du_subsetProd_of_nonempty {n : ℕ} {A : Finset (Fin n)} (hA : A.Nonempty) :
    subsetProd (duGen n) A = .elem A hA := by
  induction A using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hA)
  | insert a s ha ih =>
      by_cases hs : s.Nonempty
      · have hdisj : Disjoint ({a} : Finset (Fin n)) s := Finset.disjoint_singleton_left.mpr ha
        rw [subsetProd_insert (duGen n) ha hs, ih hs, duGen]
        simp only [DisjointUnionSemigroup.elem_mul_elem, hdisj, ↓reduceIte,
          Finset.singleton_union]
      · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        subst hse; simp [duGen]

/-- General evaluation of `subsetProd (duGen n) A` for arbitrary `A : Finset (Fin n)`. -/
theorem du_subsetProd {n : ℕ} (A : Finset (Fin n)) :
    subsetProd (duGen n) A = if h : A.Nonempty then .elem A h else .zero := by
  split_ifs with hA
  · exact du_subsetProd_of_nonempty hA
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA, subsetProd_empty]; rfl

/-- `duGen n` generates `DisjointUnionSemigroup n`. -/
theorem du_isGeneratedBy (n : ℕ) : IsGeneratedBy n (duGen n) := by
  intro s
  cases s with
  | zero => exact Or.inl rfl
  | elem A hA => exact Or.inr ⟨A, hA, du_subsetProd_of_nonempty hA⟩

/-- `duGen n` satisfies `HasSubsetUniqueness`. -/
theorem du_hasSubsetUniqueness (n : ℕ) : HasSubsetUniqueness n (duGen n) := by
  intro A hA B hB hab
  rw [du_subsetProd_of_nonempty hA, du_subsetProd_of_nonempty hB] at hab
  exact DisjointUnionSemigroup.elem_inj.mp hab

/-- Every nonempty subset product under `duGen n` is nonzero. -/
theorem du_hasNonzeroSubsetProds (n : ℕ) : HasNonzeroSubsetProds n (duGen n) := by
  intro A hA hzero
  rw [du_subsetProd_of_nonempty hA] at hzero
  cases hzero

/-- General `(2 ^ n - 1)`-element Erratum 2 counterexample family collapsing `Finset.univ` to
`zero`. -/
inductive ModUnivDisjointUnion (n : ℕ) : Type
  | zero
  | elem (A : Finset (Fin n)) (hA : A.Nonempty) (hU : A ≠ Finset.univ)
  deriving DecidableEq

namespace ModUnivDisjointUnion

/-- Quotient projection from `DisjointUnionSemigroup n` to `ModUnivDisjointUnion n`. -/
def ofDisjointUnion {n : ℕ} : DisjointUnionSemigroup n → ModUnivDisjointUnion n
  | .zero => .zero
  | .elem A hA => if hU : A = Finset.univ then .zero else .elem A hA hU

theorem ofDisjointUnion_surjective (n : ℕ) :
    Function.Surjective (ofDisjointUnion (n := n)) := fun y ↦ by
  cases y with
  | zero => exact ⟨.zero, rfl⟩
  | elem A hA hU => exact ⟨.elem A hA, by simp [ofDisjointUnion, hU]⟩

/-- Equivalence identifying `ModUnivDisjointUnion n` with proper nonempty subsets plus `Option`. -/
def equivOption (n : ℕ) :
    ModUnivDisjointUnion n ≃ Option { A : Finset (Fin n) // A ≠ ∅ ∧ A ≠ Finset.univ } where
  toFun | .zero => none | .elem A hA hU => some ⟨A, Finset.nonempty_iff_ne_empty.mp hA, hU⟩
  invFun | none => .zero | some ⟨A, hAne, hU⟩ => .elem A (Finset.nonempty_iff_ne_empty.mpr hAne) hU
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with _ | ⟨_, _, _⟩ <;> rfl

instance instFintype (n : ℕ) : Fintype (ModUnivDisjointUnion n) :=
  Fintype.ofEquiv _ (equivOption n).symm

/-- For `1 ≤ n`, `ModUnivDisjointUnion n` has cardinality `2 ^ n - 1`. -/
theorem card_eq (n : ℕ) (hn : 1 ≤ n) : Fintype.card (ModUnivDisjointUnion n) = 2 ^ n - 1 := by
  let e : ModUnivDisjointUnion n ≃ { A : Finset (Fin n) // A ≠ Finset.univ } :=
    { toFun := fun | .zero => ⟨∅, fun h ↦ by
          have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
          exact (Finset.univ_nonempty (α := Fin n)).ne_empty h.symm⟩ | .elem A _ hU => ⟨A, hU⟩
      invFun := fun ⟨A, hU⟩ ↦
        if h : A ≠ ∅ then .elem A (Finset.nonempty_iff_ne_empty.mpr h) hU else .zero
      left_inv := fun x ↦ by
        cases x with | zero => simp | elem A hA hU => simp [Finset.nonempty_iff_ne_empty.mp hA]
      right_inv := fun ⟨A, hU⟩ ↦ by by_cases h : A = ∅ <;> simp [h] }
  rw [Fintype.card_congr e, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
    Fintype.card_finset, Fintype.card_fin]

instance instZero (n : ℕ) : Zero (ModUnivDisjointUnion n) := ⟨.zero⟩

/-- Multiplication on `ModUnivDisjointUnion n` collapsing `A ∪ B = Finset.univ` to `zero`. -/
def mul {n : ℕ} : ModUnivDisjointUnion n → ModUnivDisjointUnion n → ModUnivDisjointUnion n
  | .zero, _ => .zero
  | _, .zero => .zero
  | .elem A hA _, .elem B _ _ =>
      if Disjoint A B then
        if hU : A ∪ B = Finset.univ then .zero else .elem (A ∪ B) (Finset.Nonempty.inl hA) hU
      else .zero

instance instMul (n : ℕ) : Mul (ModUnivDisjointUnion n) := ⟨mul⟩

@[simp] theorem mul_zero_left {n : ℕ} (x : ModUnivDisjointUnion n) : .zero * x = .zero := by
  cases x <;> rfl

@[simp] theorem mul_zero_right {n : ℕ} (x : ModUnivDisjointUnion n) : x * .zero = .zero := by
  cases x <;> rfl

theorem ofDisjointUnion_mul {n : ℕ} (x y : DisjointUnionSemigroup n) :
    ofDisjointUnion (x * y) = ofDisjointUnion x * ofDisjointUnion y := by
  cases x with
  | zero => simp [ofDisjointUnion]
  | elem A hA => cases y with
    | zero => simp [ofDisjointUnion]
    | elem B hB =>
      rw [DisjointUnionSemigroup.elem_mul_elem]
      by_cases hAu : A = Finset.univ
      · subst hAu
        have hnd : ¬ Disjoint (Finset.univ : Finset (Fin n)) B := fun h ↦ by
          obtain ⟨i, hi⟩ := hB; exact Finset.disjoint_left.mp h (Finset.mem_univ i) hi
        simp only [hnd, ↓reduceIte, ofDisjointUnion, ↓reduceDIte, mul_zero_left]
      · by_cases hBu : B = Finset.univ
        · subst hBu
          have hnd : ¬ Disjoint A (Finset.univ : Finset (Fin n)) := fun h ↦ by
            obtain ⟨i, hi⟩ := hA; exact Finset.disjoint_left.mp h hi (Finset.mem_univ i)
          simp only [hnd, ↓reduceIte, ofDisjointUnion, hAu, ↓reduceDIte, mul_zero_right]
        · by_cases hdisj : Disjoint A B
          · simp only [hdisj, ↓reduceIte, ofDisjointUnion, hAu, hBu, ↓reduceDIte]
            change (if hU : A ∪ B = Finset.univ then .zero
              else .elem (A ∪ B) (Finset.Nonempty.inl hA) hU) = mul _ _
            simp only [mul, hdisj, ↓reduceIte]
          · simp only [hdisj, ↓reduceIte, ofDisjointUnion, hAu, hBu, ↓reduceDIte]
            change .zero = mul _ _
            simp only [mul, hdisj, ↓reduceIte]

instance instReflexiveAbsorbingSemigroup (n : ℕ) :
    ReflexiveAbsorbingSemigroup (ModUnivDisjointUnion n) where
  mul_assoc a b c := by
    obtain ⟨x, rfl⟩ := ofDisjointUnion_surjective n a
    obtain ⟨y, rfl⟩ := ofDisjointUnion_surjective n b
    obtain ⟨z, rfl⟩ := ofDisjointUnion_surjective n c
    simp only [← ofDisjointUnion_mul, mul_assoc]
  mul_comm a b := by
    obtain ⟨x, rfl⟩ := ofDisjointUnion_surjective n a
    obtain ⟨y, rfl⟩ := ofDisjointUnion_surjective n b
    simp only [← ofDisjointUnion_mul, mul_comm]
  zero_mul := mul_zero_left
  mul_zero := mul_zero_right
  mul_self a := by
    obtain ⟨x, rfl⟩ := ofDisjointUnion_surjective n a
    rw [← ofDisjointUnion_mul, ReflexiveAbsorbingSemigroup.mul_self]; rfl

end ModUnivDisjointUnion

/-- Canonical generators of `ModUnivDisjointUnion n`. -/
def modUnivGen (n : ℕ) (i : Fin n) : ModUnivDisjointUnion n :=
  ModUnivDisjointUnion.ofDisjointUnion (duGen n i)

/-- Every `ModUnivDisjointUnion n` is generated by `modUnivGen n`. -/
theorem modUniv_isGeneratedBy (n : ℕ) : IsGeneratedBy n (modUnivGen n) := fun s ↦ by
  obtain ⟨x, rfl⟩ := ModUnivDisjointUnion.ofDisjointUnion_surjective n s
  rcases du_isGeneratedBy n x with rfl | ⟨A, hA, rfl⟩
  · exact Or.inl (by rfl)
  · exact Or.inr ⟨A, hA, (map_subsetProd_of_nonempty ModUnivDisjointUnion.ofDisjointUnion
      ModUnivDisjointUnion.ofDisjointUnion_mul (duGen n) hA).symm⟩

/-- `modUnivGen n` satisfies `HasSubsetUniqueness` for every `n`. -/
theorem modUniv_hasSubsetUniqueness (n : ℕ) : HasSubsetUniqueness n (modUnivGen n) := by
  intro A hA B hB hab
  change subsetProd (ModUnivDisjointUnion.ofDisjointUnion ∘ duGen n) A =
    subsetProd (ModUnivDisjointUnion.ofDisjointUnion ∘ duGen n) B at hab
  rw [← map_subsetProd_of_nonempty ModUnivDisjointUnion.ofDisjointUnion
      ModUnivDisjointUnion.ofDisjointUnion_mul (duGen n) hA,
    ← map_subsetProd_of_nonempty ModUnivDisjointUnion.ofDisjointUnion
      ModUnivDisjointUnion.ofDisjointUnion_mul (duGen n) hB,
    du_subsetProd_of_nonempty hA, du_subsetProd_of_nonempty hB] at hab
  by_cases hAu : A = Finset.univ <;> by_cases hBu : B = Finset.univ
  · rw [hAu, hBu]
  · simp only [ModUnivDisjointUnion.ofDisjointUnion, hAu, hBu, ↓reduceDIte] at hab; cases hab
  · simp only [ModUnivDisjointUnion.ofDisjointUnion, hAu, hBu, ↓reduceDIte] at hab; cases hab
  · simp only [ModUnivDisjointUnion.ofDisjointUnion, hAu, hBu, ↓reduceDIte] at hab
    cases hab; rfl

/-- For `1 ≤ n`, `ModUnivDisjointUnion n` violates `HasNonzeroSubsetProds` on `Finset.univ`. -/
theorem modUniv_not_nonzero (n : ℕ) (hn : 1 ≤ n) : ¬ HasNonzeroSubsetProds n (modUnivGen n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  intro hnz
  apply hnz Finset.univ Finset.univ_nonempty
  change subsetProd (ModUnivDisjointUnion.ofDisjointUnion ∘ duGen n) Finset.univ = .zero
  rw [← map_subsetProd_of_nonempty ModUnivDisjointUnion.ofDisjointUnion
    ModUnivDisjointUnion.ofDisjointUnion_mul (duGen n) Finset.univ_nonempty,
    du_subsetProd_of_nonempty Finset.univ_nonempty]
  simp [ModUnivDisjointUnion.ofDisjointUnion]

/-- For `1 ≤ n`, `ModUnivDisjointUnion n` has cardinality `2 ^ n - 1 ≠ 2 ^ n`. -/
theorem modUniv_card_ne (n : ℕ) (hn : 1 ≤ n) :
    Fintype.card (ModUnivDisjointUnion n) ≠ 2 ^ n := by
  rw [ModUnivDisjointUnion.card_eq n hn]
  have hpos : 0 < 2 ^ n := pow_pos (by norm_num) n
  omega

end CanonicalModel

section CayleyTableAndLayers

/-- Layer `k` in Newton's binomial enumeration of subsets of `Fin n`. -/
def layerFinsets (n k : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun A : Finset (Fin n) ↦ A.card = k)

/-- Membership characterization for `layerFinsets`. -/
@[simp]
theorem mem_layerFinsets {n k : ℕ} {A : Finset (Fin n)} :
    A ∈ layerFinsets n k ↔ A.card = k := by simp [layerFinsets]

/-- Identification of `layerFinsets n k` with `(Finset.univ : Finset (Fin n)).powersetCard k`. -/
theorem layerFinsets_eq_powersetCard (n k : ℕ) :
    layerFinsets n k = (Finset.univ : Finset (Fin n)).powersetCard k :=
  Finset.univ_filter_card_eq (α := Fin n) k

/-- The number of subsets in layer `k` is `n.choose k`. -/
theorem card_layerFinsets (n k : ℕ) : (layerFinsets n k).card = n.choose k := by
  rw [layerFinsets_eq_powersetCard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Summing layer cardinalities from `0` to `n` recovers `2 ^ n`. -/
theorem sum_card_layerFinsets (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (layerFinsets n k).card) = 2 ^ n := by
  simp_rw [card_layerFinsets]; exact Nat.sum_range_choose n

/-- The `|headers| × |headers|` Cayley table of `[Mul S]` along `headers`. -/
def cayleyTable {S : Type u} [Mul S] (headers : List S) : List (List S) :=
  headers.map (fun x ↦ headers.map (fun y ↦ x * y))

/-- Definitional unfolding of `cayleyTable`. -/
theorem cayleyTable_def {S : Type u} [Mul S] (headers : List S) :
    cayleyTable headers = headers.map (fun x ↦ headers.map (fun y ↦ x * y)) := by rfl

/-- Indexed entry `(i, j)` of a Cayley table along `headers`. -/
@[expose] def cayleyTableEntry {S : Type u} [Mul S] (headers : List S)
    (i j : Fin headers.length) : S :=
  headers[i] * headers[j]

@[simp] theorem cayleyTable_length {S : Type u} [Mul S] (headers : List S) :
    (cayleyTable headers).length = headers.length := by simp [cayleyTable]

theorem cayleyTable_getElem {S : Type u} [Mul S] (headers : List S) (i j : Fin headers.length) :
    ((cayleyTable headers)[i.1]'(by simp [i.2]))[j.1]'(by simp [cayleyTable, j.2]) =
      cayleyTableEntry headers i j := by simp [cayleyTable, cayleyTableEntry]

/-- First row of a `ReflexiveAbsorbingSemigroup` Cayley table is `0` when `headers[0] = 0`. -/
theorem cayleyTable_first_row {S : Type u} [ReflexiveAbsorbingSemigroup S]
    (headers : List S) (hn : 0 < headers.length) (h0 : headers[0] = 0)
    (j : Fin headers.length) : cayleyTableEntry headers ⟨0, hn⟩ j = 0 := by
  simp [cayleyTableEntry, h0]

/-- First column of a `ReflexiveAbsorbingSemigroup` Cayley table is `0` when `headers[0] = 0`. -/
theorem cayleyTable_first_col {S : Type u} [ReflexiveAbsorbingSemigroup S]
    (headers : List S) (hn : 0 < headers.length) (h0 : headers[0] = 0)
    (i : Fin headers.length) : cayleyTableEntry headers i ⟨0, hn⟩ = 0 := by
  simp [cayleyTableEntry, h0]

/-- Every main-diagonal entry of a `ReflexiveAbsorbingSemigroup` Cayley table is `0`. -/
theorem cayleyTable_diag {S : Type u} [ReflexiveAbsorbingSemigroup S]
    (headers : List S) (i : Fin headers.length) : cayleyTableEntry headers i i = 0 :=
  ReflexiveAbsorbingSemigroup.mul_self _

/-- Every `ReflexiveAbsorbingSemigroup` Cayley table is symmetric. -/
theorem cayleyTable_symm {S : Type u} [ReflexiveAbsorbingSemigroup S]
    (headers : List S) (i j : Fin headers.length) :
    cayleyTableEntry headers i j = cayleyTableEntry headers j i := mul_comm _ _

/-- Subset-indexed Cayley table of `DisjointUnionSemigroup n`. -/
@[expose] def disjointUnionTable (n : ℕ) (A B : Finset (Fin n)) : DisjointUnionSemigroup n :=
  subsetProd (duGen n) A * subsetProd (duGen n) B

@[simp] theorem disjointUnionTable_empty_left (n : ℕ) (B : Finset (Fin n)) :
    disjointUnionTable n ∅ B = .zero := by simp [disjointUnionTable]

@[simp] theorem disjointUnionTable_empty_right (n : ℕ) (A : Finset (Fin n)) :
    disjointUnionTable n A ∅ = .zero := by simp [disjointUnionTable]

@[simp] theorem disjointUnionTable_self (n : ℕ) (A : Finset (Fin n)) :
    disjointUnionTable n A A = .zero := by
  simp [disjointUnionTable, ReflexiveAbsorbingSemigroup.mul_self]

/-- `disjointUnionTable n` is symmetric in `A` and `B`. -/
theorem disjointUnionTable_symm (n : ℕ) (A B : Finset (Fin n)) :
    disjointUnionTable n A B = disjointUnionTable n B A := mul_comm _ _

/-- Last row (`Finset.univ`) of `disjointUnionTable n` is identically `0` for `1 ≤ n`. -/
theorem disjointUnionTable_univ_left {n : ℕ} (_hn : 1 ≤ n) (B : Finset (Fin n)) :
    disjointUnionTable n Finset.univ B = .zero := by
  by_cases hB : B.Nonempty
  · exact subsetProd_mul_self_eq_zero_of_not_disjoint (duGen n) fun h ↦ by
      obtain ⟨i, hi⟩ := hB; exact Finset.disjoint_left.mp h (Finset.mem_univ i) hi
  · rw [Finset.not_nonempty_iff_eq_empty.mp hB, disjointUnionTable_empty_right]

/-- Last column (`Finset.univ`) of `disjointUnionTable n` is identically `0` for `1 ≤ n`. -/
theorem disjointUnionTable_univ_right {n : ℕ} (hn : 1 ≤ n) (A : Finset (Fin n)) :
    disjointUnionTable n A Finset.univ = .zero := by
  rw [disjointUnionTable_symm]; exact disjointUnionTable_univ_left hn A

/-- Complement anti-diagonal identity: pairing proper nonempty `A` with `Finset.univ \ A`
produces `elem Finset.univ`. -/
theorem disjointUnionTable_complement {n : ℕ} {A : Finset (Fin n)}
    (hA : A.Nonempty) (hU : A ≠ Finset.univ) :
    let hAc : (Finset.univ \ A).Nonempty :=
      Finset.sdiff_nonempty.mpr fun h ↦ hU (Finset.Subset.antisymm (Finset.subset_univ A) h)
    let huniv : (Finset.univ : Finset (Fin n)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨hA.choose⟩
    DisjointUnionSemigroup.elem A hA * DisjointUnionSemigroup.elem (Finset.univ \ A) hAc =
      DisjointUnionSemigroup.elem Finset.univ huniv := by
  intro hAc huniv
  have hdisj : Disjoint A (Finset.univ \ A) := disjoint_sdiff_self_right
  simp only [DisjointUnionSemigroup.elem_mul_elem, hdisj, ↓reduceIte,
    Finset.union_sdiff_of_subset (Finset.subset_univ A)]

/-- A cell `(A, B)` of `disjointUnionTable n` equals `elem Finset.univ` iff `A` is a proper
nonempty subset and `B = Finset.univ \ A`. -/
theorem disjointUnionTable_eq_univ_iff {n : ℕ} {A B : Finset (Fin n)}
    (hU : (Finset.univ : Finset (Fin n)).Nonempty) :
    disjointUnionTable n A B = DisjointUnionSemigroup.elem Finset.univ hU ↔
      A.Nonempty ∧ A ≠ Finset.univ ∧ B = Finset.univ \ A := by
  constructor
  · intro h
    by_cases hA : A.Nonempty <;> by_cases hB : B.Nonempty
    · rw [disjointUnionTable, du_subsetProd_of_nonempty hA, du_subsetProd_of_nonempty hB,
        DisjointUnionSemigroup.elem_mul_elem] at h
      split_ifs at h with hdisj
      · rw [DisjointUnionSemigroup.elem_inj] at h
        have hBA : B = Finset.univ \ A := by
          ext x
          have hx : x ∈ A ∪ B := h.symm ▸ Finset.mem_univ x
          rw [Finset.mem_union] at hx; rw [Finset.mem_sdiff]
          exact ⟨fun hxB ↦ ⟨Finset.mem_univ x, fun hxA ↦ Finset.disjoint_left.mp hdisj hxA hxB⟩,
            fun ⟨_, hnxA⟩ ↦ hx.resolve_left hnxA⟩
        have hAu : A ≠ Finset.univ := fun hAu ↦ by
          subst hAu; rw [Finset.sdiff_self] at hBA; subst hBA; exact Finset.not_nonempty_empty hB
        exact ⟨hA, hAu, hBA⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hB, disjointUnionTable_empty_right] at h; cases h
    · rw [Finset.not_nonempty_iff_eq_empty.mp hA, disjointUnionTable_empty_left] at h; cases h
    · rw [Finset.not_nonempty_iff_eq_empty.mp hA, disjointUnionTable_empty_left] at h; cases h
  · rintro ⟨hA, hAu, rfl⟩
    rw [disjointUnionTable, du_subsetProd_of_nonempty hA, du_subsetProd_of_nonempty]
    exact disjointUnionTable_complement hA hAu

/-- Layer preservation: disjoint nonempty `A` and `B` multiply to `subsetProd (duGen n) (A ∪ B)`
in layer `A.card + B.card`. -/
theorem disjointUnionTable_layer {n : ℕ} {A B : Finset (Fin n)}
    (hdisj : Disjoint A B) (hA : A.Nonempty) (hB : B.Nonempty) :
    disjointUnionTable n A B = subsetProd (duGen n) (A ∪ B) ∧
      A ∪ B ∈ layerFinsets n (A.card + B.card) :=
  ⟨(subsetProd_union_disjoint (duGen n) hdisj hA hB).symm,
   by rw [mem_layerFinsets, Finset.card_union_of_disjoint hdisj]⟩

/-- Any two subsets whose cardinalities sum to more than `n` yield `.zero` in
`disjointUnionTable n`. -/
theorem disjointUnionTable_eq_zero_of_card_add_gt {n : ℕ} {A B : Finset (Fin n)}
    (hgt : n < A.card + B.card) : disjointUnionTable n A B = .zero := by
  have hnd : ¬ Disjoint A B := fun hdisj ↦ by
    have hle : (A ∪ B).card ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (A ∪ B)
    rw [Finset.card_union_of_disjoint hdisj] at hle; omega
  exact subsetProd_mul_self_eq_zero_of_not_disjoint (duGen n) hnd

/-- Entry `(i, j)` of the `n × n` singleton subtable `(i, j) ↦ duGen n i * duGen n j`. -/
@[expose] def singletonTableEntry (n : ℕ) (p : Fin n × Fin n) : DisjointUnionSemigroup n :=
  duGen n p.1 * duGen n p.2

@[simp] theorem singletonTableEntry_eq_zero_iff (n : ℕ) (p : Fin n × Fin n) :
    singletonTableEntry n p = .zero ↔ p.1 = p.2 := by
  constructor
  · intro h; by_contra hne
    have hdisj : Disjoint ({p.1} : Finset (Fin n)) {p.2} := Finset.disjoint_singleton.mpr hne
    rw [singletonTableEntry, duGen, duGen, DisjointUnionSemigroup.elem_mul_elem] at h
    split_ifs at h
  · intro heq; rw [singletonTableEntry, heq, ReflexiveAbsorbingSemigroup.mul_self]; rfl

/-- Total number of cells in the `n × n` singleton subtable is `n * n`. -/
theorem card_singletonTable_total (n : ℕ) :
    (Finset.univ : Finset (Fin n × Fin n)).card = n * n := by
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]

/-- Exact count `n` of zero (diagonal) cells in the `n × n` singleton subtable. -/
theorem card_singletonTable_zero (n : ℕ) :
    ((Finset.univ : Finset (Fin n × Fin n)).filter
      (fun p ↦ singletonTableEntry n p = .zero)).card = n := by
  let f : Fin n ↪ Fin n × Fin n := ⟨fun i ↦ (i, i), fun i j h ↦ (Prod.mk.inj h).1⟩
  have hset : (Finset.univ : Finset (Fin n × Fin n)).filter
      (fun p ↦ singletonTableEntry n p = .zero) = (Finset.univ : Finset (Fin n)).map f := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, singletonTableEntry_eq_zero_iff,
      Finset.mem_map, f]
    exact ⟨fun h ↦ ⟨i, Prod.ext rfl h⟩, fun ⟨k, hk⟩ ↦ by cases hk; rfl⟩
  rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Exact count `n * (n - 1)` of nonzero (off-diagonal) cells in the `n × n` singleton
subtable. -/
theorem card_singletonTable_nonzero (n : ℕ) :
    ((Finset.univ : Finset (Fin n × Fin n)).filter
      (fun p ↦ singletonTableEntry n p ≠ .zero)).card = n * (n - 1) := by
  rw [← Fintype.card_subtype,
    Fintype.card_subtype_compl (p := fun p : Fin n × Fin n ↦ singletonTableEntry n p = .zero),
    Fintype.card_subtype, Fintype.card_prod, Fintype.card_fin,
    card_singletonTable_zero, Nat.mul_sub_left_distrib, Nat.mul_one]

private theorem duGen_mul_duGen_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    duGen n i * duGen n j = .elem {i, j} (Finset.insert_nonempty i {j}) := by
  have hdisj : Disjoint ({i} : Finset (Fin n)) {j} := Finset.disjoint_singleton.mpr hij
  have hunion : ({i} : Finset (Fin n)) ∪ {j} = {i, j} := by ext y; simp
  rw [duGen, duGen, DisjointUnionSemigroup.elem_mul_elem]; simp only [hdisj, ↓reduceIte]
  exact DisjointUnionSemigroup.elem_inj.mpr hunion

/-- Exact count `n.choose 2` of distinct two-element results appearing in the `n × n` singleton
subtable. -/
theorem card_singletonTable_distinct_results (n : ℕ) :
    (((Finset.univ : Finset (Fin n × Fin n)).filter
      (fun p ↦ singletonTableEntry n p ≠ .zero)).image (singletonTableEntry n)).card =
      n.choose 2 := by
  let S2 := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ singletonTableEntry n p ≠ .zero)
  have himg : S2.image (singletonTableEntry n) =
      (layerFinsets n 2).image (subsetProd (duGen n)) := by
    ext x
    simp only [Finset.mem_image, S2, Finset.mem_filter, Finset.mem_univ, true_and, mem_layerFinsets]
    constructor
    · rintro ⟨⟨i, j⟩, hne, rfl⟩
      have hij : i ≠ j := (singletonTableEntry_eq_zero_iff n (i, j)).not.mp hne
      refine ⟨{i, j}, Finset.card_pair hij, ?_⟩
      rw [du_subsetProd_of_nonempty (Finset.insert_nonempty i {j}),
        singletonTableEntry, duGen_mul_duGen_ne hij]
    · rintro ⟨A, hA2, rfl⟩
      obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hA2
      refine ⟨(i, j), (singletonTableEntry_eq_zero_iff n (i, j)).not.mpr hij, ?_⟩
      rw [du_subsetProd_of_nonempty (Finset.insert_nonempty i {j}),
        singletonTableEntry, duGen_mul_duGen_ne hij]
  have hinj : Set.InjOn (subsetProd (duGen n)) (layerFinsets n 2 : Set (Finset (Fin n))) := by
    intro A hA B hB hab
    simp only [Finset.mem_coe, mem_layerFinsets] at hA hB
    exact du_hasSubsetUniqueness n (Finset.card_pos.mp (by omega))
      (Finset.card_pos.mp (by omega)) hab
  rw [himg, Finset.card_image_of_injOn hinj, card_layerFinsets]

end CayleyTableAndLayers

end Papers.arxiv_2504_09471
