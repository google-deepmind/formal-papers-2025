module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro González Nevado, "Order
   Structures around Evolution Algebras", arXiv:2505.01444v1, https://arxiv.org/abs/2505.01444.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Data.Set.Card
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.Lattice

import Mathlib.Order.Zorn

/-!
# Binary Related Sets, Evlattices, and Definable Lattices

This module formalizes the abstract order-theoretic foundations of Section 3 of Alejandro González
Nevado's *Order Structures around Evolution Algebras* (`arXiv:2505.01444v1`), covering binary
related sets (`brsets`), generalized bounds and extrema, mapped brsets and $\varphi$-brsets,
evlattices (and partial-set variants), lattice breakups and breakdowns, definable (semi)lattices,
the extrema-preserving inclusion order `≤_latt`, Zorn's lemma for definable lattices, tight chains,
and tight-diamond definable-lattice constructors.

## Main declarations

- `converseRel`, `strictRel`, `restrictRel`: converse, strict, and restricted binary relations.
- `IsLowerBoundRel`, `IsInfimumRel`, `IsUpperBoundRel`, `IsSupremumRel`, `IsInfimumIn`,
  `IsSupremumIn`: generalized bounds and extrema on brsets, plus equivalences with `lowerBounds`,
  `upperBounds`, `IsGLB`, and `IsLUB`.
- `NonemptySubset`, `UnorderedPair`: nonempty subsets $\mathrm{Br}(\Omega)$ and $2$-element
  subsets $\binom{E}{2}$.
- `BrsetMap`, `MappedBrset`, `IsPhiBrset`: mapped binary related sets and $\varphi$-brsets.
- `IsInfLatticeRel`, `IsSupLatticeRel`, `IsLatticeRel`, `IsInfLatticeOn`, `IsSupLatticeOn`,
  `IsLatticeOn`: infimum-lattices, supremum-lattices, and lattices in brsets.
- `IsInfEvLattice`, `IsSupEvLattice`, `IsEvLattice`, `IsInfEvLatticeSet`, `IsSupEvLatticeSet`,
  `IsEvLatticeSet`: evlattices, partial-set variants, and $\varphi$-brset equivalence.
- `IsLatticeBreakup`, `IsLatticeBreakdown`: pairs whose ambient supremum or infimum falls outside
  the subbrset.
- `DefinableInfLattice`, `DefinableSupLattice`, `DefinableLattice`: definable (semi)lattices,
  ordered by extrema-preserving inclusion (`PartialOrder`), with Zorn's lemma
  (`exists_maximal_definableLattice` and one-sided analogues).
- `AdmitsTightening`, `IsTightChain`, `AdmitsTighteningOn`, `IsTightChainOn`,
  `DefinableLattice.ofComparable`, `DefinableLattice.ofDiamond`,
  `DefinableLattice.ofTightDiamond`: tightness and definable-lattice construction from tight
  diamonds (handling both incomparable pairs and comparable chains).
- Concrete benchmark witness on `Bool × Bool` instantiating `IsEvLattice`, `IsPhiBrset`,
  `IsLatticeBreakup`, `IsLatticeBreakdown`, `IsTightChain`, `DefinableLattice`, and
  `exists_maximal_definableLattice`.

## Source correspondence

Correspondence with `main.tex` (Section 3, lines 432–616):
- Definition 11 (`main.tex:432`): `converseRel`, `strictRel`.
- Definition 12 (`main.tex:438`): `IsLowerBoundRel`, `IsInfimumRel`, `IsUpperBoundRel`,
  `IsSupremumRel`.
- Notation 13 (`main.tex:449`): `NonemptySubset`, `UnorderedPair`, `restrictRel`.
- Definition 14 (`main.tex:459`): `BrsetMap`, `MappedBrset`, `IsPhiBrset`.
- Definition 15 (`main.tex:467`): `IsInfLatticeRel`, `IsSupLatticeRel`, `IsLatticeRel`,
  `IsInfEvLattice`, `IsSupEvLattice`, `IsEvLattice` (and `*Set` partial variants).
- Definition 16 (`main.tex:483`): `IsLatticeBreakup`, `IsLatticeBreakdown`.
- Definition 27 (`main.tex:565`): `DefinableInfLattice`, `DefinableSupLattice`, `DefinableLattice`.
- Definition 29 (`main.tex:591`): `PartialOrder` instances on `DefinableInfLattice`,
  `DefinableSupLattice`, and `DefinableLattice`.
- Theorem 30 (`main.tex:597`, abstract Zorn core): `DefinableLattice.chainSup`,
  `exists_maximal_definableLattice`.
- Definition 32 (`main.tex:613`): `AdmitsTightening`, `IsTightChain`, `AdmitsTighteningOn`,
  `IsTightChainOn`.
-/

public section

namespace Papers.arxiv_2505_01444

open Set

/-! ### Binary relations, bounds, and extrema -/

section BinaryRelations

variable {Ω : Type*}

/-- The converse relation of `R`, defined by swapping arguments (`flip R`). -/
def converseRel (R : Ω → Ω → Prop) : Ω → Ω → Prop := flip R

/-- The strict relation associated to `R`: `R a b ∧ a ≠ b`. -/
def strictRel (R : Ω → Ω → Prop) : Ω → Ω → Prop := fun a b ↦ R a b ∧ a ≠ b

/-- The restriction of a binary relation `R` on `Ω` to a subset `S : Set Ω`. -/
def restrictRel (R : Ω → Ω → Prop) (S : Set Ω) : S → S → Prop := fun a b ↦ R a.1 b.1

@[simp] theorem converseRel_iff (R : Ω → Ω → Prop) (a b : Ω) :
    converseRel R a b ↔ R b a := Iff.rfl
@[simp] theorem converseRel_converseRel (R : Ω → Ω → Prop) :
    converseRel (converseRel R) = R := by rfl
@[simp] theorem strictRel_iff (R : Ω → Ω → Prop) (a b : Ω) :
    strictRel R a b ↔ R a b ∧ a ≠ b := Iff.rfl
theorem strictRel_converseRel (R : Ω → Ω → Prop) :
    strictRel (converseRel R) = converseRel (strictRel R) := by ext a b; simp [ne_comm]
@[simp] theorem restrictRel_iff (R : Ω → Ω → Prop) (S : Set Ω) (a b : S) :
    restrictRel R S a b ↔ R a.1 b.1 := Iff.rfl

/-- An element `a` is a lower bound of `S` with respect to `R` if `R a x` for all `x ∈ S`. -/
def IsLowerBoundRel (R : Ω → Ω → Prop) (S : Set Ω) (a : Ω) : Prop := ∀ x ∈ S, R a x

/-- An element `a` is an infimum of `S` with respect to `R`. -/
def IsInfimumRel (R : Ω → Ω → Prop) (S : Set Ω) (a : Ω) : Prop :=
  IsLowerBoundRel R S a ∧ ∀ y, IsLowerBoundRel R S y → R y a

/-- An element `b` is an upper bound of `S` with respect to `R` if `R x b` for all `x ∈ S`. -/
def IsUpperBoundRel (R : Ω → Ω → Prop) (S : Set Ω) (b : Ω) : Prop := ∀ x ∈ S, R x b

/-- An element `b` is a supremum of `S` with respect to `R`. -/
def IsSupremumRel (R : Ω → Ω → Prop) (S : Set Ω) (b : Ω) : Prop :=
  IsUpperBoundRel R S b ∧ ∀ z, IsUpperBoundRel R S z → R b z

theorem isLowerBoundRel_def (R : Ω → Ω → Prop) (S : Set Ω) (a : Ω) :
    IsLowerBoundRel R S a ↔ ∀ x ∈ S, R a x := Iff.rfl
theorem isInfimumRel_def (R : Ω → Ω → Prop) (S : Set Ω) (a : Ω) :
    IsInfimumRel R S a ↔ IsLowerBoundRel R S a ∧ ∀ y, IsLowerBoundRel R S y → R y a := Iff.rfl
theorem isUpperBoundRel_def (R : Ω → Ω → Prop) (S : Set Ω) (b : Ω) :
    IsUpperBoundRel R S b ↔ ∀ x ∈ S, R x b := Iff.rfl
theorem isSupremumRel_def (R : Ω → Ω → Prop) (S : Set Ω) (b : Ω) :
    IsSupremumRel R S b ↔ IsUpperBoundRel R S b ∧ ∀ z, IsUpperBoundRel R S z → R b z := Iff.rfl
theorem isUpperBoundRel_iff_converseRel (R : Ω → Ω → Prop) (S : Set Ω) (b : Ω) :
    IsUpperBoundRel R S b ↔ IsLowerBoundRel (converseRel R) S b := Iff.rfl
theorem isSupremumRel_iff_converseRel (R : Ω → Ω → Prop) (S : Set Ω) (b : Ω) :
    IsSupremumRel R S b ↔ IsInfimumRel (converseRel R) S b := Iff.rfl
@[simp] theorem isLowerBoundRel_pair (R : Ω → Ω → Prop) (a b x : Ω) :
    IsLowerBoundRel R {a, b} x ↔ R x a ∧ R x b := by simp [IsLowerBoundRel]
@[simp] theorem isUpperBoundRel_pair (R : Ω → Ω → Prop) (a b x : Ω) :
    IsUpperBoundRel R {a, b} x ↔ R a x ∧ R b x := by simp [IsUpperBoundRel]
theorem isInfimumRel_pair_iff (R : Ω → Ω → Prop) (a b i : Ω) :
    IsInfimumRel R {a, b} i ↔ (R i a ∧ R i b) ∧ ∀ y, R y a → R y b → R y i := by
  simp [IsInfimumRel, and_imp]
theorem isSupremumRel_pair_iff (R : Ω → Ω → Prop) (a b s : Ω) :
    IsSupremumRel R {a, b} s ↔ (R a s ∧ R b s) ∧ ∀ z, R a z → R b z → R s z := by
  simp [IsSupremumRel, and_imp]
theorem IsInfimumRel.unique_of_antisymm {R : Ω → Ω → Prop}
    (hanti : ∀ ⦃x y : Ω⦄, R x y → R y x → x = y) {S : Set Ω} {a b : Ω}
    (ha : IsInfimumRel R S a) (hb : IsInfimumRel R S b) : a = b :=
  hanti (hb.2 a ha.1) (ha.2 b hb.1)
theorem IsSupremumRel.unique_of_antisymm {R : Ω → Ω → Prop}
    (hanti : ∀ ⦃x y : Ω⦄, R x y → R y x → x = y) {S : Set Ω} {a b : Ω}
    (ha : IsSupremumRel R S a) (hb : IsSupremumRel R S b) : a = b :=
  hanti (ha.2 b hb.1) (hb.2 a ha.1)
theorem isLowerBoundRel_iff_mem_lowerBounds [LE Ω] (S : Set Ω) (a : Ω) :
    IsLowerBoundRel (· ≤ ·) S a ↔ a ∈ lowerBounds S := Iff.rfl
theorem isUpperBoundRel_iff_mem_upperBounds [LE Ω] (S : Set Ω) (b : Ω) :
    IsUpperBoundRel (· ≤ ·) S b ↔ b ∈ upperBounds S := Iff.rfl
theorem isInfimumRel_iff_isGLB [LE Ω] (S : Set Ω) (a : Ω) :
    IsInfimumRel (· ≤ ·) S a ↔ IsGLB S a := Iff.rfl
theorem isSupremumRel_iff_isLUB [LE Ω] (S : Set Ω) (b : Ω) :
    IsSupremumRel (· ≤ ·) S b ↔ IsLUB S b := Iff.rfl
theorem IsInfimumRel.unique [PartialOrder Ω] {S : Set Ω} {a b : Ω}
    (ha : IsInfimumRel (· ≤ ·) S a) (hb : IsInfimumRel (· ≤ ·) S b) : a = b :=
  ha.unique_of_antisymm (fun _ _ ↦ le_antisymm) hb
theorem IsSupremumRel.unique [PartialOrder Ω] {S : Set Ω} {a b : Ω}
    (ha : IsSupremumRel (· ≤ ·) S a) (hb : IsSupremumRel (· ≤ ·) S b) : a = b :=
  ha.unique_of_antisymm (fun _ _ ↦ le_antisymm) hb

theorem isInfimumRel_inf [SemilatticeInf Ω] (a b : Ω) : IsInfimumRel (· ≤ ·) {a, b} (a ⊓ b) :=
  (isInfimumRel_pair_iff _ _ _ _).2 ⟨⟨inf_le_left, inf_le_right⟩, fun _ ↦ le_inf⟩

theorem isSupremumRel_sup [SemilatticeSup Ω] (a b : Ω) : IsSupremumRel (· ≤ ·) {a, b} (a ⊔ b) :=
  (isSupremumRel_pair_iff _ _ _ _).2 ⟨⟨le_sup_left, le_sup_right⟩, fun _ ↦ sup_le⟩

theorem isInfimumRel_pair_eq_inf [SemilatticeInf Ω] {a b i : Ω} :
    IsInfimumRel (· ≤ ·) {a, b} i ↔ i = a ⊓ b :=
  ⟨fun h ↦ h.unique (isInfimumRel_inf a b), fun h ↦ h ▸ isInfimumRel_inf a b⟩

theorem isSupremumRel_pair_eq_sup [SemilatticeSup Ω] {a b s : Ω} :
    IsSupremumRel (· ≤ ·) {a, b} s ↔ s = a ⊔ b :=
  ⟨fun h ↦ h.unique (isSupremumRel_sup a b), fun h ↦ h ▸ isSupremumRel_sup a b⟩

/-- An element `i` is an infimum of `S` inside the subbrset `(H, R|_H)`. -/
def IsInfimumIn (R : Ω → Ω → Prop) (H S : Set Ω) (i : Ω) : Prop :=
  i ∈ H ∧ IsLowerBoundRel R S i ∧ ∀ y ∈ H, IsLowerBoundRel R S y → R y i

/-- An element `s` is a supremum of `S` inside the subbrset `(H, R|_H)`. -/
def IsSupremumIn (R : Ω → Ω → Prop) (H S : Set Ω) (s : Ω) : Prop :=
  s ∈ H ∧ IsUpperBoundRel R S s ∧ ∀ z ∈ H, IsUpperBoundRel R S z → R s z

theorem isInfimumIn_iff (R : Ω → Ω → Prop) (H S : Set Ω) (i : Ω) :
    IsInfimumIn R H S i ↔ i ∈ H ∧ (∀ x ∈ S, R i x) ∧ ∀ y ∈ H, (∀ x ∈ S, R y x) → R y i := Iff.rfl

theorem isSupremumIn_iff (R : Ω → Ω → Prop) (H S : Set Ω) (s : Ω) :
    IsSupremumIn R H S s ↔ s ∈ H ∧ (∀ x ∈ S, R x s) ∧ ∀ z ∈ H, (∀ x ∈ S, R x z) → R s z := Iff.rfl

@[simp] theorem isInfimumIn_univ (R : Ω → Ω → Prop) (S : Set Ω) (i : Ω) :
    IsInfimumIn R Set.univ S i ↔ IsInfimumRel R S i := by simp [IsInfimumIn, IsInfimumRel]

@[simp] theorem isSupremumIn_univ (R : Ω → Ω → Prop) (S : Set Ω) (s : Ω) :
    IsSupremumIn R Set.univ S s ↔ IsSupremumRel R S s := by simp [IsSupremumIn, IsSupremumRel]

theorem isInfimumIn_restrictRel (R : Ω → Ω → Prop) (H : Set Ω) (S' : Set H) (i : Ω) :
    IsInfimumIn R H (Subtype.val '' S') i ↔
      ∃ hi : i ∈ H, IsInfimumRel (restrictRel R H) S' ⟨i, hi⟩ :=
  ⟨fun ⟨hi, hlb, hmin⟩ ↦ ⟨hi, fun x hx ↦ hlb x.1 ⟨x, hx, rfl⟩,
      fun y hy ↦ hmin y.1 y.2 (by rintro _ ⟨x, hx, rfl⟩; exact hy x hx)⟩,
    fun ⟨hi, hlb, hmin⟩ ↦ ⟨hi, by rintro _ ⟨x, hx, rfl⟩; exact hlb x hx,
      fun y hy hyb ↦ hmin ⟨y, hy⟩ (fun x hx ↦ hyb x.1 ⟨x, hx, rfl⟩)⟩⟩

theorem isSupremumIn_restrictRel (R : Ω → Ω → Prop) (H : Set Ω) (S' : Set H) (s : Ω) :
    IsSupremumIn R H (Subtype.val '' S') s ↔
      ∃ hs : s ∈ H, IsSupremumRel (restrictRel R H) S' ⟨s, hs⟩ :=
  ⟨fun ⟨hs, hub, hmax⟩ ↦ ⟨hs, fun x hx ↦ hub x.1 ⟨x, hx, rfl⟩,
      fun z hz ↦ hmax z.1 z.2 (by rintro _ ⟨x, hx, rfl⟩; exact hz x hx)⟩,
    fun ⟨hs, hub, hmax⟩ ↦ ⟨hs, by rintro _ ⟨x, hx, rfl⟩; exact hub x hx,
      fun z hz hzb ↦ hmax ⟨z, hz⟩ (fun x hx ↦ hzb x.1 ⟨x, hx, rfl⟩)⟩⟩

end BinaryRelations

/-! ### Nonempty subsets, unordered pairs, and mapped brsets -/

section SubsetsAndPairs

/-- The collection $\mathrm{Br}(\Omega)$ of all nonempty subsets of `Ω`. -/
abbrev NonemptySubset (Ω : Type*) : Type _ := {A : Set Ω // A.Nonempty}

/-- The collection $\binom{E}{2}$ of all $2$-element subsets of `E`. -/
abbrev UnorderedPair (E : Type*) : Type _ := {p : Set E // p.ncard = 2}

namespace NonemptySubset

/-- Construct a singleton nonempty subset `{a}`. -/
def singleton {Ω : Type*} (a : Ω) : NonemptySubset Ω := ⟨{a}, Set.singleton_nonempty a⟩

/-- Construct a pair nonempty subset `{a, b}`. -/
def pair {Ω : Type*} (a b : Ω) : NonemptySubset Ω := ⟨{a, b}, ⟨a, by simp⟩⟩

@[simp] theorem coe_singleton {Ω : Type*} (a : Ω) : (singleton a : Set Ω) = {a} := by rfl
@[simp] theorem coe_pair {Ω : Type*} (a b : Ω) : (pair a b : Set Ω) = {a, b} := by rfl

end NonemptySubset

namespace UnorderedPair

variable {E L : Type*}

/-- Form the unordered pair `{a, b}` given `a ≠ b`. -/
noncomputable def mkPair {a b : E} (hab : a ≠ b) : UnorderedPair E := ⟨{a, b}, Set.ncard_pair hab⟩

@[simp] theorem coe_mkPair {a b : E} (hab : a ≠ b) : (mkPair hab : Set E) = {a, b} := by rfl
theorem mkPair_comm {a b : E} (hab : a ≠ b) : mkPair hab = mkPair hab.symm :=
  Subtype.ext (Set.pair_comm a b)
theorem mem_mkPair {a b x : E} (hab : a ≠ b) :
    x ∈ (mkPair hab : Set E) ↔ x = a ∨ x = b := by simp
theorem exists_eq (p : UnorderedPair E) : ∃ a b : E, a ≠ b ∧ (p : Set E) = {a, b} :=
  Set.ncard_eq_two.mp p.2
theorem nonempty (p : UnorderedPair E) : (p : Set E).Nonempty :=
  Set.nonempty_of_ncard_ne_zero (by simp [p.2])

/-- View an unordered pair in `E` as an element of `NonemptySubset E`. -/
def toNonemptySubset (p : UnorderedPair E) : NonemptySubset E := ⟨p.1, p.nonempty⟩

@[simp] theorem coe_toNonemptySubset (p : UnorderedPair E) :
    (p.toNonemptySubset : Set E) = (p : Set E) := by rfl

theorem eq_pair_of_subset {p : UnorderedPair E} {a b : E} (hp : (p : Set E) ⊆ {a, b}) :
    (p : Set E) = {a, b} := by
  obtain ⟨x, y, hxy, hpxy⟩ := p.exists_eq
  rw [hpxy] at hp ⊢
  have hx : x = a ∨ x = b := by simpa using hp (by simp)
  have hy : y = a ∨ y = b := by simpa using hp (by simp)
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · rfl
  · exact Set.pair_comm _ _
  · exact absurd rfl hxy

/-- Push an unordered pair forward along an injective map. -/
noncomputable def map {ι : E → L} (hι : Function.Injective ι) (p : UnorderedPair E) :
    UnorderedPair L :=
  ⟨ι '' (p : Set E), by rw [Set.ncard_image_of_injective _ hι, p.2]⟩

@[simp] theorem coe_map {ι : E → L} (hι : Function.Injective ι) (p : UnorderedPair E) :
    (p.map hι : Set L) = ι '' (p : Set E) := by rfl

/-- Lift an unordered pair in a subset `S : Set L` to an unordered pair in `L`. -/
noncomputable def val {S : Set L} (p : UnorderedPair S) : UnorderedPair L :=
  p.map Subtype.val_injective

@[simp] theorem coe_val {S : Set L} (p : UnorderedPair S) :
    (p.val : Set L) = Subtype.val '' (p : Set S) := by rfl

/-- Restrict an unordered pair in `L` whose elements lie in `S` to an unordered pair in `S`. -/
noncomputable def ofSubset {S : Set L} (p : UnorderedPair L) (hp : (p : Set L) ⊆ S) :
    UnorderedPair S :=
  ⟨Subtype.val ⁻¹' (p : Set L), by
    have himg : Subtype.val '' (Subtype.val ⁻¹' (p : Set L) : Set S) = (p : Set L) := by
      ext x; simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun hx ↦ ⟨hp hx, hx⟩⟩
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg, p.2]⟩

@[simp] theorem coe_ofSubset {S : Set L} (p : UnorderedPair L) (hp : (p : Set L) ⊆ S) :
    (ofSubset p hp : Set S) = Subtype.val ⁻¹' (p : Set L) := by rfl

@[simp] theorem val_ofSubset {S : Set L} (p : UnorderedPair L) (hp : (p : Set L) ⊆ S) :
    (ofSubset p hp).val = p := by
  ext x; simp only [coe_val, coe_ofSubset]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, hp hx⟩, hx, rfl⟩⟩

@[simp] theorem ofSubset_val {S : Set L} (p : UnorderedPair S)
    (hp : (p.val : Set L) ⊆ S := by simp) : ofSubset p.val hp = p := by ext x; simp

theorem val_subset {S : Set L} (p : UnorderedPair S) : (p.val : Set L) ⊆ S := by simp

end UnorderedPair

/-- A map from a subset of `NonemptySubset L` to `NonemptySubset L`. -/
structure BrsetMap (L : Type*) where
  /-- The domain of the map inside $\mathrm{Br}(L)$. -/
  domain : Set (NonemptySubset L)
  /-- The underlying function into $\mathrm{Br}(L)$. -/
  toFun : domain → NonemptySubset L

/-- A mapped binary related set `(L, R, H)`. -/
structure MappedBrset (L : Type*) where
  /-- The binary relation on `L`, represented as a subset of `L × L`. -/
  rel : Set (L × L)
  /-- The family of structural maps on subsets of $\mathrm{Br}(L)$. -/
  maps : Set (BrsetMap L)

/-- View the relation set `M.rel : Set (L × L)` of a mapped brset as a binary relation. -/
@[expose] def MappedBrset.toRel {L : Type*} (M : MappedBrset L) : L → L → Prop :=
  fun x y ↦ (x, y) ∈ M.rel

/-- The $\varphi$-brset relation over a mapped brset `M`. -/
def IsPhiBrset {L : Type*} (φ : MappedBrset L → Set L → Set (BrsetMap L) → Prop)
    (M : MappedBrset L) (E : Set L) (F : Set (BrsetMap L)) : Prop :=
  φ ⟨M.rel, M.maps⟩ E F

theorem isPhiBrset_def {L : Type*} (φ : MappedBrset L → Set L → Set (BrsetMap L) → Prop)
    (M : MappedBrset L) (E : Set L) (F : Set (BrsetMap L)) :
    IsPhiBrset φ M E F ↔ φ ⟨M.rel, M.maps⟩ E F := by
  cases M; exact Iff.rfl

end SubsetsAndPairs

/-! ### Lattices, evlattices, breakups, and breakdowns -/

section Evlattices

variable {L : Type*}

/-- A brset `(L, R)` is an infimum-lattice if every $2$-element subset has an infimum. -/
def IsInfLatticeRel (R : L → L → Prop) : Prop :=
  ∀ p : UnorderedPair L, ∃ i, IsInfimumRel R (p : Set L) i

/-- A brset `(L, R)` is a supremum-lattice if every $2$-element subset has a supremum. -/
def IsSupLatticeRel (R : L → L → Prop) : Prop :=
  ∀ p : UnorderedPair L, ∃ s, IsSupremumRel R (p : Set L) s

/-- A brset `(L, R)` is a lattice if every $2$-element subset has an infimum and a supremum. -/
def IsLatticeRel (R : L → L → Prop) : Prop := IsInfLatticeRel R ∧ IsSupLatticeRel R

/-- A subset `S ⊆ L` is an infimum-lattice under `restrictRel R S`. -/
def IsInfLatticeOn (R : L → L → Prop) (S : Set L) : Prop := IsInfLatticeRel (restrictRel R S)

/-- A subset `S ⊆ L` is a supremum-lattice under `restrictRel R S`. -/
def IsSupLatticeOn (R : L → L → Prop) (S : Set L) : Prop := IsSupLatticeRel (restrictRel R S)

/-- A subset `S ⊆ L` is a lattice under `restrictRel R S`. -/
def IsLatticeOn (R : L → L → Prop) (S : Set L) : Prop := IsLatticeRel (restrictRel R S)

theorem isInfLatticeRel_iff (R : L → L → Prop) :
    IsInfLatticeRel R ↔ ∀ a b : L, a ≠ b → ∃ i, IsInfimumRel R {a, b} i := by
  refine ⟨fun h a b hab ↦ h (UnorderedPair.mkPair hab), fun h p ↦ ?_⟩
  obtain ⟨a, b, hab, hpeq⟩ := p.exists_eq; simpa [hpeq] using h a b hab

theorem isSupLatticeRel_iff (R : L → L → Prop) :
    IsSupLatticeRel R ↔ ∀ a b : L, a ≠ b → ∃ s, IsSupremumRel R {a, b} s := by
  refine ⟨fun h a b hab ↦ h (UnorderedPair.mkPair hab), fun h p ↦ ?_⟩
  obtain ⟨a, b, hab, hpeq⟩ := p.exists_eq; simpa [hpeq] using h a b hab

theorem isLatticeRel_iff (R : L → L → Prop) :
    IsLatticeRel R ↔
      (∀ a b : L, a ≠ b → ∃ i, IsInfimumRel R {a, b} i) ∧
        (∀ a b : L, a ≠ b → ∃ s, IsSupremumRel R {a, b} s) := by
  rw [IsLatticeRel, isInfLatticeRel_iff, isSupLatticeRel_iff]

theorem isInfLatticeOn_iff (R : L → L → Prop) (S : Set L) :
    IsInfLatticeOn R S ↔ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∃ i, IsInfimumIn R S {a, b} i := by
  rw [IsInfLatticeOn, isInfLatticeRel_iff]
  constructor
  · intro h a ha b hb hab
    obtain ⟨⟨i, hi⟩, hinf⟩ := h ⟨a, ha⟩ ⟨b, hb⟩ (Subtype.coe_ne_coe.mp hab)
    refine ⟨i, hi, ?_, ?_⟩
    · rintro x (hx | hx)
      · rw [hx]; exact hinf.1 ⟨a, ha⟩ (by simp)
      · rw [hx]; exact hinf.1 ⟨b, hb⟩ (by simp)
    · intro y hy hyb; refine hinf.2 ⟨y, hy⟩ fun z hz ↦ ?_
      rcases hz with hz | hz
      · rw [hz]; exact hyb a (by simp)
      · rw [hz]; exact hyb b (by simp)
  · intro h a b hab
    obtain ⟨i, hi, hlb, hmin⟩ := h a.1 a.2 b.1 b.2 (Subtype.coe_ne_coe.mpr hab)
    refine ⟨⟨i, hi⟩, ?_, ?_⟩
    · rintro x (hx | hx)
      · rw [hx]; exact hlb a.1 (by simp)
      · rw [hx]; exact hlb b.1 (by simp)
    · intro y hyb; refine hmin y.1 y.2 fun z hz ↦ ?_
      rcases hz with hz | hz
      · rw [hz]; exact hyb a (by simp)
      · rw [hz]; exact hyb b (by simp)

theorem isSupLatticeOn_iff (R : L → L → Prop) (S : Set L) :
    IsSupLatticeOn R S ↔ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∃ s, IsSupremumIn R S {a, b} s := by
  rw [IsSupLatticeOn, isSupLatticeRel_iff]
  constructor
  · intro h a ha b hb hab
    obtain ⟨⟨s, hs⟩, hsup⟩ := h ⟨a, ha⟩ ⟨b, hb⟩ (Subtype.coe_ne_coe.mp hab)
    refine ⟨s, hs, ?_, ?_⟩
    · rintro x (hx | hx)
      · rw [hx]; exact hsup.1 ⟨a, ha⟩ (by simp)
      · rw [hx]; exact hsup.1 ⟨b, hb⟩ (by simp)
    · intro z hz hzb; refine hsup.2 ⟨z, hz⟩ fun w hw ↦ ?_
      rcases hw with hw | hw
      · rw [hw]; exact hzb a (by simp)
      · rw [hw]; exact hzb b (by simp)
  · intro h a b hab
    obtain ⟨s, hs, hub, hmax⟩ := h a.1 a.2 b.1 b.2 (Subtype.coe_ne_coe.mpr hab)
    refine ⟨⟨s, hs⟩, ?_, ?_⟩
    · rintro x (hx | hx)
      · rw [hx]; exact hub a.1 (by simp)
      · rw [hx]; exact hub b.1 (by simp)
    · intro z hzb; refine hmax z.1 z.2 fun w hw ↦ ?_
      rcases hw with hw | hw
      · rw [hw]; exact hzb a (by simp)
      · rw [hw]; exact hzb b (by simp)

theorem isInfLatticeOn_univ (R : L → L → Prop) : IsInfLatticeOn R Set.univ ↔ IsInfLatticeRel R := by
  simp [isInfLatticeOn_iff, isInfLatticeRel_iff]

theorem isSupLatticeOn_univ (R : L → L → Prop) : IsSupLatticeOn R Set.univ ↔ IsSupLatticeRel R := by
  simp [isSupLatticeOn_iff, isSupLatticeRel_iff]

theorem isLatticeOn_univ (R : L → L → Prop) : IsLatticeOn R Set.univ ↔ IsLatticeRel R := by
  change IsInfLatticeOn R Set.univ ∧ IsSupLatticeOn R Set.univ ↔ _
  rw [isInfLatticeOn_univ, isSupLatticeOn_univ, IsLatticeRel]

theorem isInfLatticeRel_of_semilatticeInf [SemilatticeInf L] :
    IsInfLatticeRel (· ≤ · : L → L → Prop) :=
  (isInfLatticeRel_iff _).mpr fun a b _ ↦ ⟨a ⊓ b, isInfimumRel_inf a b⟩

theorem isSupLatticeRel_of_semilatticeSup [SemilatticeSup L] :
    IsSupLatticeRel (· ≤ · : L → L → Prop) :=
  (isSupLatticeRel_iff _).mpr fun a b _ ↦ ⟨a ⊔ b, isSupremumRel_sup a b⟩

theorem isLatticeRel_of_lattice [Lattice L] : IsLatticeRel (· ≤ · : L → L → Prop) :=
  ⟨isInfLatticeRel_of_semilatticeInf, isSupLatticeRel_of_semilatticeSup⟩

/-- Partial-set variant of an infevlattice, allowing `f p : Set L` to be empty. -/
def IsInfEvLatticeSet (R : L → L → Prop) (E : Set L) (f : UnorderedPair E → Set L) : Prop :=
  IsInfLatticeRel R ∧
    ∀ p : UnorderedPair E, ∀ i, IsInfimumRel R (p.val : Set L) i → ∀ x ∈ f p, R x i

/-- Partial-set variant of a supevlattice, allowing `g p : Set L` to be empty. -/
def IsSupEvLatticeSet (R : L → L → Prop) (E : Set L) (g : UnorderedPair E → Set L) : Prop :=
  IsSupLatticeRel R ∧
    ∀ p : UnorderedPair E, ∀ s, IsSupremumRel R (p.val : Set L) s → ∀ x ∈ g p, R s x

/-- Partial-set variant of an evlattice, allowing `f p` or `g p` to be empty. -/
def IsEvLatticeSet (R : L → L → Prop) (E : Set L) (f g : UnorderedPair E → Set L) : Prop :=
  IsInfEvLatticeSet R E f ∧ IsSupEvLatticeSet R E g

/-- An infevlattice `(E, R|_E, f)` over `(L, R)`. -/
def IsInfEvLattice (R : L → L → Prop) (E : Set L)
    (f : UnorderedPair E → NonemptySubset L) : Prop :=
  IsInfLatticeRel R ∧
    ∀ p : UnorderedPair E, ∀ i, IsInfimumRel R (p.val : Set L) i → ∀ x ∈ (f p : Set L), R x i

/-- A supevlattice `(E, R|_E, g)` over `(L, R)`. -/
def IsSupEvLattice (R : L → L → Prop) (E : Set L)
    (g : UnorderedPair E → NonemptySubset L) : Prop :=
  IsSupLatticeRel R ∧
    ∀ p : UnorderedPair E, ∀ s, IsSupremumRel R (p.val : Set L) s → ∀ x ∈ (g p : Set L), R s x

/-- An evlattice `(E, R|_E, f, g)` over `(L, R)`. -/
def IsEvLattice (R : L → L → Prop) (E : Set L)
    (f g : UnorderedPair E → NonemptySubset L) : Prop :=
  IsInfEvLattice R E f ∧ IsSupEvLattice R E g

theorem isInfEvLattice_iff_isInfEvLatticeSet (R : L → L → Prop) (E : Set L)
    (f : UnorderedPair E → NonemptySubset L) :
    IsInfEvLattice R E f ↔ IsInfEvLatticeSet R E (fun p ↦ (f p : Set L)) := Iff.rfl

theorem isSupEvLattice_iff_isSupEvLatticeSet (R : L → L → Prop) (E : Set L)
    (g : UnorderedPair E → NonemptySubset L) :
    IsSupEvLattice R E g ↔ IsSupEvLatticeSet R E (fun p ↦ (g p : Set L)) := Iff.rfl

theorem isEvLattice_iff_isEvLatticeSet (R : L → L → Prop) (E : Set L)
    (f g : UnorderedPair E → NonemptySubset L) :
    IsEvLattice R E f g ↔
      IsEvLatticeSet R E (fun p ↦ (f p : Set L)) (fun p ↦ (g p : Set L)) := Iff.rfl

theorem isEvLatticeSet_iff_and (R : L → L → Prop) (E : Set L) (f g : UnorderedPair E → Set L) :
    IsEvLatticeSet R E f g ↔ IsInfEvLatticeSet R E f ∧ IsSupEvLatticeSet R E g := Iff.rfl

theorem isInfEvLatticeSet_iff_rel (R : L → L → Prop) (E : Set L) (f : UnorderedPair E → Set L) :
    IsInfEvLatticeSet R E f ↔ IsInfLatticeRel R ∧
      ∀ p : UnorderedPair E, ∀ i, IsInfimumRel R (p.val : Set L) i → ∀ x ∈ f p, R x i := Iff.rfl

theorem isSupEvLatticeSet_iff_rel (R : L → L → Prop) (E : Set L) (g : UnorderedPair E → Set L) :
    IsSupEvLatticeSet R E g ↔ IsSupLatticeRel R ∧
      ∀ p : UnorderedPair E, ∀ s, IsSupremumRel R (p.val : Set L) s → ∀ x ∈ g p, R s x := Iff.rfl

theorem isInfEvLatticeSet_iff (R : L → L → Prop) (E : Set L) (f : UnorderedPair E → Set L) :
    IsInfEvLatticeSet R E f ↔ IsInfLatticeRel R ∧
      ∀ (a b : E) (hab : a ≠ b) (i : L), IsInfimumRel R {a.1, b.1} i →
        ∀ x ∈ f (UnorderedPair.mkPair hab), R x i := by
  refine ⟨fun ⟨hinf, hf⟩ ↦ ⟨hinf, fun a b hab i hi x hx ↦
      hf (UnorderedPair.mkPair hab) i (by simpa [UnorderedPair.coe_val, Set.image_pair] using hi)
        x hx⟩,
    fun ⟨hinf, hf⟩ ↦ ⟨hinf, fun p i hi x hx ↦ ?_⟩⟩
  obtain ⟨a, b, hab, hpeq⟩ := p.exists_eq
  have hpk : p = UnorderedPair.mkPair hab := Subtype.ext hpeq
  subst hpk; exact hf a b hab i (by simpa [UnorderedPair.coe_val, Set.image_pair] using hi) x hx

theorem isSupEvLatticeSet_iff (R : L → L → Prop) (E : Set L) (g : UnorderedPair E → Set L) :
    IsSupEvLatticeSet R E g ↔ IsSupLatticeRel R ∧
      ∀ (a b : E) (hab : a ≠ b) (s : L), IsSupremumRel R {a.1, b.1} s →
        ∀ x ∈ g (UnorderedPair.mkPair hab), R s x := by
  refine ⟨fun ⟨hsup, hg⟩ ↦ ⟨hsup, fun a b hab s hs x hx ↦
      hg (UnorderedPair.mkPair hab) s (by simpa [UnorderedPair.coe_val, Set.image_pair] using hs)
        x hx⟩,
    fun ⟨hsup, hg⟩ ↦ ⟨hsup, fun p s hs x hx ↦ ?_⟩⟩
  obtain ⟨a, b, hab, hpeq⟩ := p.exists_eq
  have hpk : p = UnorderedPair.mkPair hab := Subtype.ext hpeq
  subst hpk; exact hg a b hab s (by simpa [UnorderedPair.coe_val, Set.image_pair] using hs) x hx

/-- Extend a set-valued map on unordered pairs in `E` to `UnorderedPair L → Set L` by `∅`
outside `E`. -/
noncomputable def liftPairSet {E : Set L} (f : UnorderedPair E → Set L) :
    UnorderedPair L → Set L := by
  classical
  exact fun p ↦ if hp : (p : Set L) ⊆ E then f (UnorderedPair.ofSubset p hp) else ∅

/-- Extend a `NonemptySubset L`-valued map on unordered pairs in `E` to `UnorderedPair L → Set L`.
-/
noncomputable def liftPairNonempty {E : Set L} (f : UnorderedPair E → NonemptySubset L) :
    UnorderedPair L → Set L :=
  liftPairSet (fun p ↦ (f p : Set L))

/-- Restrict a set-valued map on `UnorderedPair L` to `UnorderedPair E`. -/
noncomputable def restrictPairSet (F : UnorderedPair L → Set L) (E : Set L) :
    UnorderedPair E → Set L := fun p ↦ F p.val

@[simp] theorem liftPairSet_of_subset {E : Set L} (f : UnorderedPair E → Set L)
    (p : UnorderedPair L) (hp : (p : Set L) ⊆ E) :
    liftPairSet f p = f (UnorderedPair.ofSubset p hp) := by
  classical
  exact dite_eq_left hp

theorem liftPairSet_val {E : Set L} (f : UnorderedPair E → Set L) (p : UnorderedPair E) :
    liftPairSet f p.val = f p := by
  rw [liftPairSet_of_subset _ _ (UnorderedPair.val_subset p), UnorderedPair.ofSubset_val]

@[simp] theorem restrictPairSet_liftPairSet {E : Set L} (f : UnorderedPair E → Set L) :
    restrictPairSet (liftPairSet f) E = f := by ext p x; simp [restrictPairSet]

@[simp] theorem liftPairNonempty_val {E : Set L} (f : UnorderedPair E → NonemptySubset L)
    (p : UnorderedPair E) : liftPairNonempty f p.val = (f p : Set L) :=
  liftPairSet_val (fun q ↦ (f q : Set L)) p

/-- Convert `f : UnorderedPair E → NonemptySubset L` into a `BrsetMap L` supported on $2$-element
subsets of `E`. -/
noncomputable def pairBrsetMap (E : Set L) (f : UnorderedPair E → NonemptySubset L) :
    BrsetMap L where
  domain := {A : NonemptySubset L | (A : Set L) ⊆ E ∧ (A : Set L).ncard = 2}
  toFun A := f (UnorderedPair.ofSubset ⟨A.1.1, A.2.2⟩ A.2.1)

/-- Build a `MappedBrset` from a lattice relation `R` and infimum/supremum maps on $\binom{L}{2}$.
-/
noncomputable def latticeMappedBrset (R : L → L → Prop)
    (infL supL : UnorderedPair L → NonemptySubset L) : MappedBrset L where
  rel := {p : L × L | R p.1 p.2}
  maps := {pairBrsetMap Set.univ (fun p ↦ infL p.val),
    pairBrsetMap Set.univ (fun p ↦ supL p.val)}

/-- Equivalence between `IsEvLattice` and `IsPhiBrset` over `latticeMappedBrset`. -/
theorem isEvLattice_iff_isPhiBrset (R : L → L → Prop)
    (infL supL : UnorderedPair L → NonemptySubset L)
    (E : Set L) (f g : UnorderedPair E → NonemptySubset L) :
    IsEvLattice R E f g ↔
      IsPhiBrset
        (fun M E' F ↦
          pairBrsetMap E f ∈ F ∧ pairBrsetMap E g ∈ F ∧ IsLatticeRel M.toRel ∧
            (∀ p : UnorderedPair E, ∀ i, IsInfimumRel M.toRel (p.val : Set L) i →
              ∀ x ∈ (f p : Set L), M.toRel x i) ∧
            (∀ p : UnorderedPair E, ∀ s, IsSupremumRel M.toRel (p.val : Set L) s →
              ∀ x ∈ (g p : Set L), M.toRel s x) ∧ E' = E)
        (latticeMappedBrset R infL supL) E {pairBrsetMap E f, pairBrsetMap E g} := by
  rw [isPhiBrset_def]
  simp only [IsEvLattice, IsInfEvLattice, IsSupEvLattice, IsLatticeRel, latticeMappedBrset,
    MappedBrset.toRel, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hinf, hf⟩, ⟨hsup, hg⟩⟩
    exact ⟨by simp, by simp, ⟨hinf, hsup⟩, hf, hg, trivial⟩
  · rintro ⟨_, _, ⟨hinf, hsup⟩, hf, hg, _⟩
    exact ⟨⟨hinf, hf⟩, ⟨hsup, hg⟩⟩

/-- A pair `a, b ∈ E` is a lattice breakup of `E` in `(L, R)` if no supremum of `{a, b}` lies
in `E`. -/
def IsLatticeBreakup (R : L → L → Prop) (E : Set L) (a b : L) : Prop :=
  a ∈ E ∧ b ∈ E ∧ ∀ s, IsSupremumRel R {a, b} s → s ∉ E

/-- A pair `a, b ∈ E` is a lattice breakdown of `E` in `(L, R)` if no infimum of `{a, b}` lies
in `E`. -/
def IsLatticeBreakdown (R : L → L → Prop) (E : Set L) (a b : L) : Prop :=
  a ∈ E ∧ b ∈ E ∧ ∀ i, IsInfimumRel R {a, b} i → i ∉ E

theorem IsLatticeBreakup.symm {R : L → L → Prop} {E : Set L} {a b : L}
    (h : IsLatticeBreakup R E a b) : IsLatticeBreakup R E b a :=
  ⟨h.2.1, h.1, fun s hs ↦ h.2.2 s (by simpa [Set.pair_comm] using hs)⟩

theorem IsLatticeBreakdown.symm {R : L → L → Prop} {E : Set L} {a b : L}
    (h : IsLatticeBreakdown R E a b) : IsLatticeBreakdown R E b a :=
  ⟨h.2.1, h.1, fun i hi ↦ h.2.2 i (by simpa [Set.pair_comm] using hi)⟩

theorem isLatticeBreakup_iff [Lattice L] (E : Set L) (a b : L) :
    IsLatticeBreakup (· ≤ ·) E a b ↔ a ∈ E ∧ b ∈ E ∧ a ⊔ b ∉ E := by
  simp [IsLatticeBreakup, isSupremumRel_pair_eq_sup]

theorem isLatticeBreakdown_iff [Lattice L] (E : Set L) (a b : L) :
    IsLatticeBreakdown (· ≤ ·) E a b ↔ a ∈ E ∧ b ∈ E ∧ a ⊓ b ∉ E := by
  simp [IsLatticeBreakdown, isInfimumRel_pair_eq_inf]

end Evlattices

/-! ### Definable lattices, extension order, and Zorn's theorem -/

section DefinableLattices

theorem chainPairSubset {α L : Type*} [Preorder α] {carrierOf : α → Set L}
    (hmono : ∀ {D₁ D₂ : α}, D₁ ≤ D₂ → carrierOf D₁ ⊆ carrierOf D₂)
    {c : Set α} (hc : IsChain (· ≤ ·) c) (p : UnorderedPair L)
    (hp : (p : Set L) ⊆ ⋃ D ∈ c, carrierOf D) :
    ∃ D ∈ c, (p : Set L) ⊆ carrierOf D := by
  obtain ⟨a, b, _, hpeq⟩ := p.exists_eq
  have ha : a ∈ ⋃ D ∈ c, carrierOf D := hp (hpeq ▸ by simp)
  have hb : b ∈ ⋃ D ∈ c, carrierOf D := hp (hpeq ▸ by simp)
  rw [Set.mem_iUnion₂] at ha hb
  obtain ⟨D₁, hD₁c, haD₁⟩ := ha; obtain ⟨D₂, hD₂c, hbD₂⟩ := hb
  rcases hc.total hD₁c hD₂c with hle | hle
  · exact ⟨D₂, hD₂c, hpeq ▸ Set.insert_subset (hmono hle haD₁) (Set.singleton_subset_iff.mpr hbD₂)⟩
  · exact ⟨D₁, hD₁c, hpeq ▸ Set.insert_subset haD₁ (Set.singleton_subset_iff.mpr (hmono hle hbD₂))⟩

/-- Choose a lattice in the chain `c` containing the unordered pair `p`. -/
noncomputable def chainChoose {α L : Type*} [Preorder α] (carrierOf : α → Set L)
    (hmono : ∀ {D₁ D₂ : α}, D₁ ≤ D₂ → carrierOf D₁ ⊆ carrierOf D₂)
    {c : Set α} (hc : IsChain (· ≤ ·) c) (p : UnorderedPair L)
    (hp : (p : Set L) ⊆ ⋃ D ∈ c, carrierOf D) :
    {D : α // D ∈ c ∧ (p : Set L) ⊆ carrierOf D} :=
  let h := chainPairSubset hmono hc p hp
  ⟨Classical.choose h, Classical.choose_spec h⟩

/-- An infimum-lattice definable within the ambient frame `(L, R, E, f)`. -/
structure DefinableInfLattice {L : Type*} (R : L → L → Prop) (E : Set L)
    (f : UnorderedPair L → Set L) where
  /-- Underlying set of the definable infimum-lattice. -/
  carrier : Set L
  subset : carrier ⊆ E
  /-- Pairwise infimum operation on pairs inside `carrier`. -/
  infOp : ∀ p : UnorderedPair L, (p : Set L) ⊆ carrier → L
  isInf : ∀ (p : UnorderedPair L) (hp : (p : Set L) ⊆ carrier),
    IsInfimumIn R carrier (p : Set L) (infOp p hp)
  inf_mem : ∀ (p : UnorderedPair L) (hp : (p : Set L) ⊆ carrier), infOp p hp ∈ f p

/-- A supremum-lattice definable within the ambient frame `(L, R, E, g)`. -/
structure DefinableSupLattice {L : Type*} (R : L → L → Prop) (E : Set L)
    (g : UnorderedPair L → Set L) where
  /-- Underlying set of the definable supremum-lattice. -/
  carrier : Set L
  subset : carrier ⊆ E
  /-- Pairwise supremum operation on pairs inside `carrier`. -/
  supOp : ∀ p : UnorderedPair L, (p : Set L) ⊆ carrier → L
  isSup : ∀ (p : UnorderedPair L) (hp : (p : Set L) ⊆ carrier),
    IsSupremumIn R carrier (p : Set L) (supOp p hp)
  sup_mem : ∀ (p : UnorderedPair L) (hp : (p : Set L) ⊆ carrier), supOp p hp ∈ g p

/-- A lattice definable within the ambient frame `(L, R, E, f, g)`. -/
structure DefinableLattice {L : Type*} (R : L → L → Prop) (E : Set L)
    (f g : UnorderedPair L → Set L) where
  /-- Underlying set of the definable lattice. -/
  carrier : Set L
  subset : carrier ⊆ E
  /-- Pairwise infimum operation on pairs inside `carrier`. -/
  infOp : ∀ p : UnorderedPair L, (p : Set L) ⊆ carrier → L
  /-- Pairwise supremum operation on pairs inside `carrier`. -/
  supOp : ∀ p : UnorderedPair L, (p : Set L) ⊆ carrier → L
  isInf : ∀ (p : UnorderedPair L) (hp : (p : Set L) ⊆ carrier),
    IsInfimumIn R carrier (p : Set L) (infOp p hp)
  isSup : ∀ (p : UnorderedPair L) (hp : (p : Set L) ⊆ carrier),
    IsSupremumIn R carrier (p : Set L) (supOp p hp)
  inf_mem : ∀ (p : UnorderedPair L) (hp : (p : Set L) ⊆ carrier), infOp p hp ∈ f p
  sup_mem : ∀ (p : UnorderedPair L) (hp : (p : Set L) ⊆ carrier), supOp p hp ∈ g p

namespace DefinableInfLattice

variable {L : Type*} {R : L → L → Prop} {E : Set L} {f : UnorderedPair L → Set L}

@[ext (iff := false)] theorem ext {D₁ D₂ : DefinableInfLattice R E f} (hc : D₁.carrier = D₂.carrier)
    (hinf : ∀ (p : UnorderedPair L) (h₁ : (p : Set L) ⊆ D₁.carrier),
      D₁.infOp p h₁ = D₂.infOp p (hc ▸ h₁)) : D₁ = D₂ := by
  cases D₁ with | mk c₁ s₁ i₁ p₁ m₁ =>
  cases D₂ with | mk c₂ s₂ i₂ p₂ m₂ =>
  simp only at hc; subst hc; have hi : i₁ = i₂ := funext fun p ↦ funext fun h ↦ hinf p h
  subst hi; rfl

theorem isInfLatticeOn (D : DefinableInfLattice R E f) : IsInfLatticeOn R D.carrier := by
  intro p; have hp := UnorderedPair.val_subset p; have hinf := D.isInf p.val hp
  rw [UnorderedPair.coe_val, isInfimumIn_restrictRel] at hinf
  exact ⟨⟨D.infOp p.val hp, hinf.1⟩, hinf.2⟩

instance : PartialOrder (DefinableInfLattice R E f) where
  le D₁ D₂ := ∃ hsub : D₁.carrier ⊆ D₂.carrier,
    ∀ (p : UnorderedPair L) (hp : (p : Set L) ⊆ D₁.carrier),
      D₁.infOp p hp = D₂.infOp p (hp.trans hsub)
  le_refl D := ⟨Subset.rfl, fun _ _ ↦ rfl⟩
  le_trans _ _ _ h₁₂ h₂₃ :=
    ⟨h₁₂.1.trans h₂₃.1, fun p hp ↦ (h₁₂.2 p hp).trans (h₂₃.2 p (hp.trans h₁₂.1))⟩
  le_antisymm D₁ D₂ h₁₂ h₂₁ := ext (h₁₂.1.antisymm h₂₁.1) (fun p h₁ ↦ h₁₂.2 p h₁)

theorem le_def {D₁ D₂ : DefinableInfLattice R E f} :
    D₁ ≤ D₂ ↔ ∃ hsub : D₁.carrier ⊆ D₂.carrier,
      ∀ (p : UnorderedPair L) (hp : (p : Set L) ⊆ D₁.carrier),
        D₁.infOp p hp = D₂.infOp p (hp.trans hsub) := Iff.rfl

/-- The empty definable infimum-lattice. -/
def empty : DefinableInfLattice R E f where
  carrier := ∅; subset := Set.empty_subset E
  infOp p hp := False.elim (let ⟨_, hx⟩ := p.nonempty; hp hx)
  isInf p hp := False.elim (let ⟨_, hx⟩ := p.nonempty; hp hx)
  inf_mem p hp := False.elim (let ⟨_, hx⟩ := p.nonempty; hp hx)

/-- Union of a chain of definable infimum-lattices under `≤`. -/
noncomputable def chainSup (c : Set (DefinableInfLattice R E f))
    (hc : IsChain (· ≤ ·) c) : DefinableInfLattice R E f where
  carrier := ⋃ D ∈ c, D.carrier
  subset := Set.iUnion₂_subset fun D _ ↦ D.subset
  infOp p hp :=
    let ch := chainChoose carrier (fun h ↦ (le_def.mp h).1) hc p hp; ch.1.infOp p ch.2.2
  isInf p hp := by
    let ch := chainChoose carrier (fun h ↦ (le_def.mp h).1) hc p hp
    have hDinf := ch.1.isInf p ch.2.2
    refine ⟨Set.mem_biUnion ch.2.1 hDinf.1, hDinf.2.1, fun y hy hyb ↦ ?_⟩
    rw [Set.mem_iUnion₂] at hy; obtain ⟨Dy, hDyc, hyDy⟩ := hy
    rcases hc.total ch.2.1 hDyc with hle | hle
    · obtain ⟨hsub, hinf⟩ := le_def.mp hle
      rw [hinf p ch.2.2]; exact (Dy.isInf p (ch.2.2.trans hsub)).2.2 y hyDy hyb
    · exact hDinf.2.2 y ((le_def.mp hle).1 hyDy) hyb
  inf_mem p hp :=
    let ch := chainChoose carrier (fun h ↦ (le_def.mp h).1) hc p hp; ch.1.inf_mem p ch.2.2

theorem le_chainSup {c : Set (DefinableInfLattice R E f)} (hc : IsChain (· ≤ ·) c)
    {D : DefinableInfLattice R E f} (hDc : D ∈ c) : D ≤ chainSup c hc := by
  refine ⟨Set.subset_biUnion_of_mem hDc, fun p hp ↦ ?_⟩
  let ch := chainChoose carrier (fun h ↦ (le_def.mp h).1) hc p
    (hp.trans (Set.subset_biUnion_of_mem hDc))
  rcases hc.total hDc ch.2.1 with hle | hle
  · exact (le_def.mp hle).2 p hp
  · exact ((le_def.mp hle).2 p ch.2.2).symm

theorem exists_maximal_definableInfLattice (D₀ : DefinableInfLattice R E f) :
    ∃ M : DefinableInfLattice R E f, D₀ ≤ M ∧ IsMax M := by
  obtain ⟨M, hDM, _, hM⟩ := zorn_le_nonempty₀ Set.univ
    (fun c _ hc _ _ ↦ ⟨chainSup c hc, Set.mem_univ _, fun D hDc ↦ le_chainSup hc hDc⟩)
    D₀ (Set.mem_univ _)
  exact ⟨M, hDM, fun D hMD ↦ hM (Set.mem_univ D) hMD⟩

end DefinableInfLattice

namespace DefinableSupLattice

variable {L : Type*} {R : L → L → Prop} {E : Set L} {g : UnorderedPair L → Set L}

@[ext (iff := false)] theorem ext {D₁ D₂ : DefinableSupLattice R E g} (hc : D₁.carrier = D₂.carrier)
    (hsup : ∀ (p : UnorderedPair L) (h₁ : (p : Set L) ⊆ D₁.carrier),
      D₁.supOp p h₁ = D₂.supOp p (hc ▸ h₁)) : D₁ = D₂ := by
  cases D₁ with | mk c₁ s₁ i₁ p₁ m₁ =>
  cases D₂ with | mk c₂ s₂ i₂ p₂ m₂ =>
  simp only at hc; subst hc; have hs : i₁ = i₂ := funext fun p ↦ funext fun h ↦ hsup p h
  subst hs; rfl

theorem isSupLatticeOn (D : DefinableSupLattice R E g) : IsSupLatticeOn R D.carrier := by
  intro p; have hp := UnorderedPair.val_subset p; have hsup := D.isSup p.val hp
  rw [UnorderedPair.coe_val, isSupremumIn_restrictRel] at hsup
  exact ⟨⟨D.supOp p.val hp, hsup.1⟩, hsup.2⟩

instance : PartialOrder (DefinableSupLattice R E g) where
  le D₁ D₂ := ∃ hsub : D₁.carrier ⊆ D₂.carrier,
    ∀ (p : UnorderedPair L) (hp : (p : Set L) ⊆ D₁.carrier),
      D₁.supOp p hp = D₂.supOp p (hp.trans hsub)
  le_refl D := ⟨Subset.rfl, fun _ _ ↦ rfl⟩
  le_trans _ _ _ h₁₂ h₂₃ :=
    ⟨h₁₂.1.trans h₂₃.1, fun p hp ↦ (h₁₂.2 p hp).trans (h₂₃.2 p (hp.trans h₁₂.1))⟩
  le_antisymm D₁ D₂ h₁₂ h₂₁ := ext (h₁₂.1.antisymm h₂₁.1) (fun p h₁ ↦ h₁₂.2 p h₁)

theorem le_def {D₁ D₂ : DefinableSupLattice R E g} :
    D₁ ≤ D₂ ↔ ∃ hsub : D₁.carrier ⊆ D₂.carrier,
      ∀ (p : UnorderedPair L) (hp : (p : Set L) ⊆ D₁.carrier),
        D₁.supOp p hp = D₂.supOp p (hp.trans hsub) := Iff.rfl

/-- The empty definable supremum-lattice. -/
def empty : DefinableSupLattice R E g where
  carrier := ∅; subset := Set.empty_subset E
  supOp p hp := False.elim (let ⟨_, hx⟩ := p.nonempty; hp hx)
  isSup p hp := False.elim (let ⟨_, hx⟩ := p.nonempty; hp hx)
  sup_mem p hp := False.elim (let ⟨_, hx⟩ := p.nonempty; hp hx)

/-- Union of a chain of definable supremum-lattices under `≤`. -/
noncomputable def chainSup (c : Set (DefinableSupLattice R E g))
    (hc : IsChain (· ≤ ·) c) : DefinableSupLattice R E g where
  carrier := ⋃ D ∈ c, D.carrier
  subset := Set.iUnion₂_subset fun D _ ↦ D.subset
  supOp p hp :=
    let ch := chainChoose carrier (fun h ↦ (le_def.mp h).1) hc p hp; ch.1.supOp p ch.2.2
  isSup p hp := by
    let ch := chainChoose carrier (fun h ↦ (le_def.mp h).1) hc p hp
    have hDsup := ch.1.isSup p ch.2.2
    refine ⟨Set.mem_biUnion ch.2.1 hDsup.1, hDsup.2.1, fun z hz hzb ↦ ?_⟩
    rw [Set.mem_iUnion₂] at hz; obtain ⟨Dz, hDzc, hzDz⟩ := hz
    rcases hc.total ch.2.1 hDzc with hle | hle
    · obtain ⟨hsub, hsup⟩ := le_def.mp hle
      rw [hsup p ch.2.2]; exact (Dz.isSup p (ch.2.2.trans hsub)).2.2 z hzDz hzb
    · exact hDsup.2.2 z ((le_def.mp hle).1 hzDz) hzb
  sup_mem p hp :=
    let ch := chainChoose carrier (fun h ↦ (le_def.mp h).1) hc p hp; ch.1.sup_mem p ch.2.2

theorem le_chainSup {c : Set (DefinableSupLattice R E g)} (hc : IsChain (· ≤ ·) c)
    {D : DefinableSupLattice R E g} (hDc : D ∈ c) : D ≤ chainSup c hc := by
  refine ⟨Set.subset_biUnion_of_mem hDc, fun p hp ↦ ?_⟩
  let ch := chainChoose carrier (fun h ↦ (le_def.mp h).1) hc p
    (hp.trans (Set.subset_biUnion_of_mem hDc))
  rcases hc.total hDc ch.2.1 with hle | hle
  · exact (le_def.mp hle).2 p hp
  · exact ((le_def.mp hle).2 p ch.2.2).symm

theorem exists_maximal_definableSupLattice (D₀ : DefinableSupLattice R E g) :
    ∃ M : DefinableSupLattice R E g, D₀ ≤ M ∧ IsMax M := by
  obtain ⟨M, hDM, _, hM⟩ := zorn_le_nonempty₀ Set.univ
    (fun c _ hc _ _ ↦ ⟨chainSup c hc, Set.mem_univ _, fun D hDc ↦ le_chainSup hc hDc⟩)
    D₀ (Set.mem_univ _)
  exact ⟨M, hDM, fun D hMD ↦ hM (Set.mem_univ D) hMD⟩

end DefinableSupLattice

namespace DefinableLattice

variable {L : Type*} {R : L → L → Prop} {E : Set L} {f g : UnorderedPair L → Set L}

@[ext (iff := false)] theorem ext {D₁ D₂ : DefinableLattice R E f g} (hc : D₁.carrier = D₂.carrier)
    (hinf : ∀ (p : UnorderedPair L) (h₁ : (p : Set L) ⊆ D₁.carrier),
      D₁.infOp p h₁ = D₂.infOp p (hc ▸ h₁))
    (hsup : ∀ (p : UnorderedPair L) (h₁ : (p : Set L) ⊆ D₁.carrier),
      D₁.supOp p h₁ = D₂.supOp p (hc ▸ h₁)) : D₁ = D₂ := by
  cases D₁ with | mk c₁ s₁ i₁ u₁ pi₁ pu₁ mi₁ mu₁ =>
  cases D₂ with | mk c₂ s₂ i₂ u₂ pi₂ pu₂ mi₂ mu₂ =>
  simp only at hc; subst hc
  have hi : i₁ = i₂ := funext fun p ↦ funext fun h ↦ hinf p h
  have hs : u₁ = u₂ := funext fun p ↦ funext fun h ↦ hsup p h
  subst hi hs; rfl

/-- Forget the supremum operation to obtain a `DefinableInfLattice`. -/
def toInf (D : DefinableLattice R E f g) : DefinableInfLattice R E f :=
  ⟨D.carrier, D.subset, D.infOp, D.isInf, D.inf_mem⟩

/-- Forget the infimum operation to obtain a `DefinableSupLattice`. -/
def toSup (D : DefinableLattice R E f g) : DefinableSupLattice R E g :=
  ⟨D.carrier, D.subset, D.supOp, D.isSup, D.sup_mem⟩

theorem isLatticeOn (D : DefinableLattice R E f g) : IsLatticeOn R D.carrier :=
  ⟨D.toInf.isInfLatticeOn, D.toSup.isSupLatticeOn⟩

/-- Infimum of two distinct elements in `D.carrier`. -/
noncomputable def infPair (D : DefinableLattice R E f g) {a b : L}
    (ha : a ∈ D.carrier) (hb : b ∈ D.carrier) (hab : a ≠ b) : L :=
  D.infOp (UnorderedPair.mkPair hab) (Set.insert_subset ha (Set.singleton_subset_iff.mpr hb))

/-- Supremum of two distinct elements in `D.carrier`. -/
noncomputable def supPair (D : DefinableLattice R E f g) {a b : L}
    (ha : a ∈ D.carrier) (hb : b ∈ D.carrier) (hab : a ≠ b) : L :=
  D.supOp (UnorderedPair.mkPair hab) (Set.insert_subset ha (Set.singleton_subset_iff.mpr hb))

theorem infPair_comm (D : DefinableLattice R E f g) {a b : L}
    (ha : a ∈ D.carrier) (hb : b ∈ D.carrier) (hab : a ≠ b) :
    D.infPair ha hb hab = D.infPair hb ha hab.symm := by
  have h : ∀ (p q : UnorderedPair L) (hp : (p : Set L) ⊆ D.carrier) (hq : (q : Set L) ⊆ D.carrier),
      p = q → D.infOp p hp = D.infOp q hq := by rintro p _ hp hq rfl; rfl
  exact h _ _ _ _ (UnorderedPair.mkPair_comm hab)

theorem supPair_comm (D : DefinableLattice R E f g) {a b : L}
    (ha : a ∈ D.carrier) (hb : b ∈ D.carrier) (hab : a ≠ b) :
    D.supPair ha hb hab = D.supPair hb ha hab.symm := by
  have h : ∀ (p q : UnorderedPair L) (hp : (p : Set L) ⊆ D.carrier) (hq : (q : Set L) ⊆ D.carrier),
      p = q → D.supOp p hp = D.supOp q hq := by rintro p _ hp hq rfl; rfl
  exact h _ _ _ _ (UnorderedPair.mkPair_comm hab)

theorem isInfimumIn_infPair (D : DefinableLattice R E f g) {a b : L}
    (ha : a ∈ D.carrier) (hb : b ∈ D.carrier) (hab : a ≠ b) :
    IsInfimumIn R D.carrier {a, b} (D.infPair ha hb hab) := by
  simpa [infPair] using D.isInf (UnorderedPair.mkPair hab) _

theorem isSupremumIn_supPair (D : DefinableLattice R E f g) {a b : L}
    (ha : a ∈ D.carrier) (hb : b ∈ D.carrier) (hab : a ≠ b) :
    IsSupremumIn R D.carrier {a, b} (D.supPair ha hb hab) := by
  simpa [supPair] using D.isSup (UnorderedPair.mkPair hab) _

instance : PartialOrder (DefinableLattice R E f g) where
  le D₁ D₂ := ∃ hsub : D₁.carrier ⊆ D₂.carrier,
    (∀ (p : UnorderedPair L) (hp : (p : Set L) ⊆ D₁.carrier),
      D₁.infOp p hp = D₂.infOp p (hp.trans hsub)) ∧
    (∀ (p : UnorderedPair L) (hp : (p : Set L) ⊆ D₁.carrier),
      D₁.supOp p hp = D₂.supOp p (hp.trans hsub))
  le_refl D := ⟨Subset.rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  le_trans _ _ _ h₁₂ h₂₃ :=
    ⟨h₁₂.1.trans h₂₃.1, fun p hp ↦ (h₁₂.2.1 p hp).trans (h₂₃.2.1 p (hp.trans h₁₂.1)),
      fun p hp ↦ (h₁₂.2.2 p hp).trans (h₂₃.2.2 p (hp.trans h₁₂.1))⟩
  le_antisymm D₁ D₂ h₁₂ h₂₁ :=
    ext (h₁₂.1.antisymm h₂₁.1) (fun p h₁ ↦ h₁₂.2.1 p h₁) (fun p h₁ ↦ h₁₂.2.2 p h₁)

theorem le_def {D₁ D₂ : DefinableLattice R E f g} :
    D₁ ≤ D₂ ↔ ∃ hsub : D₁.carrier ⊆ D₂.carrier,
      (∀ (p : UnorderedPair L) (hp : (p : Set L) ⊆ D₁.carrier),
        D₁.infOp p hp = D₂.infOp p (hp.trans hsub)) ∧
      (∀ (p : UnorderedPair L) (hp : (p : Set L) ⊆ D₁.carrier),
        D₁.supOp p hp = D₂.supOp p (hp.trans hsub)) := Iff.rfl

theorem le_iff_pairwise {D₁ D₂ : DefinableLattice R E f g} :
    D₁ ≤ D₂ ↔ ∃ hsub : D₁.carrier ⊆ D₂.carrier,
      ∀ {a b : L} (ha : a ∈ D₁.carrier) (hb : b ∈ D₁.carrier) (hab : a ≠ b),
        D₁.infPair ha hb hab = D₂.infPair (hsub ha) (hsub hb) hab ∧
        D₁.supPair ha hb hab = D₂.supPair (hsub ha) (hsub hb) hab := by
  refine ⟨fun ⟨hsub, hinf, hsup⟩ ↦ ⟨hsub, fun ha hb hab ↦ ⟨hinf _ _, hsup _ _⟩⟩,
    fun ⟨hsub, hpair⟩ ↦ ⟨hsub, fun p hp ↦ ?_, fun p hp ↦ ?_⟩⟩
  · obtain ⟨a, b, hab, hpeq⟩ := p.exists_eq
    have hpk : p = UnorderedPair.mkPair hab := Subtype.ext hpeq
    subst hpk; exact (hpair (hp (by simp)) (hp (by simp)) hab).1
  · obtain ⟨a, b, hab, hpeq⟩ := p.exists_eq
    have hpk : p = UnorderedPair.mkPair hab := Subtype.ext hpeq
    subst hpk; exact (hpair (hp (by simp)) (hp (by simp)) hab).2

/-- Replace `D.carrier` by a propositionally equal set `s` while keeping operations identical. -/
def copy (D : DefinableLattice R E f g) (s : Set L) (hs : D.carrier = s) :
    DefinableLattice R E f g where
  carrier := s; subset := hs ▸ D.subset
  infOp p hp := D.infOp p (hs ▸ hp); supOp p hp := D.supOp p (hs ▸ hp)
  isInf p hp := hs ▸ D.isInf p (hs ▸ hp); isSup p hp := hs ▸ D.isSup p (hs ▸ hp)
  inf_mem p hp := D.inf_mem p (hs ▸ hp); sup_mem p hp := D.sup_mem p (hs ▸ hp)

@[simp] theorem copy_carrier (D : DefinableLattice R E f g) (s : Set L) (hs : D.carrier = s) :
    (D.copy s hs).carrier = s := by rfl

/-- The empty definable lattice. -/
def empty : DefinableLattice R E f g where
  carrier := ∅; subset := Set.empty_subset E
  infOp p hp := False.elim (let ⟨_, hx⟩ := p.nonempty; hp hx)
  supOp p hp := False.elim (let ⟨_, hx⟩ := p.nonempty; hp hx)
  isInf p hp := False.elim (let ⟨_, hx⟩ := p.nonempty; hp hx)
  isSup p hp := False.elim (let ⟨_, hx⟩ := p.nonempty; hp hx)
  inf_mem p hp := False.elim (let ⟨_, hx⟩ := p.nonempty; hp hx)
  sup_mem p hp := False.elim (let ⟨_, hx⟩ := p.nonempty; hp hx)

@[simp] theorem empty_carrier : (empty : DefinableLattice R E f g).carrier = ∅ := by rfl

/-- Union of a chain of definable lattices under extrema-preserving inclusion. -/
noncomputable def chainSup (c : Set (DefinableLattice R E f g))
    (hc : IsChain (· ≤ ·) c) : DefinableLattice R E f g where
  carrier := ⋃ D ∈ c, D.carrier
  subset := Set.iUnion₂_subset fun D _ ↦ D.subset
  infOp p hp :=
    let ch := chainChoose carrier (fun h ↦ (le_def.mp h).1) hc p hp; ch.1.infOp p ch.2.2
  supOp p hp :=
    let ch := chainChoose carrier (fun h ↦ (le_def.mp h).1) hc p hp; ch.1.supOp p ch.2.2
  isInf p hp := by
    let ch := chainChoose carrier (fun h ↦ (le_def.mp h).1) hc p hp
    have hDinf := ch.1.isInf p ch.2.2
    refine ⟨Set.mem_biUnion ch.2.1 hDinf.1, hDinf.2.1, fun y hy hyb ↦ ?_⟩
    rw [Set.mem_iUnion₂] at hy; obtain ⟨Dy, hDyc, hyDy⟩ := hy
    rcases hc.total ch.2.1 hDyc with hle | hle
    · obtain ⟨hsub, hinf, _⟩ := le_def.mp hle
      rw [hinf p ch.2.2]; exact (Dy.isInf p (ch.2.2.trans hsub)).2.2 y hyDy hyb
    · exact hDinf.2.2 y ((le_def.mp hle).1 hyDy) hyb
  isSup p hp := by
    let ch := chainChoose carrier (fun h ↦ (le_def.mp h).1) hc p hp
    have hDsup := ch.1.isSup p ch.2.2
    refine ⟨Set.mem_biUnion ch.2.1 hDsup.1, hDsup.2.1, fun z hz hzb ↦ ?_⟩
    rw [Set.mem_iUnion₂] at hz; obtain ⟨Dz, hDzc, hzDz⟩ := hz
    rcases hc.total ch.2.1 hDzc with hle | hle
    · obtain ⟨hsub, _, hsup⟩ := le_def.mp hle
      rw [hsup p ch.2.2]; exact (Dz.isSup p (ch.2.2.trans hsub)).2.2 z hzDz hzb
    · exact hDsup.2.2 z ((le_def.mp hle).1 hzDz) hzb
  inf_mem p hp :=
    let ch := chainChoose carrier (fun h ↦ (le_def.mp h).1) hc p hp; ch.1.inf_mem p ch.2.2
  sup_mem p hp :=
    let ch := chainChoose carrier (fun h ↦ (le_def.mp h).1) hc p hp; ch.1.sup_mem p ch.2.2

theorem le_chainSup {c : Set (DefinableLattice R E f g)} (hc : IsChain (· ≤ ·) c)
    {D : DefinableLattice R E f g} (hDc : D ∈ c) : D ≤ chainSup c hc := by
  refine ⟨Set.subset_biUnion_of_mem hDc, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · let ch := chainChoose carrier (fun h ↦ (le_def.mp h).1) hc p
      (hp.trans (Set.subset_biUnion_of_mem hDc))
    rcases hc.total hDc ch.2.1 with hle | hle
    · exact (le_def.mp hle).2.1 p hp
    · exact ((le_def.mp hle).2.1 p ch.2.2).symm
  · let ch := chainChoose carrier (fun h ↦ (le_def.mp h).1) hc p
      (hp.trans (Set.subset_biUnion_of_mem hDc))
    rcases hc.total hDc ch.2.1 with hle | hle
    · exact (le_def.mp hle).2.2 p hp
    · exact ((le_def.mp hle).2.2 p ch.2.2).symm

/-- Every definable lattice is contained in a maximal definable lattice under `≤`. -/
theorem exists_maximal_definableLattice (D₀ : DefinableLattice R E f g) :
    ∃ M : DefinableLattice R E f g, D₀ ≤ M ∧ IsMax M := by
  obtain ⟨M, hDM, _, hM⟩ := zorn_le_nonempty₀ Set.univ
    (fun c _ hc _ _ ↦ ⟨chainSup c hc, Set.mem_univ _, fun D hDc ↦ le_chainSup hc hDc⟩)
    D₀ (Set.mem_univ _)
  exact ⟨M, hDM, fun D hMD ↦ hM (Set.mem_univ D) hMD⟩

theorem exists_maximal_definableLattice_eq (D₀ : DefinableLattice R E f g) :
    ∃ M : DefinableLattice R E f g, D₀ ≤ M ∧ ∀ D, M ≤ D → M = D := by
  obtain ⟨M, hDM, hmax⟩ := exists_maximal_definableLattice D₀
  exact ⟨M, hDM, fun D hMD ↦ le_antisymm hMD (hmax hMD)⟩

end DefinableLattice

end DefinableLattices

/-! ### Tight chains and diamond definable lattices -/

section TightnessAndDiamonds

variable {L : Type*}

/-- A chain `a ≤_R B ≤_R c` admits a tightening in `(L, R)`. -/
def AdmitsTightening (R : L → L → Prop) (a : L) (B : Set L) (c : L) : Prop :=
  ∃ l m : L, (l ≠ a ∨ m ≠ c) ∧
    R a l ∧ IsLowerBoundRel R B l ∧ IsUpperBoundRel R B m ∧ R m c

/-- A chain `a ≤_R B ≤_R c` is tight in `(L, R)` if it bounds `B` and admits no tightening. -/
def IsTightChain (R : L → L → Prop) (a : L) (B : Set L) (c : L) : Prop :=
  IsLowerBoundRel R B a ∧ IsUpperBoundRel R B c ∧ ¬ AdmitsTightening R a B c

/-- Subset-restricted version of `AdmitsTightening` within `E : Set L`. -/
def AdmitsTighteningOn (R : L → L → Prop) (E : Set L) (a : L) (B : Set L) (c : L) : Prop :=
  ∃ l ∈ E, ∃ m ∈ E, (l ≠ a ∨ m ≠ c) ∧
    R a l ∧ IsLowerBoundRel R B l ∧ IsUpperBoundRel R B m ∧ R m c

/-- Subset-restricted version of `IsTightChain` within `E : Set L`. -/
def IsTightChainOn (R : L → L → Prop) (E : Set L) (a : L) (B : Set L) (c : L) : Prop :=
  a ∈ E ∧ B ⊆ E ∧ c ∈ E ∧
    IsLowerBoundRel R B a ∧ IsUpperBoundRel R B c ∧ ¬ AdmitsTighteningOn R E a B c

@[simp] theorem isTightChainOn_univ (R : L → L → Prop) (a : L) (B : Set L) (c : L) :
    IsTightChainOn R Set.univ a B c ↔ IsTightChain R a B c := by
  simp [IsTightChainOn, IsTightChain, AdmitsTighteningOn, AdmitsTightening]

theorem isTightChainOn_iff_restrictRel (R : L → L → Prop) (E : Set L) (a : L) (B : Set L)
    (c : L) (ha : a ∈ E) (hB : B ⊆ E) (hc : c ∈ E) :
    IsTightChainOn R E a B c ↔
      IsTightChain (restrictRel R E) ⟨a, ha⟩ (Subtype.val ⁻¹' B) ⟨c, hc⟩ := by
  constructor
  · rintro ⟨-, -, -, hlb, hub, hnot⟩
    refine ⟨fun x hx ↦ hlb x.1 hx, fun x hx ↦ hub x.1 hx, ?_⟩
    rintro ⟨⟨l, hl⟩, ⟨m, hm⟩, hne, hal, hll, hlm, hmc⟩
    exact hnot ⟨l, hl, m, hm, by simpa [Subtype.ext_iff] using hne, hal,
      fun x hx ↦ hll ⟨x, hB hx⟩ hx, fun x hx ↦ hlm ⟨x, hB hx⟩ hx, hmc⟩
  · rintro ⟨hlb, hub, hnot⟩
    refine ⟨ha, hB, hc, fun x hx ↦ hlb ⟨x, hB hx⟩ hx, fun x hx ↦ hub ⟨x, hB hx⟩ hx, ?_⟩
    rintro ⟨l, hl, m, hm, hne, hal, hll, hlm, hmc⟩
    exact hnot ⟨⟨l, hl⟩, ⟨m, hm⟩, by simpa [Subtype.ext_iff] using hne, hal,
      fun x hx ↦ hll x.1 hx, fun x hx ↦ hlm x.1 hx, hmc⟩

theorem isTightChainOn_pair_iff [Preorder L] (E : Set L) (a b₁ b₂ c : L) :
    IsTightChainOn (· ≤ ·) E a {b₁, b₂} c ↔
      a ∈ E ∧ b₁ ∈ E ∧ b₂ ∈ E ∧ c ∈ E ∧ a ≤ b₁ ∧ a ≤ b₂ ∧ b₁ ≤ c ∧ b₂ ≤ c ∧
      (∀ l ∈ E, a ≤ l → l ≤ b₁ → l ≤ b₂ → l = a) ∧
      (∀ m ∈ E, b₁ ≤ m → b₂ ≤ m → m ≤ c → m = c) := by
  constructor
  · rintro ⟨ha, hB, hc, hlb, hub, hnot⟩
    rw [isLowerBoundRel_pair] at hlb; rw [isUpperBoundRel_pair] at hub
    refine ⟨ha, hB (by simp), hB (by simp), hc, hlb.1, hlb.2, hub.1, hub.2, ?_, ?_⟩
    · intro l hl hal hlb₁ hlb₂; by_contra hne
      exact hnot ⟨l, hl, c, hc, Or.inl hne, hal,
        (isLowerBoundRel_pair _ _ _ _).2 ⟨hlb₁, hlb₂⟩, (isUpperBoundRel_pair _ _ _ _).2 hub, le_rfl⟩
    · intro m hm hb₁m hb₂m hmc; by_contra hne
      exact hnot ⟨a, ha, m, hm, Or.inr hne, le_rfl,
        (isLowerBoundRel_pair _ _ _ _).2 hlb, (isUpperBoundRel_pair _ _ _ _).2 ⟨hb₁m, hb₂m⟩, hmc⟩
  · rintro ⟨ha, hb₁, hb₂, hc, hab₁, hab₂, hb₁c, hb₂c, hmax, hmin⟩
    refine ⟨ha, Set.insert_subset hb₁ (Set.singleton_subset_iff.mpr hb₂), hc,
      (isLowerBoundRel_pair _ _ _ _).2 ⟨hab₁, hab₂⟩,
      (isUpperBoundRel_pair _ _ _ _).2 ⟨hb₁c, hb₂c⟩, ?_⟩
    rintro ⟨l, hl, m, hm, hne, hal, hll, hlm, hmc⟩
    rw [isLowerBoundRel_pair] at hll; rw [isUpperBoundRel_pair] at hlm
    have hl_eq : l = a := hmax l hl hal hll.1 hll.2
    have hm_eq : m = c := hmin m hm hlm.1 hlm.2 hmc
    rcases hne with hne | hne <;> contradiction

namespace DefinableLattice

/-- A comparable pair `a < b` inside `E` forms a $2$-element `DefinableLattice`. -/
def ofComparable [PartialOrder L] (E : Set L) (f g : UnorderedPair L → Set L)
    (a b : L) (ha : a ∈ E) (hb : b ∈ E) (hab : a < b)
    (haf : ∀ p : UnorderedPair L, (p : Set L) = {a, b} → a ∈ f p)
    (hbg : ∀ p : UnorderedPair L, (p : Set L) = {a, b} → b ∈ g p) :
    DefinableLattice (· ≤ ·) E f g where
  carrier := {a, b}
  subset := Set.insert_subset ha (Set.singleton_subset_iff.mpr hb)
  infOp _ _ := a; supOp _ _ := b
  isInf p hp := by
    have hpab := UnorderedPair.eq_pair_of_subset hp
    refine ⟨by simp, ?_, fun y _ hyb ↦ hyb a (hpab ▸ by simp)⟩
    rw [hpab]; rintro x (rfl | rfl) <;> [exact le_rfl; exact hab.le]
  isSup p hp := by
    have hpab := UnorderedPair.eq_pair_of_subset hp
    refine ⟨by simp, ?_, fun z _ hzb ↦ hzb b (hpab ▸ by simp)⟩
    rw [hpab]; rintro x (rfl | rfl) <;> [exact hab.le; exact le_rfl]
  inf_mem p hp := haf p (UnorderedPair.eq_pair_of_subset hp)
  sup_mem p hp := hbg p (UnorderedPair.eq_pair_of_subset hp)

@[simp] theorem ofComparable_carrier [PartialOrder L] (E : Set L) (f g : UnorderedPair L → Set L)
    (a b : L) (ha : a ∈ E) (hb : b ∈ E) (hab : a < b)
    (haf : ∀ p : UnorderedPair L, (p : Set L) = {a, b} → a ∈ f p)
    (hbg : ∀ p : UnorderedPair L, (p : Set L) = {a, b} → b ∈ g p) :
    (ofComparable E f g a b ha hb hab haf hbg).carrier = {a, b} := by rfl

@[simp] theorem ofComparable_infOp [PartialOrder L] (E : Set L) (f g : UnorderedPair L → Set L)
    (a b : L) (ha : a ∈ E) (hb : b ∈ E) (hab : a < b)
    (haf : ∀ p : UnorderedPair L, (p : Set L) = {a, b} → a ∈ f p)
    (hbg : ∀ p : UnorderedPair L, (p : Set L) = {a, b} → b ∈ g p)
    (p : UnorderedPair L) (hp : (p : Set L) ⊆ (ofComparable E f g a b ha hb hab haf hbg).carrier) :
    (ofComparable E f g a b ha hb hab haf hbg).infOp p hp = a := by rfl

@[simp] theorem ofComparable_supOp [PartialOrder L] (E : Set L) (f g : UnorderedPair L → Set L)
    (a b : L) (ha : a ∈ E) (hb : b ∈ E) (hab : a < b)
    (haf : ∀ p : UnorderedPair L, (p : Set L) = {a, b} → a ∈ f p)
    (hbg : ∀ p : UnorderedPair L, (p : Set L) = {a, b} → b ∈ g p)
    (p : UnorderedPair L) (hp : (p : Set L) ⊆ (ofComparable E f g a b ha hb hab haf hbg).carrier) :
    (ofComparable E f g a b ha hb hab haf hbg).supOp p hp = b := by rfl

theorem diamond_comparable_of_ne_pair [Preorder L] {r I J t x y : L}
    (hrI : r ≤ I) (hrJ : r ≤ J) (hIt : I ≤ t) (hJt : J ≤ t)
    (hx : x ∈ ({r, I, J, t} : Set L)) (hy : y ∈ ({r, I, J, t} : Set L))
    (hne : ({x, y} : Set L) ≠ {I, J}) : x ≤ y ∨ y ≤ x := by
  have hrt : r ≤ t := hrI.trans hIt
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    first
    | exact Or.inl le_rfl | exact Or.inl hrI | exact Or.inl hrJ | exact Or.inl hrt
    | exact Or.inr hrI | exact Or.inr hrJ | exact Or.inl hIt | exact Or.inl hJt
    | exact Or.inr hrt | exact Or.inr hIt | exact Or.inr hJt
    | exact absurd rfl hne | exact absurd (Set.pair_comm _ _) hne

theorem diamond_pair_eq_of_not_least [Preorder L] {r I J t : L}
    (hrI : r ≤ I) (hrJ : r ≤ J) (hIt : I ≤ t) (hJt : J ≤ t)
    {p : UnorderedPair L} (hp : (p : Set L) ⊆ {r, I, J, t})
    (hno : ¬ ∃ x ∈ (p : Set L), ∀ y ∈ (p : Set L), x ≤ y) : (p : Set L) = {I, J} := by
  obtain ⟨x, y, _, hpeq⟩ := p.exists_eq; by_contra hne; rw [hpeq] at hne
  rcases diamond_comparable_of_ne_pair hrI hrJ hIt hJt
      (hp (hpeq ▸ by simp)) (hp (hpeq ▸ by simp)) hne with hle | hle
  · exact hno ⟨x, hpeq ▸ by simp, fun z hz ↦ by
      rw [hpeq] at hz; rcases hz with rfl | rfl <;> [exact le_rfl; exact hle]⟩
  · exact hno ⟨y, hpeq ▸ by simp, fun z hz ↦ by
      rw [hpeq] at hz; rcases hz with rfl | rfl <;> [exact hle; exact le_rfl]⟩

theorem diamond_pair_eq_of_not_greatest [Preorder L] {r I J t : L}
    (hrI : r ≤ I) (hrJ : r ≤ J) (hIt : I ≤ t) (hJt : J ≤ t)
    {p : UnorderedPair L} (hp : (p : Set L) ⊆ {r, I, J, t})
    (hno : ¬ ∃ x ∈ (p : Set L), ∀ y ∈ (p : Set L), y ≤ x) : (p : Set L) = {I, J} := by
  obtain ⟨x, y, _, hpeq⟩ := p.exists_eq; by_contra hne; rw [hpeq] at hne
  rcases diamond_comparable_of_ne_pair hrI hrJ hIt hJt
      (hp (hpeq ▸ by simp)) (hp (hpeq ▸ by simp)) hne with hle | hle
  · exact hno ⟨y, hpeq ▸ by simp, fun z hz ↦ by
      rw [hpeq] at hz; rcases hz with rfl | rfl <;> [exact hle; exact le_rfl]⟩
  · exact hno ⟨x, hpeq ▸ by simp, fun z hz ↦ by
      rw [hpeq] at hz; rcases hz with rfl | rfl <;> [exact le_rfl; exact hle]⟩

/-- Pairwise infimum map on a 4-element diamond, defaulting to `r` for incomparable pairs. -/
noncomputable def diamondInfFn [Preorder L] (r : L) (p : UnorderedPair L) : L := by
  classical
  exact if h : ∃ x ∈ (p : Set L), ∀ y ∈ (p : Set L), x ≤ y then Classical.choose h else r

/-- Pairwise supremum map on a 4-element diamond, defaulting to `t` for incomparable pairs. -/
noncomputable def diamondSupFn [Preorder L] (t : L) (p : UnorderedPair L) : L := by
  classical
  exact if h : ∃ x ∈ (p : Set L), ∀ y ∈ (p : Set L), y ≤ x then Classical.choose h else t

/-- Four elements `{r, I, J, t}` with `r ≤ I, J ≤ t` and `I, J` incomparable form a `4`-element
diamond `DefinableLattice`. -/
noncomputable def ofDiamond [PartialOrder L] (E : Set L) (f g : UnorderedPair L → Set L)
    (r I J t : L) (hr : r ∈ E) (hI : I ∈ E) (hJ : J ∈ E) (ht : t ∈ E)
    (hrI : r ≤ I) (hrJ : r ≤ J) (hIt : I ≤ t) (hJt : J ≤ t)
    (hIJ_not : ¬ I ≤ J) (hJI_not : ¬ J ≤ I)
    (hrf : ∀ p : UnorderedPair L, (p : Set L) = {I, J} → r ∈ f p)
    (htg : ∀ p : UnorderedPair L, (p : Set L) = {I, J} → t ∈ g p)
    (hcomp : ∀ a ∈ ({r, I, J, t} : Set L), ∀ b ∈ ({r, I, J, t} : Set L),
      a ≠ b → a ≤ b → ∀ p : UnorderedPair L, (p : Set L) = {a, b} → a ∈ f p ∧ b ∈ g p) :
    DefinableLattice (· ≤ ·) E f g where
  carrier := {r, I, J, t}
  subset := Set.insert_subset hr (Set.insert_subset hI
    (Set.insert_subset hJ (Set.singleton_subset_iff.mpr ht)))
  infOp p _ := diamondInfFn r p
  supOp p _ := diamondSupFn t p
  isInf p hp := by
    classical
    dsimp only [diamondInfFn]
    by_cases h : ∃ x ∈ (p : Set L), ∀ y ∈ (p : Set L), x ≤ y
    · rw [dite_eq_left h]; have hm := Classical.choose_spec h
      exact ⟨hp hm.1, hm.2, fun y _ hyb ↦ hyb _ hm.1⟩
    · rw [dite_eq_right h]; have hpIJ := diamond_pair_eq_of_not_least hrI hrJ hIt hJt hp h
      refine ⟨by simp, ?_, fun z hz hzb ↦ ?_⟩
      · rw [hpIJ]; rintro w (rfl | rfl) <;> assumption
      · rw [hpIJ] at hzb
        rcases hz with rfl | rfl | rfl | rfl
        · exact le_rfl
        · exact absurd (hzb J (by simp)) hIJ_not
        · exact absurd (hzb I (by simp)) hJI_not
        · exact absurd (hJt.trans (hzb I (by simp))) hJI_not
  isSup p hp := by
    classical
    dsimp only [diamondSupFn]
    by_cases h : ∃ x ∈ (p : Set L), ∀ y ∈ (p : Set L), y ≤ x
    · rw [dite_eq_left h]; have hm := Classical.choose_spec h
      exact ⟨hp hm.1, hm.2, fun z _ hzb ↦ hzb _ hm.1⟩
    · rw [dite_eq_right h]; have hpIJ := diamond_pair_eq_of_not_greatest hrI hrJ hIt hJt hp h
      refine ⟨by simp, ?_, fun z hz hzb ↦ ?_⟩
      · rw [hpIJ]; rintro w (rfl | rfl) <;> assumption
      · rw [hpIJ] at hzb
        rcases hz with rfl | rfl | rfl | rfl
        · exact absurd ((hzb I (by simp)).trans hrJ) hIJ_not
        · exact absurd (hzb J (by simp)) hJI_not
        · exact absurd (hzb I (by simp)) hIJ_not
        · exact le_rfl
  inf_mem p hp := by
    classical
    dsimp only [diamondInfFn]
    by_cases h : ∃ x ∈ (p : Set L), ∀ y ∈ (p : Set L), x ≤ y
    · rw [dite_eq_left h]; have hm := Classical.choose_spec h
      obtain ⟨x, y, hxy, hpeq⟩ := p.exists_eq
      rcases (hpeq ▸ hm.1 : Classical.choose h ∈ ({x, y} : Set L)) with hmx | hmy
      · have hmx' : Classical.choose h = x := hmx; rw [hmx'] at hm ⊢
        exact (hcomp x (hp hm.1) y (hp (hpeq ▸ by simp)) hxy (hm.2 y (hpeq ▸ by simp)) p hpeq).1
      · have hmy' : Classical.choose h = y := hmy; rw [hmy'] at hm ⊢
        exact (hcomp y (hp hm.1) x (hp (hpeq ▸ by simp)) hxy.symm (hm.2 x (hpeq ▸ by simp))
          p (hpeq.trans (Set.pair_comm x y))).1
    · rw [dite_eq_right h]; exact hrf p (diamond_pair_eq_of_not_least hrI hrJ hIt hJt hp h)
  sup_mem p hp := by
    classical
    dsimp only [diamondSupFn]
    by_cases h : ∃ x ∈ (p : Set L), ∀ y ∈ (p : Set L), y ≤ x
    · rw [dite_eq_left h]; have hm := Classical.choose_spec h
      obtain ⟨x, y, hxy, hpeq⟩ := p.exists_eq
      rcases (hpeq ▸ hm.1 : Classical.choose h ∈ ({x, y} : Set L)) with hmx | hmy
      · have hmx' : Classical.choose h = x := hmx; rw [hmx'] at hm ⊢
        exact (hcomp y (hp (hpeq ▸ by simp)) x (hp hm.1) hxy.symm (hm.2 y (hpeq ▸ by simp))
          p (hpeq.trans (Set.pair_comm x y))).2
      · have hmy' : Classical.choose h = y := hmy; rw [hmy'] at hm ⊢
        exact (hcomp x (hp (hpeq ▸ by simp)) y (hp hm.1) hxy (hm.2 x (hpeq ▸ by simp)) p hpeq).2
    · rw [dite_eq_right h]; exact htg p (diamond_pair_eq_of_not_greatest hrI hrJ hIt hJt hp h)

@[simp] theorem ofDiamond_carrier [PartialOrder L] (E : Set L) (f g : UnorderedPair L → Set L)
    (r I J t : L) (hr hrI hI hrJ hJ hIt ht hJt hIJ_not hJI_not hrf htg hcomp) :
    (ofDiamond E f g r I J t hr hrI hI hrJ hJ hIt ht hJt hIJ_not hJI_not
      hrf htg hcomp).carrier = {r, I, J, t} := by rfl

theorem diamondInfFn_eq_of_incomp [Preorder L] {r I J : L}
    (hIJ : ¬ I ≤ J) (hJI : ¬ J ≤ I) {p : UnorderedPair L} (hpIJ : (p : Set L) = {I, J}) :
    diamondInfFn r p = r := by
  classical
  dsimp only [diamondInfFn]
  have hno : ¬ ∃ x ∈ (p : Set L), ∀ y ∈ (p : Set L), x ≤ y := by
    rintro ⟨x, hx, hmin⟩; rw [hpIJ] at hx hmin
    rcases hx with rfl | rfl <;> [exact hIJ (hmin J (by simp)); exact hJI (hmin I (by simp))]
  exact dite_eq_right hno

theorem diamondSupFn_eq_of_incomp [Preorder L] {t I J : L}
    (hIJ : ¬ I ≤ J) (hJI : ¬ J ≤ I) {p : UnorderedPair L} (hpIJ : (p : Set L) = {I, J}) :
    diamondSupFn t p = t := by
  classical
  dsimp only [diamondSupFn]
  have hno : ¬ ∃ x ∈ (p : Set L), ∀ y ∈ (p : Set L), y ≤ x := by
    rintro ⟨x, hx, hmax⟩; rw [hpIJ] at hx hmax
    rcases hx with rfl | rfl <;> [exact hJI (hmax J (by simp)); exact hIJ (hmax I (by simp))]
  exact dite_eq_right hno

/-- Unified definable-lattice constructor from a tight chain `r ≤_E {I, J} ≤_E t` (`I ≠ J`). -/
noncomputable def ofTightDiamond [PartialOrder L] (E : Set L) (f g : UnorderedPair L → Set L)
    (r I J t : L) (hIJ : I ≠ J) (htight : IsTightChainOn (· ≤ ·) E r {I, J} t)
    (hrf : ∀ p : UnorderedPair L, (p : Set L) = {I, J} → r ∈ f p)
    (htg : ∀ p : UnorderedPair L, (p : Set L) = {I, J} → t ∈ g p)
    (hcomp : ∀ a ∈ E, ∀ b ∈ E, a ≠ b → a ≤ b →
      ∀ p : UnorderedPair L, (p : Set L) = {a, b} → a ∈ f p ∧ b ∈ g p) :
    DefinableLattice (· ≤ ·) E f g := by
  classical
  obtain ⟨hr, hI, hJ, ht, hrI, hrJ, hIt, hJt, hmax, hmin⟩ :=
    (isTightChainOn_pair_iff E r I J t).1 htight
  by_cases h1 : I ≤ J
  · have hr_eq : r = I := (hmax I hI hrI le_rfl h1).symm
    have ht_eq : t = J := (hmin J hJ h1 le_rfl hJt).symm
    have hset : (ofComparable E f g I J hI hJ (lt_of_le_of_ne h1 hIJ)
        (fun p hp ↦ hr_eq ▸ hrf p hp) (fun p hp ↦ ht_eq ▸ htg p hp)).carrier = {r, I, J, t} := by
      subst hr_eq ht_eq; ext x; simp
    exact copy _ {r, I, J, t} hset
  · by_cases h2 : J ≤ I
    · have hr_eq : r = J := (hmax J hJ hrJ h2 le_rfl).symm
      have ht_eq : t = I := (hmin I hI le_rfl h2 hIt).symm
      have hset : (ofComparable E f g J I hJ hI (lt_of_le_of_ne h2 hIJ.symm)
          (fun p hp ↦ hr_eq ▸ hrf p (hp.trans (Set.pair_comm J I)))
          (fun p hp ↦ ht_eq ▸ htg p (hp.trans (Set.pair_comm J I)))).carrier =
          {r, I, J, t} := by subst hr_eq ht_eq; ext x; simp [or_comm]
      exact copy _ {r, I, J, t} hset
    · refine ofDiamond E f g r I J t hr hI hJ ht hrI hrJ hIt hJt h1 h2 hrf htg ?_
      intro a ha b hb hab hle p hp
      have hsub : ({r, I, J, t} : Set L) ⊆ E := Set.insert_subset hr
        (Set.insert_subset hI (Set.insert_subset hJ (Set.singleton_subset_iff.mpr ht)))
      exact hcomp a (hsub ha) b (hsub hb) hab hle p hp

@[simp] theorem ofTightDiamond_carrier [PartialOrder L] (E : Set L) (f g : UnorderedPair L → Set L)
    (r I J t : L) (hIJ htight hrf htg hcomp) :
    (ofTightDiamond E f g r I J t hIJ htight hrf htg hcomp).carrier = {r, I, J, t} := by
  classical
  dsimp only [ofTightDiamond]; split_ifs <;> rfl

theorem ofTightDiamond_infOp_pair [PartialOrder L] (E : Set L) (f g : UnorderedPair L → Set L)
    (r I J t : L) (hIJ : I ≠ J) (htight : IsTightChainOn (· ≤ ·) E r {I, J} t)
    (hrf : ∀ p : UnorderedPair L, (p : Set L) = {I, J} → r ∈ f p)
    (htg : ∀ p : UnorderedPair L, (p : Set L) = {I, J} → t ∈ g p)
    (hcomp : ∀ a ∈ E, ∀ b ∈ E, a ≠ b → a ≤ b →
      ∀ p : UnorderedPair L, (p : Set L) = {a, b} → a ∈ f p ∧ b ∈ g p)
    (p : UnorderedPair L)
    (hp : (p : Set L) ⊆ (ofTightDiamond E f g r I J t hIJ htight hrf htg hcomp).carrier)
    (hpIJ : (p : Set L) = {I, J}) :
    (ofTightDiamond E f g r I J t hIJ htight hrf htg hcomp).infOp p hp = r := by
  classical
  obtain ⟨_, hI, hJ, _, hrI, hrJ, _, _, hmax, _⟩ := (isTightChainOn_pair_iff E r I J t).1 htight
  dsimp only [ofTightDiamond]; split_ifs with h1 h2
  · exact hmax I hI hrI le_rfl h1
  · exact hmax J hJ hrJ h2 le_rfl
  · exact diamondInfFn_eq_of_incomp h1 h2 hpIJ

theorem ofTightDiamond_supOp_pair [PartialOrder L] (E : Set L) (f g : UnorderedPair L → Set L)
    (r I J t : L) (hIJ : I ≠ J) (htight : IsTightChainOn (· ≤ ·) E r {I, J} t)
    (hrf : ∀ p : UnorderedPair L, (p : Set L) = {I, J} → r ∈ f p)
    (htg : ∀ p : UnorderedPair L, (p : Set L) = {I, J} → t ∈ g p)
    (hcomp : ∀ a ∈ E, ∀ b ∈ E, a ≠ b → a ≤ b →
      ∀ p : UnorderedPair L, (p : Set L) = {a, b} → a ∈ f p ∧ b ∈ g p)
    (p : UnorderedPair L)
    (hp : (p : Set L) ⊆ (ofTightDiamond E f g r I J t hIJ htight hrf htg hcomp).carrier)
    (hpIJ : (p : Set L) = {I, J}) :
    (ofTightDiamond E f g r I J t hIJ htight hrf htg hcomp).supOp p hp = t := by
  classical
  obtain ⟨_, hI, hJ, _, _, _, hIt, hJt, _, hmin⟩ := (isTightChainOn_pair_iff E r I J t).1 htight
  dsimp only [ofTightDiamond]; split_ifs with h1 h2
  · exact hmin J hJ h1 le_rfl hJt
  · exact hmin I hI le_rfl h2 hIt
  · exact diamondSupFn_eq_of_incomp h1 h2 hpIJ

end DefinableLattice

end TightnessAndDiamonds

/-! ### Concrete 4-element diamond witness (`Bool × Bool`) -/

section DiamondWitness

/-- Proper subset of `Bool × Bool` omitting the top element `(true, true)`. -/
def diamondWithoutTop : Set (Bool × Bool) := {(false, false), (true, false), (false, true)}

/-- Proper subset of `Bool × Bool` omitting the bottom element `(false, false)`. -/
def diamondWithoutBot : Set (Bool × Bool) := {(true, false), (false, true), (true, true)}

theorem diamond_breakup_witness :
    IsLatticeBreakup (· ≤ ·) diamondWithoutTop (true, false) (false, true) := by
  rw [isLatticeBreakup_iff]
  exact ⟨by simp [diamondWithoutTop], by simp [diamondWithoutTop], by simp [diamondWithoutTop]⟩

theorem diamond_breakdown_witness :
    IsLatticeBreakdown (· ≤ ·) diamondWithoutBot (true, false) (false, true) := by
  rw [isLatticeBreakdown_iff]
  exact ⟨by simp [diamondWithoutBot], by simp [diamondWithoutBot], by simp [diamondWithoutBot]⟩

/-- Front of infima on `Bool × Bool`: all lower bounds of the unordered pair `p`. -/
noncomputable def diamondInfFront (p : UnorderedPair (Set.univ : Set (Bool × Bool))) :
    NonemptySubset (Bool × Bool) :=
  ⟨{x : Bool × Bool | ∀ y ∈ (p.val : Set (Bool × Bool)), x ≤ y}, ⟨(false, false), fun _ _ ↦ bot_le⟩⟩

/-- Rear of suprema on `Bool × Bool`: all upper bounds of the unordered pair `p`. -/
noncomputable def diamondSupRear (p : UnorderedPair (Set.univ : Set (Bool × Bool))) :
    NonemptySubset (Bool × Bool) :=
  ⟨{x : Bool × Bool | ∀ y ∈ (p.val : Set (Bool × Bool)), y ≤ x}, ⟨(true, true), fun _ _ ↦ le_top⟩⟩

theorem diamond_isEvLattice :
    IsEvLattice (· ≤ ·) (Set.univ : Set (Bool × Bool)) diamondInfFront diamondSupRear :=
  ⟨⟨isInfLatticeRel_of_semilatticeInf, fun _ _ hi x hx ↦ hi.2 x (fun y hy ↦ hx y hy)⟩,
   ⟨isSupLatticeRel_of_semilatticeSup, fun _ _ hs x hx ↦ hs.2 x (fun y hy ↦ hx y hy)⟩⟩

theorem diamond_isPhiBrset :
    IsPhiBrset
      (fun M E' F ↦
        pairBrsetMap Set.univ diamondInfFront ∈ F ∧
          pairBrsetMap Set.univ diamondSupRear ∈ F ∧ IsLatticeRel M.toRel ∧
          (∀ p : UnorderedPair (Set.univ : Set (Bool × Bool)), ∀ i,
            IsInfimumRel M.toRel (p.val : Set (Bool × Bool)) i →
              ∀ x ∈ (diamondInfFront p : Set (Bool × Bool)), M.toRel x i) ∧
          (∀ p : UnorderedPair (Set.univ : Set (Bool × Bool)), ∀ s,
            IsSupremumRel M.toRel (p.val : Set (Bool × Bool)) s →
              ∀ x ∈ (diamondSupRear p : Set (Bool × Bool)), M.toRel s x) ∧
          E' = Set.univ)
      (latticeMappedBrset (· ≤ ·)
        (fun p ↦ diamondInfFront (UnorderedPair.ofSubset p (Set.subset_univ _)))
        (fun p ↦ diamondSupRear (UnorderedPair.ofSubset p (Set.subset_univ _))))
      Set.univ {pairBrsetMap Set.univ diamondInfFront, pairBrsetMap Set.univ diamondSupRear} :=
  (isEvLattice_iff_isPhiBrset _ _ _ _ _ _).1 diamond_isEvLattice

theorem diamond_isTightChain :
    IsTightChain (· ≤ · : Bool × Bool → Bool × Bool → Prop)
      (false, false) {(true, false), (false, true)} (true, true) := by
  rw [← isTightChainOn_univ, isTightChainOn_pair_iff]
  refine ⟨trivial, trivial, trivial, trivial, by decide, by decide, by decide, by decide,
    fun l _ _ hl1 hl2 ↦ le_antisymm (le_inf hl1 hl2) bot_le,
    fun m _ hm1 hm2 _ ↦ le_antisymm le_top (sup_le hm1 hm2)⟩

/-- A $2$-element definable chain sublattice inside `Bool × Bool`. -/
noncomputable def diamondChain2 :
    DefinableLattice (· ≤ ·) (Set.univ : Set (Bool × Bool))
      (liftPairNonempty diamondInfFront) (liftPairNonempty diamondSupRear) :=
  DefinableLattice.ofComparable Set.univ
    (liftPairNonempty diamondInfFront) (liftPairNonempty diamondSupRear)
    (false, false) (true, false) (Set.mem_univ _) (Set.mem_univ _)
    (lt_of_le_of_ne (by decide) (by decide))
    (fun p hp ↦ by
      rw [liftPairNonempty, liftPairSet_of_subset _ _ (Set.subset_univ _)]
      intro y hy; have hy' : y ∈ (p : Set (Bool × Bool)) := by simpa using hy
      rw [hp] at hy'; rcases hy' with rfl | rfl <;> decide)
    (fun p hp ↦ by
      rw [liftPairNonempty, liftPairSet_of_subset _ _ (Set.subset_univ _)]
      intro y hy; have hy' : y ∈ (p : Set (Bool × Bool)) := by simpa using hy
      rw [hp] at hy'; rcases hy' with rfl | rfl <;> decide)

/-- The full $4$-element diamond definable lattice built via `ofTightDiamond`. -/
noncomputable def diamondFull :
    DefinableLattice (· ≤ ·) (Set.univ : Set (Bool × Bool))
      (liftPairNonempty diamondInfFront) (liftPairNonempty diamondSupRear) :=
  DefinableLattice.ofTightDiamond Set.univ
    (liftPairNonempty diamondInfFront) (liftPairNonempty diamondSupRear)
    (false, false) (true, false) (false, true) (true, true) (by decide)
    ((isTightChainOn_univ _ _ _ _).2 diamond_isTightChain)
    (fun p _ ↦ by
      rw [liftPairNonempty, liftPairSet_of_subset _ _ (Set.subset_univ _)]; exact fun _ _ ↦ bot_le)
    (fun p _ ↦ by
      rw [liftPairNonempty, liftPairSet_of_subset _ _ (Set.subset_univ _)]; exact fun _ _ ↦ le_top)
    (fun a _ b _ _ hab p hp ↦ by
      simp_rw [liftPairNonempty, liftPairSet_of_subset _ _ (Set.subset_univ _)]
      refine ⟨?_, ?_⟩
      · intro y hy; have hy' : y ∈ (p : Set (Bool × Bool)) := by simpa using hy
        rw [hp] at hy'; rcases hy' with rfl | rfl <;> [exact le_rfl; exact hab]
      · intro y hy; have hy' : y ∈ (p : Set (Bool × Bool)) := by simpa using hy
        rw [hp] at hy'; rcases hy' with rfl | rfl <;> [exact hab; exact le_rfl])

theorem diamondChain2_lt_diamondFull : diamondChain2 < diamondFull := by
  refine lt_of_le_of_ne ⟨?_, ?_, ?_⟩ ?_
  · simp [diamondChain2, diamondFull]
  · intro p hp
    have hp2 := UnorderedPair.eq_pair_of_subset hp
    have hfull_inf := (diamondFull.isInf p (hp.trans (by simp [diamondChain2, diamondFull]))).2.1
    exact le_antisymm bot_le (hfull_inf (false, false) (hp2 ▸ by simp))
  · intro p hp
    have hp2 := UnorderedPair.eq_pair_of_subset hp
    have hfull_isSup := diamondFull.isSup p (hp.trans (by simp [diamondChain2, diamondFull]))
    have hle1 : diamondFull.supOp p (hp.trans (by simp [diamondChain2, diamondFull])) ≤
        (true, false) := by
      apply hfull_isSup.2.2 (true, false) (by simp [diamondFull])
      intro w hw; rw [hp2] at hw; rcases hw with rfl | rfl <;> decide
    exact (le_antisymm hle1 (hfull_isSup.2.1 (true, false) (hp2 ▸ by simp))).symm
  · intro heq
    have hmem : (true, true) ∈ diamondFull.carrier := by simp [diamondFull]
    rw [← heq] at hmem; simp [diamondChain2] at hmem

theorem diamond_exists_maximal :
    ∃ M : DefinableLattice (· ≤ ·) (Set.univ : Set (Bool × Bool))
      (liftPairNonempty diamondInfFront) (liftPairNonempty diamondSupRear),
      diamondChain2 ≤ M ∧ IsMax M :=
  DefinableLattice.exists_maximal_definableLattice diamondChain2

end DiamondWitness

end Papers.arxiv_2505_01444
