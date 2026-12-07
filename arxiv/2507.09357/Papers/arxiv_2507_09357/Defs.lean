module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Maram Almahariq, "On approximately ideals: primary and 1-absorbing ideals in descriptive relator
spaces", arXiv:2507.09357 (v1), https://arxiv.org/abs/2507.09357v1. Original paper copyright (c)
2025 Maram Almahariq, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Topology.Proximity.Descriptive
public import Mathlib.Data.PNat.Basic

/-!
# Descriptive Proximity Recalls, Positive Powers, and Approximate Rings

This module sets up the foundational definitions and APIs for descriptive proximity spaces,
positive integer powers in a magma, and approximate groups and rings from Maram Almahariq,
*"On approximately ideals: primary and 1-absorbing ideals in descriptive relator spaces"*
(`arXiv:2507.09357v1`).

Rather than redefining descriptive intersection, descriptive nearness, or upper approximation,
this module reuses `CechProximity.descriptiveInter`, `CechProximity.ofFeature`, and the induced
closure operator `(CechProximity.ofFeature Φ).closure` from
`PaperLib.Topology.Proximity.Descriptive`.

## Main declarations

* `Papers.arxiv_2507_09357.descriptiveInter_comm`, `descriptiveInter_empty_left`,
  `descriptiveInter_empty_right`, `descriptiveInter_nonempty_iff`: descriptive intersection
  recalls.
* `Papers.arxiv_2507_09357.not_descNear_empty_right`, `not_descNear_empty_left`,
  `descNear_comm`, `descNear_iff_descriptiveInter_nonempty`, `descNear_union_right`,
  `descNear_union_left`: paper recalls of axioms `(DP.0)`–`(DP.3)`.
* `Papers.arxiv_2507_09357.mem_closure_ofFeature_iff`, `mem_closure_ofFeature_iff_rel`,
  `mem_closure_ofFeature_iff_exists`, `subset_closure_ofFeature`, `closure_ofFeature_mono`,
  `closure_ofFeature_empty`, `closure_ofFeature_univ`, `closure_ofFeature_idem`,
  `closure_ofFeature_union`, `closure_ofFeature_inter_subset`, `closure_ofFeature_id`,
  `closure_ofFeature_nonempty_iff`, `closure_ofFeature_prodMap_prod`: API for
  `(CechProximity.ofFeature Φ).closure`.
* `Papers.arxiv_2507_09357.posPow`: positive integer exponentiation `x ^ n` (`n : ℕ+`) in an
  arbitrary multiplicative magma `[Mul X]`.
* `Papers.arxiv_2507_09357.IsApproxMulGroupoid`, `IsApproxAddGroupoid`, `IsApproxSemigroup`,
  `IsApproxAddSemigroup`, `IsApproxGroup`, `IsApproxAddGroup`, `IsApproxAddCommGroup`:
  approximate groupoids, semigroups, and groups.
* `Papers.arxiv_2507_09357.IsApproxRing`, `IsApproxCommRing`, `IsApproxUnitalRing`,
  `IsApproxUnitalCommRing`: approximate rings and unital commutative approximate rings.

## Source correspondence

* Section 1, descriptive intersection and axioms `(DP.0)`–`(DP.3)`: `descriptiveInter_comm`,
  `descriptiveInter_empty_left`, `descriptiveInter_empty_right`, `descriptiveInter_nonempty_iff`,
  `not_descNear_empty_right`, `not_descNear_empty_left`, `descNear_comm`,
  `descNear_iff_descriptiveInter_nonempty`, `descNear_union_right`, `descNear_union_left`.
* Section 1, upper approximation `Φ^* N`: `(CechProximity.ofFeature Φ).closure`,
  `mem_closure_ofFeature_iff`, `mem_closure_ofFeature_iff_rel`, and `closure_ofFeature_*`.
* Section 1, Definition 1 (`(AH₁)`–`(AH₄)`): `IsApproxMulGroupoid`, `IsApproxSemigroup`,
  `IsApproxGroup`, `IsApproxAddGroupoid`, `IsApproxAddSemigroup`, `IsApproxAddGroup`,
  `IsApproxAddCommGroup`.
* Section 1, Definition 2 (`(AR₁)`–`(AR₅)`): `IsApproxRing`, `IsApproxCommRing`,
  `IsApproxUnitalRing`, `IsApproxUnitalCommRing`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_09357

open CechProximity

section DescriptiveProximityRecalls

variable {X Y : Type*}

/-- Descriptive intersection is symmetric in its two set arguments. -/
theorem descriptiveInter_comm (Φ : X → Y) (W Q : Set X) :
    descriptiveInter Φ W Q = descriptiveInter Φ Q W :=
  CechProximity.descriptiveInter_comm Φ W Q

/-- Descriptive intersection with `∅` on the left is empty. -/
theorem descriptiveInter_empty_left (Φ : X → Y) (Q : Set X) : descriptiveInter Φ ∅ Q = ∅ :=
  CechProximity.descriptiveInter_empty_left Φ Q

/-- Descriptive intersection with `∅` on the right is empty. -/
theorem descriptiveInter_empty_right (Φ : X → Y) (W : Set X) : descriptiveInter Φ W ∅ = ∅ :=
  CechProximity.descriptiveInter_empty_right Φ W

/-- Descriptive intersection is nonempty iff the feature images `Φ '' W` and `Φ '' Q` overlap. -/
theorem descriptiveInter_nonempty_iff {Φ : X → Y} {W Q : Set X} :
    (descriptiveInter Φ W Q).Nonempty ↔ (Φ '' W ∩ Φ '' Q).Nonempty :=
  CechProximity.nonempty_descriptiveInter_iff

/-- Every subset is descriptively far from the empty set on the right (`(DP.0)`). -/
theorem not_descNear_empty_right (Φ : X → Y) (K : Set X) : ¬ (ofFeature Φ).Rel K ∅ :=
  CechProximity.empty_right

/-- The empty set is descriptively far from every subset on the left (`(DP.0)`). -/
theorem not_descNear_empty_left (Φ : X → Y) (S : Set X) : ¬ (ofFeature Φ).Rel ∅ S :=
  CechProximity.empty_left

/-- Descriptive nearness is symmetric (`(DP.1)`). -/
theorem descNear_comm {Φ : X → Y} {K S : Set X} : (ofFeature Φ).Rel S K ↔ (ofFeature Φ).Rel K S :=
  CechProximity.symm_iff

/-- Two subsets are descriptively near iff their descriptive intersection is nonempty
(`(DP.2)`). -/
theorem descNear_iff_descriptiveInter_nonempty {Φ : X → Y} {K S : Set X} :
    (ofFeature Φ).Rel K S ↔ (descriptiveInter Φ K S).Nonempty :=
  CechProximity.rel_ofFeature_iff_nonempty_descriptiveInter

/-- Descriptive nearness distributes over binary unions in the right argument (`(DP.3)`). -/
theorem descNear_union_right {Φ : X → Y} {K S L : Set X} :
    (ofFeature Φ).Rel K (S ∪ L) ↔ (ofFeature Φ).Rel K S ∨ (ofFeature Φ).Rel K L :=
  CechProximity.union_iff

/-- Descriptive nearness distributes over binary unions in the left argument (`(DP.3)`). -/
theorem descNear_union_left {Φ : X → Y} {K S L : Set X} :
    (ofFeature Φ).Rel (K ∪ L) S ↔ (ofFeature Φ).Rel K S ∨ (ofFeature Φ).Rel L S :=
  CechProximity.union_left_iff

/-- Membership characterization for `(ofFeature Φ).closure N` in terms of feature images. -/
@[scoped grind =]
theorem mem_closure_ofFeature_iff {Φ : X → Y} {N : Set X} {x : X} :
    x ∈ (ofFeature Φ).closure N ↔ Φ x ∈ Φ '' N := by
  rw [CechProximity.closure_ofFeature_eq, Set.mem_preimage]

/-- Membership in the descriptive upper approximation `(ofFeature Φ).closure N` in terms of
singleton descriptive nearness `{x} δ_Φ N`. -/
theorem mem_closure_ofFeature_iff_rel {Φ : X → Y} {N : Set X} {x : X} :
    x ∈ (ofFeature Φ).closure N ↔ (ofFeature Φ).Rel {x} N := by
  rw [mem_closure_ofFeature_iff, CechProximity.rel_ofFeature_iff, Set.image_singleton,
    Set.singleton_inter_nonempty]

/-- Membership in `(ofFeature Φ).closure N` witnessed by an element of `N` with the same probe
image. -/
theorem mem_closure_ofFeature_iff_exists {Φ : X → Y} {N : Set X} {x : X} :
    x ∈ (ofFeature Φ).closure N ↔ ∃ y ∈ N, Φ y = Φ x := by
  rw [mem_closure_ofFeature_iff, Set.mem_image]

/-- Every subset is contained in its descriptive upper approximation `(ofFeature Φ).closure N`. -/
theorem subset_closure_ofFeature (Φ : X → Y) (N : Set X) : N ⊆ (ofFeature Φ).closure N :=
  fun x hx ↦ mem_closure_ofFeature_iff_exists.mpr ⟨x, hx, rfl⟩

/-- Descriptive upper approximation `(ofFeature Φ).closure` is monotone under set inclusion. -/
theorem closure_ofFeature_mono (Φ : X → Y) : Monotone (ofFeature Φ).closure :=
  fun _ _ hAB _ hx ↦
    mem_closure_ofFeature_iff.mpr (Set.image_mono hAB (mem_closure_ofFeature_iff.mp hx))

/-- The descriptive upper approximation of the empty set is empty. -/
@[scoped simp]
theorem closure_ofFeature_empty (Φ : X → Y) : (ofFeature Φ).closure ∅ = ∅ := by ext x; simp

/-- The descriptive upper approximation of `Set.univ` is `Set.univ`. -/
@[scoped simp]
theorem closure_ofFeature_univ (Φ : X → Y) : (ofFeature Φ).closure Set.univ = Set.univ := by
  ext x; simp

/-- Descriptive upper approximation `(ofFeature Φ).closure` is idempotent. -/
@[scoped simp]
theorem closure_ofFeature_idem (Φ : X → Y) (N : Set X) :
    (ofFeature Φ).closure ((ofFeature Φ).closure N) = (ofFeature Φ).closure N := by
  apply Set.Subset.antisymm
  · intro x hx
    rcases mem_closure_ofFeature_iff_exists.mp hx with ⟨y, hy, hyx⟩
    rcases mem_closure_ofFeature_iff_exists.mp hy with ⟨z, hz, hzy⟩
    exact mem_closure_ofFeature_iff_exists.mpr ⟨z, hz, hzy.trans hyx⟩
  · exact subset_closure_ofFeature Φ ((ofFeature Φ).closure N)

/-- Descriptive upper approximation distributes over binary unions. -/
@[scoped simp]
theorem closure_ofFeature_union (Φ : X → Y) (A B : Set X) :
    (ofFeature Φ).closure (A ∪ B) = (ofFeature Φ).closure A ∪ (ofFeature Φ).closure B := by
  ext x; simp [Set.image_union]

/-- Upper approximation of an intersection is contained in the intersection of the upper
approximations. -/
theorem closure_ofFeature_inter_subset (Φ : X → Y) (A B : Set X) :
    (ofFeature Φ).closure (A ∩ B) ⊆ (ofFeature Φ).closure A ∩ (ofFeature Φ).closure B :=
  fun _ hx ↦ ⟨closure_ofFeature_mono Φ Set.inter_subset_left hx,
    closure_ofFeature_mono Φ Set.inter_subset_right hx⟩

/-- Descriptive upper approximation along `id` is the identity on subsets. -/
@[scoped simp]
theorem closure_ofFeature_id (N : Set X) : (ofFeature (id : X → X)).closure N = N := by
  ext x; simp

/-- The upper approximation `(ofFeature Φ).closure N` is nonempty iff `N` is nonempty. -/
@[scoped simp]
theorem closure_ofFeature_nonempty_iff {Φ : X → Y} {N : Set X} :
    ((ofFeature Φ).closure N).Nonempty ↔ N.Nonempty := by
  refine ⟨?_, fun hN ↦ hN.mono (subset_closure_ofFeature Φ N)⟩
  rintro ⟨x, hx⟩
  rcases mem_closure_ofFeature_iff_exists.mp hx with ⟨y, hy, -⟩
  exact ⟨y, hy⟩

/-- Upper approximation along a product probe map factors over set products. -/
@[scoped simp]
theorem closure_ofFeature_prodMap_prod {X₁ Y₁ X₂ Y₂ : Type*} (Φ₁ : X₁ → Y₁) (Φ₂ : X₂ → Y₂)
    (A : Set X₁) (B : Set X₂) :
    (ofFeature (Prod.map Φ₁ Φ₂)).closure (A ×ˢ B) =
      (ofFeature Φ₁).closure A ×ˢ (ofFeature Φ₂).closure B := by
  ext ⟨x₁, x₂⟩
  simp only [mem_closure_ofFeature_iff_exists, Set.mem_prod, Prod.exists, Prod.map_apply,
    Prod.mk.injEq]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, ha₁, hb₂⟩ ↦ ⟨⟨a, ha, ha₁⟩, ⟨b, hb, hb₂⟩⟩,
    fun ⟨⟨a, ha, ha₁⟩, ⟨b, hb, hb₂⟩⟩ ↦ ⟨a, b, ⟨ha, hb⟩, ha₁, hb₂⟩⟩

end DescriptiveProximityRecalls

section PosPow

/-- Positive integer power `x ^ n` (`n : ℕ+`) in a multiplicative magma `[Mul X]`, defined by
right-associated iteration starting at `posPow x 1 = x`. -/
def posPow {X : Type*} [Mul X] (x : X) (n : ℕ+) : X :=
  Nat.rec x (fun _ acc ↦ acc * x) n.natPred

/-- Explicit recursion formula for `posPow`. -/
theorem posPow_def {X : Type*} [Mul X] (x : X) (n : ℕ+) :
    posPow x n = Nat.rec x (fun _ acc ↦ acc * x) n.natPred := by rfl

@[simp, grind =]
theorem posPow_one {X : Type*} [Mul X] (x : X) : posPow x 1 = x := by rfl

@[simp, grind =]
theorem posPow_add_one {X : Type*} [Mul X] (x : X) (n : ℕ+) :
    posPow x (n + 1) = posPow x n * x := by
  have hpred : (n + 1).natPred = n.natPred + 1 := by
    rw [PNat.natPred, PNat.add_coe, PNat.val_ofNat, Nat.add_sub_cancel, PNat.natPred_add_one]
  rw [posPow_def, hpred]; rfl

@[simp]
theorem posPow_eq_pow {X : Type*} [Monoid X] (x : X) (n : ℕ+) : posPow x n = x ^ (n : ℕ) := by
  induction n using PNat.recOn with
  | one => simp
  | succ m ih => rw [posPow_add_one, ih, PNat.add_coe, PNat.val_ofNat, pow_succ]

/-- Multiplicative homomorphisms preserve `posPow`. -/
theorem map_posPow {X Y F : Type*} [Mul X] [Mul Y] [FunLike F X Y] [MulHomClass F X Y]
    (f : F) (x : X) (n : ℕ+) : f (posPow x n) = posPow (f x) n := by
  induction n using PNat.recOn with
  | one => simp
  | succ m ih => rw [posPow_add_one, map_mul, ih, posPow_add_one]

/-- Positive powers in a semigroup satisfy the law of exponents `x ^ (m + n) = x ^ m * x ^ n`. -/
theorem posPow_add {X : Type*} [Semigroup X] (x : X) (m n : ℕ+) :
    posPow x (m + n) = posPow x m * posPow x n := by
  induction n using PNat.recOn with
  | one => rw [posPow_add_one, posPow_one]
  | succ k ih => rw [← add_assoc, posPow_add_one, ih, posPow_add_one, mul_assoc]

/-- Left multiplication by `x` commutes with `posPow x n` in any semigroup. -/
theorem mul_posPow {X : Type*} [Semigroup X] (x : X) (n : ℕ+) :
    x * posPow x n = posPow x n * x := by
  simpa [posPow_add, posPow_one] using congrArg (posPow x) (add_comm (1 : ℕ+) n)

/-- Positive powers in a semigroup satisfy `x ^ (m * n) = (x ^ m) ^ n`. -/
theorem posPow_mul {X : Type*} [Semigroup X] (x : X) (m n : ℕ+) :
    posPow x (m * n) = posPow (posPow x m) n := by
  induction n using PNat.recOn with
  | one => rw [mul_one, posPow_one]
  | succ k ih => rw [mul_add, mul_one, posPow_add, ih, posPow_add_one]

/-- Positive powers distribute over multiplication in a commutative semigroup. -/
theorem posPow_mul_distrib {X : Type*} [CommSemigroup X] (x y : X) (n : ℕ+) :
    posPow (x * y) n = posPow x n * posPow y n := by
  induction n using PNat.recOn with
  | one => simp
  | succ k ih => rw [posPow_add_one, ih, posPow_add_one, posPow_add_one]; ac_rfl

/-- Any multiplicatively closed subset `R` contains all positive powers of its elements. -/
theorem posPow_mem_of_mul_closed {X : Type*} [Mul X] {R : Set X}
    (hR : ∀ ⦃a b⦄, a ∈ R → b ∈ R → a * b ∈ R) {x : X} (hx : x ∈ R) (n : ℕ+) :
    posPow x n ∈ R := by
  induction n using PNat.recOn with
  | one => simpa using hx
  | succ k ih => rw [posPow_add_one]; exact hR ih hx

@[simp]
theorem posPow_prod {X₁ X₂ : Type*} [Mul X₁] [Mul X₂] (x : X₁) (y : X₂) (n : ℕ+) :
    posPow (x, y) n = (posPow x n, posPow y n) := by
  induction n using PNat.recOn with
  | one => rfl
  | succ k ih => rw [posPow_add_one, ih, Prod.mk_mul_mk, posPow_add_one, posPow_add_one]

end PosPow

section ApproxAlgebra

variable {X Y : Type*}

/-- Subset `H` of a multiplicative magma `X` whose products of elements of `H` lie in the
descriptive upper approximation `(ofFeature Φ).closure H`. -/
@[to_additive /-- Subset `H` of an additive magma `X` whose sums of elements of `H` lie in the
descriptive upper approximation `(ofFeature Φ).closure H`. -/]
def IsApproxMulGroupoid [Mul X] (Φ : X → Y) (H : Set X) : Prop :=
  ∀ ⦃a b⦄, a ∈ H → b ∈ H → a * b ∈ (ofFeature Φ).closure H

@[to_additive]
theorem isApproxMulGroupoid_def [Mul X] (Φ : X → Y) (H : Set X) :
    IsApproxMulGroupoid Φ H ↔ ∀ ⦃a b⦄, a ∈ H → b ∈ H → a * b ∈ (ofFeature Φ).closure H := Iff.rfl

@[to_additive (attr := simp, grind =)]
theorem isApproxMulGroupoid_iff [Mul X] {Φ : X → Y} {H : Set X} :
    IsApproxMulGroupoid Φ H ↔ ∀ ⦃a b⦄, a ∈ H → b ∈ H → a * b ∈ (ofFeature Φ).closure H := Iff.rfl

/-- By idempotence of `(ofFeature Φ).closure`, `(ofFeature Φ).closure H` is an approximate
groupoid under `Φ` if and only if it is closed under multiplication. -/
@[to_additive /-- By idempotence of `(ofFeature Φ).closure`, `(ofFeature Φ).closure H` is an
approximate additive groupoid under `Φ` if and only if it is closed under addition. -/]
theorem isApproxMulGroupoid_closure_ofFeature_iff [Mul X] {Φ : X → Y} {H : Set X} :
    IsApproxMulGroupoid Φ ((ofFeature Φ).closure H) ↔
      ∀ ⦃a b⦄, a ∈ (ofFeature Φ).closure H → b ∈ (ofFeature Φ).closure H →
        a * b ∈ (ofFeature Φ).closure H := by
  rw [isApproxMulGroupoid_iff, closure_ofFeature_idem]

/-- Approximate multiplicative semigroup: `H` is an approximate multiplicative groupoid on which
multiplication is associative. -/
@[to_additive /-- Approximate additive semigroup: `H` is an approximate additive groupoid on which
addition is associative. -/]
def IsApproxSemigroup [Mul X] (Φ : X → Y) (H : Set X) : Prop :=
  IsApproxMulGroupoid Φ H ∧ ∀ ⦃a b c⦄, a ∈ H → b ∈ H → c ∈ H → a * b * c = a * (b * c)

@[to_additive]
theorem isApproxSemigroup_def [Mul X] (Φ : X → Y) (H : Set X) :
    IsApproxSemigroup Φ H ↔
      IsApproxMulGroupoid Φ H ∧ ∀ ⦃a b c⦄, a ∈ H → b ∈ H → c ∈ H → a * b * c = a * (b * c) :=
  Iff.rfl

@[to_additive (attr := grind =)]
theorem isApproxSemigroup_iff [Mul X] {Φ : X → Y} {H : Set X} :
    IsApproxSemigroup Φ H ↔
      IsApproxMulGroupoid Φ H ∧ ∀ ⦃a b c⦄, a ∈ H → b ∈ H → c ∈ H → a * b * c = a * (b * c) :=
  Iff.rfl

@[to_additive]
theorem IsApproxSemigroup.isApproxMulGroupoid [Mul X] {Φ : X → Y} {H : Set X}
    (hH : IsApproxSemigroup Φ H) : IsApproxMulGroupoid Φ H := hH.1

@[to_additive]
theorem IsApproxSemigroup.mul_mem_upperApprox [Mul X] {Φ : X → Y} {H : Set X}
    (hH : IsApproxSemigroup Φ H) {a b : X} (ha : a ∈ H) (hb : b ∈ H) :
    a * b ∈ (ofFeature Φ).closure H := hH.1 ha hb

@[to_additive]
theorem IsApproxSemigroup.mul_assoc [Mul X] {Φ : X → Y} {H : Set X}
    (hH : IsApproxSemigroup Φ H) {a b c : X} (ha : a ∈ H) (hb : b ∈ H) (hc : c ∈ H) :
    a * b * c = a * (b * c) := hH.2 ha hb hc

/-- Approximate multiplicative group: an approximate semigroup `H` admitting an identity element
`e ∈ (ofFeature Φ).closure H` for `H` such that every element of `H` has a two-sided inverse in
`H` relative to `e`. -/
@[to_additive /-- Approximate additive group: an approximate additive semigroup `H` admitting a
zero element `e ∈ (ofFeature Φ).closure H` for `H` such that every element of `H` has a two-sided
additive inverse in `H` relative to `e`. -/]
def IsApproxGroup [Mul X] (Φ : X → Y) (H : Set X) : Prop :=
  IsApproxSemigroup Φ H ∧ ∃ e ∈ (ofFeature Φ).closure H,
    (∀ a ∈ H, a * e = a ∧ e * a = a) ∧ ∀ a ∈ H, ∃ b ∈ H, a * b = e ∧ b * a = e

@[to_additive]
theorem isApproxGroup_def [Mul X] (Φ : X → Y) (H : Set X) :
    IsApproxGroup Φ H ↔
      IsApproxSemigroup Φ H ∧ ∃ e ∈ (ofFeature Φ).closure H,
        (∀ a ∈ H, a * e = a ∧ e * a = a) ∧ ∀ a ∈ H, ∃ b ∈ H, a * b = e ∧ b * a = e := Iff.rfl

@[to_additive (attr := grind =)]
theorem isApproxGroup_iff [Mul X] {Φ : X → Y} {H : Set X} :
    IsApproxGroup Φ H ↔
      IsApproxSemigroup Φ H ∧ ∃ e ∈ (ofFeature Φ).closure H,
        (∀ a ∈ H, a * e = a ∧ e * a = a) ∧ ∀ a ∈ H, ∃ b ∈ H, a * b = e ∧ b * a = e := Iff.rfl

@[to_additive]
theorem IsApproxGroup.isApproxSemigroup [Mul X] {Φ : X → Y} {H : Set X}
    (hH : IsApproxGroup Φ H) : IsApproxSemigroup Φ H := hH.1

/-- Approximate abelian group: an approximate additive group whose addition is commutative on `H`.
-/
def IsApproxAddCommGroup [Add X] (Φ : X → Y) (H : Set X) : Prop :=
  IsApproxAddGroup Φ H ∧ ∀ ⦃a b⦄, a ∈ H → b ∈ H → a + b = b + a

theorem isApproxAddCommGroup_def [Add X] (Φ : X → Y) (H : Set X) :
    IsApproxAddCommGroup Φ H ↔
      IsApproxAddGroup Φ H ∧ ∀ ⦃a b⦄, a ∈ H → b ∈ H → a + b = b + a := Iff.rfl

@[grind =]
theorem isApproxAddCommGroup_iff [Add X] {Φ : X → Y} {H : Set X} :
    IsApproxAddCommGroup Φ H ↔
      IsApproxAddGroup Φ H ∧ ∀ ⦃a b⦄, a ∈ H → b ∈ H → a + b = b + a := Iff.rfl

theorem IsApproxAddCommGroup.isApproxAddGroup [Add X] {Φ : X → Y} {H : Set X}
    (hH : IsApproxAddCommGroup Φ H) : IsApproxAddGroup Φ H := hH.1

/-- Approximate ring `R` in `(X, 0, +, -, *)` under probe `Φ`: `(R, +)` forms an approximate
abelian group with identity `0 ∈ (ofFeature Φ).closure R` and negation in `R`, `(R, *)` forms an
approximate semigroup, and multiplication distributes over addition on `R`. -/
def IsApproxRing [Zero X] [Add X] [Neg X] [Mul X] (Φ : X → Y) (R : Set X) : Prop :=
  (0 : X) ∈ (ofFeature Φ).closure R ∧
    (∀ ⦃a b⦄, a ∈ R → b ∈ R → a + b ∈ (ofFeature Φ).closure R) ∧
    (∀ ⦃a b c⦄, a ∈ R → b ∈ R → c ∈ R → a + b + c = a + (b + c)) ∧
    (∀ ⦃a b⦄, a ∈ R → b ∈ R → a + b = b + a) ∧
    (∀ ⦃a⦄, a ∈ R → a + 0 = a ∧ 0 + a = a) ∧
    (∀ ⦃a⦄, a ∈ R → -a ∈ R) ∧
    (∀ ⦃a⦄, a ∈ R → a + -a = 0 ∧ -a + a = 0) ∧
    IsApproxSemigroup Φ R ∧
    (∀ ⦃a b c⦄, a ∈ R → b ∈ R → c ∈ R →
      a * (b + c) = a * b + a * c ∧ (a + b) * c = a * c + b * c)

theorem isApproxRing_def [Zero X] [Add X] [Neg X] [Mul X] (Φ : X → Y) (R : Set X) :
    IsApproxRing Φ R ↔
      (0 : X) ∈ (ofFeature Φ).closure R ∧
        (∀ ⦃a b⦄, a ∈ R → b ∈ R → a + b ∈ (ofFeature Φ).closure R) ∧
        (∀ ⦃a b c⦄, a ∈ R → b ∈ R → c ∈ R → a + b + c = a + (b + c)) ∧
        (∀ ⦃a b⦄, a ∈ R → b ∈ R → a + b = b + a) ∧
        (∀ ⦃a⦄, a ∈ R → a + 0 = a ∧ 0 + a = a) ∧
        (∀ ⦃a⦄, a ∈ R → -a ∈ R) ∧
        (∀ ⦃a⦄, a ∈ R → a + -a = 0 ∧ -a + a = 0) ∧
        IsApproxSemigroup Φ R ∧
        (∀ ⦃a b c⦄, a ∈ R → b ∈ R → c ∈ R →
          a * (b + c) = a * b + a * c ∧ (a + b) * c = a * c + b * c) := Iff.rfl

@[grind =]
theorem isApproxRing_iff [Zero X] [Add X] [Neg X] [Mul X] {Φ : X → Y} {R : Set X} :
    IsApproxRing Φ R ↔
      (0 : X) ∈ (ofFeature Φ).closure R ∧
        (∀ ⦃a b⦄, a ∈ R → b ∈ R → a + b ∈ (ofFeature Φ).closure R) ∧
        (∀ ⦃a b c⦄, a ∈ R → b ∈ R → c ∈ R → a + b + c = a + (b + c)) ∧
        (∀ ⦃a b⦄, a ∈ R → b ∈ R → a + b = b + a) ∧
        (∀ ⦃a⦄, a ∈ R → a + 0 = a ∧ 0 + a = a) ∧
        (∀ ⦃a⦄, a ∈ R → -a ∈ R) ∧
        (∀ ⦃a⦄, a ∈ R → a + -a = 0 ∧ -a + a = 0) ∧
        IsApproxSemigroup Φ R ∧
        (∀ ⦃a b c⦄, a ∈ R → b ∈ R → c ∈ R →
          a * (b + c) = a * b + a * c ∧ (a + b) * c = a * c + b * c) := Iff.rfl

theorem IsApproxRing.zero_mem_upperApprox [Zero X] [Add X] [Neg X] [Mul X]
    {Φ : X → Y} {R : Set X} (hR : IsApproxRing Φ R) : (0 : X) ∈ (ofFeature Φ).closure R := hR.1

theorem IsApproxRing.add_mem_upperApprox [Zero X] [Add X] [Neg X] [Mul X]
    {Φ : X → Y} {R : Set X} (hR : IsApproxRing Φ R) {a b : X} (ha : a ∈ R) (hb : b ∈ R) :
    a + b ∈ (ofFeature Φ).closure R := hR.2.1 ha hb

theorem IsApproxRing.neg_mem [Zero X] [Add X] [Neg X] [Mul X]
    {Φ : X → Y} {R : Set X} (hR : IsApproxRing Φ R) {a : X} (ha : a ∈ R) : -a ∈ R :=
  hR.2.2.2.2.2.1 ha

theorem IsApproxRing.isApproxSemigroup [Zero X] [Add X] [Neg X] [Mul X]
    {Φ : X → Y} {R : Set X} (hR : IsApproxRing Φ R) : IsApproxSemigroup Φ R :=
  hR.2.2.2.2.2.2.2.1

theorem IsApproxRing.mul_mem_upperApprox [Zero X] [Add X] [Neg X] [Mul X]
    {Φ : X → Y} {R : Set X} (hR : IsApproxRing Φ R) {a b : X} (ha : a ∈ R) (hb : b ∈ R) :
    a * b ∈ (ofFeature Φ).closure R := hR.isApproxSemigroup.mul_mem_upperApprox ha hb

/-- Every approximate ring is an approximate abelian group under addition with zero `0`. -/
theorem IsApproxRing.isApproxAddCommGroup [Zero X] [Add X] [Neg X] [Mul X]
    {Φ : X → Y} {R : Set X} (hR : IsApproxRing Φ R) : IsApproxAddCommGroup Φ R := by
  rcases hR with ⟨h0, hadd, hassoc, hcomm, hzero, hneg, hinv, -, -⟩
  exact ⟨⟨⟨hadd, hassoc⟩, 0, h0, fun a ha ↦ hzero ha, fun a ha ↦ ⟨-a, hneg ha, hinv ha⟩⟩, hcomm⟩

/-- Approximate commutative ring: an approximate ring whose multiplication is commutative on `R`.
-/
def IsApproxCommRing [Zero X] [Add X] [Neg X] [Mul X] (Φ : X → Y) (R : Set X) : Prop :=
  IsApproxRing Φ R ∧ ∀ ⦃a b⦄, a ∈ R → b ∈ R → a * b = b * a

theorem isApproxCommRing_def [Zero X] [Add X] [Neg X] [Mul X] (Φ : X → Y) (R : Set X) :
    IsApproxCommRing Φ R ↔ IsApproxRing Φ R ∧ ∀ ⦃a b⦄, a ∈ R → b ∈ R → a * b = b * a := Iff.rfl

@[grind =]
theorem isApproxCommRing_iff [Zero X] [Add X] [Neg X] [Mul X] {Φ : X → Y} {R : Set X} :
    IsApproxCommRing Φ R ↔ IsApproxRing Φ R ∧ ∀ ⦃a b⦄, a ∈ R → b ∈ R → a * b = b * a := Iff.rfl

theorem IsApproxCommRing.isApproxRing [Zero X] [Add X] [Neg X] [Mul X]
    {Φ : X → Y} {R : Set X} (hR : IsApproxCommRing Φ R) : IsApproxRing Φ R := hR.1

theorem IsApproxCommRing.mul_comm [Zero X] [Add X] [Neg X] [Mul X]
    {Φ : X → Y} {R : Set X} (hR : IsApproxCommRing Φ R) {a b : X} (ha : a ∈ R) (hb : b ∈ R) :
    a * b = b * a := hR.2 ha hb

/-- Constructor building `IsApproxCommRing Φ R` for a subset `R` of a commutative ring `X` from
approximate closure of `0`, `+`, `*` and closure under `-`. -/
theorem IsApproxCommRing.of_commRing [CommRing X] {Φ : X → Y} {R : Set X}
    (h0 : (0 : X) ∈ (ofFeature Φ).closure R)
    (hadd : ∀ ⦃a b⦄, a ∈ R → b ∈ R → a + b ∈ (ofFeature Φ).closure R)
    (hneg : ∀ ⦃a⦄, a ∈ R → -a ∈ R)
    (hmul : ∀ ⦃a b⦄, a ∈ R → b ∈ R → a * b ∈ (ofFeature Φ).closure R) :
    IsApproxCommRing Φ R :=
  ⟨⟨h0, hadd, fun a b c _ _ _ ↦ add_assoc a b c, fun a b _ _ ↦ add_comm a b,
    fun a _ ↦ ⟨add_zero a, zero_add a⟩, hneg,
    fun a _ ↦ ⟨add_neg_cancel a, neg_add_cancel a⟩,
    ⟨hmul, fun a b c _ _ _ ↦ mul_assoc a b c⟩,
    fun a b c _ _ _ ↦ ⟨mul_add a b c, add_mul a b c⟩⟩,
    fun a b _ _ ↦ _root_.mul_comm a b⟩

/-- The full ambient commutative ring `Set.univ` is an approximate commutative ring under any
probe `Φ`. -/
theorem isApproxCommRing_univ [CommRing X] (Φ : X → Y) :
    IsApproxCommRing Φ (Set.univ : Set X) :=
  IsApproxCommRing.of_commRing (by simp) (fun _ _ _ _ ↦ by simp) (fun _ _ ↦ trivial)
    (fun _ _ _ _ ↦ by simp)

/-- Approximate ring with unity: an approximate ring `R` such that `1 ∈ (ofFeature Φ).closure R`
acts as a two-sided multiplicative identity on `R`. -/
def IsApproxUnitalRing [Zero X] [One X] [Add X] [Neg X] [Mul X] (Φ : X → Y) (R : Set X) : Prop :=
  IsApproxRing Φ R ∧ (1 : X) ∈ (ofFeature Φ).closure R ∧ ∀ ⦃a⦄, a ∈ R → a * 1 = a ∧ 1 * a = a

theorem isApproxUnitalRing_def [Zero X] [One X] [Add X] [Neg X] [Mul X]
    (Φ : X → Y) (R : Set X) :
    IsApproxUnitalRing Φ R ↔
      IsApproxRing Φ R ∧ (1 : X) ∈ (ofFeature Φ).closure R ∧
        ∀ ⦃a⦄, a ∈ R → a * 1 = a ∧ 1 * a = a :=
  Iff.rfl

@[grind =]
theorem isApproxUnitalRing_iff [Zero X] [One X] [Add X] [Neg X] [Mul X]
    {Φ : X → Y} {R : Set X} :
    IsApproxUnitalRing Φ R ↔
      IsApproxRing Φ R ∧ (1 : X) ∈ (ofFeature Φ).closure R ∧
        ∀ ⦃a⦄, a ∈ R → a * 1 = a ∧ 1 * a = a :=
  Iff.rfl

theorem IsApproxUnitalRing.isApproxRing [Zero X] [One X] [Add X] [Neg X] [Mul X]
    {Φ : X → Y} {R : Set X} (hR : IsApproxUnitalRing Φ R) : IsApproxRing Φ R := hR.1

theorem IsApproxUnitalRing.one_mem_upperApprox [Zero X] [One X] [Add X] [Neg X] [Mul X]
    {Φ : X → Y} {R : Set X} (hR : IsApproxUnitalRing Φ R) :
    (1 : X) ∈ (ofFeature Φ).closure R := hR.2.1

/-- Approximate commutative ring with unity, combining `IsApproxCommRing` and
`IsApproxUnitalRing`. -/
def IsApproxUnitalCommRing [Zero X] [One X] [Add X] [Neg X] [Mul X]
    (Φ : X → Y) (R : Set X) : Prop :=
  IsApproxCommRing Φ R ∧ IsApproxUnitalRing Φ R

theorem isApproxUnitalCommRing_def [Zero X] [One X] [Add X] [Neg X] [Mul X]
    (Φ : X → Y) (R : Set X) :
    IsApproxUnitalCommRing Φ R ↔ IsApproxCommRing Φ R ∧ IsApproxUnitalRing Φ R := Iff.rfl

@[grind =]
theorem isApproxUnitalCommRing_iff [Zero X] [One X] [Add X] [Neg X] [Mul X]
    {Φ : X → Y} {R : Set X} :
    IsApproxUnitalCommRing Φ R ↔ IsApproxCommRing Φ R ∧ IsApproxUnitalRing Φ R := Iff.rfl

theorem IsApproxUnitalCommRing.isApproxCommRing [Zero X] [One X] [Add X] [Neg X] [Mul X]
    {Φ : X → Y} {R : Set X} (hR : IsApproxUnitalCommRing Φ R) : IsApproxCommRing Φ R := hR.1

theorem IsApproxUnitalCommRing.isApproxUnitalRing [Zero X] [One X] [Add X] [Neg X] [Mul X]
    {Φ : X → Y} {R : Set X} (hR : IsApproxUnitalCommRing Φ R) : IsApproxUnitalRing Φ R := hR.2

theorem IsApproxUnitalCommRing.isApproxRing [Zero X] [One X] [Add X] [Neg X] [Mul X]
    {Φ : X → Y} {R : Set X} (hR : IsApproxUnitalCommRing Φ R) : IsApproxRing Φ R := hR.1.1

/-- Constructor building `IsApproxUnitalCommRing Φ R` for a subset `R` of a commutative ring `X`
from approximate closure of `0`, `1`, `+`, `*` and closure under `-`. -/
theorem IsApproxUnitalCommRing.of_commRing [CommRing X] {Φ : X → Y} {R : Set X}
    (h0 : (0 : X) ∈ (ofFeature Φ).closure R)
    (h1 : (1 : X) ∈ (ofFeature Φ).closure R)
    (hadd : ∀ ⦃a b⦄, a ∈ R → b ∈ R → a + b ∈ (ofFeature Φ).closure R)
    (hneg : ∀ ⦃a⦄, a ∈ R → -a ∈ R)
    (hmul : ∀ ⦃a b⦄, a ∈ R → b ∈ R → a * b ∈ (ofFeature Φ).closure R) :
    IsApproxUnitalCommRing Φ R := by
  have hcomm : IsApproxCommRing Φ R := IsApproxCommRing.of_commRing h0 hadd hneg hmul
  exact ⟨hcomm, hcomm.isApproxRing, h1, fun a _ ↦ ⟨mul_one a, one_mul a⟩⟩

/-- The full ambient commutative ring `Set.univ` is an approximate unital commutative ring under
any probe `Φ`. -/
theorem isApproxUnitalCommRing_univ [CommRing X] (Φ : X → Y) :
    IsApproxUnitalCommRing Φ (Set.univ : Set X) :=
  IsApproxUnitalCommRing.of_commRing (by simp) (by simp) (fun _ _ _ _ ↦ by simp)
    (fun _ _ ↦ trivial) (fun _ _ _ _ ↦ by simp)

end ApproxAlgebra

end Papers.arxiv_2507_09357
