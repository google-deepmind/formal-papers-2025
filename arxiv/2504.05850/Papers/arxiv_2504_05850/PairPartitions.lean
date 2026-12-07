module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Schnetz, "Graphical functions with
   spin", arXiv:2504.05850 (v2), https://arxiv.org/abs/2504.05850. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import TauCeti.Combinatorics.Enumerative.PerfectMatching

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset

/-!
# Pair Partitions for One-, Two-, and Three-Point Spin Structures

We formalize the pair-partition index sets $\Pi_0^\alpha$, $\Pi_1^\alpha$, and $\Pi_2^\alpha$
introduced in Sections 4, 5, and 6 of `arXiv:2504.05850v2` (`gft2.tex`) via a unified
colored-singleton pair-partition carrier `ColoredPairPartition I C`:

* `PairPartition0 I` ($\Pi_0^\alpha$, $C = \mathrm{Empty}$): partitions of the spin index set $I$
  into unordered pairs, equivalent to `TauCeti.PerfectMatching I`.
* `PairPartition1 I` ($\Pi_1^\alpha$, $C = \mathrm{Unit}$): partitions of $I$ into pairs $\pi^0$
  and a single distinguished singleton slot $\pi^1$.
* `PairPartition2 I` ($\Pi_2^\alpha$, $C = \mathrm{Fin}\ 2$): partitions of $I$ into pairs $\pi^0$
  and two distinguished singleton slots $\pi^1, \pi^2$.

## Main declarations

* `ColoredPairPartition`, `PairPartition0`, `PairPartition1`, `PairPartition2`.
* `pairPartition0Equiv`, `pairPartition0ColoredEquiv`, `pairPartition1ColoredEquiv`,
  `pairPartition2ColoredEquiv`.
* `pairPartition0To1`, `pairPartition1To2`, `pairPartition0To2`.
* `pairCount`, `singletonCount`, `PairPartition2.slot0Count`, `PairPartition2.slot1Count`,
  `PairPartition2.two_mul_pairCount_add_slot0Count_add_slot1Count`.

## Source correspondence

Corresponds to `gft2.tex` (`arXiv:2504.05850v2`), Section 4
(lines 471--474), Section 5 (lines 568--574), and Section 6 (lines 713--718).

## Formalization notes

None.
-/

@[expose] public section

open scoped Nat

namespace Papers.arxiv_2504_05850

section ColoredPairPartition

/-- A **colored pair partition** of `I` with singleton colors in `C`: an involution `pair` on `I`
together with a partial coloring `label : I → Option C` defined precisely on the fixed points of
`pair`. -/
@[ext]
structure ColoredPairPartition (I C : Type*) where
  /-- The underlying involutive permutation whose 2-cycles form the pairs. -/
  pair : Equiv.Perm I
  /-- Proof that `pair` is an involution. -/
  pair_involutive : ∀ x, pair (pair x) = x
  /-- Singleton color assignment, defined precisely on fixed points of `pair`. -/
  label : I → Option C
  /-- Compatibility between the domain of `label` and the fixed points of `pair`. -/
  label_isSome_iff : ∀ x, (label x).isSome ↔ pair x = x

namespace ColoredPairPartition

variable {I C : Type*}

/-- Applying the underlying involution twice returns the original index. -/
@[simp, grind =]
theorem apply_apply (π : ColoredPairPartition I C) (x : I) : π.pair (π.pair x) = x :=
  π.pair_involutive x

/-- The underlying permutation of a colored pair partition is involutive. -/
theorem involutive (π : ColoredPairPartition I C) : Function.Involutive π.pair :=
  π.pair_involutive

/-- The inverse of an involutive pair permutation is itself. -/
@[simp]
theorem pair_symm (π : ColoredPairPartition I C) : π.pair.symm = π.pair :=
  Equiv.ext fun x => (π.pair.symm_apply_eq).mpr (π.apply_apply x).symm

/-- Pairing is symmetric: `π.pair x = y` if and only if `π.pair y = x`. -/
theorem pair_apply_eq_comm (π : ColoredPairPartition I C) {x y : I} :
    π.pair x = y ↔ π.pair y = x :=
  ⟨fun h => h ▸ π.apply_apply x, fun h => h ▸ π.apply_apply y⟩

/-- A point has `none` label if and only if it is moved by `pair`. -/
@[simp]
theorem label_eq_none_iff (π : ColoredPairPartition I C) (x : I) :
    π.label x = none ↔ π.pair x ≠ x := by
  rw [← Option.not_isSome_iff_eq_none, π.label_isSome_iff]

/-- If `π.label x = some c`, then `x` is a fixed point of `π.pair`. -/
theorem pair_eq_self_of_label_eq_some (π : ColoredPairPartition I C) {x : I} {c : C}
    (h : π.label x = some c) : π.pair x = x :=
  (π.label_isSome_iff x).mp (by simp [h])

/-- If `π.pair x ≠ x`, then `π.label x = none`. -/
theorem label_eq_none_of_pair_ne (π : ColoredPairPartition I C) {x : I} (h : π.pair x ≠ x) :
    π.label x = none :=
  (π.label_eq_none_iff x).mpr h

instance instDecidableEq [Fintype I] [DecidableEq I] [DecidableEq C] :
    DecidableEq (ColoredPairPartition I C) :=
  fun π₁ π₂ => decidable_of_iff (π₁.pair = π₂.pair ∧ π₁.label = π₂.label)
    ⟨fun ⟨h1, h2⟩ => ColoredPairPartition.ext h1 h2, fun h => h ▸ ⟨rfl, rfl⟩⟩

instance instFintype [Fintype I] [DecidableEq I] [Fintype C] :
    Fintype (ColoredPairPartition I C) :=
  Fintype.ofEquiv
    { p : Equiv.Perm I × (I → Option C) //
      (∀ x, p.1 (p.1 x) = x) ∧ ∀ x, (p.2 x).isSome ↔ p.1 x = x }
    { toFun := fun p => ⟨p.1.1, p.2.1, p.1.2, p.2.2⟩
      invFun := fun π => ⟨(π.pair, π.label), π.pair_involutive, π.label_isSome_iff⟩
      left_inv := fun p => by ext <;> rfl
      right_inv := fun π => by ext <;> rfl }

end ColoredPairPartition

end ColoredPairPartition

section PairPartition0

/-- An uncolored pair partition without singletons (`Π₀`), wrapping a `TauCeti.PerfectMatching`. -/
@[ext]
structure PairPartition0 (I : Type*) where
  /-- The underlying perfect matching on `I`. -/
  toPerfectMatching : TauCeti.PerfectMatching I

namespace PairPartition0

variable {I : Type*}

/-- Two elements of `PairPartition0 I` are equal if their underlying permutations agree. -/
theorem ext_perm {π₁ π₂ : PairPartition0 I}
    (h : π₁.toPerfectMatching.val = π₂.toPerfectMatching.val) : π₁ = π₂ :=
  PairPartition0.ext (Subtype.ext h)

/-- Applying the underlying perfect matching twice returns the original index. -/
@[grind =]
theorem apply_apply (π : PairPartition0 I) (x : I) :
    π.toPerfectMatching.val (π.toPerfectMatching.val x) = x :=
  π.toPerfectMatching.apply_apply x

/-- Every index is moved by an element of `PairPartition0 I`. -/
theorem apply_ne (π : PairPartition0 I) (x : I) : π.toPerfectMatching.val x ≠ x :=
  π.toPerfectMatching.apply_ne x

/-- The underlying permutation of `π : PairPartition0 I` is involutive. -/
theorem involutive (π : PairPartition0 I) : Function.Involutive π.toPerfectMatching.val :=
  π.apply_apply

/-- The inverse of the underlying permutation of `π : PairPartition0 I` is itself. -/
@[simp]
theorem perm_symm (π : PairPartition0 I) : π.toPerfectMatching.val.symm = π.toPerfectMatching.val :=
  Equiv.ext fun x => (π.toPerfectMatching.val.symm_apply_eq).mpr (π.apply_apply x).symm

instance instFintype [Fintype I] [DecidableEq I] : Fintype (PairPartition0 I) :=
  Fintype.ofEquiv (TauCeti.PerfectMatching I) ⟨PairPartition0.mk, PairPartition0.toPerfectMatching,
    fun _ => rfl, fun _ => rfl⟩

instance instDecidableEq [Fintype I] [DecidableEq I] : DecidableEq (PairPartition0 I) :=
  fun π₁ π₂ => decidable_of_iff (π₁.toPerfectMatching = π₂.toPerfectMatching)
    ⟨PairPartition0.ext, fun h => h ▸ rfl⟩

end PairPartition0

/-- Equivalence between `PairPartition0 I` and `TauCeti.PerfectMatching I`. -/
def pairPartition0Equiv (I : Type*) : PairPartition0 I ≃ TauCeti.PerfectMatching I where
  toFun := PairPartition0.toPerfectMatching
  invFun := PairPartition0.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Applying `pairPartition0Equiv` extracts `toPerfectMatching`. -/
@[simp, grind =]
theorem pairPartition0Equiv_apply {I : Type*} (π : PairPartition0 I) :
    pairPartition0Equiv I π = π.toPerfectMatching := rfl

/-- Applying `(pairPartition0Equiv I).symm` wraps a `TauCeti.PerfectMatching`. -/
@[simp, grind =]
theorem pairPartition0Equiv_symm_apply {I : Type*} (M : TauCeti.PerfectMatching I) :
    (pairPartition0Equiv I).symm M = ⟨M⟩ := rfl

/-- Equivalence between `PairPartition0 I` and `ColoredPairPartition I Empty`. -/
def pairPartition0ColoredEquiv (I : Type*) : PairPartition0 I ≃ ColoredPairPartition I Empty where
  toFun π :=
    { pair := π.toPerfectMatching.val
      pair_involutive := π.apply_apply
      label := fun _ => none
      label_isSome_iff := fun x => by simp [π.apply_ne x] }
  invFun π :=
    { toPerfectMatching := TauCeti.PerfectMatching.mk π.pair π.pair_involutive fun x hx => by
        have hs : (π.label x).isSome := (π.label_isSome_iff x).mpr hx
        cases h : π.label x with
        | none => simp [h] at hs
        | some c => exact Empty.elim c }
  left_inv π := PairPartition0.ext (Subtype.ext (by simp))
  right_inv π := by
    refine ColoredPairPartition.ext (by simp) (funext fun x => ?_)
    cases h : π.label x with
    | none => rfl
    | some c => exact Empty.elim c

/-- The pair permutation of `pairPartition0ColoredEquiv I π` is `π.toPerfectMatching.val`. -/
@[simp, grind =]
theorem pairPartition0ColoredEquiv_apply_pair {I : Type*} (π : PairPartition0 I) :
    (pairPartition0ColoredEquiv I π).pair = π.toPerfectMatching.val := rfl

/-- The label of `pairPartition0ColoredEquiv I π` is identically `none`. -/
@[simp, grind =]
theorem pairPartition0ColoredEquiv_apply_label {I : Type*} (π : PairPartition0 I) (x : I) :
    (pairPartition0ColoredEquiv I π).label x = none := rfl

/-- The underlying permutation of `(pairPartition0ColoredEquiv I).symm π` is `π.pair`. -/
@[simp, grind =]
theorem pairPartition0ColoredEquiv_symm_apply_val {I : Type*}
    (π : ColoredPairPartition I Empty) :
    ((pairPartition0ColoredEquiv I).symm π).toPerfectMatching.val = π.pair := by
  simp [pairPartition0ColoredEquiv]

end PairPartition0

section PairPartition1

/-- A pair partition with one uncolored singleton slot (`Π₁ = {(π⁰, π¹)}`), where 2-cycles of
`pair` form `π⁰` and fixed points of `pair` form `π¹`. -/
@[ext]
structure PairPartition1 (I : Type*) where
  /-- The underlying involutive permutation on `I`. -/
  pair : Equiv.Perm I
  /-- Proof that `pair` is an involution. -/
  pair_involutive : ∀ x, pair (pair x) = x

namespace PairPartition1

variable {I : Type*}

/-- Applying `pair` twice returns the original index. -/
@[simp, grind =]
theorem apply_apply (π : PairPartition1 I) (x : I) : π.pair (π.pair x) = x :=
  π.pair_involutive x

/-- The permutation `π.pair` is involutive. -/
theorem involutive (π : PairPartition1 I) : Function.Involutive π.pair :=
  π.pair_involutive

/-- The inverse of `π.pair` is itself. -/
@[simp]
theorem pair_symm (π : PairPartition1 I) : π.pair.symm = π.pair :=
  Equiv.ext fun x => (π.pair.symm_apply_eq).mpr (π.apply_apply x).symm

/-- Pairing is symmetric: `π.pair x = y` if and only if `π.pair y = x`. -/
theorem pair_apply_eq_comm (π : PairPartition1 I) {x y : I} :
    π.pair x = y ↔ π.pair y = x :=
  ⟨fun h => h ▸ π.apply_apply x, fun h => h ▸ π.apply_apply y⟩

instance instDecidableEq [Fintype I] [DecidableEq I] : DecidableEq (PairPartition1 I) :=
  fun π₁ π₂ => decidable_of_iff (π₁.pair = π₂.pair)
    ⟨PairPartition1.ext, fun h => h ▸ rfl⟩

instance instFintype [Fintype I] [DecidableEq I] : Fintype (PairPartition1 I) :=
  Fintype.ofEquiv { f : Equiv.Perm I // ∀ x, f (f x) = x }
    { toFun := fun f => ⟨f.1, f.2⟩
      invFun := fun π => ⟨π.pair, π.pair_involutive⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end PairPartition1

/-- Equivalence between `PairPartition1 I` and `ColoredPairPartition I Unit`. -/
noncomputable def pairPartition1ColoredEquiv (I : Type*) :
    PairPartition1 I ≃ ColoredPairPartition I Unit := by
  classical
  exact
    { toFun := fun π =>
        { pair := π.pair
          pair_involutive := π.pair_involutive
          label := fun x => if π.pair x = x then some () else none
          label_isSome_iff := fun x => by split_ifs with h <;> simp [h] }
      invFun := fun π => ⟨π.pair, π.pair_involutive⟩
      left_inv := fun π => by ext; rfl
      right_inv := fun π => by
        refine ColoredPairPartition.ext rfl (funext fun x => ?_)
        dsimp only
        by_cases h : π.pair x = x
        · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp ((π.label_isSome_iff x).mpr h)
          cases u
          rw [ite_eq_left h, hu]
        · rw [ite_eq_right h, π.label_eq_none_of_pair_ne h] }

/-- The pair permutation of `pairPartition1ColoredEquiv I π` is `π.pair`. -/
@[simp, grind =]
theorem pairPartition1ColoredEquiv_apply_pair {I : Type*} (π : PairPartition1 I) :
    (pairPartition1ColoredEquiv I π).pair = π.pair := rfl

/-- The pair permutation of `(pairPartition1ColoredEquiv I).symm π` is `π.pair`. -/
@[simp, grind =]
theorem pairPartition1ColoredEquiv_symm_apply_pair {I : Type*}
    (π : ColoredPairPartition I Unit) :
    ((pairPartition1ColoredEquiv I).symm π).pair = π.pair := rfl

/-- Canonical embedding of `PairPartition0 I` into `PairPartition1 I` (zero singletons). -/
def pairPartition0To1 (I : Type*) : PairPartition0 I ↪ PairPartition1 I where
  toFun π := ⟨π.toPerfectMatching.val, π.toPerfectMatching.apply_apply⟩
  inj' _ _ h := PairPartition0.ext_perm (congrArg PairPartition1.pair h)

/-- The pair permutation of `pairPartition0To1 I π` is `π.toPerfectMatching.val`. -/
@[simp, grind =]
theorem pairPartition0To1_apply_pair {I : Type*} (π : PairPartition0 I) :
    (pairPartition0To1 I π).pair = π.toPerfectMatching.val := rfl

end PairPartition1

section PairPartition2

/-- A pair partition with two singleton slots (`Π₂ = {(π⁰, π¹, π²)}`), where 2-cycles of `pair`
form `π⁰`, indices with `slot x = some 0` form `π¹`, and indices with `slot x = some 1` form
`π²`. -/
@[ext]
structure PairPartition2 (I : Type*) where
  /-- The underlying involutive permutation on `I`. -/
  pair : Equiv.Perm I
  /-- Proof that `pair` is an involution. -/
  pair_involutive : ∀ x, pair (pair x) = x
  /-- Singleton slot assignment (`some 0` for `π¹`, `some 1` for `π²`, `none` for pairs). -/
  slot : I → Option (Fin 2)
  /-- Compatibility between `slot` and fixed points of `pair`. -/
  slot_isSome_iff : ∀ x, (slot x).isSome ↔ pair x = x

namespace PairPartition2

variable {I : Type*}

/-- Applying `pair` twice returns the original index. -/
@[simp, grind =]
theorem apply_apply (π : PairPartition2 I) (x : I) : π.pair (π.pair x) = x :=
  π.pair_involutive x

/-- The permutation `π.pair` is involutive. -/
theorem involutive (π : PairPartition2 I) : Function.Involutive π.pair :=
  π.pair_involutive

/-- The inverse of `π.pair` is itself. -/
@[simp]
theorem pair_symm (π : PairPartition2 I) : π.pair.symm = π.pair :=
  Equiv.ext fun x => (π.pair.symm_apply_eq).mpr (π.apply_apply x).symm

/-- Pairing is symmetric: `π.pair x = y` if and only if `π.pair y = x`. -/
theorem pair_apply_eq_comm (π : PairPartition2 I) {x y : I} :
    π.pair x = y ↔ π.pair y = x :=
  ⟨fun h => h ▸ π.apply_apply x, fun h => h ▸ π.apply_apply y⟩

/-- A point has `slot x = none` if and only if it is moved by `pair`. -/
@[simp]
theorem slot_eq_none_iff (π : PairPartition2 I) (x : I) :
    π.slot x = none ↔ π.pair x ≠ x := by
  rw [← Option.not_isSome_iff_eq_none, π.slot_isSome_iff]

/-- If `π.slot x = some s`, then `x` is a fixed point of `π.pair`. -/
theorem pair_eq_self_of_slot_eq_some (π : PairPartition2 I) {x : I} {s : Fin 2}
    (h : π.slot x = some s) : π.pair x = x :=
  (π.slot_isSome_iff x).mp (by simp [h])

/-- If `π.pair x ≠ x`, then `π.slot x = none`. -/
theorem slot_eq_none_of_pair_ne (π : PairPartition2 I) {x : I} (h : π.pair x ≠ x) :
    π.slot x = none :=
  (π.slot_eq_none_iff x).mpr h

/-- Every fixed point of `π.pair` is assigned either `some 0` or `some 1`. -/
theorem slot_eq_some_zero_or_one (π : PairPartition2 I) {x : I} (hx : π.pair x = x) :
    π.slot x = some 0 ∨ π.slot x = some 1 := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp ((π.slot_isSome_iff x).mpr hx)
  fin_cases s
  · exact Or.inl hs
  · exact Or.inr hs

instance instDecidableEq [Fintype I] [DecidableEq I] : DecidableEq (PairPartition2 I) :=
  fun π₁ π₂ => decidable_of_iff (π₁.pair = π₂.pair ∧ π₁.slot = π₂.slot)
    ⟨fun ⟨h1, h2⟩ => PairPartition2.ext h1 h2, fun h => h ▸ ⟨rfl, rfl⟩⟩

instance instFintype [Fintype I] [DecidableEq I] : Fintype (PairPartition2 I) :=
  Fintype.ofEquiv
    { p : Equiv.Perm I × (I → Option (Fin 2)) //
      (∀ x, p.1 (p.1 x) = x) ∧ ∀ x, (p.2 x).isSome ↔ p.1 x = x }
    { toFun := fun p => ⟨p.1.1, p.2.1, p.1.2, p.2.2⟩
      invFun := fun π => ⟨(π.pair, π.slot), π.pair_involutive, π.slot_isSome_iff⟩
      left_inv := fun p => by ext <;> rfl
      right_inv := fun π => by ext <;> rfl }

end PairPartition2

/-- Equivalence between `PairPartition2 I` and `ColoredPairPartition I (Fin 2)`. -/
def pairPartition2ColoredEquiv (I : Type*) : PairPartition2 I ≃ ColoredPairPartition I (Fin 2) where
  toFun π := ⟨π.pair, π.pair_involutive, π.slot, π.slot_isSome_iff⟩
  invFun π := ⟨π.pair, π.pair_involutive, π.label, π.label_isSome_iff⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The pair permutation of `pairPartition2ColoredEquiv I π` is `π.pair`. -/
@[simp, grind =]
theorem pairPartition2ColoredEquiv_apply_pair {I : Type*} (π : PairPartition2 I) :
    (pairPartition2ColoredEquiv I π).pair = π.pair := rfl

/-- The label of `pairPartition2ColoredEquiv I π` is `π.slot`. -/
@[simp, grind =]
theorem pairPartition2ColoredEquiv_apply_label {I : Type*} (π : PairPartition2 I) :
    (pairPartition2ColoredEquiv I π).label = π.slot := rfl

/-- The pair permutation of `(pairPartition2ColoredEquiv I).symm π` is `π.pair`. -/
@[simp, grind =]
theorem pairPartition2ColoredEquiv_symm_apply_pair {I : Type*}
    (π : ColoredPairPartition I (Fin 2)) :
    ((pairPartition2ColoredEquiv I).symm π).pair = π.pair := rfl

/-- The slot of `(pairPartition2ColoredEquiv I).symm π` is `π.label`. -/
@[simp, grind =]
theorem pairPartition2ColoredEquiv_symm_apply_slot {I : Type*}
    (π : ColoredPairPartition I (Fin 2)) :
    ((pairPartition2ColoredEquiv I).symm π).slot = π.label := rfl

/-- Canonical embedding of `PairPartition1 I` into `PairPartition2 I`, placing all singletons into
slot `0` (`π¹`). -/
noncomputable def pairPartition1To2 (I : Type*) : PairPartition1 I ↪ PairPartition2 I where
  toFun π :=
    { pair := π.pair
      pair_involutive := π.pair_involutive
      slot := fun x =>
        @ite (Option (Fin 2)) (π.pair x = x) (Classical.propDecidable _) (some 0) none
      slot_isSome_iff := fun x => by
        by_cases h : π.pair x = x <;> simp [h] }
  inj' _ _ h := PairPartition1.ext (congrArg PairPartition2.pair h)

/-- The pair permutation of `pairPartition1To2 I π` is `π.pair`. -/
@[simp, grind =]
theorem pairPartition1To2_apply_pair {I : Type*} (π : PairPartition1 I) :
    (pairPartition1To2 I π).pair = π.pair := rfl

/-- In `pairPartition1To2 I π`, every fixed point receives `some 0` and moved points receive
`none`. -/
theorem pairPartition1To2_apply_slot_eq {I : Type*} [DecidableEq I] (π : PairPartition1 I)
    (x : I) : (pairPartition1To2 I π).slot x = if π.pair x = x then some 0 else none := by
  have h : (pairPartition1To2 I π).slot x =
      @ite (Option (Fin 2)) (π.pair x = x) (Classical.propDecidable _) (some 0) none := rfl
  rw [h]
  split_ifs <;> simp

/-- In `pairPartition1To2 I π`, `slot x = some 0` if and only if `π.pair x = x`. -/
@[simp]
theorem pairPartition1To2_apply_slot_eq_some_zero_iff {I : Type*} (π : PairPartition1 I) (x : I) :
    (pairPartition1To2 I π).slot x = some 0 ↔ π.pair x = x := by
  classical
  rw [pairPartition1To2_apply_slot_eq]
  split_ifs with h <;> simp [h]

/-- In `pairPartition1To2 I π`, no index is assigned to slot `1`. -/
@[simp]
theorem pairPartition1To2_apply_slot_ne_some_one {I : Type*} (π : PairPartition1 I) (x : I) :
    (pairPartition1To2 I π).slot x ≠ some 1 := by
  classical
  rw [pairPartition1To2_apply_slot_eq]
  split_ifs <;> simp

/-- Canonical embedding of `PairPartition0 I` into `PairPartition2 I` (no singletons). -/
noncomputable def pairPartition0To2 (I : Type*) : PairPartition0 I ↪ PairPartition2 I :=
  (pairPartition0To1 I).trans (pairPartition1To2 I)

/-- Unfolding `pairPartition0To2`. -/
theorem pairPartition0To2_def (I : Type*) :
    pairPartition0To2 I = (pairPartition0To1 I).trans (pairPartition1To2 I) := rfl

/-- The pair permutation of `pairPartition0To2 I π` is `π.toPerfectMatching.val`. -/
@[simp, grind =]
theorem pairPartition0To2_apply_pair {I : Type*} (π : PairPartition0 I) :
    (pairPartition0To2 I π).pair = π.toPerfectMatching.val := rfl

/-- Every index in `pairPartition0To2 I π` has `slot x = none`. -/
@[simp]
theorem pairPartition0To2_apply_slot {I : Type*} (π : PairPartition0 I) (x : I) :
    (pairPartition0To2 I π).slot x = none := by
  rw [pairPartition0To2, Function.Embedding.trans_apply, PairPartition2.slot_eq_none_iff]
  simp [π.apply_ne x]

end PairPartition2

section Counts

section SlotCounts

variable {I : Type*} [Fintype I]

/-- Number of slot-`0` singletons (`π¹`) in `π : PairPartition2 I`. -/
def PairPartition2.slot0Count (π : PairPartition2 I) : ℕ :=
  (Finset.univ.filter fun x => π.slot x = some 0).card

/-- Unfolding `PairPartition2.slot0Count`. -/
theorem PairPartition2.slot0Count_def (π : PairPartition2 I) :
    π.slot0Count = (Finset.univ.filter fun x => π.slot x = some 0).card := rfl

/-- Number of slot-`1` singletons (`π²`) in `π : PairPartition2 I`. -/
def PairPartition2.slot1Count (π : PairPartition2 I) : ℕ :=
  (Finset.univ.filter fun x => π.slot x = some 1).card

/-- Unfolding `PairPartition2.slot1Count`. -/
theorem PairPartition2.slot1Count_def (π : PairPartition2 I) :
    π.slot1Count = (Finset.univ.filter fun x => π.slot x = some 1).card := rfl

end SlotCounts

variable {I C : Type*} [Fintype I] [DecidableEq I]

/-- Number of 2-cycles (unordered pairs) of a permutation `σ : Equiv.Perm I`. -/
def pairCount (σ : Equiv.Perm I) : ℕ :=
  (Finset.univ.filter fun x => σ x ≠ x ∧ σ (σ x) = x).card / 2

/-- Unfolding `pairCount`. -/
theorem pairCount_def (σ : Equiv.Perm I) :
    pairCount σ = (Finset.univ.filter fun x => σ x ≠ x ∧ σ (σ x) = x).card / 2 := rfl

/-- Number of fixed points (singletons) of a permutation `σ : Equiv.Perm I`. -/
def singletonCount (σ : Equiv.Perm I) : ℕ :=
  (Finset.univ.filter fun x => σ x = x).card

/-- Unfolding `singletonCount`. -/
theorem singletonCount_def (σ : Equiv.Perm I) :
    singletonCount σ = (Finset.univ.filter fun x => σ x = x).card := rfl

/-- For an involution `σ`, `2 * pairCount σ` equals the number of moved points `{x | σ x ≠ x}`. -/
theorem two_mul_pairCount_eq_card_ne {σ : Equiv.Perm I} (hσ : Function.Involutive σ) :
    2 * pairCount σ = (Finset.univ.filter fun x => σ x ≠ x).card := by
  let S : Finset I := Finset.univ.filter fun x => σ x ≠ x
  have hfilter : (Finset.univ.filter fun x => σ x ≠ x ∧ σ (σ x) = x) = S := by
    ext x
    simp [S, hσ x]
  have hmaps : ∀ x ∈ S, σ x ∈ S := by
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ _, fun h => hx.2 (σ.injective h)⟩
  have hiff : ∀ x, σ x ∈ S ↔ x ∈ S := fun x => ⟨fun hx => hσ x ▸ hmaps _ hx, hmaps x⟩
  have heven : Even S.card := by
    rw [← Fintype.card_coe]
    exact TauCeti.even_card_of_nonempty_perfectMatching S
      ⟨TauCeti.PerfectMatching.mk (σ.subtypePerm hiff) (fun x => Subtype.ext (hσ x.1))
        (fun x h => (Finset.mem_filter.mp x.2).2 (congrArg Subtype.val h))⟩
  rw [pairCount_def, hfilter]
  obtain ⟨k, hk⟩ := heven
  change 2 * (S.card / 2) = S.card
  omega

/-- For an involution `σ`, twice the pair count plus the singleton count equals `Fintype.card I`. -/
theorem two_mul_pairCount_add_singletonCount {σ : Equiv.Perm I} (hσ : Function.Involutive σ) :
    2 * pairCount σ + singletonCount σ = Fintype.card I := by
  rw [two_mul_pairCount_eq_card_ne hσ, singletonCount_def]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset I)) (p := fun x => σ x ≠ x)
  simpa [Finset.card_univ] using hpart

/-- Number of pairs in a colored pair partition. -/
def ColoredPairPartition.pairCount (π : ColoredPairPartition I C) : ℕ :=
  Papers.arxiv_2504_05850.pairCount π.pair

/-- Unfolding `ColoredPairPartition.pairCount`. -/
theorem ColoredPairPartition.pairCount_def (π : ColoredPairPartition I C) :
    π.pairCount = Papers.arxiv_2504_05850.pairCount π.pair := rfl

/-- Number of singletons in a colored pair partition. -/
def ColoredPairPartition.singletonCount (π : ColoredPairPartition I C) : ℕ :=
  Papers.arxiv_2504_05850.singletonCount π.pair

/-- Unfolding `ColoredPairPartition.singletonCount`. -/
theorem ColoredPairPartition.singletonCount_def (π : ColoredPairPartition I C) :
    π.singletonCount = Papers.arxiv_2504_05850.singletonCount π.pair := rfl

/-- Number of pairs in `π : PairPartition0 I`. -/
def PairPartition0.pairCount (π : PairPartition0 I) : ℕ :=
  Papers.arxiv_2504_05850.pairCount π.toPerfectMatching.val

/-- Unfolding `PairPartition0.pairCount`. -/
theorem PairPartition0.pairCount_def (π : PairPartition0 I) :
    π.pairCount = Papers.arxiv_2504_05850.pairCount π.toPerfectMatching.val := rfl

/-- Twice the pair count of `π : PairPartition0 I` equals `Fintype.card I`. -/
theorem PairPartition0.two_mul_pairCount (π : PairPartition0 I) :
    2 * π.pairCount = Fintype.card I := by
  have h := Papers.arxiv_2504_05850.two_mul_pairCount_add_singletonCount π.involutive
  have hzero : Papers.arxiv_2504_05850.singletonCount π.toPerfectMatching.val = 0 := by
    rw [Papers.arxiv_2504_05850.singletonCount_def, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro x _
    exact π.apply_ne x
  rw [PairPartition0.pairCount_def]
  omega

/-- Number of pairs in `π : PairPartition1 I`. -/
def PairPartition1.pairCount (π : PairPartition1 I) : ℕ :=
  Papers.arxiv_2504_05850.pairCount π.pair

/-- Unfolding `PairPartition1.pairCount`. -/
theorem PairPartition1.pairCount_def (π : PairPartition1 I) :
    π.pairCount = Papers.arxiv_2504_05850.pairCount π.pair := rfl

/-- Number of singletons in `π : PairPartition1 I`. -/
def PairPartition1.singletonCount (π : PairPartition1 I) : ℕ :=
  Papers.arxiv_2504_05850.singletonCount π.pair

/-- Unfolding `PairPartition1.singletonCount`. -/
theorem PairPartition1.singletonCount_def (π : PairPartition1 I) :
    π.singletonCount = Papers.arxiv_2504_05850.singletonCount π.pair := rfl

/-- Partition identity for `PairPartition1`:
`2 * π.pairCount + π.singletonCount = Fintype.card I`. -/
theorem PairPartition1.two_mul_pairCount_add_singletonCount (π : PairPartition1 I) :
    2 * π.pairCount + π.singletonCount = Fintype.card I :=
  Papers.arxiv_2504_05850.two_mul_pairCount_add_singletonCount π.involutive

/-- Number of pairs in `π : PairPartition2 I`. -/
def PairPartition2.pairCount (π : PairPartition2 I) : ℕ :=
  Papers.arxiv_2504_05850.pairCount π.pair

/-- Unfolding `PairPartition2.pairCount`. -/
theorem PairPartition2.pairCount_def (π : PairPartition2 I) :
    π.pairCount = Papers.arxiv_2504_05850.pairCount π.pair := rfl

/-- Number of singletons in `π : PairPartition2 I`. -/
def PairPartition2.singletonCount (π : PairPartition2 I) : ℕ :=
  Papers.arxiv_2504_05850.singletonCount π.pair

/-- Unfolding `PairPartition2.singletonCount`. -/
theorem PairPartition2.singletonCount_def (π : PairPartition2 I) :
    π.singletonCount = Papers.arxiv_2504_05850.singletonCount π.pair := rfl

/-- The singletons of `π : PairPartition2 I` split into slot-`0` and slot-`1` singletons. -/
theorem PairPartition2.singletonCount_eq_slot0Count_add_slot1Count (π : PairPartition2 I) :
    π.singletonCount = π.slot0Count + π.slot1Count := by
  rw [PairPartition2.singletonCount_def, Papers.arxiv_2504_05850.singletonCount_def,
    PairPartition2.slot0Count_def, PairPartition2.slot1Count_def]
  have hfilter : (Finset.univ.filter fun x => π.pair x = x) =
      (Finset.univ.filter fun x => π.slot x = some 0) ∪
        (Finset.univ.filter fun x => π.slot x = some 1) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · exact π.slot_eq_some_zero_or_one
    · rintro (h | h) <;> exact π.pair_eq_self_of_slot_eq_some h
  have hdisj : Disjoint (Finset.univ.filter fun x => π.slot x = some 0)
      (Finset.univ.filter fun x => π.slot x = some 1) := by
    rw [Finset.disjoint_filter]
    intro x _ h0 h1
    simp [h0] at h1
  rw [hfilter, Finset.card_union_of_disjoint hdisj]

/-- Partition identity for `PairPartition2`:
`2 * π.pairCount + π.slot0Count + π.slot1Count = Fintype.card I`. -/
theorem PairPartition2.two_mul_pairCount_add_slot0Count_add_slot1Count (π : PairPartition2 I) :
    2 * π.pairCount + π.slot0Count + π.slot1Count = Fintype.card I := by
  have h := Papers.arxiv_2504_05850.two_mul_pairCount_add_singletonCount π.involutive
  rw [← PairPartition2.pairCount_def, ← PairPartition2.singletonCount_def,
    π.singletonCount_eq_slot0Count_add_slot1Count] at h
  omega

end Counts

end Papers.arxiv_2504_05850
