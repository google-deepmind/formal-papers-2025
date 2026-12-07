module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfonso Davila Vera, "Explicit
   Constructions of Maximal 3-Zero-Sum-Free Subsets in $ (\mathbb{Z}/4\mathbb{Z})^n $",
   arXiv:2509.01735 (v2), https://arxiv.org/abs/2509.01735v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.ZeroSumFree.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Sharp Half-Cardinality Upper Bound for 3-Zero-Sum-Free Subsets of `(ℤ/4ℤ)^n`

This module proves under standard Lean axioms that for every `n ≥ 2`, every `3`-zero-sum-free
subset `H : Finset (Fin n → ZMod 4)` satisfies `2 * #H ≤ 4 ^ n`, and hence `#H ≤ 4 ^ n / 2` and
`AddCommMonoid.maxThreeZeroSumFreeCard (Fin n → ZMod 4) ≤ 4 ^ n / 2`.

The proof decomposes `(ℤ/4ℤ)^n` along the doubling homomorphism `x ↦ 2 • x` into the `2 ^ n`
cosets (`doublingFiber u`) of the `2`-torsion subgroup `twoTorsion n ≅ (ℤ/2ℤ)^n`:
* On `twoTorsion n`, pullback along `twoTorsionEquiv n` transfers elementary `2`-torsion bounds to
  show `#(H ∩ twoTorsion n) ≤ 2 ^ (n - 1) + 1` in general and `#(H ∩ twoTorsion n) ≤ 2 ^ (n - 1)`
  whenever `0 ∉ H`.
* Whenever `u ∈ twoTorsion n` is nonzero and `H ∩ twoTorsion n` contains an element `w ≠ u`, the
  fixed-point-free involution `x ↦ -x + w` preserves `doublingFiber u` and pairs elements into
  zero-sum triples `(x, -x + w, w)`, forcing `2 * #(H ∩ doublingFiber u) ≤ 2 ^ n`.
* Whenever `w ∈ twoTorsion n` is nonzero with `w ∉ H`, translating `H ∩ twoTorsion n` into
  `doublingFiber w` via `s ↦ -x₀ + s` around any `x₀ ∈ H ∩ doublingFiber w` yields the deficiency
  estimate `#(H ∩ doublingFiber w) + #(H ∩ twoTorsion n) ≤ 2 ^ n`.
* When `0 ∈ H` and `n ≥ 2`, summing the fiber bounds across `twoTorsion n` (using the deficiency
  estimate at an omitted element `w ∈ twoTorsion n \ H` in the extremal case
  `#(H ∩ twoTorsion n) = 2 ^ (n - 1) + 1`) gives `2 * #H ≤ 4 ^ n`.
* When `0 ∉ H` and `n ≥ 2`, combining Costello's exponent-`4` pair-counting inequality
  `2 * (#H) ^ 2 ≤ 4 ^ n * #H + 3 * #(H.filter fun x ↦ 2 • x ∈ H)` with the fiber decomposition of
  `{x ∈ H | 2 • x ∈ H}` over `H ∩ twoTorsion n` bounds the collision term by `4 ^ n`, which forces
  `2 * #H ≤ 4 ^ n` by parity of `4 ^ n`.

We also record the low-dimensional evaluations `maxThreeZeroSumFreeCard (Fin 1 → ZMod 4) = 3` and
`maxThreeZeroSumFreeCard (Fin 0 → ZMod 4) = 1`, showing that `n ≥ 2` is sharp.

## Main declarations

* `Papers.arxiv_2509_01735.twoTorsion`, `Papers.arxiv_2509_01735.twoTorsionSubgroup`,
  `Papers.arxiv_2509_01735.twoTorsionEquiv`: the `2`-torsion finset and additive subgroup in
  `Fin n → ZMod 4`, together with the coordinatewise isomorphism `(Fin n → ZMod 2) ≃+
  twoTorsionSubgroup n` and `#(twoTorsion n) = 2 ^ n`.
* `Papers.arxiv_2509_01735.doublingFiber`, `Papers.arxiv_2509_01735.halfLift`,
  `Papers.arxiv_2509_01735.card_doublingFiber`,
  `Papers.arxiv_2509_01735.card_eq_sum_card_inter_doublingFiber`,
  `Papers.arxiv_2509_01735.card_filter_two_nsmul_mem_eq_sum`: doubling fibers `{x | 2 • x = u}`,
  explicit section `halfLift`, uniform fiber cardinality `2 ^ n` over `twoTorsion n`, and fiberwise
  counting decompositions.
* `Papers.arxiv_2509_01735.card_inter_doublingFiber_le_half`,
  `Papers.arxiv_2509_01735.card_inter_twoTorsion_le`,
  `Papers.arxiv_2509_01735.card_inter_twoTorsion_le_of_zero_notMem`,
  `Papers.arxiv_2509_01735.card_inter_doublingFiber_le_sub_card_of_notMem`: fiber involution
  half-bound, `2`-torsion intersection bounds, and omitted-torsion deficiency bound.
* `Papers.arxiv_2509_01735.card_le_half_of_zero_mem`,
  `Papers.arxiv_2509_01735.card_le_half_of_zero_notMem`,
  `Papers.arxiv_2509_01735.two_mul_card_le_four_pow_of_isThreeZeroSumFree`,
  `Papers.arxiv_2509_01735.card_le_half_of_isThreeZeroSumFree`,
  `Papers.arxiv_2509_01735.maxThreeZeroSumFreeCard_le_half`: sharp `4 ^ n / 2` upper bound for
  every `n ≥ 2`.
* `Papers.arxiv_2509_01735.exists_isThreeZeroSumFree_gt_half_fin_one`,
  `Papers.arxiv_2509_01735.maxThreeZeroSumFreeCard_fin_one_eq_three`,
  `Papers.arxiv_2509_01735.maxThreeZeroSumFreeCard_fin_zero_eq_one`: low-dimensional sharpness
  witnesses for `n = 1` and `n = 0`.

## Source correspondence

Corresponds to `3_Zero_Sum_Free_Z4_v6.tex` (`arXiv:2509.01735v2`,
Section 3, Theorem 2).

## Formalization Notes

In `arXiv:2509.01735v2` (Section 3, Theorem 2, `3_Zero_Sum_Free_Z4_v6.tex:47-52`), the upper bound
`|H| ≤ 4 ^ n / 2` on a `3`-zero-sum-free subset `H ⊆ (ℤ/4ℤ)^n` is stated without a dimension
condition on `n`, and its pair-counting proof asserts that every ordered pair `(x, y) ∈ H × H` with
`x ≠ y` satisfies `-(x + y) ∉ H`. In an exponent-`4` group, however, `-(x + y)` can belong to
`{x, y}` without producing three pairwise distinct elements summing to `0` whenever `y = 2x` or
`x = 2y`. In dimension `n = 1`, the nonzero subset `{1, 2, 3} ⊆ ℤ/4ℤ` (and `{0, 1, 2} ⊆ ℤ/4ℤ`) is
`3`-zero-sum-free of cardinality `3 > 4 ^ 1 / 2 = 2`
(`exists_isThreeZeroSumFree_gt_half_fin_one`, `maxThreeZeroSumFreeCard_fin_one_eq_three`), and in
dimension `n = 0` the singleton `{0}` has cardinality `1 > 4 ^ 0 / 2 = 0`
(`maxThreeZeroSumFreeCard_fin_zero_eq_one`). Incorporating the `2`-torsion collision analysis and
doubling-fiber bounds establishes the sharp bound `#H ≤ 4 ^ n / 2` for all `n ≥ 2`
(`card_le_half_of_isThreeZeroSumFree`, `maxThreeZeroSumFreeCard_le_half`).
-/

public section

namespace Papers.arxiv_2509_01735

open PaperLib
open scoped Finset

/-! ### 1. Coordinate Arithmetic, Two-Torsion Subgroup, and Doubling Fibers -/

private lemma four_nsmul_zmod_four (a : ZMod 4) : 4 • a = 0 := by
  revert a; decide

private lemma two_nsmul_two_nsmul_zmod_four (a : ZMod 4) : 2 • (2 • a) = 0 := by
  revert a; decide

private lemma neg_of_two_nsmul_eq_zero_zmod_four {a : ZMod 4} (ha : 2 • a = 0) : -a = a := by
  revert a ha; decide

private lemma two_nsmul_zmod_two (b : ZMod 2) : 2 • b = 0 := by
  revert b; decide

private def zmodTwoToFour (b : ZMod 2) : ZMod 4 :=
  if b = 0 then 0 else 2

private def zmodFourToTwo (a : ZMod 4) : ZMod 2 :=
  if a = 2 then 1 else 0

private lemma zmodTwoToFour_add (a b : ZMod 2) :
    zmodTwoToFour (a + b) = zmodTwoToFour a + zmodTwoToFour b := by
  revert a b; decide

private lemma two_nsmul_zmodTwoToFour (b : ZMod 2) : 2 • zmodTwoToFour b = 0 := by
  revert b; decide

private lemma zmodFourToTwo_zmodTwoToFour (b : ZMod 2) :
    zmodFourToTwo (zmodTwoToFour b) = b := by
  revert b; decide

private lemma zmodTwoToFour_zmodFourToTwo {a : ZMod 4} (ha : 2 • a = 0) :
    zmodTwoToFour (zmodFourToTwo a) = a := by
  revert a ha; decide

private lemma two_nsmul_ite_two_eq (a : ZMod 4) (ha : 2 • a = 0) :
    2 • (if a = 2 then (1 : ZMod 4) else 0) = a := by
  revert a ha; decide

/-- Every element of `Fin n → ZMod 4` has additive order dividing `4`. -/
theorem four_nsmul_eq_zero {n : ℕ} (x : Fin n → ZMod 4) : 4 • x = 0 := by
  ext i
  exact four_nsmul_zmod_four (x i)

/-- The `2`-torsion finset `{x ∈ (ℤ/4ℤ)^n | 2 • x = 0}` in `Fin n → ZMod 4`. -/
def twoTorsion (n : ℕ) : Finset (Fin n → ZMod 4) :=
  Finset.univ.filter fun x ↦ 2 • x = 0

/-- Unfolding identity for `twoTorsion`. -/
theorem twoTorsion_def (n : ℕ) :
    twoTorsion n = Finset.univ.filter fun x ↦ 2 • x = 0 := by rfl

/-- Membership in `twoTorsion n` is equivalent to `2 • x = 0`. -/
@[simp, grind =]
theorem mem_twoTorsion {n : ℕ} {x : Fin n → ZMod 4} :
    x ∈ twoTorsion n ↔ 2 • x = 0 := by
  simp [twoTorsion_def]

/-- Every doubled vector `2 • x` in `Fin n → ZMod 4` lies in `twoTorsion n`. -/
theorem two_nsmul_mem_twoTorsion {n : ℕ} (x : Fin n → ZMod 4) :
    2 • x ∈ twoTorsion n := by
  rw [mem_twoTorsion]
  ext i
  exact two_nsmul_two_nsmul_zmod_four (x i)

/-- Every `2`-torsion vector in `Fin n → ZMod 4` equals its own negation. -/
theorem neg_eq_self_of_mem_twoTorsion {n : ℕ} {u : Fin n → ZMod 4} (hu : u ∈ twoTorsion n) :
    -u = u := by
  rw [mem_twoTorsion] at hu
  ext i
  exact neg_of_two_nsmul_eq_zero_zmod_four (congrFun hu i)

/-- The `2`-torsion additive subgroup `{x : Fin n → ZMod 4 | 2 • x = 0}`. -/
def twoTorsionSubgroup (n : ℕ) : AddSubgroup (Fin n → ZMod 4) where
  carrier := {x | 2 • x = 0}
  add_mem' {a b} ha hb := by
    change 2 • (a + b) = 0
    rw [nsmul_add, ha, hb, add_zero]
  zero_mem' := nsmul_zero 2
  neg_mem' {a} ha := by
    change 2 • (-a) = 0
    rw [smul_neg, ha, neg_zero]

/-- Unfolding identity for `twoTorsionSubgroup`. -/
theorem twoTorsionSubgroup_def (n : ℕ) :
    (twoTorsionSubgroup n : Set (Fin n → ZMod 4)) = {x | 2 • x = 0} := by rfl

/-- Membership in `twoTorsionSubgroup n` is equivalent to `2 • x = 0`. -/
@[simp, grind =]
theorem mem_twoTorsionSubgroup {n : ℕ} {x : Fin n → ZMod 4} :
    x ∈ twoTorsionSubgroup n ↔ 2 • x = 0 :=
  Iff.rfl

/-- Coordinatewise additive isomorphism `(Fin n → ZMod 2) ≃+ twoTorsionSubgroup n` sending `0 ↦ 0`
and `1 ↦ 2` in each coordinate. -/
def twoTorsionEquiv (n : ℕ) : (Fin n → ZMod 2) ≃+ twoTorsionSubgroup n where
  toFun v := ⟨fun i ↦ zmodTwoToFour (v i), by
    change 2 • (fun i ↦ zmodTwoToFour (v i)) = 0
    ext i
    exact two_nsmul_zmodTwoToFour (v i)⟩
  invFun x i := zmodFourToTwo (x.1 i)
  left_inv v := by
    ext i
    exact zmodFourToTwo_zmodTwoToFour (v i)
  right_inv x := by
    ext i
    exact zmodTwoToFour_zmodFourToTwo (congrFun x.2 i)
  map_add' u v := by
    ext i
    exact zmodTwoToFour_add (u i) (v i)

/-- Unfolding identity for `twoTorsionEquiv`. -/
theorem twoTorsionEquiv_def (n : ℕ) (v : Fin n → ZMod 2) (i : Fin n) :
    (twoTorsionEquiv n v : Fin n → ZMod 4) i = if v i = 0 then 0 else 2 := by
  rfl

/-- Coordinatewise evaluation of `twoTorsionEquiv n v` inside `Fin n → ZMod 4`. -/
@[simp, grind =]
theorem coe_twoTorsionEquiv_apply (n : ℕ) (v : Fin n → ZMod 2) (i : Fin n) :
    (twoTorsionEquiv n v : Fin n → ZMod 4) i = if v i = 0 then 0 else 2 := by
  rfl

/-- Coordinatewise evaluation of `(twoTorsionEquiv n).symm` on `twoTorsionSubgroup n`. -/
@[simp, grind =]
theorem twoTorsionEquiv_symm_apply (n : ℕ) (x : twoTorsionSubgroup n) (i : Fin n) :
    (twoTorsionEquiv n).symm x i = if (x : Fin n → ZMod 4) i = 2 then 1 else 0 := by
  rfl

private def twoTorsionEmbed (n : ℕ) : (Fin n → ZMod 2) →+ (Fin n → ZMod 4) :=
  (twoTorsionSubgroup n).subtype.comp (twoTorsionEquiv n).toAddMonoidHom

private lemma twoTorsionEmbed_injective (n : ℕ) : Function.Injective (twoTorsionEmbed n) :=
  Subtype.val_injective.comp (twoTorsionEquiv n).injective

private lemma range_twoTorsionEmbed (n : ℕ) (x : Fin n → ZMod 4) :
    (∃ v : Fin n → ZMod 2, twoTorsionEmbed n v = x) ↔ x ∈ twoTorsion n := by
  rw [mem_twoTorsion]
  constructor
  · rintro ⟨v, rfl⟩
    exact (twoTorsionEquiv n v).2
  · intro hx
    exact ⟨(twoTorsionEquiv n).symm ⟨x, hx⟩,
      congrArg Subtype.val ((twoTorsionEquiv n).apply_symm_apply ⟨x, hx⟩)⟩

private lemma twoTorsion_eq_map_univ (n : ℕ) :
    twoTorsion n = (Finset.univ : Finset (Fin n → ZMod 2)).map
      ⟨twoTorsionEmbed n, twoTorsionEmbed_injective n⟩ := by
  ext x
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
  exact (range_twoTorsionEmbed n x).symm

/-- The `2`-torsion subgroup `twoTorsion n` has cardinality `2 ^ n`. -/
@[simp]
theorem card_twoTorsion (n : ℕ) : #(twoTorsion n) = 2 ^ n := by
  rw [twoTorsion_eq_map_univ, Finset.card_map, Finset.card_univ]
  simp

/-- The doubling fiber `{x ∈ (ℤ/4ℤ)^n | 2 • x = u}` over `u : Fin n → ZMod 4`. -/
def doublingFiber {n : ℕ} (u : Fin n → ZMod 4) : Finset (Fin n → ZMod 4) :=
  Finset.univ.filter fun x ↦ 2 • x = u

/-- Unfolding identity for `doublingFiber`. -/
theorem doublingFiber_def {n : ℕ} (u : Fin n → ZMod 4) :
    doublingFiber u = Finset.univ.filter fun x ↦ 2 • x = u := by rfl

/-- Membership in `doublingFiber u` is equivalent to `2 • x = u`. -/
@[simp, grind =]
theorem mem_doublingFiber {n : ℕ} {u x : Fin n → ZMod 4} :
    x ∈ doublingFiber u ↔ 2 • x = u := by
  simp [doublingFiber_def]

/-- The doubling fiber over `0` is the `2`-torsion finset `twoTorsion n`. -/
@[simp]
theorem doublingFiber_zero (n : ℕ) :
    doublingFiber (0 : Fin n → ZMod 4) = twoTorsion n := by
  ext x
  simp

/-- Coordinatewise section `halfLift u` sending coordinate `2` to `1` and all other coordinates to
`0`, providing a canonical preimage under doubling for every `u ∈ twoTorsion n`. -/
def halfLift {n : ℕ} (u : Fin n → ZMod 4) : Fin n → ZMod 4 :=
  fun i ↦ if u i = 2 then 1 else 0

/-- Unfolding identity for `halfLift`. -/
theorem halfLift_def {n : ℕ} (u : Fin n → ZMod 4) :
    halfLift u = fun i ↦ if u i = 2 then 1 else 0 := by rfl

/-- Coordinatewise evaluation of `halfLift u`. -/
@[simp, grind =]
theorem halfLift_apply {n : ℕ} (u : Fin n → ZMod 4) (i : Fin n) :
    halfLift u i = if u i = 2 then 1 else 0 := by rfl

/-- `halfLift` maps `0` to `0`. -/
@[simp]
theorem halfLift_zero (n : ℕ) : halfLift (0 : Fin n → ZMod 4) = 0 := by
  ext i
  rw [halfLift_apply, Pi.zero_apply]
  decide

/-- For every `u ∈ twoTorsion n`, `halfLift u` satisfies `2 • halfLift u = u`. -/
theorem two_nsmul_halfLift {n : ℕ} {u : Fin n → ZMod 4} (hu : u ∈ twoTorsion n) :
    2 • halfLift u = u := by
  rw [mem_twoTorsion] at hu
  ext i
  exact two_nsmul_ite_two_eq (u i) (congrFun hu i)

/-- For `u ∈ twoTorsion n`, `doublingFiber u` is the coset `halfLift u + twoTorsion n`. -/
theorem mem_doublingFiber_iff_sub_halfLift_mem_twoTorsion {n : ℕ} {u x : Fin n → ZMod 4}
    (hu : u ∈ twoTorsion n) :
    x ∈ doublingFiber u ↔ x - halfLift u ∈ twoTorsion n := by
  rw [mem_doublingFiber, mem_twoTorsion, sub_eq_add_neg, nsmul_add, smul_neg,
    two_nsmul_halfLift hu, ← sub_eq_add_neg, sub_eq_zero]

private lemma doublingFiber_eq_map_twoTorsion {n : ℕ} {u : Fin n → ZMod 4}
    (hu : u ∈ twoTorsion n) :
    doublingFiber u =
      (twoTorsion n).map ⟨fun t ↦ t + halfLift u, fun _ _ h ↦ add_right_cancel h⟩ := by
  ext x
  rw [mem_doublingFiber_iff_sub_halfLift_mem_twoTorsion hu, Finset.mem_map]
  constructor
  · intro hx
    exact ⟨x - halfLift u, hx, sub_add_cancel x (halfLift u)⟩
  · rintro ⟨t, ht, rfl⟩
    change (t + halfLift u) - halfLift u ∈ twoTorsion n
    rwa [add_sub_cancel_right]

/-- Every doubling fiber over `u ∈ twoTorsion n` has cardinality `2 ^ n`. -/
theorem card_doublingFiber {n : ℕ} {u : Fin n → ZMod 4} (hu : u ∈ twoTorsion n) :
    #(doublingFiber u) = 2 ^ n := by
  rw [doublingFiber_eq_map_twoTorsion hu, Finset.card_map, card_twoTorsion]

/-- Fiberwise cardinality decomposition of any subset `H ⊆ (ℤ/4ℤ)^n` across the `2 ^ n` doubling
fibers indexed by `twoTorsion n`. -/
theorem card_eq_sum_card_inter_doublingFiber {n : ℕ} (H : Finset (Fin n → ZMod 4)) :
    #H = ∑ u ∈ twoTorsion n, #(H ∩ doublingFiber u) := by
  have hmaps : ∀ x ∈ H, 2 • x ∈ twoTorsion n := fun x _ ↦ two_nsmul_mem_twoTorsion x
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun u _ ↦ congrArg Finset.card ?_
  ext x
  simp

/-- Fiberwise cardinality decomposition of the doubling-collision subset
`{x ∈ H | 2 • x ∈ H}` across `u ∈ H ∩ twoTorsion n`. -/
theorem card_filter_two_nsmul_mem_eq_sum {n : ℕ} (H : Finset (Fin n → ZMod 4)) :
    #(H.filter fun x ↦ 2 • x ∈ H) = ∑ u ∈ H ∩ twoTorsion n, #(H ∩ doublingFiber u) := by
  have hmaps : ∀ x ∈ H.filter (fun x ↦ 2 • x ∈ H), 2 • x ∈ H ∩ twoTorsion n := by
    intro x hx
    exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hx).2, two_nsmul_mem_twoTorsion x⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun u hu ↦ congrArg Finset.card ?_
  have huH : u ∈ H := (Finset.mem_inter.mp hu).1
  ext x
  simp only [Finset.mem_filter, Finset.mem_inter, mem_doublingFiber]
  constructor
  · rintro ⟨⟨hxH, _⟩, h2x⟩
    exact ⟨hxH, h2x⟩
  · rintro ⟨hxH, h2x⟩
    exact ⟨⟨hxH, h2x ▸ huH⟩, h2x⟩

/-! ### 2. Fiber Involution, Two-Torsion Bounds, and Deficiency Lemma -/

private lemma pow_two_eq_two_mul_pred {n : ℕ} (hn : 1 ≤ n) :
    2 ^ n = 2 * 2 ^ (n - 1) := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  simp [pow_succ']

/-- If `H` is `3`-zero-sum-free, `u ∈ twoTorsion n` is nonzero, and `w ∈ H ∩ twoTorsion n` satisfies
`w ≠ u`, then the involution `x ↦ -x + w` pairs `H ∩ doublingFiber u` into its complement inside
`doublingFiber u`, giving `2 * #(H ∩ doublingFiber u) ≤ 2 ^ n`. -/
theorem two_mul_card_inter_doublingFiber_le {n : ℕ} {H : Finset (Fin n → ZMod 4)}
    (hH : H.IsThreeZeroSumFree) {u w : Fin n → ZMod 4} (hu : u ∈ twoTorsion n) (hu0 : u ≠ 0)
    (hw : w ∈ H ∩ twoTorsion n) (hwu : w ≠ u) :
    2 * #(H ∩ doublingFiber u) ≤ 2 ^ n := by
  rw [Finset.isThreeZeroSumFree_def] at hH
  obtain ⟨hwH, hwT⟩ := Finset.mem_inter.mp hw
  have hw2 : 2 • w = 0 := mem_twoTorsion.mp hwT
  have hu_neg : -u = u := neg_eq_self_of_mem_twoTorsion hu
  let ψ : (Fin n → ZMod 4) ↪ (Fin n → ZMod 4) :=
    ⟨fun x ↦ -x + w, fun _ _ hxy ↦ neg_inj.mp (add_right_cancel hxy)⟩
  let F : Finset (Fin n → ZMod 4) := H ∩ doublingFiber u
  have hψsub : F.map ψ ⊆ doublingFiber u := by
    intro y hy
    rcases Finset.mem_map.mp hy with ⟨x, hxF, rfl⟩
    have hx2 : 2 • x = u := mem_doublingFiber.mp (Finset.mem_inter.mp hxF).2
    rw [mem_doublingFiber]
    change 2 • (-x + w) = u
    rw [nsmul_add, smul_neg, hx2, hw2, add_zero, hu_neg]
  have hdisj : Disjoint F (F.map ψ) := by
    refine Finset.disjoint_left.mpr fun y hyF hyψ ↦ ?_
    rcases Finset.mem_map.mp hyψ with ⟨x, hxF, rfl⟩
    obtain ⟨hxH, hxD⟩ := Finset.mem_inter.mp hxF
    obtain ⟨hyH, hyD⟩ := Finset.mem_inter.mp hyF
    have hx2 : 2 • x = u := mem_doublingFiber.mp hxD
    have hy2 : 2 • (-x + w) = u := mem_doublingFiber.mp hyD
    have hxy : x ≠ -x + w := by
      intro heq
      apply hwu
      calc
        w = x + (-x + w) := by abel
        _ = x + x := by rw [← heq]
        _ = 2 • x := (two_nsmul x).symm
        _ = u := hx2
    have hxw : x ≠ w := by
      intro heq
      rw [heq, hw2] at hx2
      exact hu0 hx2.symm
    have hyw : -x + w ≠ w := by
      intro heq
      rw [heq, hw2] at hy2
      exact hu0 hy2.symm
    have hsum : x + (-x + w) + w = 0 := by
      calc
        x + (-x + w) + w = w + w := by abel
        _ = 2 • w := (two_nsmul w).symm
        _ = 0 := hw2
    exact hH hxH hyH hwH hxy hxw hyw hsum
  have hunion : #(F ∪ F.map ψ) ≤ #(doublingFiber u) :=
    Finset.card_le_card (Finset.union_subset Finset.inter_subset_right hψsub)
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, card_doublingFiber hu] at hunion
  change 2 * #F ≤ 2 ^ n
  omega

/-- Half-fiber upper bound: whenever `H` is `3`-zero-sum-free, `u ∈ twoTorsion n` is nonzero, and
`w ∈ H ∩ twoTorsion n` satisfies `w ≠ u`, we have `#(H ∩ doublingFiber u) ≤ 2 ^ (n - 1)`. -/
theorem card_inter_doublingFiber_le_half {n : ℕ} {H : Finset (Fin n → ZMod 4)}
    (hH : H.IsThreeZeroSumFree) {u w : Fin n → ZMod 4} (hu : u ∈ twoTorsion n) (hu0 : u ≠ 0)
    (hw : w ∈ H ∩ twoTorsion n) (hwu : w ≠ u) :
    #(H ∩ doublingFiber u) ≤ 2 ^ (n - 1) := by
  have hn : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    exact hu0 (Subsingleton.elim u 0)
  have h2 := two_mul_card_inter_doublingFiber_le hH hu hu0 hw hwu
  rw [pow_two_eq_two_mul_pred hn] at h2
  omega

private lemma preimage_twoTorsionEmbed_eq {n : ℕ} (H : Finset (Fin n → ZMod 4)) :
    (Finset.univ.filter fun v : Fin n → ZMod 2 ↦ twoTorsionEmbed n v ∈ H).map
      ⟨twoTorsionEmbed n, twoTorsionEmbed_injective n⟩ = H ∩ twoTorsion n := by
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk, Finset.mem_inter]
  constructor
  · rintro ⟨v, hvH, rfl⟩
    exact ⟨hvH, (range_twoTorsionEmbed n _).mp ⟨v, rfl⟩⟩
  · rintro ⟨hxH, hxT⟩
    obtain ⟨v, rfl⟩ := (range_twoTorsionEmbed n x).mpr hxT
    exact ⟨v, hxH, rfl⟩

/-- Every `3`-zero-sum-free subset `H` of `Fin n → ZMod 4` intersects `twoTorsion n` in at most
`2 ^ n / 2 + 1` elements. -/
theorem card_inter_twoTorsion_le_div_two_add_one {n : ℕ} {H : Finset (Fin n → ZMod 4)}
    (hH : H.IsThreeZeroSumFree) :
    #(H ∩ twoTorsion n) ≤ 2 ^ n / 2 + 1 := by
  let S : Finset (Fin n → ZMod 2) := Finset.univ.filter fun v ↦ twoTorsionEmbed n v ∈ H
  have hmap : S.map ⟨twoTorsionEmbed n, twoTorsionEmbed_injective n⟩ = H ∩ twoTorsion n :=
    preimage_twoTorsionEmbed_eq H
  have himg : S.image (twoTorsionEmbed n) = H ∩ twoTorsion n := by
    simpa [Finset.map_eq_image] using hmap
  have hS : S.IsThreeZeroSumFree := by
    rw [← Finset.isThreeZeroSumFree_image_of_injective (twoTorsionEmbed_injective n), himg]
    exact hH.subset Finset.inter_subset_left
  have h2 : ∀ v : Fin n → ZMod 2, 2 • v = 0 := fun v ↦ by
    ext i
    exact two_nsmul_zmod_two (v i)
  have hle := AddCommGroup.card_le_half_add_one_of_two_nsmul_eq_zero h2 hS
  have hcard : #(H ∩ twoTorsion n) = #S := by
    rw [← hmap, Finset.card_map]
  have hV : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by simp
  rwa [← hcard, hV] at hle

/-- For `1 ≤ n`, every `3`-zero-sum-free subset `H` of `Fin n → ZMod 4` satisfies
`#(H ∩ twoTorsion n) ≤ 2 ^ (n - 1) + 1`. -/
theorem card_inter_twoTorsion_le {n : ℕ} (hn : 1 ≤ n) {H : Finset (Fin n → ZMod 4)}
    (hH : H.IsThreeZeroSumFree) :
    #(H ∩ twoTorsion n) ≤ 2 ^ (n - 1) + 1 := by
  have hle := card_inter_twoTorsion_le_div_two_add_one hH
  rw [pow_two_eq_two_mul_pred hn] at hle
  omega

/-- Every `3`-zero-sum-free subset `H` of `Fin n → ZMod 4` avoiding `0` intersects `twoTorsion n`
in at most `2 ^ n / 2` elements. -/
theorem card_inter_twoTorsion_le_of_zero_notMem {n : ℕ} {H : Finset (Fin n → ZMod 4)}
    (hH : H.IsThreeZeroSumFree) (h0 : (0 : Fin n → ZMod 4) ∉ H) :
    #(H ∩ twoTorsion n) ≤ 2 ^ n / 2 := by
  let S : Finset (Fin n → ZMod 2) := Finset.univ.filter fun v ↦ twoTorsionEmbed n v ∈ H
  have hmap : S.map ⟨twoTorsionEmbed n, twoTorsionEmbed_injective n⟩ = H ∩ twoTorsion n :=
    preimage_twoTorsionEmbed_eq H
  have himg : S.image (twoTorsionEmbed n) = H ∩ twoTorsion n := by
    simpa [Finset.map_eq_image] using hmap
  have hS : S.IsThreeZeroSumFree := by
    rw [← Finset.isThreeZeroSumFree_image_of_injective (twoTorsionEmbed_injective n), himg]
    exact hH.subset Finset.inter_subset_left
  have h0S : (0 : Fin n → ZMod 2) ∉ S := by
    simp [S, map_zero, h0]
  have h2 : ∀ v : Fin n → ZMod 2, 2 • v = 0 := fun v ↦ by
    ext i
    exact two_nsmul_zmod_two (v i)
  have hle := AddCommGroup.card_le_half_of_two_nsmul_eq_zero_of_zero_notMem h2 hS h0S
  have hcard : #(H ∩ twoTorsion n) = #S := by
    rw [← hmap, Finset.card_map]
  have hV : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by simp
  rwa [← hcard, hV] at hle

/-- Deficiency fiber inequality: if `H` is `3`-zero-sum-free and `w ∈ twoTorsion n` is nonzero with
`w ∉ H`, then `#(H ∩ doublingFiber w) + #(H ∩ twoTorsion n) ≤ 2 ^ n`. -/
theorem card_inter_doublingFiber_add_card_inter_twoTorsion_le {n : ℕ}
    {H : Finset (Fin n → ZMod 4)} (hH : H.IsThreeZeroSumFree) {w : Fin n → ZMod 4}
    (hw : w ∈ twoTorsion n) (hw0 : w ≠ 0) (hwH : w ∉ H) :
    #(H ∩ doublingFiber w) + #(H ∩ twoTorsion n) ≤ 2 ^ n := by
  by_cases hne : (H ∩ doublingFiber w).Nonempty
  · rw [Finset.isThreeZeroSumFree_def] at hH
    obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨hx₀H, hx₀D⟩ := Finset.mem_inter.mp hx₀
    have hx₀2 : 2 • x₀ = w := mem_doublingFiber.mp hx₀D
    have hw_neg : -w = w := neg_eq_self_of_mem_twoTorsion hw
    let φ : (Fin n → ZMod 4) ↪ (Fin n → ZMod 4) :=
      ⟨fun s ↦ -x₀ + s, fun _ _ hxy ↦ add_left_cancel hxy⟩
    let S₀ : Finset (Fin n → ZMod 4) := H ∩ twoTorsion n
    have hφsub : S₀.map φ ⊆ doublingFiber w := by
      intro y hy
      rcases Finset.mem_map.mp hy with ⟨s, hsS, rfl⟩
      have hs2 : 2 • s = 0 := mem_twoTorsion.mp (Finset.mem_inter.mp hsS).2
      rw [mem_doublingFiber]
      change 2 • (-x₀ + s) = w
      rw [nsmul_add, smul_neg, hx₀2, hs2, add_zero, hw_neg]
    have hdisj : Disjoint (H ∩ doublingFiber w) (S₀.map φ) := by
      refine Finset.disjoint_left.mpr fun y hyD hyφ ↦ ?_
      rcases Finset.mem_map.mp hyφ with ⟨s, hsS, rfl⟩
      obtain ⟨hsH, hsT⟩ := Finset.mem_inter.mp hsS
      obtain ⟨hyH, hyF⟩ := Finset.mem_inter.mp hyD
      have hs2 : 2 • s = 0 := mem_twoTorsion.mp hsT
      have hy2 : 2 • (-x₀ + s) = w := mem_doublingFiber.mp hyF
      have hx₀y : x₀ ≠ -x₀ + s := by
        intro heq
        apply hwH
        have hsw : s = w := by
          calc
            s = x₀ + (-x₀ + s) := by abel
            _ = x₀ + x₀ := by rw [← heq]
            _ = 2 • x₀ := (two_nsmul x₀).symm
            _ = w := hx₀2
        exact hsw ▸ hsH
      have hx₀s : x₀ ≠ s := by
        intro heq
        rw [heq, hs2] at hx₀2
        exact hw0 hx₀2.symm
      have hys : -x₀ + s ≠ s := by
        intro heq
        rw [heq, hs2] at hy2
        exact hw0 hy2.symm
      have hsum : x₀ + (-x₀ + s) + s = 0 := by
        calc
          x₀ + (-x₀ + s) + s = s + s := by abel
          _ = 2 • s := (two_nsmul s).symm
          _ = 0 := hs2
      exact hH hx₀H hyH hsH hx₀y hx₀s hys hsum
    have hunion : #((H ∩ doublingFiber w) ∪ S₀.map φ) ≤ #(doublingFiber w) :=
      Finset.card_le_card (Finset.union_subset Finset.inter_subset_right hφsub)
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, card_doublingFiber hw] at hunion
    exact hunion
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, zero_add]
    exact (Finset.card_le_card Finset.inter_subset_right).trans_eq (card_twoTorsion n)

/-- Subtracted form of the deficiency fiber bound: for nonzero `w ∈ twoTorsion n` with `w ∉ H`,
`#(H ∩ doublingFiber w) ≤ 2 ^ n - #(H ∩ twoTorsion n)`. -/
theorem card_inter_doublingFiber_le_sub_card_of_notMem {n : ℕ} {H : Finset (Fin n → ZMod 4)}
    (hH : H.IsThreeZeroSumFree) {w : Fin n → ZMod 4} (hw : w ∈ twoTorsion n) (hw0 : w ≠ 0)
    (hwH : w ∉ H) :
    #(H ∩ doublingFiber w) ≤ 2 ^ n - #(H ∩ twoTorsion n) := by
  have h := card_inter_doublingFiber_add_card_inter_twoTorsion_le hH hw hw0 hwH
  omega

/-! ### 3. Case Split on `0 ∈ H` vs `0 ∉ H` and Sharp `4 ^ n / 2` Upper Bound (`n ≥ 2`) -/

private lemma two_mul_pow_mul_pred {n : ℕ} (hn : 1 ≤ n) :
    2 * (2 ^ n * 2 ^ (n - 1)) = 4 ^ n := by
  calc
    2 * (2 ^ n * 2 ^ (n - 1)) = 2 ^ n * (2 * 2 ^ (n - 1)) := by ring
    _ = 2 ^ n * 2 ^ n := by rw [← pow_two_eq_two_mul_pred hn]
    _ = (2 * 2) ^ n := (mul_pow 2 2 n).symm
    _ = 4 ^ n := rfl

private lemma pow_four_eq_four_mul_pred {n : ℕ} (hn : 1 ≤ n) :
    4 ^ n = 4 * 4 ^ (n - 1) := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  simp [pow_succ']

/-- When `2 ≤ n` and `0 ∈ H`, every `3`-zero-sum-free subset `H ⊆ (ℤ/4ℤ)^n` satisfies
`2 * #H ≤ 4 ^ n`. -/
theorem two_mul_card_le_four_pow_of_zero_mem {n : ℕ} (hn : 2 ≤ n)
    {H : Finset (Fin n → ZMod 4)} (hH : H.IsThreeZeroSumFree) (h0 : (0 : Fin n → ZMod 4) ∈ H) :
    2 * #H ≤ 4 ^ n := by
  let S₀ : Finset (Fin n → ZMod 4) := H ∩ twoTorsion n
  have hn1 : 1 ≤ n := by omega
  have h0T : (0 : Fin n → ZMod 4) ∈ twoTorsion n := by simp
  have h0S : (0 : Fin n → ZMod 4) ∈ S₀ := Finset.mem_inter.mpr ⟨h0, h0T⟩
  have hfiber : ∀ u ∈ (twoTorsion n).erase 0, #(H ∩ doublingFiber u) ≤ 2 ^ (n - 1) := by
    intro u hu
    obtain ⟨hu0, huT⟩ := Finset.mem_erase.mp hu
    exact card_inter_doublingFiber_le_half hH huT hu0 h0S hu0.symm
  have hdecomp : #H = #S₀ + ∑ u ∈ (twoTorsion n).erase 0, #(H ∩ doublingFiber u) := by
    rw [card_eq_sum_card_inter_doublingFiber H, ← Finset.add_sum_erase _ _ h0T, doublingFiber_zero]
  have herase_card : #((twoTorsion n).erase 0) = 2 ^ n - 1 := by
    rw [Finset.card_erase_of_mem h0T, card_twoTorsion]
  have h2pow_ge2 : 2 ≤ 2 ^ (n - 1) := by
    calc
      2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2pow_eq : 2 ^ n = 2 * 2 ^ (n - 1) := pow_two_eq_two_mul_pred hn1
  have hS₀_le : #S₀ ≤ 2 ^ (n - 1) + 1 := card_inter_twoTorsion_le hn1 hH
  by_cases hS₀_half : #S₀ ≤ 2 ^ (n - 1)
  · have hsum_le :
        ∑ u ∈ (twoTorsion n).erase 0, #(H ∩ doublingFiber u) ≤ (2 ^ n - 1) * 2 ^ (n - 1) := by
      calc
        ∑ u ∈ (twoTorsion n).erase 0, #(H ∩ doublingFiber u)
          ≤ ∑ _u ∈ (twoTorsion n).erase 0, 2 ^ (n - 1) := Finset.sum_le_sum hfiber
        _ = #((twoTorsion n).erase 0) * 2 ^ (n - 1) := by simp
        _ = (2 ^ n - 1) * 2 ^ (n - 1) := by rw [herase_card]
    have hH_le : #H ≤ 2 ^ n * 2 ^ (n - 1) := by
      have h1 : 1 + (2 ^ n - 1) = 2 ^ n := by omega
      calc
        #H ≤ 2 ^ (n - 1) + (2 ^ n - 1) * 2 ^ (n - 1) := by
          rw [hdecomp]
          exact Nat.add_le_add hS₀_half hsum_le
        _ = (1 + (2 ^ n - 1)) * 2 ^ (n - 1) := by ring
        _ = 2 ^ n * 2 ^ (n - 1) := by rw [h1]
    calc
      2 * #H ≤ 2 * (2 ^ n * 2 ^ (n - 1)) := Nat.mul_le_mul_left 2 hH_le
      _ = 4 ^ n := two_mul_pow_mul_pred hn1
  · have hS₀_eq : #S₀ = 2 ^ (n - 1) + 1 := by omega
    have hlt_card : #S₀ < #(twoTorsion n) := by
      rw [card_twoTorsion]
      omega
    have hex : ∃ w ∈ twoTorsion n, w ∉ S₀ := by
      by_contra! hsub
      have hle := Finset.card_le_card hsub
      omega
    obtain ⟨w, hwT, hwS⟩ := hex
    have hwH : w ∉ H := fun hmem ↦ hwS (Finset.mem_inter.mpr ⟨hmem, hwT⟩)
    have hw0 : w ≠ 0 := fun hzero ↦ hwS (hzero ▸ h0S)
    have hw_erase : w ∈ (twoTorsion n).erase 0 := Finset.mem_erase.mpr ⟨hw0, hwT⟩
    have hdef : #(H ∩ doublingFiber w) + #S₀ ≤ 2 ^ n :=
      card_inter_doublingFiber_add_card_inter_twoTorsion_le hH hwT hw0 hwH
    have hsplit_w :
        ∑ u ∈ (twoTorsion n).erase 0, #(H ∩ doublingFiber u) =
          #(H ∩ doublingFiber w) +
            ∑ u ∈ ((twoTorsion n).erase 0).erase w, #(H ∩ doublingFiber u) :=
      (Finset.add_sum_erase _ _ hw_erase).symm
    have hrem_card : #(((twoTorsion n).erase 0).erase w) = 2 ^ n - 2 := by
      rw [Finset.card_erase_of_mem hw_erase, herase_card]
      omega
    have hrem_le :
        ∑ u ∈ ((twoTorsion n).erase 0).erase w, #(H ∩ doublingFiber u) ≤
          (2 ^ n - 2) * 2 ^ (n - 1) := by
      calc
        ∑ u ∈ ((twoTorsion n).erase 0).erase w, #(H ∩ doublingFiber u)
          ≤ ∑ _u ∈ ((twoTorsion n).erase 0).erase w, 2 ^ (n - 1) :=
            Finset.sum_le_sum fun u hu ↦ hfiber u (Finset.mem_of_mem_erase hu)
        _ = #(((twoTorsion n).erase 0).erase w) * 2 ^ (n - 1) := by simp
        _ = (2 ^ n - 2) * 2 ^ (n - 1) := by rw [hrem_card]
    have hH_le : #H ≤ 2 ^ n * 2 ^ (n - 1) := by
      have h2sub : 2 + (2 ^ n - 2) = 2 ^ n := by omega
      calc
        #H = (#S₀ + #(H ∩ doublingFiber w)) +
            ∑ u ∈ ((twoTorsion n).erase 0).erase w, #(H ∩ doublingFiber u) := by
          rw [hdecomp, hsplit_w, add_assoc]
        _ ≤ 2 ^ n + (2 ^ n - 2) * 2 ^ (n - 1) :=
          Nat.add_le_add (by omega) hrem_le
        _ = 2 * 2 ^ (n - 1) + (2 ^ n - 2) * 2 ^ (n - 1) := by rw [← h2pow_eq]
        _ = (2 + (2 ^ n - 2)) * 2 ^ (n - 1) := by ring
        _ = 2 ^ n * 2 ^ (n - 1) := by rw [h2sub]
    calc
      2 * #H ≤ 2 * (2 ^ n * 2 ^ (n - 1)) := Nat.mul_le_mul_left 2 hH_le
      _ = 4 ^ n := two_mul_pow_mul_pred hn1

/-- Half-cardinality upper bound `#H ≤ 4 ^ n / 2` when `2 ≤ n` and `0 ∈ H`. -/
theorem card_le_half_of_zero_mem {n : ℕ} (hn : 2 ≤ n)
    {H : Finset (Fin n → ZMod 4)} (hH : H.IsThreeZeroSumFree) (h0 : (0 : Fin n → ZMod 4) ∈ H) :
    #H ≤ 4 ^ n / 2 := by
  have h := two_mul_card_le_four_pow_of_zero_mem hn hH h0
  omega

private lemma three_mul_card_filter_two_nsmul_mem_le {n : ℕ} (hn : 2 ≤ n)
    {H : Finset (Fin n → ZMod 4)} (hH : H.IsThreeZeroSumFree) (h0 : (0 : Fin n → ZMod 4) ∉ H) :
    3 * #(H.filter fun x ↦ 2 • x ∈ H) ≤ 4 ^ n := by
  let S₀ : Finset (Fin n → ZMod 4) := H ∩ twoTorsion n
  have hn1 : 1 ≤ n := by omega
  have hA : #(H.filter fun x ↦ 2 • x ∈ H) = ∑ u ∈ S₀, #(H ∩ doublingFiber u) :=
    card_filter_two_nsmul_mem_eq_sum H
  by_cases hS₀_le1 : #S₀ ≤ 1
  · have hA_le : #(H.filter fun x ↦ 2 • x ∈ H) ≤ 2 ^ n := by
      rw [hA]
      calc
        ∑ u ∈ S₀, #(H ∩ doublingFiber u)
          ≤ ∑ _u ∈ S₀, 2 ^ n := by
            refine Finset.sum_le_sum fun u hu ↦ ?_
            exact (Finset.card_le_card Finset.inter_subset_right).trans_eq
              (card_doublingFiber (Finset.mem_inter.mp hu).2)
        _ = #S₀ * 2 ^ n := by simp
        _ ≤ 1 * 2 ^ n := Nat.mul_le_mul_right (2 ^ n) hS₀_le1
        _ = 2 ^ n := one_mul _
    have h4_le_2pow : 4 ≤ 2 ^ n := by
      calc
        4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
    have h2pow_sq : 2 ^ n * 2 ^ n = 4 ^ n := by
      rw [← mul_pow]
      rfl
    calc
      3 * #(H.filter fun x ↦ 2 • x ∈ H) ≤ 3 * 2 ^ n := Nat.mul_le_mul_left 3 hA_le
      _ ≤ 4 * 2 ^ n := Nat.mul_le_mul_right (2 ^ n) (by decide)
      _ ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_right (2 ^ n) h4_le_2pow
      _ = 4 ^ n := h2pow_sq
  · have hS₀_ge2 : 2 ≤ #S₀ := by omega
    have hS₀_le : #S₀ ≤ 2 ^ (n - 1) := by
      have h : #S₀ ≤ 2 ^ n / 2 := card_inter_twoTorsion_le_of_zero_notMem hH h0
      rw [pow_two_eq_two_mul_pred hn1] at h
      omega
    have hfiber : ∀ u ∈ S₀, #(H ∩ doublingFiber u) ≤ 2 ^ (n - 1) := by
      intro u hu
      obtain ⟨huH, huT⟩ := Finset.mem_inter.mp hu
      have hu0 : u ≠ 0 := fun hzero ↦ h0 (hzero ▸ huH)
      have hex_w : ∃ w ∈ S₀, w ≠ u := by
        have hpos : 0 < #(S₀.erase u) := by
          rw [Finset.card_erase_of_mem hu]
          omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        exact ⟨w, Finset.mem_of_mem_erase hw, (Finset.mem_erase.mp hw).1⟩
      obtain ⟨w, hwS, hwu⟩ := hex_w
      exact card_inter_doublingFiber_le_half hH huT hu0 hwS hwu
    have hA_le : #(H.filter fun x ↦ 2 • x ∈ H) ≤ 4 ^ (n - 1) := by
      rw [hA]
      calc
        ∑ u ∈ S₀, #(H ∩ doublingFiber u)
          ≤ ∑ _u ∈ S₀, 2 ^ (n - 1) := Finset.sum_le_sum hfiber
        _ = #S₀ * 2 ^ (n - 1) := by simp
        _ ≤ 2 ^ (n - 1) * 2 ^ (n - 1) := Nat.mul_le_mul_right _ hS₀_le
        _ = (2 * 2) ^ (n - 1) := (mul_pow 2 2 (n - 1)).symm
        _ = 4 ^ (n - 1) := rfl
    calc
      3 * #(H.filter fun x ↦ 2 • x ∈ H) ≤ 3 * 4 ^ (n - 1) := Nat.mul_le_mul_left 3 hA_le
      _ ≤ 4 * 4 ^ (n - 1) := Nat.mul_le_mul_right _ (by decide)
      _ = 4 ^ n := (pow_four_eq_four_mul_pred hn1).symm

/-- When `2 ≤ n` and `0 ∉ H`, every `3`-zero-sum-free subset `H ⊆ (ℤ/4ℤ)^n` satisfies
`2 * #H ≤ 4 ^ n`. -/
theorem two_mul_card_le_four_pow_of_zero_notMem {n : ℕ} (hn : 2 ≤ n)
    {H : Finset (Fin n → ZMod 4)} (hH : H.IsThreeZeroSumFree) (h0 : (0 : Fin n → ZMod 4) ∉ H) :
    2 * #H ≤ 4 ^ n := by
  have hcost := AddCommGroup.two_mul_card_sq_le_of_four_nsmul_eq_zero four_nsmul_eq_zero hH
  have hcardG : Fintype.card (Fin n → ZMod 4) = 4 ^ n := by simp
  rw [hcardG] at hcost
  have h3A := three_mul_card_filter_two_nsmul_mem_le hn hH h0
  have heven : 4 ^ n = 2 * (2 * 4 ^ (n - 1)) := by
    rw [pow_four_eq_four_mul_pred (by omega)]
    ring
  by_contra hgt
  have h2H : 4 ^ n + 2 ≤ 2 * #H := by omega
  have hmul : 4 ^ n * #H + 2 * #H ≤ 2 * (#H) ^ 2 := by
    calc
      4 ^ n * #H + 2 * #H = #H * (4 ^ n + 2) := by ring
      _ ≤ #H * (2 * #H) := Nat.mul_le_mul_left #H h2H
      _ = 2 * (#H) ^ 2 := by ring
  omega

/-- Half-cardinality upper bound `#H ≤ 4 ^ n / 2` when `2 ≤ n` and `0 ∉ H`. -/
theorem card_le_half_of_zero_notMem {n : ℕ} (hn : 2 ≤ n)
    {H : Finset (Fin n → ZMod 4)} (hH : H.IsThreeZeroSumFree) (h0 : (0 : Fin n → ZMod 4) ∉ H) :
    #H ≤ 4 ^ n / 2 := by
  have h := two_mul_card_le_four_pow_of_zero_notMem hn hH h0
  omega

/-- For every `n ≥ 2`, every `3`-zero-sum-free subset `H : Finset (Fin n → ZMod 4)` satisfies
`2 * #H ≤ 4 ^ n`. -/
theorem two_mul_card_le_four_pow_of_isThreeZeroSumFree {n : ℕ} (hn : 2 ≤ n)
    {H : Finset (Fin n → ZMod 4)} (hH : H.IsThreeZeroSumFree) :
    2 * #H ≤ 4 ^ n := by
  by_cases h0 : (0 : Fin n → ZMod 4) ∈ H
  · exact two_mul_card_le_four_pow_of_zero_mem hn hH h0
  · exact two_mul_card_le_four_pow_of_zero_notMem hn hH h0

/-- Sharp half-cardinality upper bound: for every `n ≥ 2`, every `3`-zero-sum-free subset
`H : Finset (Fin n → ZMod 4)` has cardinality at most `4 ^ n / 2`. -/
theorem card_le_half_of_isThreeZeroSumFree {n : ℕ} (hn : 2 ≤ n)
    {H : Finset (Fin n → ZMod 4)} (hH : H.IsThreeZeroSumFree) :
    #H ≤ 4 ^ n / 2 := by
  have h := two_mul_card_le_four_pow_of_isThreeZeroSumFree hn hH
  omega

/-- Extremal upper bound `maxThreeZeroSumFreeCard (Fin n → ZMod 4) ≤ 4 ^ n / 2` for every
`n ≥ 2`. -/
theorem maxThreeZeroSumFreeCard_le_half {n : ℕ} (hn : 2 ≤ n) :
    AddCommMonoid.maxThreeZeroSumFreeCard (Fin n → ZMod 4) ≤ 4 ^ n / 2 :=
  AddCommMonoid.maxThreeZeroSumFreeCard_le_iff.mpr fun _ hH ↦
    card_le_half_of_isThreeZeroSumFree hn hH

/-! ### 4. Low-Dimensional Sharpness Witnesses (`n = 1` and `n = 0`) -/

private def finOneAddEquiv : (Fin 1 → ZMod 4) ≃+ ZMod 4 where
  toFun v := v 0
  invFun a _ := a
  left_inv v := by
    ext i
    rw [Subsingleton.elim i 0]
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Counterexample in dimension `n = 1`: `Fin 1 → ZMod 4` admits a `3`-zero-sum-free subset of
cardinality `3 > 4 ^ 1 / 2 = 2` (namely the three nonzero vectors `{1, 2, 3}`), showing that the
assumption `2 ≤ n` in `card_le_half_of_isThreeZeroSumFree` cannot be dropped. -/
theorem exists_isThreeZeroSumFree_gt_half_fin_one :
    ∃ H : Finset (Fin 1 → ZMod 4), H.IsThreeZeroSumFree ∧ 4 ^ 1 / 2 < #H ∧ #H = 3 := by
  let H : Finset (Fin 1 → ZMod 4) :=
    ({1, 2, 3} : Finset (ZMod 4)).map finOneAddEquiv.symm.toEmbedding
  have hH : H.IsThreeZeroSumFree :=
    finOneAddEquiv.symm.isThreeZeroSumFree_map_iff.mpr ZMod.isThreeZeroSumFree_zmod_four_nonzero
  have hcard : #H = 3 := by
    rw [Finset.card_map]
    decide
  exact ⟨H, hH, by omega, hcard⟩

/-- Exact evaluation `maxThreeZeroSumFreeCard (Fin 1 → ZMod 4) = 3`. -/
theorem maxThreeZeroSumFreeCard_fin_one_eq_three :
    AddCommMonoid.maxThreeZeroSumFreeCard (Fin 1 → ZMod 4) = 3 :=
  finOneAddEquiv.maxThreeZeroSumFreeCard_eq.trans ZMod.maxThreeZeroSumFreeCard_four

/-- Exact evaluation `maxThreeZeroSumFreeCard (Fin 0 → ZMod 4) = 1`. -/
theorem maxThreeZeroSumFreeCard_fin_zero_eq_one :
    AddCommMonoid.maxThreeZeroSumFreeCard (Fin 0 → ZMod 4) = 1 :=
  AddCommMonoid.maxThreeZeroSumFreeCard_of_card_le_two (by simp)

end Papers.arxiv_2509_01735

end
