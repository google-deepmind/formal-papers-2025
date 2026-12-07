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
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Explicit 3-Zero-Sum-Free Constructions in `(ℤ/4ℤ)^n`

Explicit constructions of `3`-zero-sum-free subsets of `(ℤ/4ℤ)^n` modeled on the canonical carrier
`Fin n → ZMod 4` under standard Lean axioms, establishing their exact cardinalities, ambient
densities, `ZMod 4`-linear equivalence, index-two subgroup complement structure, lower bound on
`AddCommMonoid.maxThreeZeroSumFreeCard (Fin n → ZMod 4)`, and comparison against the odd hypercube
`{1, 3}^n`.

## Main declarations

* **Ambient subset density in `Fin n → ZMod 4`**:
  `Papers.arxiv_2509_01735.subsetDensity`, `Papers.arxiv_2509_01735.subsetDensityRat`,
  `Papers.arxiv_2509_01735.ratCast_subsetDensityRat`,
  `Papers.arxiv_2509_01735.subsetDensity_nonneg`,
  `Papers.arxiv_2509_01735.subsetDensity_le_one`,
  `Papers.arxiv_2509_01735.subsetDensity_empty`,
  `Papers.arxiv_2509_01735.subsetDensity_univ`.
* **Coordinate-odd and first-coordinate-odd constructions**:
  `Papers.arxiv_2509_01735.coordOdd`, `Papers.arxiv_2509_01735.firstCoordOdd`,
  `Papers.arxiv_2509_01735.coordModTwoHom`, `Papers.arxiv_2509_01735.coordOddKer`,
  `Papers.arxiv_2509_01735.index_coordOddKer`,
  `Papers.arxiv_2509_01735.coordOdd_eq_filter_notMem_coordOddKer`,
  `Papers.arxiv_2509_01735.card_coordOdd`, `Papers.arxiv_2509_01735.two_mul_card_coordOdd`,
  `Papers.arxiv_2509_01735.card_coordOdd_eq_div`,
  `Papers.arxiv_2509_01735.card_firstCoordOdd`,
  `Papers.arxiv_2509_01735.card_firstCoordOdd_eq_div`,
  `Papers.arxiv_2509_01735.two_mul_card_firstCoordOdd`,
  `Papers.arxiv_2509_01735.subsetDensity_firstCoordOdd`,
  `Papers.arxiv_2509_01735.subsetDensityRat_firstCoordOdd`,
  `Papers.arxiv_2509_01735.sum_three_ne_zero_of_mem_coordOdd`,
  `Papers.arxiv_2509_01735.sum_three_ne_zero_of_mem_firstCoordOdd`,
  `Papers.arxiv_2509_01735.isThreeZeroSumFree_coordOdd`,
  `Papers.arxiv_2509_01735.isThreeZeroSumFree_firstCoordOdd`,
  `Papers.arxiv_2509_01735.half_le_maxThreeZeroSumFreeCard`.
* **Odd-weight construction and `ZMod 4`-linear equivalence**:
  `Papers.arxiv_2509_01735.oddWeight`,
  `Papers.arxiv_2509_01735.mem_oddWeight_iff_odd_sum_val`,
  `Papers.arxiv_2509_01735.mem_oddWeight_iff_cast_sum`,
  `Papers.arxiv_2509_01735.mem_oddWeight_iff_sum_eq_one_or_three`,
  `Papers.arxiv_2509_01735.sum_three_ne_zero_of_mem_oddWeight`,
  `Papers.arxiv_2509_01735.isThreeZeroSumFree_oddWeight`,
  `Papers.arxiv_2509_01735.firstCoordToOddWeightEquiv`,
  `Papers.arxiv_2509_01735.map_firstCoordOdd_eq_oddWeight`,
  `Papers.arxiv_2509_01735.card_oddWeight`,
  `Papers.arxiv_2509_01735.card_oddWeight_eq_div`,
  `Papers.arxiv_2509_01735.two_mul_card_oddWeight`,
  `Papers.arxiv_2509_01735.subsetDensity_oddWeight`,
  `Papers.arxiv_2509_01735.subsetDensityRat_oddWeight`.
* **Suboptimal odd-hypercube construction `{1, 3}^n`**:
  `Papers.arxiv_2509_01735.allCoordsOdd`,
  `Papers.arxiv_2509_01735.isThreeZeroSumFree_allCoordsOdd`,
  `Papers.arxiv_2509_01735.card_allCoordsOdd`,
  `Papers.arxiv_2509_01735.subsetDensity_allCoordsOdd`,
  `Papers.arxiv_2509_01735.subsetDensityRat_allCoordsOdd`,
  `Papers.arxiv_2509_01735.card_allCoordsOdd_lt_half`,
  `Papers.arxiv_2509_01735.card_allCoordsOdd_lt_card_firstCoordOdd`,
  `Papers.arxiv_2509_01735.card_allCoordsOdd_lt_maxThreeZeroSumFreeCard`.

## Source correspondence

Corresponds to `3_Zero_Sum_Free_Z4_v6.tex` (`arXiv:2509.01735v2`,
Abstract, Section 1, and Section 2):
* Abstract and Section 1 (even-order Sylow / primary cyclic factor decomposition
  `G ≃+ ZMod (2 ^ k) × G'` and `|G| / 2` lower bound):
  `exists_zmod_two_pow_prod_equiv_of_even_card`,
  `exists_isThreeZeroSumFree_card_eq_half_of_even_card`,
  `div_two_le_maxThreeZeroSumFreeCard_of_even_card`.
* Abstract and Section 2 (`H = {v ∈ (ℤ/4ℤ)^n | v_1 ≡ 1 or 3 (mod 4)}`, cardinality
  `2 * 4 ^ (n - 1) = 4 ^ n / 2`, density `1 / 2`, and index-two coset structure):
  `coordOdd`, `firstCoordOdd`, `coordOddKer`, `index_coordOddKer`,
  `coordOdd_eq_filter_notMem_coordOddKer`, `card_firstCoordOdd`, `card_firstCoordOdd_eq_div`,
  `two_mul_card_firstCoordOdd`, `subsetDensity_firstCoordOdd`, `subsetDensityRat_firstCoordOdd`.
* Section 2, Theorem 1 (`H` is `3`-zero-sum-free via odd residue sums modulo `4`, giving the
  `4 ^ n / 2` lower bound for `n ≥ 1`): `sum_three_ne_zero_of_mem_coordOdd`,
  `sum_three_ne_zero_of_mem_firstCoordOdd`, `isThreeZeroSumFree_coordOdd`,
  `isThreeZeroSumFree_firstCoordOdd`, `half_le_maxThreeZeroSumFreeCard`.
* Abstract and Section 2 (equivalent odd-weight construction with coordinate sum odd modulo `2`
  and `ZMod 4`-linear automorphism mapping `firstCoordOdd n` onto `oddWeight n`): `oddWeight`,
  `mem_oddWeight_iff_odd_sum_val`, `mem_oddWeight_iff_cast_sum`,
  `mem_oddWeight_iff_sum_eq_one_or_three`, `isThreeZeroSumFree_oddWeight`,
  `firstCoordToOddWeightEquiv`, `map_firstCoordOdd_eq_oddWeight`, `card_oddWeight`,
  `subsetDensity_oddWeight`.
* Section 1 (`{1, 3}^n` of size `2 ^ n` and suboptimality): `allCoordsOdd`,
  `isThreeZeroSumFree_allCoordsOdd`, `card_allCoordsOdd`, `subsetDensity_allCoordsOdd`,
  `card_allCoordsOdd_lt_half`, `card_allCoordsOdd_lt_card_firstCoordOdd`,
  `card_allCoordsOdd_lt_maxThreeZeroSumFreeCard`.

## Formalization Notes

None in Section 2 (referencing a first coordinate `v_1` or `2 * 4 ^ (n - 1)` presupposes positive
dimension `[NeZero n]`). For the low-dimensional (`n ∈ {0, 1}`) boundary analysis of Section 3's
upper-bound claim, see `Papers/arxiv_2509_01735/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2509_01735

open PaperLib
open scoped Finset

/-! ### 0. Even-Order Finite Abelian Group `|G| / 2` Lower Bound (Abstract & Section 1) -/

/-- Sylow / primary cyclic factor decomposition recalled from
`PaperLib.Combinatorics.ZeroSumFree.Basic`: every finite abelian group `G` of even order splits
as `G ≃+ ZMod (2 ^ k) × G'` for some `k ≥ 1`. -/
theorem exists_zmod_two_pow_prod_equiv_of_even_card.{u} (G : Type u) [AddCommGroup G] [Fintype G]
    (hEven : Even (Fintype.card G)) :
    ∃ (k : ℕ) (G' : Type u) (_ : AddCommGroup G') (_ : Fintype G'),
      1 ≤ k ∧ Nonempty (G ≃+ ZMod (2 ^ k) × G') :=
  AddCommGroup.exists_zmod_two_pow_prod_equiv_of_even_card G hEven

/-- Every finite abelian group `G` of even order contains a `3`-zero-sum-free subset of cardinality
`|G| / 2` (elements odd in a `ZMod (2 ^ k)` cyclic factor). -/
theorem exists_isThreeZeroSumFree_card_eq_half_of_even_card {G : Type*} [AddCommGroup G]
    [Fintype G] (hEven : Even (Fintype.card G)) :
    ∃ H : Finset G, H.IsThreeZeroSumFree ∧ 2 * #H = Fintype.card G ∧ #H = Fintype.card G / 2 :=
  AddCommGroup.exists_isThreeZeroSumFree_card_eq_half_of_even_card hEven

/-- Standard `|G| / 2` lower bound on `AddCommMonoid.maxThreeZeroSumFreeCard G` for every finite
abelian group `G` of even order. -/
theorem div_two_le_maxThreeZeroSumFreeCard_of_even_card {G : Type*} [AddCommGroup G] [Fintype G]
    (hEven : Even (Fintype.card G)) :
    Fintype.card G / 2 ≤ AddCommMonoid.maxThreeZeroSumFreeCard G :=
  AddCommGroup.div_two_le_maxThreeZeroSumFreeCard_of_even_card hEven

private lemma card_fin_zmod_four (n : ℕ) : Fintype.card (Fin n → ZMod 4) = 4 ^ n := by
  simp

private lemma card_univ_fin_zmod_four (n : ℕ) :
    #(Finset.univ : Finset (Fin n → ZMod 4)) = 4 ^ n := by
  simp

/-! ### 1. Subset Density in `Fin n → ZMod 4` -/

/-- Ambient real density `#H / 4 ^ n` of a finite subset `H ⊆ (ℤ/4ℤ)^n`. -/
noncomputable def subsetDensity {n : ℕ} (H : Finset (Fin n → ZMod 4)) : ℝ :=
  (#H : ℝ) / (4 : ℝ) ^ n

/-- Unfolding identity for `subsetDensity`. -/
theorem subsetDensity_def {n : ℕ} (H : Finset (Fin n → ZMod 4)) :
    subsetDensity H = (#H : ℝ) / (4 : ℝ) ^ n := by
  rfl

/-- Exact rational ambient density `#H / 4 ^ n` of a finite subset `H ⊆ (ℤ/4ℤ)^n`. -/
def subsetDensityRat {n : ℕ} (H : Finset (Fin n → ZMod 4)) : ℚ :=
  (#H : ℚ) / (4 : ℚ) ^ n

/-- Unfolding identity for `subsetDensityRat`. -/
theorem subsetDensityRat_def {n : ℕ} (H : Finset (Fin n → ZMod 4)) :
    subsetDensityRat H = (#H : ℚ) / (4 : ℚ) ^ n := by
  rfl

/-- Coercing `subsetDensityRat H` from `ℚ` to `ℝ` recovers `subsetDensity H`. -/
@[simp]
theorem ratCast_subsetDensityRat {n : ℕ} (H : Finset (Fin n → ZMod 4)) :
    (subsetDensityRat H : ℝ) = subsetDensity H := by
  rw [subsetDensityRat_def, subsetDensity_def]
  push_cast
  rfl

/-- Every finite subset of `(ℤ/4ℤ)^n` has nonnegative real density. -/
theorem subsetDensity_nonneg {n : ℕ} (H : Finset (Fin n → ZMod 4)) :
    0 ≤ subsetDensity H := by
  rw [subsetDensity_def]
  positivity

/-- Every finite subset of `(ℤ/4ℤ)^n` has real density at most `1`. -/
theorem subsetDensity_le_one {n : ℕ} (H : Finset (Fin n → ZMod 4)) :
    subsetDensity H ≤ 1 := by
  rw [subsetDensity_def, div_le_one (by positivity)]
  have hcard : #H ≤ 4 ^ n :=
    (Finset.card_le_univ H).trans_eq (card_univ_fin_zmod_four n)
  exact_mod_cast hcard

/-- Every finite subset of `(ℤ/4ℤ)^n` has nonnegative rational density. -/
theorem subsetDensityRat_nonneg {n : ℕ} (H : Finset (Fin n → ZMod 4)) :
    0 ≤ subsetDensityRat H := by
  rw [subsetDensityRat_def]
  positivity

/-- Every finite subset of `(ℤ/4ℤ)^n` has rational density at most `1`. -/
theorem subsetDensityRat_le_one {n : ℕ} (H : Finset (Fin n → ZMod 4)) :
    subsetDensityRat H ≤ 1 := by
  rw [subsetDensityRat_def, div_le_one (by positivity)]
  have hcard : #H ≤ 4 ^ n :=
    (Finset.card_le_univ H).trans_eq (card_univ_fin_zmod_four n)
  exact_mod_cast hcard

/-- Monotonicity of `subsetDensity` with respect to subset inclusion. -/
theorem subsetDensity_mono {n : ℕ} {H₁ H₂ : Finset (Fin n → ZMod 4)} (h : H₁ ⊆ H₂) :
    subsetDensity H₁ ≤ subsetDensity H₂ := by
  rw [subsetDensity_def, subsetDensity_def]
  gcongr

/-- The empty subset of `(ℤ/4ℤ)^n` has real density `0`. -/
@[simp]
theorem subsetDensity_empty (n : ℕ) :
    subsetDensity (∅ : Finset (Fin n → ZMod 4)) = 0 := by
  simp [subsetDensity_def]

/-- The ambient finset `Finset.univ` of `(ℤ/4ℤ)^n` has real density `1`. -/
@[simp]
theorem subsetDensity_univ (n : ℕ) :
    subsetDensity (Finset.univ : Finset (Fin n → ZMod 4)) = 1 := by
  rw [subsetDensity_def, card_univ_fin_zmod_four]
  push_cast
  exact div_self (by positivity)

/-- The empty subset of `(ℤ/4ℤ)^n` has rational density `0`. -/
@[simp]
theorem subsetDensityRat_empty (n : ℕ) :
    subsetDensityRat (∅ : Finset (Fin n → ZMod 4)) = 0 := by
  simp [subsetDensityRat_def]

/-- The ambient finset `Finset.univ` of `(ℤ/4ℤ)^n` has rational density `1`. -/
@[simp]
theorem subsetDensityRat_univ (n : ℕ) :
    subsetDensityRat (Finset.univ : Finset (Fin n → ZMod 4)) = 1 := by
  rw [subsetDensityRat_def, card_univ_fin_zmod_four]
  push_cast
  exact div_self (by positivity)

/-! ### 2. Coordinate-Odd and First-Coordinate-Odd Constructions -/

private lemma zmod4_eq_one_or_three_iff_odd_val (a : ZMod 4) :
    (a = 1 ∨ a = 3) ↔ Odd a.val := by
  revert a; decide

private lemma zmod4_eq_one_or_three_iff_cast_zmod_two (a : ZMod 4) :
    (a = 1 ∨ a = 3) ↔ ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) a = 1 := by
  revert a; decide

private lemma zmod4_cast_zmod_two_eq_zero_iff (a : ZMod 4) :
    ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) a = 0 ↔ ¬(a = 1 ∨ a = 3) := by
  revert a; decide

private lemma zmod4_add_one_odd_iff (a : ZMod 4) :
    (a + 1 = 1 ∨ a + 1 = 3) ↔ ¬(a = 1 ∨ a = 3) := by
  revert a; decide

private lemma zmod4_sum_three_odd_mem {a b c : ZMod 4}
    (ha : a = 1 ∨ a = 3) (hb : b = 1 ∨ b = 3) (hc : c = 1 ∨ c = 3) :
    a + b + c = 1 ∨ a + b + c = 3 := by
  revert a b c ha hb hc; decide

private lemma zmod4_sum_three_odd_ne_zero {a b c : ZMod 4}
    (ha : a = 1 ∨ a = 3) (hb : b = 1 ∨ b = 3) (hc : c = 1 ∨ c = 3) :
    a + b + c ≠ 0 := by
  rcases zmod4_sum_three_odd_mem ha hb hc with h | h <;> rw [h] <;> decide

/-- The subset `{v ∈ (ℤ/4ℤ)^n | v i = 1 ∨ v i = 3}` of vectors whose `i`-th coordinate is odd
modulo `4`. -/
def coordOdd {n : ℕ} (i : Fin n) : Finset (Fin n → ZMod 4) :=
  Finset.univ.filter fun v ↦ v i = 1 ∨ v i = 3

/-- Unfolding identity for `coordOdd`. -/
theorem coordOdd_def {n : ℕ} (i : Fin n) :
    coordOdd i = Finset.univ.filter fun v ↦ v i = 1 ∨ v i = 3 := by
  rfl

@[simp, grind =]
theorem mem_coordOdd {n : ℕ} {i : Fin n} {v : Fin n → ZMod 4} :
    v ∈ coordOdd i ↔ v i = 1 ∨ v i = 3 := by
  simp [coordOdd_def]

/-- Membership in `coordOdd i` is equivalent to `Odd (v i).val`. -/
theorem mem_coordOdd_iff_odd_val {n : ℕ} {i : Fin n} {v : Fin n → ZMod 4} :
    v ∈ coordOdd i ↔ Odd (v i).val := by
  rw [mem_coordOdd, zmod4_eq_one_or_three_iff_odd_val]

/-- Membership in `coordOdd i` is equivalent to `(v i : ZMod 2) = 1` via `ZMod.castHom`. -/
theorem mem_coordOdd_iff_cast_zmod_two {n : ℕ} {i : Fin n} {v : Fin n → ZMod 4} :
    v ∈ coordOdd i ↔ ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (v i) = 1 := by
  rw [mem_coordOdd, zmod4_eq_one_or_three_iff_cast_zmod_two]

/-- The explicit construction `H = {v ∈ (ℤ/4ℤ)^n | v 0 = 1 ∨ v 0 = 3}` of vectors with odd first
coordinate in positive dimension `n`. -/
def firstCoordOdd (n : ℕ) [NeZero n] : Finset (Fin n → ZMod 4) :=
  coordOdd (0 : Fin n)

/-- Unfolding identity for `firstCoordOdd`. -/
theorem firstCoordOdd_def (n : ℕ) [NeZero n] :
    firstCoordOdd n = coordOdd (0 : Fin n) := by
  rfl

@[simp, grind =]
theorem mem_firstCoordOdd {n : ℕ} [NeZero n] {v : Fin n → ZMod 4} :
    v ∈ firstCoordOdd n ↔ v 0 = 1 ∨ v 0 = 3 := by
  rw [firstCoordOdd_def, mem_coordOdd]

/-- Membership in `firstCoordOdd n` is equivalent to `Odd (v 0).val`. -/
theorem mem_firstCoordOdd_iff_odd_val {n : ℕ} [NeZero n] {v : Fin n → ZMod 4} :
    v ∈ firstCoordOdd n ↔ Odd (v 0).val := by
  rw [firstCoordOdd_def, mem_coordOdd_iff_odd_val]

/-- Membership in `firstCoordOdd n` is equivalent to `ZMod.castHom (2 ∣ 4) (ZMod 2) (v 0) = 1`. -/
theorem mem_firstCoordOdd_iff_cast_zmod_two {n : ℕ} [NeZero n] {v : Fin n → ZMod 4} :
    v ∈ firstCoordOdd n ↔ ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (v 0) = 1 := by
  rw [firstCoordOdd_def, mem_coordOdd_iff_cast_zmod_two]

/-- Additive homomorphism `(ℤ/4ℤ)^n →+ ℤ/2ℤ` reducing the `i`-th coordinate modulo `2`. -/
def coordModTwoHom {n : ℕ} (i : Fin n) : (Fin n → ZMod 4) →+ ZMod 2 where
  toFun v := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (v i)
  map_zero' := by simp
  map_add' u v := by simp [Pi.add_apply, map_add]

@[simp]
theorem coordModTwoHom_apply {n : ℕ} (i : Fin n) (v : Fin n → ZMod 4) :
    coordModTwoHom i v = ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (v i) := by
  rfl

/-- The index-two additive subgroup of `(ℤ/4ℤ)^n` consisting of vectors whose `i`-th coordinate is
even (`0` or `2` modulo `4`), realized as the kernel of `coordModTwoHom i`. -/
def coordOddKer {n : ℕ} (i : Fin n) : AddSubgroup (Fin n → ZMod 4) :=
  (coordModTwoHom i).ker

/-- Unfolding identity for `coordOddKer`. -/
theorem coordOddKer_def {n : ℕ} (i : Fin n) :
    coordOddKer i = (coordModTwoHom i).ker := by
  rfl

@[simp, grind =]
theorem mem_coordOddKer {n : ℕ} {i : Fin n} {v : Fin n → ZMod 4} :
    v ∈ coordOddKer i ↔ ¬(v i = 1 ∨ v i = 3) := by
  rw [coordOddKer_def, AddMonoidHom.mem_ker, coordModTwoHom_apply,
    zmod4_cast_zmod_two_eq_zero_iff]

/-- Decidable membership in `coordOddKer i`. -/
instance instDecidablePredMemCoordOddKer {n : ℕ} (i : Fin n) :
    DecidablePred (· ∈ coordOddKer i) :=
  fun v ↦ decidable_of_iff (¬(v i = 1 ∨ v i = 3)) mem_coordOddKer.symm

/-- `coordOdd i` is the exact complement finset of the subgroup `coordOddKer i` in `(ℤ/4ℤ)^n`. -/
theorem coordOdd_eq_filter_notMem_coordOddKer {n : ℕ} (i : Fin n) :
    coordOdd i = Finset.univ.filter (· ∉ coordOddKer i) := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_coordOdd, mem_coordOddKer, not_not]

/-- Twice the cardinality of `coordOdd i` equals `4 ^ n`, proved via the coordinate-shift bijection
`v ↦ Function.update v i (v i + 1)` between `coordOdd i` and its complement `coordOddKer i`. -/
theorem two_mul_card_coordOdd {n : ℕ} (i : Fin n) :
    2 * #(coordOdd i) = 4 ^ n := by
  let E : Finset (Fin n → ZMod 4) := Finset.univ.filter (· ∈ coordOddKer i)
  have hbij : #(coordOdd i) = #E := by
    refine Finset.card_bij (fun v _ ↦ Function.update v i (v i + 1))
      (fun v hv ↦ ?_) (fun u _ v _ huv ↦ ?_) (fun w hw ↦ ?_)
    · simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, mem_coordOddKer,
        Function.update_self]
      exact (zmod4_add_one_odd_iff (v i)).not.mpr (not_not.mpr (mem_coordOdd.mp hv))
    · ext j
      by_cases hji : j = i
      · subst hji
        have hval := congrFun huv j
        simp only [Function.update_self] at hval
        exact add_right_cancel hval
      · have hval := congrFun huv j
        simpa [Function.update_of_ne hji] using hval
    · have hwE : ¬(w i = 1 ∨ w i = 3) := mem_coordOddKer.mp (Finset.mem_filter.mp hw).2
      refine ⟨Function.update w i (w i - 1), ?_, ?_⟩
      · rw [mem_coordOdd, Function.update_self]
        by_contra hnot
        have hadd : (w i - 1) + 1 = 1 ∨ (w i - 1) + 1 = 3 :=
          (zmod4_add_one_odd_iff (w i - 1)).mpr hnot
        rw [sub_add_cancel] at hadd
        exact hwE hadd
      · ext j
        by_cases hji : j = i
        · subst hji
          simp
        · simp [Function.update_of_ne hji]
  have hpart : #E + #(Finset.univ.filter (· ∉ coordOddKer i)) = 4 ^ n := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n → ZMod 4))) (· ∈ coordOddKer i)
    simpa [E, card_univ_fin_zmod_four] using h
  rw [← coordOdd_eq_filter_notMem_coordOddKer i, ← hbij] at hpart
  omega

/-- The subgroup `coordOddKer i` has index `2` in `(ℤ/4ℤ)^n`. -/
theorem index_coordOddKer {n : ℕ} (i : Fin n) :
    (coordOddKer i).index = 2 := by
  have hlag : (coordOddKer i).index * Nat.card (coordOddKer i) = 4 ^ n := by
    simpa [Nat.card_eq_fintype_card, card_fin_zmod_four] using (coordOddKer i).index_mul_card
  have hKcard : #(Finset.univ.filter (· ∈ coordOddKer i)) = Nat.card (coordOddKer i) := by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_of_subtype (Finset.univ.filter (· ∈ coordOddKer i)) (by simp)).symm
  have hpart : #(Finset.univ.filter (· ∈ coordOddKer i)) + #(coordOdd i) = 4 ^ n := by
    rw [coordOdd_eq_filter_notMem_coordOddKer i]
    simpa [card_univ_fin_zmod_four] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n → ZMod 4))) (· ∈ coordOddKer i)
  have htwo := two_mul_card_coordOdd i
  have hpos : 0 < 4 ^ n := by positivity
  have hK2 : 2 * Nat.card (coordOddKer i) = 4 ^ n := by omega
  have hKpos : 0 < Nat.card (coordOddKer i) := by omega
  exact Nat.mul_right_cancel hKpos (hlag.trans hK2.symm)

/-- Exact cardinality `#(coordOdd i) = 2 * 4 ^ (n - 1)`. -/
theorem card_coordOdd {n : ℕ} (i : Fin n) :
    #(coordOdd i) = 2 * 4 ^ (n - 1) := by
  have hn : 1 ≤ n := i.pos
  have hpow : 4 ^ n = 4 * 4 ^ (n - 1) := by
    rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
    simp [pow_succ']
  have htwo := two_mul_card_coordOdd i
  omega

/-- Exact quotient cardinality `#(coordOdd i) = 4 ^ n / 2`. -/
theorem card_coordOdd_eq_div {n : ℕ} (i : Fin n) :
    #(coordOdd i) = 4 ^ n / 2 := by
  have htwo := two_mul_card_coordOdd i
  omega

/-- Exact rational density `subsetDensityRat (coordOdd i) = 1 / 2`. -/
theorem subsetDensityRat_coordOdd {n : ℕ} (i : Fin n) :
    subsetDensityRat (coordOdd i) = 1 / 2 := by
  rw [subsetDensityRat_def]
  have htwo : (2 : ℚ) * (#(coordOdd i) : ℚ) = (4 : ℚ) ^ n := by
    exact_mod_cast two_mul_card_coordOdd i
  rw [div_eq_div_iff (by positivity) (by norm_num), one_mul, mul_comm]
  exact htwo

/-- Exact real density `subsetDensity (coordOdd i) = 1 / 2`. -/
theorem subsetDensity_coordOdd {n : ℕ} (i : Fin n) :
    subsetDensity (coordOdd i) = 1 / 2 := by
  rw [← ratCast_subsetDensityRat, subsetDensityRat_coordOdd]
  norm_num

/-- Exact cardinality `#(firstCoordOdd n) = 2 * 4 ^ (n - 1)` for `n ≥ 1`. -/
theorem card_firstCoordOdd (n : ℕ) [NeZero n] :
    #(firstCoordOdd n) = 2 * 4 ^ (n - 1) :=
  card_coordOdd (0 : Fin n)

/-- Exact quotient cardinality `#(firstCoordOdd n) = 4 ^ n / 2` for `n ≥ 1`. -/
theorem card_firstCoordOdd_eq_div (n : ℕ) [NeZero n] :
    #(firstCoordOdd n) = 4 ^ n / 2 :=
  card_coordOdd_eq_div (0 : Fin n)

/-- Twice the cardinality of `firstCoordOdd n` equals `4 ^ n` for `n ≥ 1`. -/
theorem two_mul_card_firstCoordOdd (n : ℕ) [NeZero n] :
    2 * #(firstCoordOdd n) = 4 ^ n :=
  two_mul_card_coordOdd (0 : Fin n)

/-- Exact rational density `subsetDensityRat (firstCoordOdd n) = 1 / 2` for `n ≥ 1`. -/
theorem subsetDensityRat_firstCoordOdd (n : ℕ) [NeZero n] :
    subsetDensityRat (firstCoordOdd n) = 1 / 2 :=
  subsetDensityRat_coordOdd (0 : Fin n)

/-- Exact real density `subsetDensity (firstCoordOdd n) = 1 / 2` for `n ≥ 1`. -/
theorem subsetDensity_firstCoordOdd (n : ℕ) [NeZero n] :
    subsetDensity (firstCoordOdd n) = 1 / 2 :=
  subsetDensity_coordOdd (0 : Fin n)

/-- Closure of `coordOdd i` under ternary addition: the sum of any three vectors with odd `i`-th
coordinate again has `i`-th coordinate equal to `1` or `3` modulo `4`. -/
theorem sum_three_mem_coordOdd {n : ℕ} {i : Fin n} {a b c : Fin n → ZMod 4}
    (ha : a ∈ coordOdd i) (hb : b ∈ coordOdd i) (hc : c ∈ coordOdd i) :
    a + b + c ∈ coordOdd i := by
  rw [mem_coordOdd, Pi.add_apply, Pi.add_apply]
  exact zmod4_sum_three_odd_mem (mem_coordOdd.mp ha) (mem_coordOdd.mp hb) (mem_coordOdd.mp hc)

/-- Strong three-sum avoidance on `coordOdd i`: any three (not necessarily distinct) vectors in
`coordOdd i` have nonzero sum in `(ℤ/4ℤ)^n`. -/
theorem sum_three_ne_zero_of_mem_coordOdd {n : ℕ} {i : Fin n} {a b c : Fin n → ZMod 4}
    (ha : a ∈ coordOdd i) (hb : b ∈ coordOdd i) (hc : c ∈ coordOdd i) :
    a + b + c ≠ 0 := by
  intro hzero
  have hi : (a + b + c) i = 0 := by rw [hzero, Pi.zero_apply]
  rw [Pi.add_apply, Pi.add_apply] at hi
  exact zmod4_sum_three_odd_ne_zero
    (mem_coordOdd.mp ha) (mem_coordOdd.mp hb) (mem_coordOdd.mp hc) hi

/-- Strong three-sum avoidance on `firstCoordOdd n`: any three (not necessarily distinct) vectors
with odd first coordinate have nonzero sum in `(ℤ/4ℤ)^n`. -/
theorem sum_three_ne_zero_of_mem_firstCoordOdd {n : ℕ} [NeZero n] {a b c : Fin n → ZMod 4}
    (ha : a ∈ firstCoordOdd n) (hb : b ∈ firstCoordOdd n) (hc : c ∈ firstCoordOdd n) :
    a + b + c ≠ 0 :=
  sum_three_ne_zero_of_mem_coordOdd ha hb hc

/-- For every coordinate `i : Fin n`, `coordOdd i` is `3`-zero-sum-free in `(ℤ/4ℤ)^n`. -/
theorem isThreeZeroSumFree_coordOdd {n : ℕ} (i : Fin n) :
    (coordOdd i).IsThreeZeroSumFree := by
  rw [Finset.isThreeZeroSumFree_def]
  intro a ha b hb c hc _ _ _
  exact sum_three_ne_zero_of_mem_coordOdd ha hb hc

/-- For every positive dimension `n`, the first-coordinate-odd subset `firstCoordOdd n` is
`3`-zero-sum-free in `(ℤ/4ℤ)^n`. -/
theorem isThreeZeroSumFree_firstCoordOdd (n : ℕ) [NeZero n] :
    (firstCoordOdd n).IsThreeZeroSumFree :=
  isThreeZeroSumFree_coordOdd (0 : Fin n)

/-- Lower bound `4 ^ n / 2 ≤ maxThreeZeroSumFreeCard (Fin n → ZMod 4)` witnessed explicitly by
`firstCoordOdd n` for every `n ≥ 1`. -/
theorem half_le_maxThreeZeroSumFreeCard (n : ℕ) [NeZero n] :
    4 ^ n / 2 ≤ AddCommMonoid.maxThreeZeroSumFreeCard (Fin n → ZMod 4) := by
  rw [← card_firstCoordOdd_eq_div n]
  exact (isThreeZeroSumFree_firstCoordOdd n).card_le_maxThreeZeroSumFreeCard

/-! ### 3. Odd-Weight Construction and `ZMod 4`-Linear Equivalence -/

private lemma castHom_zmod4_eq_natCast_val (a : ZMod 4) :
    ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) a = (a.val : ZMod 2) := by
  revert a; decide

private lemma natCast_zmod2_eq_one_iff_odd (m : ℕ) :
    (m : ZMod 2) = 1 ↔ Odd m := by
  rw [Nat.odd_iff]
  have hmod : ZMod.val (m : ZMod 2) = m % 2 := ZMod.val_natCast (n := 2) m
  constructor
  · intro h1
    rw [← hmod, h1]
    rfl
  · intro h1
    apply ZMod.val_injective (n := 2)
    rw [hmod, h1]
    rfl

/-- The odd-weight subset of `(ℤ/4ℤ)^n`, consisting of all vectors whose coordinate parity sum
`∑ i, (v i).val % 2` is odd. -/
def oddWeight (n : ℕ) : Finset (Fin n → ZMod 4) :=
  Finset.univ.filter fun v ↦ Odd (∑ i : Fin n, (v i).val % 2)

/-- Unfolding identity for `oddWeight`. -/
theorem oddWeight_def (n : ℕ) :
    oddWeight n = Finset.univ.filter fun v ↦ Odd (∑ i : Fin n, (v i).val % 2) := by
  rfl

@[simp, grind =]
theorem mem_oddWeight {n : ℕ} {v : Fin n → ZMod 4} :
    v ∈ oddWeight n ↔ Odd (∑ i : Fin n, (v i).val % 2) := by
  simp [oddWeight_def]

/-- At dimension `n = 0`, `oddWeight 0` is empty since the empty sum `0` is even. -/
@[simp]
theorem oddWeight_zero : oddWeight 0 = ∅ := by
  ext v
  simp [oddWeight_def]

/-- Membership in `oddWeight n` is equivalent to oddness of the unreduced coordinate representative
sum `∑ i, (v i).val`. -/
theorem mem_oddWeight_iff_odd_sum_val {n : ℕ} {v : Fin n → ZMod 4} :
    v ∈ oddWeight n ↔ Odd (∑ i : Fin n, (v i).val) := by
  rw [mem_oddWeight, Nat.odd_iff, Nat.odd_iff, ← Finset.sum_nat_mod]

/-- Membership in `oddWeight n` is equivalent to the `ZMod 4` coordinate sum reducing to `1` in
`ZMod 2` under `ZMod.castHom`. -/
theorem mem_oddWeight_iff_cast_sum {n : ℕ} {v : Fin n → ZMod 4} :
    v ∈ oddWeight n ↔
      ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (∑ i : Fin n, v i) = 1 := by
  rw [mem_oddWeight_iff_odd_sum_val, ← natCast_zmod2_eq_one_iff_odd]
  have hcast : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (∑ i : Fin n, v i) =
      ((∑ i : Fin n, (v i).val : ℕ) : ZMod 2) := by
    rw [map_sum]
    push_cast
    exact Finset.sum_congr rfl fun i _ ↦ castHom_zmod4_eq_natCast_val (v i)
  rw [hcast]

/-- Membership in `oddWeight n` is equivalent to the `ZMod 4` coordinate sum `∑ i, v i` being `1`
or `3` modulo `4`. -/
theorem mem_oddWeight_iff_sum_eq_one_or_three {n : ℕ} {v : Fin n → ZMod 4} :
    v ∈ oddWeight n ↔ (∑ i : Fin n, v i) = 1 ∨ (∑ i : Fin n, v i) = 3 := by
  rw [mem_oddWeight_iff_cast_sum, ← zmod4_eq_one_or_three_iff_cast_zmod_two]

/-- Closure of `oddWeight n` under ternary addition: the sum of any three odd-weight vectors in
`(ℤ/4ℤ)^n` again has odd weight. -/
theorem sum_three_mem_oddWeight {n : ℕ} {a b c : Fin n → ZMod 4}
    (ha : a ∈ oddWeight n) (hb : b ∈ oddWeight n) (hc : c ∈ oddWeight n) :
    a + b + c ∈ oddWeight n := by
  rw [mem_oddWeight_iff_sum_eq_one_or_three] at ha hb hc ⊢
  have hsum : (∑ i : Fin n, (a + b + c) i) =
      (∑ i : Fin n, a i) + (∑ i : Fin n, b i) + (∑ i : Fin n, c i) := by
    simp [Pi.add_apply, Finset.sum_add_distrib]
  rw [hsum]
  exact zmod4_sum_three_odd_mem ha hb hc

/-- Strong three-sum avoidance on `oddWeight n`: any three (not necessarily distinct) odd-weight
vectors have nonzero sum in `(ℤ/4ℤ)^n`. -/
theorem sum_three_ne_zero_of_mem_oddWeight {n : ℕ} {a b c : Fin n → ZMod 4}
    (ha : a ∈ oddWeight n) (hb : b ∈ oddWeight n) (hc : c ∈ oddWeight n) :
    a + b + c ≠ 0 := by
  intro hzero
  have hmem := sum_three_mem_oddWeight ha hb hc
  rw [hzero, mem_oddWeight_iff_sum_eq_one_or_three] at hmem
  simp only [Pi.zero_apply, Finset.sum_const_zero] at hmem
  rcases hmem with h | h <;> exact absurd h (by decide)

/-- For every dimension `n : ℕ`, `oddWeight n` is `3`-zero-sum-free in `(ℤ/4ℤ)^n`. -/
theorem isThreeZeroSumFree_oddWeight (n : ℕ) :
    (oddWeight n).IsThreeZeroSumFree := by
  rw [Finset.isThreeZeroSumFree_def]
  intro a ha b hb c hc _ _ _
  exact sum_three_ne_zero_of_mem_oddWeight ha hb hc

private lemma sum_erase_zero_update_zero {n : ℕ} [NeZero n] (v : Fin n → ZMod 4) (x : ZMod 4) :
    ∑ i ∈ Finset.univ.erase (0 : Fin n), Function.update v 0 x i =
      ∑ i ∈ Finset.univ.erase (0 : Fin n), v i :=
  Finset.sum_congr rfl fun _ hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) x v

private lemma sum_update_zero {n : ℕ} [NeZero n] (v : Fin n → ZMod 4) (x : ZMod 4) :
    ∑ i : Fin n, Function.update v 0 x i = x + ∑ i ∈ Finset.univ.erase (0 : Fin n), v i := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n)),
    Function.update_self, sum_erase_zero_update_zero]

/-- Invertible `ZMod 4`-linear automorphism of `(ℤ/4ℤ)^n` (`n ≥ 1`) sending `v` to
`Function.update v 0 (v 0 - ∑ i ∈ Finset.univ.erase 0, v i)`, with inverse sending `w` to
`Function.update w 0 (∑ i, w i)`. -/
def firstCoordToOddWeightEquiv (n : ℕ) [NeZero n] :
    (Fin n → ZMod 4) ≃ₗ[ZMod 4] (Fin n → ZMod 4) where
  toFun v := Function.update v 0 (v 0 - ∑ i ∈ Finset.univ.erase 0, v i)
  invFun w := Function.update w 0 (∑ i : Fin n, w i)
  left_inv v := by
    dsimp only
    rw [sum_update_zero, sub_add_cancel, Function.update_idem, Function.update_eq_self]
  right_inv w := by
    dsimp only
    have hsum : (Function.update w 0 (∑ i : Fin n, w i) 0) -
        ∑ i ∈ Finset.univ.erase 0, Function.update w 0 (∑ j : Fin n, w j) i = w 0 := by
      rw [Function.update_self, sum_erase_zero_update_zero,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin n)), add_sub_cancel_right]
    rw [hsum, Function.update_idem, Function.update_eq_self]
  map_add' u v := by
    ext j
    by_cases hj : j = 0
    · subst hj
      simp only [Function.update_self, Pi.add_apply, Finset.sum_add_distrib]
      abel
    · simp [Function.update_of_ne hj]
  map_smul' c v := by
    ext j
    by_cases hj : j = 0
    · subst hj
      simp only [Function.update_self, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        ← Finset.mul_sum, mul_sub]
    · simp [Function.update_of_ne hj]

@[simp]
theorem firstCoordToOddWeightEquiv_apply {n : ℕ} [NeZero n] (v : Fin n → ZMod 4) :
    firstCoordToOddWeightEquiv n v =
      Function.update v 0 (v 0 - ∑ i ∈ Finset.univ.erase 0, v i) := by
  rfl

@[simp]
theorem firstCoordToOddWeightEquiv_symm_apply {n : ℕ} [NeZero n] (w : Fin n → ZMod 4) :
    (firstCoordToOddWeightEquiv n).symm w = Function.update w 0 (∑ i : Fin n, w i) := by
  rfl

/-- The coordinate sum of `firstCoordToOddWeightEquiv n v` equals the first coordinate `v 0`. -/
theorem sum_firstCoordToOddWeightEquiv {n : ℕ} [NeZero n] (v : Fin n → ZMod 4) :
    ∑ i : Fin n, firstCoordToOddWeightEquiv n v i = v 0 := by
  rw [firstCoordToOddWeightEquiv_apply, sum_update_zero, sub_add_cancel]

/-- `firstCoordToOddWeightEquiv n` maps `v` into `oddWeight n` if and only if `v ∈ firstCoordOdd n`.
-/
theorem firstCoordToOddWeightEquiv_mem_oddWeight_iff {n : ℕ} [NeZero n]
    {v : Fin n → ZMod 4} :
    firstCoordToOddWeightEquiv n v ∈ oddWeight n ↔ v ∈ firstCoordOdd n := by
  rw [mem_oddWeight_iff_sum_eq_one_or_three, sum_firstCoordToOddWeightEquiv, mem_firstCoordOdd]

/-- The `ZMod 4`-linear automorphism `firstCoordToOddWeightEquiv n` maps `firstCoordOdd n`
bijectively onto `oddWeight n`. -/
theorem map_firstCoordOdd_eq_oddWeight (n : ℕ) [NeZero n] :
    (firstCoordOdd n).map (firstCoordToOddWeightEquiv n).toEquiv.toEmbedding = oddWeight n := by
  ext w
  constructor
  · intro hw
    rcases Finset.mem_map.mp hw with ⟨v, hv, rfl⟩
    exact firstCoordToOddWeightEquiv_mem_oddWeight_iff.mpr hv
  · intro hw
    refine Finset.mem_map.mpr ⟨(firstCoordToOddWeightEquiv n).symm w, ?_, ?_⟩
    · rw [← firstCoordToOddWeightEquiv_mem_oddWeight_iff,
        (firstCoordToOddWeightEquiv n).apply_symm_apply]
      exact hw
    · exact (firstCoordToOddWeightEquiv n).apply_symm_apply w

/-- Exact cardinality `#(oddWeight n) = 2 * 4 ^ (n - 1)` for `n ≥ 1`. -/
theorem card_oddWeight (n : ℕ) [NeZero n] :
    #(oddWeight n) = 2 * 4 ^ (n - 1) := by
  rw [← map_firstCoordOdd_eq_oddWeight n, Finset.card_map, card_firstCoordOdd n]

/-- Exact quotient cardinality `#(oddWeight n) = 4 ^ n / 2` for `n ≥ 1`. -/
theorem card_oddWeight_eq_div (n : ℕ) [NeZero n] :
    #(oddWeight n) = 4 ^ n / 2 := by
  rw [← map_firstCoordOdd_eq_oddWeight n, Finset.card_map, card_firstCoordOdd_eq_div n]

/-- Twice the cardinality of `oddWeight n` equals `4 ^ n` for `n ≥ 1`. -/
theorem two_mul_card_oddWeight (n : ℕ) [NeZero n] :
    2 * #(oddWeight n) = 4 ^ n := by
  rw [← map_firstCoordOdd_eq_oddWeight n, Finset.card_map, two_mul_card_firstCoordOdd n]

/-- Exact rational density `subsetDensityRat (oddWeight n) = 1 / 2` for `n ≥ 1`. -/
theorem subsetDensityRat_oddWeight (n : ℕ) [NeZero n] :
    subsetDensityRat (oddWeight n) = 1 / 2 := by
  rw [subsetDensityRat_def, ← map_firstCoordOdd_eq_oddWeight n, Finset.card_map,
    ← subsetDensityRat_def, subsetDensityRat_firstCoordOdd n]

/-- Exact real density `subsetDensity (oddWeight n) = 1 / 2` for `n ≥ 1`. -/
theorem subsetDensity_oddWeight (n : ℕ) [NeZero n] :
    subsetDensity (oddWeight n) = 1 / 2 := by
  rw [← ratCast_subsetDensityRat, subsetDensityRat_oddWeight]
  norm_num

/-! ### 4. Suboptimal Odd-Hypercube Construction `{1, 3}^n` -/

/-- The odd hypercube `{1, 3}^n ⊆ (ℤ/4ℤ)^n` of vectors whose coordinates are all `1` or `3`
modulo `4`. -/
def allCoordsOdd (n : ℕ) : Finset (Fin n → ZMod 4) :=
  Finset.univ.filter fun v ↦ ∀ i : Fin n, v i = 1 ∨ v i = 3

/-- Unfolding identity for `allCoordsOdd`. -/
theorem allCoordsOdd_def (n : ℕ) :
    allCoordsOdd n = Finset.univ.filter fun v ↦ ∀ i : Fin n, v i = 1 ∨ v i = 3 := by
  rfl

@[simp, grind =]
theorem mem_allCoordsOdd {n : ℕ} {v : Fin n → ZMod 4} :
    v ∈ allCoordsOdd n ↔ ∀ i : Fin n, v i = 1 ∨ v i = 3 := by
  simp [allCoordsOdd_def]

/-- Membership in `allCoordsOdd n` is equivalent to every coordinate having odd `ZMod.val`. -/
theorem mem_allCoordsOdd_iff_odd_val {n : ℕ} {v : Fin n → ZMod 4} :
    v ∈ allCoordsOdd n ↔ ∀ i : Fin n, Odd (v i).val := by
  simp_rw [mem_allCoordsOdd, zmod4_eq_one_or_three_iff_odd_val]

/-- For every coordinate `i : Fin n`, the odd hypercube `allCoordsOdd n` is contained in
`coordOdd i`. -/
theorem allCoordsOdd_subset_coordOdd {n : ℕ} (i : Fin n) :
    allCoordsOdd n ⊆ coordOdd i := by
  intro v hv
  exact mem_coordOdd.mpr (mem_allCoordsOdd.mp hv i)

/-- For `n ≥ 1`, the odd hypercube `allCoordsOdd n` is contained in `firstCoordOdd n`. -/
theorem allCoordsOdd_subset_firstCoordOdd (n : ℕ) [NeZero n] :
    allCoordsOdd n ⊆ firstCoordOdd n :=
  allCoordsOdd_subset_coordOdd (0 : Fin n)

/-- At dimension `n = 1`, `allCoordsOdd 1` coincides with `firstCoordOdd 1`. -/
theorem allCoordsOdd_one_eq_firstCoordOdd :
    allCoordsOdd 1 = firstCoordOdd 1 := by
  ext v
  simp [Fin.forall_fin_one]

/-- For every dimension `n : ℕ`, the odd hypercube `allCoordsOdd n` is `3`-zero-sum-free. -/
theorem isThreeZeroSumFree_allCoordsOdd (n : ℕ) :
    (allCoordsOdd n).IsThreeZeroSumFree := by
  rcases n with _ | m
  · refine Finset.isThreeZeroSumFree_of_card_le_two ?_
    exact (Finset.card_le_univ _).trans (by simp)
  · exact (isThreeZeroSumFree_firstCoordOdd (m + 1)).subset
      (allCoordsOdd_subset_firstCoordOdd (m + 1))

/-- Exact cardinality `#(allCoordsOdd n) = 2 ^ n` via coordinatewise bijection with `Fin n → Bool`.
-/
theorem card_allCoordsOdd (n : ℕ) :
    #(allCoordsOdd n) = 2 ^ n := by
  have hbij : #(Finset.univ : Finset (Fin n → Bool)) = #(allCoordsOdd n) := by
    refine Finset.card_bij (fun (b : Fin n → Bool) _ i ↦ if b i then (3 : ZMod 4) else 1)
      (fun b _ ↦ ?_) (fun b₁ _ b₂ _ hb ↦ ?_) (fun v hv ↦ ?_)
    · rw [mem_allCoordsOdd]
      intro i
      cases b i <;> simp
    · ext i
      have hi := congrFun hb i
      cases h1 : b₁ i <;> cases h2 : b₂ i
      · rfl
      · rw [h1, h2] at hi
        exact absurd hi (by decide)
      · rw [h1, h2] at hi
        exact absurd hi (by decide)
      · rfl
    · refine ⟨fun i ↦ decide (v i = 3), Finset.mem_univ _, ?_⟩
      ext i
      rcases mem_allCoordsOdd.mp hv i with h1 | h3
      · simp only [h1, decide_eq_true_eq, ite_eq_right_iff]
        exact Eq.symm
      · simp [h3]
  simpa using hbij.symm

/-- Exact rational density `subsetDensityRat (allCoordsOdd n) = (1 / 2) ^ n`. -/
theorem subsetDensityRat_allCoordsOdd (n : ℕ) :
    subsetDensityRat (allCoordsOdd n) = (1 / 2 : ℚ) ^ n := by
  rw [subsetDensityRat_def, card_allCoordsOdd]
  push_cast
  rw [← div_pow]
  norm_num

/-- Exact real density `subsetDensity (allCoordsOdd n) = (1 / 2) ^ n`. -/
theorem subsetDensity_allCoordsOdd (n : ℕ) :
    subsetDensity (allCoordsOdd n) = (1 / 2 : ℝ) ^ n := by
  rw [← ratCast_subsetDensityRat, subsetDensityRat_allCoordsOdd]
  push_cast
  rfl

/-- For every `n ≥ 2`, the odd hypercube `{1, 3}^n` has cardinality strictly below `4 ^ n / 2`. -/
theorem card_allCoordsOdd_lt_half {n : ℕ} (hn : 2 ≤ n) :
    #(allCoordsOdd n) < 4 ^ n / 2 := by
  rw [card_allCoordsOdd]
  rcases Nat.exists_eq_add_of_le hn with ⟨m, rfl⟩
  have h2 : 2 ^ (2 + m) = 4 * 2 ^ m := by
    rw [pow_add]
    norm_num
  have h4 : 4 ^ (2 + m) / 2 = 8 * 4 ^ m := by
    rw [pow_add]
    omega
  have hle : 2 ^ m ≤ 4 ^ m := Nat.pow_le_pow_left (by decide) m
  have hpos : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by decide)
  omega

/-- For every `n ≥ 2`, `allCoordsOdd n` has strictly smaller cardinality than `firstCoordOdd n`. -/
theorem card_allCoordsOdd_lt_card_firstCoordOdd {n : ℕ} (hn : 2 ≤ n) [NeZero n] :
    #(allCoordsOdd n) < #(firstCoordOdd n) := by
  rw [card_firstCoordOdd_eq_div n]
  exact card_allCoordsOdd_lt_half hn

/-- For every `n ≥ 2`, `allCoordsOdd n` has strictly smaller cardinality than `oddWeight n`. -/
theorem card_allCoordsOdd_lt_card_oddWeight {n : ℕ} (hn : 2 ≤ n) :
    #(allCoordsOdd n) < #(oddWeight n) := by
  have : NeZero n := ⟨by omega⟩
  rw [card_oddWeight_eq_div n]
  exact card_allCoordsOdd_lt_half hn

/-- For every `n ≥ 2`, `allCoordsOdd n` has strictly smaller ambient density than
`firstCoordOdd n`. -/
theorem subsetDensity_allCoordsOdd_lt_subsetDensity_firstCoordOdd {n : ℕ} (hn : 2 ≤ n) [NeZero n] :
    subsetDensity (allCoordsOdd n) < subsetDensity (firstCoordOdd n) := by
  rw [subsetDensity_def, subsetDensity_def]
  have hlt : (#(allCoordsOdd n) : ℝ) < (#(firstCoordOdd n) : ℝ) := by
    exact_mod_cast card_allCoordsOdd_lt_card_firstCoordOdd hn
  exact div_lt_div_of_pos_right hlt (by positivity)

/-- For every positive dimension `n ≥ 1`, the odd hypercube `{1, 3}^n` is strictly suboptimal:
`#(allCoordsOdd n) < AddCommMonoid.maxThreeZeroSumFreeCard (Fin n → ZMod 4)` (at `n = 1`, `2 < 3`;
for `n ≥ 2`, `2 ^ n < 4 ^ n / 2`). -/
theorem card_allCoordsOdd_lt_maxThreeZeroSumFreeCard (n : ℕ) [NeZero n] :
    #(allCoordsOdd n) < AddCommMonoid.maxThreeZeroSumFreeCard (Fin n → ZMod 4) := by
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  rcases eq_or_lt_of_le hn1 with rfl | hgt
  · let e : (Fin 1 → ZMod 4) ≃+ ZMod 4 :=
      { toFun := fun v ↦ v 0
        invFun := fun a _ ↦ a
        left_inv := fun v ↦ by ext i; rw [Fin.eq_zero i]
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
    rw [card_allCoordsOdd, e.maxThreeZeroSumFreeCard_eq, ZMod.maxThreeZeroSumFreeCard_four]
    decide
  · exact (card_allCoordsOdd_lt_half hgt).trans_le (half_le_maxThreeZeroSumFreeCard n)

end Papers.arxiv_2509_01735

end
