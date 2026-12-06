module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ka Hin Leung, Ran Tao, Daohua Wang, Tao
   Zhang, "On lattice tilings of $\mathbb{Z}^n$ by limited magnitude error balls
   $\mathcal{B}(n,2,k_{1},k_{2})$ with $k_1>k_2$", arXiv:2505.08495,
   https://arxiv.org/abs/2505.08495. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_08495.IntersectionBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Partition Blocks, Inversion Disjointness, and Counting Bounds for `𝓑(n, 2, k, k - 1)`

This module establishes the partition-block decompositions, inversion cardinality and disjointness
identities (Lemma 4.1), pair-intersection counting inequalities (Inequality (4)),
and parity/involution bounds on `ψ(2k, 0)` from Section 4 of `arXiv:2505.08495v1` under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2505_08495.diffOneLowerBlock`, `Papers.arxiv_2505_08495.diffOneUpperBlock`:
  the lower symmetric partition block on `[-k + 1, k - 1]^*` and the upper partition block
  `Set.univ \ S(k, k)`.
* `Papers.arxiv_2505_08495.IsBallTilingSet.ncard_pairPowerSet_neg_k_one`,
  `Papers.arxiv_2505_08495.IsBallTilingSet.disjoint_neg_k_one_lowerBlock`,
  `Papers.arxiv_2505_08495.IsBallTilingSet.disjoint_neg_k_two_lowerBlock`: cardinalities and
  disjointness of `S(-k, 1)`, `S(-k, -1)`, `S(-k, 2)`, and `diffOneLowerBlock`.
* `Papers.arxiv_2505_08495.IsBallTilingSet.ncard_pairPowerSet_neg_k_inter_upperBlock_le`,
  `Papers.arxiv_2505_08495.IsBallTilingSet.ncard_inter_pair_sum_le`,
  `Papers.arxiv_2505_08495.IsBallTilingSet.ncard_inter_pair_lower_bound`: upper and lower bounds
  on `|S(-k, u) ∩ diffOneUpperBlock T k|` and the combined counting inequality for
  `k₁ = k, k₂ = k - 1`.
* `Papers.arxiv_2505_08495.IsBallTilingSet.psiOne_eq_zero_of_odd_card`,
  `Papers.arxiv_2505_08495.IsBallTilingSet.psiOne_le_one_of_not_four_dvd`,
  `Papers.arxiv_2505_08495.IsBallTilingSet.psiOne_two_k_le_three`: parity and involution-subgroup
  upper bounds on `ψ(2k, 0)`.

## Source correspondence

* Section 4 (`L543–550`, `L572–575`): `diffOneLowerBlock`, `diffOneUpperBlock`,
  `disjoint_diffOneUpperBlock_diag`, `diffOneUpperBlock_union_diag`, `ncard_diffOneUpperBlock`,
  `diffOneUpperBlock_eq_lowerBlock_union`.
* Section 4, `\label{lemma19}` (`L554–567`): `ncard_pairPowerSet_neg_k_one`,
  `disjoint_neg_k_one_lowerBlock`, `disjoint_neg_k_two_lowerBlock`.
* Section 4, `\label{eq10}` (`L580–598`, Inequality (4)):
  `ncard_pairPowerSet_neg_k_inter_upperBlock_le`, `ncard_inter_pair_sum_le`,
  `ncard_inter_pair_sum_add_psi_le`, `ncard_inter_pair_lower_bound`,
  `psiOne_le_one_of_not_four_dvd`, `psiOne_two_k_le_three`.

## Formalization notes

* Section 4 (`L581`): the equality for `|S(-k, u) ∩ (T^{(k)} ∪ ⋃_j S(j, k))|` is repaired to the
  upper bound `ncard_pairPowerSet_neg_k_inter_upperBlock_le` (counterexample
  `counterexample_sec4_eq` in `ErrataWitnesses.lean`; see
  `Papers/arxiv_2505_08495/README.md` `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2505_08495

/-! ### 1. Lower and upper partition blocks for `k₁ = k, k₂ = k - 1` -/

/-- The lower symmetric partition block
`{1} ∪ ⋃_{i ∈ [-k+1, k-1]^*} T^{(i)} ∪ ⋃_{i ≤ j in [-k+1, k-1]^*} S(i, j)` in a group `G`. -/
def diffOneLowerBlock {G : Type*} [Group G] (T : Set G) (k : ℕ) : Set G :=
  let I_lo := puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ)
  ({1} : Set G) ∪ (⋃ i ∈ I_lo, powerSet T i) ∪
    (⋃ i ∈ I_lo, ⋃ j ∈ I_lo.filter (i ≤ ·), pairPowerSet T i j)

/-- Explicit union formula for `diffOneLowerBlock T k`. -/
theorem diffOneLowerBlock_def {G : Type*} [Group G] (T : Set G) (k : ℕ) :
    diffOneLowerBlock T k = let I_lo := puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ)
      ({1} : Set G) ∪ (⋃ i ∈ I_lo, powerSet T i) ∪
        (⋃ i ∈ I_lo, ⋃ j ∈ I_lo.filter (i ≤ ·), pairPowerSet T i j) := by rfl

/-- Membership characterization for `diffOneLowerBlock T k`. -/
@[simp, grind =]
theorem mem_diffOneLowerBlock {G : Type*} [Group G] {T : Set G} {k : ℕ} {x : G} :
    x ∈ diffOneLowerBlock T k ↔ let I_lo := puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ)
      x = 1 ∨ (∃ i ∈ I_lo, x ∈ powerSet T i) ∨
        ∃ i ∈ I_lo, ∃ j ∈ I_lo, i ≤ j ∧ x ∈ pairPowerSet T i j := by
  simp only [diffOneLowerBlock_def, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion,
    Finset.mem_filter, exists_prop, or_assoc, and_assoc]

/-- The upper partition block
`{1} ∪ ⋃_{i ∈ [-k+1, k]^*} T^{(i)} ∪ ⋃_{(i, j) ∈ Y} S(i, j)`,
where `Y = {(i, j) | i ∈ [-k+1, k-1]^*, j ∈ [-k+1, k]^*, i ≤ j}`. -/
def diffOneUpperBlock {G : Type*} [Group G] (T : Set G) (k : ℕ) : Set G :=
  let I := puncturedIcc (-((k - 1 : ℕ) : ℤ)) (k : ℤ)
  let I_lo := puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ)
  ({1} : Set G) ∪ (⋃ i ∈ I, powerSet T i) ∪
    (⋃ i ∈ I_lo, ⋃ j ∈ I.filter (i ≤ ·), pairPowerSet T i j)

/-- Explicit union formula for `diffOneUpperBlock T k`. -/
theorem diffOneUpperBlock_def {G : Type*} [Group G] (T : Set G) (k : ℕ) :
    diffOneUpperBlock T k = let I := puncturedIcc (-((k - 1 : ℕ) : ℤ)) (k : ℤ)
      let I_lo := puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ)
      ({1} : Set G) ∪ (⋃ i ∈ I, powerSet T i) ∪
        (⋃ i ∈ I_lo, ⋃ j ∈ I.filter (i ≤ ·), pairPowerSet T i j) := by rfl

/-- Membership characterization for `diffOneUpperBlock T k`. -/
@[simp, grind =]
theorem mem_diffOneUpperBlock {G : Type*} [Group G] {T : Set G} {k : ℕ} {x : G} :
    x ∈ diffOneUpperBlock T k ↔ let I := puncturedIcc (-((k - 1 : ℕ) : ℤ)) (k : ℤ)
      let I_lo := puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ)
      x = 1 ∨ (∃ i ∈ I, x ∈ powerSet T i) ∨
        ∃ i ∈ I_lo, ∃ j ∈ I, i ≤ j ∧ x ∈ pairPowerSet T i j := by
  simp only [diffOneUpperBlock_def, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion,
    Finset.mem_filter, exists_prop, or_assoc, and_assoc]

/-! ### 2. Private arithmetic, set, and inversion helpers -/

private theorem mem_upperIcc_self {k : ℕ} (hk : 2 ≤ k) :
    (k : ℤ) ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) (k : ℤ) := by rw [mem_puncturedIcc]; omega

private theorem one_mem_lowerIcc {k : ℕ} (hk : 2 ≤ k) :
    (1 : ℤ) ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ) := by rw [mem_puncturedIcc]; omega

private theorem neg_one_mem_lowerIcc {k : ℕ} (hk : 2 ≤ k) :
    (-1 : ℤ) ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ) := by
  rw [mem_puncturedIcc]; omega

private theorem neg_mem_lowerIcc {k : ℕ} {i : ℤ}
    (hi : i ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ)) :
    -i ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ) := by
  rw [mem_puncturedIcc] at hi ⊢; omega

private theorem lowerIcc_subset_upperIcc {k : ℕ} {i : ℤ}
    (hi : i ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ)) :
    i ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) (k : ℤ) := by rw [mem_puncturedIcc] at hi ⊢; omega

private theorem inv_image_powerSet {G : Type*} [Group G] (T : Set G) (i : ℤ) :
    (fun x : G ↦ x⁻¹) '' powerSet T i = powerSet T (-i) := by
  ext x; simp only [Set.mem_image, mem_powerSet]
  exact ⟨fun ⟨_, ⟨g, hg, rfl⟩, hinv⟩ ↦ ⟨g, hg, by rw [zpow_neg, hinv]⟩,
    fun ⟨g, hg, hpow⟩ ↦ ⟨g ^ i, ⟨g, hg, rfl⟩, by rw [← zpow_neg, hpow]⟩⟩

private theorem inv_image_pairPowerSet {G : Type*} [CommGroup G] (T : Set G) (i j : ℤ) :
    (fun x : G ↦ x⁻¹) '' pairPowerSet T i j = pairPowerSet T (-i) (-j) := by
  ext x; simp only [Set.mem_image, mem_pairPowerSet]
  exact ⟨fun ⟨_, ⟨g, hg, h, hh, hne, rfl⟩, hinv⟩ ↦
      ⟨g, hg, h, hh, hne, by rw [zpow_neg, zpow_neg, ← mul_inv, hinv]⟩,
    fun ⟨g, hg, h, hh, hne, hpow⟩ ↦
      ⟨g ^ i * h ^ j, ⟨g, hg, h, hh, hne, rfl⟩, by rw [mul_inv, ← zpow_neg, ← zpow_neg, hpow]⟩⟩

private theorem disjoint_inv_image {G : Type*} [Group G] {A B : Set G} (h : Disjoint A B) :
    Disjoint ((fun x : G ↦ x⁻¹) '' A) ((fun x : G ↦ x⁻¹) '' B) := by
  rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
  exact Set.disjoint_left.mp h hx (inv_injective heq ▸ hy)

private theorem ncard_biUnion_finset_le {α β : Type*}
    (s : Finset α) (f : α → Set β) : (⋃ a ∈ s, f a).ncard ≤ ∑ a ∈ s, (f a).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [show (⋃ x ∈ insert a s, f x) = f a ∪ ⋃ x ∈ s, f x by ext y; simp, Finset.sum_insert ha]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

private theorem ncard_biUnion_finset_eq {α β : Type*} [Finite β]
    (s : Finset α) (f : α → Set β) (hdisj : (s : Set α).PairwiseDisjoint f) :
    (⋃ a ∈ s, f a).ncard = ∑ a ∈ s, (f a).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hd : Disjoint (f a) (⋃ x ∈ s, f x) := Set.disjoint_left.mpr fun y hya hyu ↦ by
      simp only [Set.mem_iUnion] at hyu; obtain ⟨b, hbs, hyb⟩ := hyu
      exact Set.disjoint_left.mp (hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hbs)) (fun hEq ↦ ha (hEq ▸ hbs))) hya hyb
    rw [show (⋃ x ∈ insert a s, f x) = f a ∪ ⋃ x ∈ s, f x by ext y; simp,
      Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _), Finset.sum_insert ha,
      ih (hdisj.subset (Finset.coe_subset.mpr (Finset.subset_insert a s)))]

private theorem exists_two_mul_choose_two (n : ℕ) :
    ∃ v, n * (n - 1) = 2 * v ∧ n.choose 2 = v := by
  rcases Nat.even_mul_pred_self n |>.two_dvd with ⟨v, hv⟩
  exact ⟨v, hv, by rw [Nat.choose_two_right, hv, Nat.mul_div_cancel_left _ (by decide)]⟩

private def involutionSubgroup (G : Type*) [CommGroup G] : Subgroup G where
  carrier := {x : G | x * x = 1}
  mul_mem' ha hb := by change _ * _ = 1; rw [mul_mul_mul_comm, ha, hb, mul_one]
  one_mem' := mul_one 1
  inv_mem' ha := by change _ * _ = 1; rw [← mul_inv, ha, inv_one]

/-! ### 3. Block decompositions, Lemma 4.1, and Inequality (4) -/

namespace IsBallTilingSet

variable {k : ℕ} {G : Type*} [CommGroup G] {T : Set G}

/-- `diffOneUpperBlock T k` and `S(k, k)` are disjoint when `2 ≤ k`. -/
theorem disjoint_diffOneUpperBlock_diag (h : IsBallTilingSet k (k - 1) T) (hk : 2 ≤ k) :
    Disjoint (diffOneUpperBlock T k) (pairPowerSet T k k) := by
  have hkI := mem_upperIcc_self (by omega : 2 ≤ k)
  rw [Set.disjoint_left]; intro x hx hdiag; rw [mem_diffOneUpperBlock] at hx
  rcases hx with rfl | ⟨i, hi, hxi⟩ | ⟨i, hi, j, hj, hij, hxij⟩
  · exact h.one_notMem_pairPowerSet hkI hkI hdiag
  · exact Set.disjoint_left.mp (h.disjoint_powerSet_pairPowerSet hi hkI hkI) hxi hdiag
  · have hne : (i, j) ≠ ((k : ℤ), (k : ℤ)) := fun heq ↦ by
      have := congr_arg Prod.fst heq; rw [mem_puncturedIcc] at hi; omega
    exact Set.disjoint_left.mp
      (h.disjoint_pairPowerSet (lowerIcc_subset_upperIcc hi) hj hij hkI hkI le_rfl hne) hxij hdiag

/-- `diffOneUpperBlock T k ∪ S(k, k) = Set.univ` when `2 ≤ k`. -/
theorem diffOneUpperBlock_union_diag (h : IsBallTilingSet k (k - 1) T) (hk : 2 ≤ k) :
    diffOneUpperBlock T k ∪ pairPowerSet T k k = Set.univ := by
  ext x; simp only [Set.mem_union, Set.mem_univ, iff_true, mem_diffOneUpperBlock]
  rcases h.mem_partition x with rfl | ⟨i, hi, hxi⟩ | ⟨i, hi, j, hj, hij, hxij⟩
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr (Or.inl ⟨i, hi, hxi⟩))
  · by_cases hik : i = (k : ℤ)
    · subst hik; have hjk : j = (k : ℤ) := by rw [mem_puncturedIcc] at hj; omega
      subst hjk; exact Or.inr hxij
    · exact Or.inl (Or.inr (Or.inr ⟨i, by rw [mem_puncturedIcc] at hi ⊢; omega, j, hj, hij, hxij⟩))

/-- The cardinality of `diffOneUpperBlock T k` is `|G| - |T|.choose 2` when `2 ≤ k`. -/
theorem ncard_diffOneUpperBlock (h : IsBallTilingSet k (k - 1) T) (hk : 2 ≤ k) :
    (diffOneUpperBlock T k).ncard = Nat.card G - T.ncard.choose 2 := by
  have := h.finite_group; have hkI := mem_upperIcc_self (by omega : 2 ≤ k)
  have huniv :
      (diffOneUpperBlock T k).ncard + (pairPowerSet T k k).ncard = (Set.univ : Set G).ncard := by
    rw [← Set.ncard_union_eq (h.disjoint_diffOneUpperBlock_diag hk)
      (Set.toFinite _) (Set.toFinite _), h.diffOneUpperBlock_union_diag hk]
  rw [Set.ncard_univ, h.ncard_pairPowerSet_diag hkI] at huniv; omega

/-- Decomposition of `diffOneUpperBlock T k` into `diffOneLowerBlock T k` and the top slice
`T^{(k)} ∪ ⋃_{j ∈ [-k+1, k-1]^*} S(j, k)` when `2 ≤ k`. -/
theorem diffOneUpperBlock_eq_lowerBlock_union (hk : 2 ≤ k) :
    diffOneUpperBlock T k = diffOneLowerBlock T k ∪ (powerSet T k ∪
      ⋃ j ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ), pairPowerSet T j k) := by
  ext x; simp only [mem_diffOneUpperBlock, mem_diffOneLowerBlock, Set.mem_union, Set.mem_iUnion]
  refine ⟨?_, ?_⟩
  · rintro (rfl | ⟨i, hi, hxi⟩ | ⟨i, hi, j, hj, hij, hxij⟩)
    · exact Or.inl (Or.inl rfl)
    · by_cases hik : i = (k : ℤ)
      · subst hik; exact Or.inr (Or.inl hxi)
      · exact Or.inl (Or.inr (Or.inl ⟨i, by rw [mem_puncturedIcc] at hi ⊢; omega, hxi⟩))
    · by_cases hjk : j = (k : ℤ)
      · subst hjk; exact Or.inr (Or.inr ⟨i, hi, hxij⟩)
      · exact Or.inl (Or.inr (Or.inr
          ⟨i, hi, j, by rw [mem_puncturedIcc] at hj ⊢; omega, hij, hxij⟩))
  · rintro ((rfl | ⟨i, hi, hxi⟩ | ⟨i, hi, j, hj, hij, hxij⟩) | (hxk | ⟨j, hj, hxjk⟩))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨i, lowerIcc_subset_upperIcc hi, hxi⟩)
    · exact Or.inr (Or.inr ⟨i, hi, j, lowerIcc_subset_upperIcc hj, hij, hxij⟩)
    · exact Or.inr (Or.inl ⟨k, mem_puncturedIcc.mpr (by omega), hxk⟩)
    · exact Or.inr (Or.inr ⟨j, hj, k, mem_puncturedIcc.mpr (by omega),
        by have := (mem_puncturedIcc.mp hj).2.1; omega, hxjk⟩)

/-! #### Lemma 4.1 -/

private theorem ncard_pairPowerSet_neg_k_of_mem_lowerIcc (h : IsBallTilingSet k (k - 1) T)
    (hk : 2 ≤ k) {u : ℤ} (hu : u ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ)) :
    (pairPowerSet T (-(k : ℤ)) u).ncard = T.ncard ^ 2 - T.ncard := by
  have hu' := mem_puncturedIcc.mp hu; rw [pairPowerSet_comm, ← ncard_pairPowerSet_neg, neg_neg]
  refine h.ncard_pairPowerSet_eq_of_psi_eq_zero (i := -u) (j := (k : ℤ))
    (mem_puncturedIcc.mpr (by omega)) (mem_puncturedIcc.mpr (by omega))
    (Or.inl ⟨by omega, by omega⟩) ?_
  rw [show (k : ℤ) - -u = (k : ℤ) + u by omega, neg_neg]; by_cases hpos : 0 < u
  · exact h.psi_eq_zero_of_sub_le (by omega) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hu
      (mem_puncturedIcc.mpr (by omega)) (by omega) (by omega)
  · exact h.psi_eq_zero_of_mem_puncturedIcc (mem_puncturedIcc.mpr (by omega))
      (lowerIcc_subset_upperIcc hu) (mem_puncturedIcc.mpr (by omega))

/-- For `k₁ = k ≥ 2` and `k₂ = k - 1`,
`|S(-k, 1)| = |S(-k, -1)| = |T|^2 - |T|`, and `|S(-k, 2)| = |T|^2 - |T|` when `k ≥ 3`. -/
theorem ncard_pairPowerSet_neg_k_one (h : IsBallTilingSet k (k - 1) T) (hk : 2 ≤ k) :
    (pairPowerSet T (-(k : ℤ)) 1).ncard = T.ncard ^ 2 - T.ncard ∧
      (pairPowerSet T (-(k : ℤ)) (-1)).ncard = T.ncard ^ 2 - T.ncard ∧
      (3 ≤ k → (pairPowerSet T (-(k : ℤ)) 2).ncard = T.ncard ^ 2 - T.ncard) :=
  ⟨ncard_pairPowerSet_neg_k_of_mem_lowerIcc h hk (mem_puncturedIcc.mpr (by omega)),
   ncard_pairPowerSet_neg_k_of_mem_lowerIcc h hk (mem_puncturedIcc.mpr (by omega)),
   fun hk3 ↦ ncard_pairPowerSet_neg_k_of_mem_lowerIcc h hk (mem_puncturedIcc.mpr (by omega))⟩

private theorem disjoint_neg_k_pair_of_ne (h : IsBallTilingSet k (k - 1) T) (hk : 2 ≤ k)
    {u v : ℤ} (hu : u ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ))
    (hv : v ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ)) (huv : u ≠ v) :
    Disjoint (pairPowerSet T (-(k : ℤ)) u) (pairPowerSet T (-(k : ℤ)) v) := by
  have hu' := mem_puncturedIcc.mp hu; have hv' := mem_puncturedIcc.mp hv
  have h1 : pairPowerSet T (-(k : ℤ)) u = (fun x : G ↦ x⁻¹) '' pairPowerSet T (-u) (k : ℤ) := by
    rw [pairPowerSet_comm, inv_image_pairPowerSet, neg_neg]
  have h2 : pairPowerSet T (-(k : ℤ)) v = (fun x : G ↦ x⁻¹) '' pairPowerSet T (-v) (k : ℤ) := by
    rw [pairPowerSet_comm, inv_image_pairPowerSet, neg_neg]
  rw [h1, h2]
  exact disjoint_inv_image (h.disjoint_pairPowerSet
    (mem_puncturedIcc.mpr (by omega)) (mem_puncturedIcc.mpr (by omega)) (by omega)
    (mem_puncturedIcc.mpr (by omega)) (mem_puncturedIcc.mpr (by omega)) (by omega)
    fun heq ↦ huv (by have := congr_arg Prod.fst heq; omega))

private theorem disjoint_neg_k_lowerBlock_of_mem (h : IsBallTilingSet k (k - 1) T) (hk : 2 ≤ k)
    {u : ℤ} (hu : u ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ)) :
    Disjoint (pairPowerSet T (-(k : ℤ)) u) (diffOneLowerBlock T k) := by
  have hu' := mem_puncturedIcc.mp hu; have hkI := mem_upperIcc_self (by omega : 2 ≤ k)
  have h1 : pairPowerSet T (-(k : ℤ)) u = (fun x : G ↦ x⁻¹) '' pairPowerSet T (-u) (k : ℤ) := by
    rw [pairPowerSet_comm, inv_image_pairPowerSet, neg_neg]
  have hnuI : -u ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) (k : ℤ) := mem_puncturedIcc.mpr (by omega)
  rw [Set.disjoint_left]; intro x hxu hxlo; rw [mem_diffOneLowerBlock] at hxlo; rw [h1] at hxu
  rcases hxlo with rfl | ⟨i, hi, hxi⟩ | ⟨i, hi, j, hj, hij, hxij⟩
  · obtain ⟨y, hy, hy1⟩ := hxu
    exact h.one_notMem_pairPowerSet hnuI hkI (inv_injective (hy1.trans inv_one.symm) ▸ hy)
  · rw [show powerSet T i = (fun z : G ↦ z⁻¹) '' powerSet T (-i) by
      rw [inv_image_powerSet, neg_neg]] at hxi
    exact Set.disjoint_left.mp (disjoint_inv_image (h.disjoint_powerSet_pairPowerSet
      (lowerIcc_subset_upperIcc (neg_mem_lowerIcc hi)) hnuI hkI).symm) hxu hxi
  · have hpair_eq : pairPowerSet T i j = (fun z : G ↦ z⁻¹) '' pairPowerSet T (-j) (-i) := by
      rw [pairPowerSet_comm, inv_image_pairPowerSet, neg_neg, neg_neg]
    have hne : (-u, (k : ℤ)) ≠ (-j, -i) := fun heq ↦ by
      have := congr_arg Prod.snd heq; have := (mem_puncturedIcc.mp hi).1; omega
    rw [hpair_eq] at hxij
    exact Set.disjoint_left.mp (disjoint_inv_image (h.disjoint_pairPowerSet hnuI hkI (by omega)
      (lowerIcc_subset_upperIcc (neg_mem_lowerIcc hj))
      (lowerIcc_subset_upperIcc (neg_mem_lowerIcc hi)) (by omega) hne)) hxu hxij

/-- For `k₁ = k ≥ 2` and `k₂ = k - 1`,
`S(-k, 1)`, `S(-k, -1)`, and `diffOneLowerBlock T k` are pairwise disjoint. -/
theorem disjoint_neg_k_one_lowerBlock (h : IsBallTilingSet k (k - 1) T) (hk : 2 ≤ k) :
    Disjoint (pairPowerSet T (-(k : ℤ)) 1) (pairPowerSet T (-(k : ℤ)) (-1)) ∧
      Disjoint (pairPowerSet T (-(k : ℤ)) 1) (diffOneLowerBlock T k) ∧
      Disjoint (pairPowerSet T (-(k : ℤ)) (-1)) (diffOneLowerBlock T k) :=
  ⟨disjoint_neg_k_pair_of_ne h hk (one_mem_lowerIcc hk) (neg_one_mem_lowerIcc hk) (by omega),
   disjoint_neg_k_lowerBlock_of_mem h hk (one_mem_lowerIcc hk),
   disjoint_neg_k_lowerBlock_of_mem h hk (neg_one_mem_lowerIcc hk)⟩

/-- For `k₁ = k ≥ 3` and `k₂ = k - 1`,
`S(-k, 2)` is disjoint from `S(-k, 1)`, `S(-k, -1)`, and `diffOneLowerBlock T k`. -/
theorem disjoint_neg_k_two_lowerBlock (h : IsBallTilingSet k (k - 1) T) (hk : 3 ≤ k) :
    Disjoint (pairPowerSet T (-(k : ℤ)) 2) (pairPowerSet T (-(k : ℤ)) 1) ∧
      Disjoint (pairPowerSet T (-(k : ℤ)) 2) (pairPowerSet T (-(k : ℤ)) (-1)) ∧
      Disjoint (pairPowerSet T (-(k : ℤ)) 2) (diffOneLowerBlock T k) := by
  have h2 : (2 : ℤ) ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ) :=
    mem_puncturedIcc.mpr (by omega)
  exact ⟨disjoint_neg_k_pair_of_ne h (by omega) h2 (one_mem_lowerIcc (by omega)) (by omega),
    disjoint_neg_k_pair_of_ne h (by omega) h2 (neg_one_mem_lowerIcc (by omega)) (by omega),
    disjoint_neg_k_lowerBlock_of_mem h (by omega) h2⟩

/-! #### Intersection bounds and Inequality (4) -/

/-- Upper bound on `|S(-k, u) ∩ diffOneUpperBlock T k|` for `u ∈ [-k + 1, k - 1]^*` in terms of
the counters `ψ(2k, u)`, `ψ(2k, 0)`, `ψ(2k, -j, u)`, `ψ(u - j, k, k)`, and `ψ(2k, u - j)`. -/
theorem ncard_pairPowerSet_neg_k_inter_upperBlock_le
    (h : IsBallTilingSet k (k - 1) T) (hk : 2 ≤ k)
    {u : ℤ} (hu : u ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ)) :
    (pairPowerSet T (-(k : ℤ)) u ∩ diffOneUpperBlock T k).ncard ≤
      psiPow T (2 * (k : ℤ)) u + psi T (2 * (k : ℤ)) (-u) u +
        (T.ncard - 1) * psiOne T (2 * (k : ℤ)) +
        ∑ j ∈ (puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ)).erase u,
          ((if -j = u then 2 else 1) * psi T (2 * (k : ℤ)) (-j) u +
            2 * psi T (u - j) k k + psiPow T (2 * (k : ℤ)) (u - j)) := by
  have := h.finite_group; have hu' := mem_puncturedIcc.mp hu
  rw [diffOneUpperBlock_eq_lowerBlock_union hk, Set.inter_union_distrib_left,
    Set.disjoint_iff_inter_eq_empty.mp (disjoint_neg_k_lowerBlock_of_mem h hk hu),
    Set.empty_union, Set.inter_union_distrib_left]
  have h1 : (pairPowerSet T (-(k : ℤ)) u ∩ powerSet T k).ncard ≤ psiPow T (2 * (k : ℤ)) u := by
    have hle := h.ncard_pairPowerSet_inter_powerSet_le (by omega)
      (i := -(k : ℤ)) (j := u) (l := (k : ℤ)) (mem_puncturedIcc.mpr (by omega))
      (lowerIcc_subset_upperIcc hu) (mem_puncturedIcc.mpr (by omega))
    rwa [show (k : ℤ) - -(k : ℤ) = 2 * (k : ℤ) by omega, ite_eq_left_iff.mpr (by omega)] at hle
  have h2_dist : pairPowerSet T (-(k : ℤ)) u ∩
        (⋃ j ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ), pairPowerSet T j k) =
      ⋃ j ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ),
        (pairPowerSet T j k ∩ pairPowerSet T (-(k : ℤ)) u) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_iUnion]
    exact ⟨fun ⟨hx1, j, hj, hx2⟩ ↦ ⟨j, hj, hx2, hx1⟩, fun ⟨j, hj, hx2, hx1⟩ ↦ ⟨hx1, j, hj, hx2⟩⟩
  have h2_sum : (pairPowerSet T (-(k : ℤ)) u ∩
        (⋃ j ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ), pairPowerSet T j k)).ncard ≤
      ∑ j ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ),
        (pairPowerSet T j k ∩ pairPowerSet T (-(k : ℤ)) u).ncard := by
    rw [h2_dist]; exact ncard_biUnion_finset_le _ _
  rw [← Finset.add_sum_erase _ _ hu] at h2_sum
  have h2_eq : (pairPowerSet T u k ∩ pairPowerSet T (-(k : ℤ)) u).ncard ≤
      psi T (2 * (k : ℤ)) (-u) u + (T.ncard - 1) * psiOne T (2 * (k : ℤ)) := by
    have hle := h.ncard_pairPowerSet_inter_pairPowerSet_le_of_eq
      (i₁ := u) (j₁ := (k : ℤ)) (i₂ := -(k : ℤ))
      (mem_puncturedIcc.mpr (by omega)) (mem_puncturedIcc.mpr (by omega))
      (mem_puncturedIcc.mpr (by omega)) (lowerIcc_subset_upperIcc hu)
      (fun heq ↦ by have := congr_arg Prod.snd heq; omega)
    rwa [show (k : ℤ) - -(k : ℤ) = 2 * (k : ℤ) by omega] at hle
  have h2_ne : ∑ j ∈ (puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ)).erase u,
        (pairPowerSet T j k ∩ pairPowerSet T (-(k : ℤ)) u).ncard ≤
      ∑ j ∈ (puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ)).erase u,
        ((if -j = u then 2 else 1) * psi T (2 * (k : ℤ)) (-j) u +
          2 * psi T (u - j) k k + psiPow T (2 * (k : ℤ)) (u - j)) := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    obtain ⟨hju, hjI⟩ := Finset.mem_erase.mp hj; have hj' := mem_puncturedIcc.mp hjI
    have hle := h.ncard_pairPowerSet_inter_pairPowerSet_le_general (by omega)
      (i₁ := j) (j₁ := (k : ℤ)) (i₂ := -(k : ℤ)) (j₂ := u)
      (mem_puncturedIcc.mpr (by omega)) (mem_puncturedIcc.mpr (by omega))
      (mem_puncturedIcc.mpr (by omega)) (lowerIcc_subset_upperIcc hu)
      (fun heq ↦ by have := congr_arg Prod.snd heq; omega)
      (by omega) (mem_puncturedIcc.mpr (by omega))
    rw [show (k : ℤ) - -(k : ℤ) = 2 * (k : ℤ) by omega, neg_neg] at hle
    simpa only [↓reduceIte, show (k : ℤ) + ((k - 1 : ℕ) : ℤ) < 2 * (k : ℤ) by omega] using hle
  have hunion := Set.ncard_union_le (pairPowerSet T (-(k : ℤ)) u ∩ powerSet T k)
    (pairPowerSet T (-(k : ℤ)) u ∩
      ⋃ j ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ), pairPowerSet T j k)
  omega

private theorem sum_pair_psi_two_elems_general (hk : 2 ≤ k) (u₁ u₂ : ℤ)
    (hu₁ : u₁ ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ))
    (hu₂ : u₂ ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ)) (hne : u₁ ≠ u₂)
    {i₀ j₀ : ℤ} (hi₀ : i₀ ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) (k : ℤ))
    (hj₀ : j₀ ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) (k : ℤ)) (hij₀ : i₀ ≤ j₀)
    (hne1 : (i₀, j₀) ≠ (u₁, u₁)) (hne2 : (i₀, j₀) ≠ (u₂, u₂))
    (hne12 : (i₀, j₀) ≠ (min u₂ u₁, max u₂ u₁)) :
    (psi T (2 * (k : ℤ)) (-u₁) u₁ +
      ∑ j ∈ (puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ)).erase u₁,
        (if -j = u₁ then 2 else 1) * psi T (2 * (k : ℤ)) (-j) u₁) +
    (psi T (2 * (k : ℤ)) (-u₂) u₂ +
      ∑ j ∈ (puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ)).erase u₂,
        (if -j = u₂ then 2 else 1) * psi T (2 * (k : ℤ)) (-j) u₂) +
      (if (i₀, j₀) = ((k : ℤ), (k : ℤ)) then 2 else 1) * psi T (2 * (k : ℤ)) i₀ j₀ ≤
    2 * ∑ a ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) (k : ℤ),
      ∑ b ∈ (puncturedIcc (-((k - 1 : ℕ) : ℤ)) (k : ℤ)).filter (a ≤ ·),
        psi T (2 * (k : ℤ)) a b := by
  let I := puncturedIcc (-((k - 1 : ℕ) : ℤ)) (k : ℤ)
  let I_lo := puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ)
  let f : ℤ × ℤ → ℕ := fun p ↦ psi T (2 * (k : ℤ)) p.1 p.2
  have h_rew : ∀ u ∈ I_lo, psi T (2 * (k : ℤ)) (-u) u +
        ∑ j ∈ I_lo.erase u, (if -j = u then 2 else 1) * psi T (2 * (k : ℤ)) (-j) u =
      ∑ i ∈ I_lo, (if i = u then 2 else 1) * f (min i u, max i u) := by
    intro u hu; have hu' := mem_puncturedIcc.mp hu; have hsplit := Finset.add_sum_erase I_lo
      (fun j ↦ (if -j = u then 2 else 1) * psi T (2 * (k : ℤ)) (-j) u) hu
    rw [ite_eq_right_iff.mpr (by omega), one_mul] at hsplit; rw [hsplit]
    refine Finset.sum_bij (fun j _ ↦ -j) (fun j hj ↦ neg_mem_lowerIcc hj)
      (fun _ _ _ _ heq ↦ neg_inj.mp heq)
      (fun i hi ↦ ⟨-i, neg_mem_lowerIcc hi, neg_neg i⟩) (fun j _ ↦ ?_)
    dsimp only [f]; rcases le_total (-j) u with hle | hge
    exacts [by rw [min_eq_left hle, max_eq_right hle],
      by rw [min_eq_right hge, max_eq_left hge, psi_comm]]
  rw [h_rew u₁ hu₁, h_rew u₂ hu₂, ← Finset.sum_add_distrib]
  let P := I.sigma (fun a ↦ I.filter (a ≤ ·))
  rw [show ∑ a ∈ I, ∑ b ∈ I.filter (a ≤ ·), psi T (2 * (k : ℤ)) a b =
      ∑ p ∈ P, f (p.1, p.2) by rw [Finset.sum_sigma]]
  let φ : ℤ → ℤ → Σ _ : ℤ, ℤ := fun u i ↦ ⟨min i u, max i u⟩
  have hφ_mem : ∀ u ∈ I_lo, ∀ i ∈ I_lo, φ u i ∈ P := fun u hu i hi ↦ by
    have hu' := mem_puncturedIcc.mp hu; have hi' := mem_puncturedIcc.mp hi
    simp only [P, φ, Finset.mem_sigma, Finset.mem_filter]
    refine ⟨?_, ?_, min_le_max⟩ <;> (rw [mem_puncturedIcc]; omega)
  have hφ_inj : ∀ u : ℤ, Set.InjOn (φ u) (I_lo : Set ℤ) := fun u _ _ _ _ heq ↦ by
    have h1 := congr_arg Sigma.fst heq; have h2 := congr_arg Sigma.snd heq
    dsimp only [φ] at h1 h2; simp only [min_def, max_def] at h1 h2; split_ifs at h1 h2 <;> omega
  let c : (Σ _ : ℤ, ℤ) → ℕ := fun p ↦
    (if p ∈ I_lo.image (φ u₁) then if p = ⟨u₁, u₁⟩ then 2 else 1 else 0) +
    (if p ∈ I_lo.image (φ u₂) then if p = ⟨u₂, u₂⟩ then 2 else 1 else 0)
  have hc_both : ∀ p : Σ _ : ℤ, ℤ,
      p ∈ I_lo.image (φ u₁) → p ∈ I_lo.image (φ u₂) → p = φ u₁ u₂ := fun p h1 h2 ↦ by
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨i₂, _, heq2⟩ := Finset.mem_image.mp h2
    have hf1 := congr_arg Sigma.fst heq2; have hf2 := congr_arg Sigma.snd heq2
    dsimp only [φ] at hf1 hf2; simp only [min_def, max_def] at hf1 hf2
    have hi1 : i₁ = u₂ := by split_ifs at hf1 hf2 <;> omega
    rw [hi1]
  have hc_le2 : ∀ p ∈ P, c p ≤ 2 := fun p _ ↦ by
    dsimp only [c]; by_cases h1 : p ∈ I_lo.image (φ u₁) <;> by_cases h2 : p ∈ I_lo.image (φ u₂)
    · have hp_eq := hc_both p h1 h2; rw [hp_eq] at h1 h2 ⊢
      have hne_diag : ∀ w : ℤ, φ u₁ u₂ ≠ ⟨w, w⟩ := fun w h' ↦ by
        have hfst := congr_arg Sigma.fst h'; have hsnd := congr_arg Sigma.snd h'
        dsimp only [φ] at hfst hsnd; simp only [min_def, max_def] at hfst hsnd
        split_ifs at hfst hsnd <;> omega
      simp only [h1, h2, hne_diag u₁, hne_diag u₂, ↓reduceIte]; decide
    · simp only [h1, h2, ↓reduceIte, add_zero]; split_ifs <;> omega
    · simp only [h1, h2, ↓reduceIte, zero_add]; split_ifs <;> omega
    · simp [h1, h2]
  have hs_side : ∀ u ∈ I_lo, ∑ i ∈ I_lo, (if i = u then 2 else 1) * f (min i u, max i u) =
      ∑ p ∈ P, (if p ∈ I_lo.image (φ u) then if p = ⟨u, u⟩ then 2 else 1 else 0) *
        f (p.1, p.2) := by
    intro u hu; rw [← Finset.sum_subset (Finset.image_subset_iff.mpr (hφ_mem u hu))
      (fun p _ hp ↦ by simp [hp]), Finset.sum_image (hφ_inj u)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hmem : φ u i ∈ I_lo.image (φ u) := Finset.mem_image_of_mem (φ u) hi
    simp only [hmem, ↓reduceIte]; have hiff : φ u i = ⟨u, u⟩ ↔ i = u := by
      refine ⟨fun h' ↦ ?_, fun h' ↦ by subst h'; simp [φ]⟩
      have hf1 := congr_arg Sigma.fst h'; have hf2 := congr_arg Sigma.snd h'
      dsimp only [φ] at hf1 hf2; simp only [min_def, max_def] at hf1 hf2
      split_ifs at hf1 hf2 <;> omega
    by_cases hiu : i = u
    · simp only [hiu, ↓reduceIte, φ, min_self, max_self]
    · simp only [hiu, mt hiff.mp hiu, ↓reduceIte]; rfl
  have hsum_eq : ∑ i ∈ I_lo, ((if i = u₁ then 2 else 1) * f (min i u₁, max i u₁) +
        (if i = u₂ then 2 else 1) * f (min i u₂, max i u₂)) =
      ∑ p ∈ P, c p * f (p.1, p.2) := by
    rw [Finset.sum_add_distrib, hs_side u₁ hu₁, hs_side u₂ hu₂, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ (Nat.add_mul _ _ _).symm
  let p₀ : Σ _ : ℤ, ℤ := ⟨i₀, j₀⟩
  have hp₀ : p₀ ∈ P := by
    simp only [P, p₀, Finset.mem_sigma, Finset.mem_filter]; exact ⟨hi₀, hj₀, hij₀⟩
  rw [hsum_eq, Finset.mul_sum, ← Finset.add_sum_erase P (fun p ↦ c p * f (p.1, p.2)) hp₀,
    ← Finset.add_sum_erase P (fun p ↦ 2 * f (p.1, p.2)) hp₀]
  have hle_rest : ∑ p ∈ P.erase p₀, c p * f (p.1, p.2) ≤ ∑ p ∈ P.erase p₀, 2 * f (p.1, p.2) :=
    Finset.sum_le_sum fun p hp ↦ Nat.mul_le_mul_right _ (hc_le2 p (Finset.mem_of_mem_erase hp))
  by_cases hkk : (i₀, j₀) = ((k : ℤ), (k : ℤ))
  · have hi_eq : i₀ = (k : ℤ) := congr_arg Prod.fst hkk
    have hj_eq : j₀ = (k : ℤ) := congr_arg Prod.snd hkk
    have hc_kk : c p₀ = 0 := by
      have hnot : ∀ u : ℤ, p₀ ∉ I_lo.image (φ u) := fun u hmem ↦ by
        obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hmem
        have hi' := mem_puncturedIcc.mp hi; have hfst := congr_arg Sigma.fst heq
        dsimp only [φ, p₀] at hfst; rw [hi_eq] at hfst; simp only [min_def] at hfst
        split_ifs at hfst <;> omega
      dsimp only [c]; simp [hnot u₁, hnot u₂]
    simp only [hkk, ↓reduceIte, hc_kk, zero_mul, zero_add]
    dsimp only [f, p₀] at hle_rest ⊢; linarith only [hle_rest]
  · have hc_p₀ : c p₀ ≤ 1 := by
      have hne_sig : ∀ a b : ℤ, (i₀, j₀) ≠ (a, b) → p₀ ≠ ⟨a, b⟩ := fun a b hne' heq ↦
        hne' (Prod.ext (congr_arg Sigma.fst heq) (congr_arg Sigma.snd heq))
      dsimp only [c]; by_cases h1 : p₀ ∈ I_lo.image (φ u₁) <;> by_cases h2 : p₀ ∈ I_lo.image (φ u₂)
      · exact absurd (hc_both p₀ h1 h2) (hne_sig _ _ hne12)
      · simp only [h1, h2, hne_sig u₁ u₁ hne1, ↓reduceIte]; decide
      · simp only [h1, h2, hne_sig u₂ u₂ hne2, ↓reduceIte]; decide
      · simp [h1, h2]
    simp only [hkk, ↓reduceIte, one_mul]
    dsimp only [f, p₀] at hc_p₀ hle_rest ⊢
    rcases (by omega : c ⟨i₀, j₀⟩ = 0 ∨ c ⟨i₀, j₀⟩ = 1) with hc0 | hc1
    · rw [hc0]; linarith only [hle_rest]
    · rw [hc1]; linarith only [hle_rest]

private theorem sum_psiPow_sub_le {u : ℤ}
    (hu : u ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) (k : ℤ)) {S : Finset ℤ}
    (hS : ∀ j ∈ S, j ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ) ∧
      u - j ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) (k : ℤ)) :
    psiPow T (2 * (k : ℤ)) u + ∑ j ∈ S, psiPow T (2 * (k : ℤ)) (u - j) ≤
      ∑ a ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) (k : ℤ), psiPow T (2 * (k : ℤ)) a := by
  let I := puncturedIcc (-((k - 1 : ℕ) : ℤ)) (k : ℤ)
  have hsub : S.image (fun j ↦ u - j) ⊆ I.erase u := fun a ha ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hj1, hj2⟩ := hS j hj; have hj1' := mem_puncturedIcc.mp hj1
    rw [Finset.mem_erase]; exact ⟨by omega, hj2⟩
  calc psiPow T (2 * (k : ℤ)) u + ∑ j ∈ S, psiPow T (2 * (k : ℤ)) (u - j)
      = psiPow T (2 * (k : ℤ)) u + ∑ a ∈ S.image (fun j ↦ u - j), psiPow T (2 * (k : ℤ)) a := by
        rw [Finset.sum_image (fun _ _ _ _ h' ↦ by omega)]
    _ ≤ psiPow T (2 * (k : ℤ)) u + ∑ a ∈ I.erase u, psiPow T (2 * (k : ℤ)) a :=
        Nat.add_le_add_left (Finset.sum_le_sum_of_subset hsub) _
    _ = ∑ a ∈ I, psiPow T (2 * (k : ℤ)) a := Finset.add_sum_erase I _ hu

private theorem sum_psiPow_two_elems_le (hk : 2 ≤ k) {u₂ j₀ : ℤ}
    (hu₂ : u₂ ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) (k : ℤ))
    (hj₀ : j₀ ∈ (puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ)).erase u₂)
    (hrest_mem : ∀ j ∈ (puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ)).erase u₂,
      j ≠ j₀ → u₂ - j ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) (k : ℤ)) :
    (psiPow T (2 * (k : ℤ)) 1 +
      ∑ j ∈ (puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ)).erase 1,
        psiPow T (2 * (k : ℤ)) (1 - j)) +
    (psiPow T (2 * (k : ℤ)) u₂ +
      ∑ j ∈ (puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ)).erase u₂,
        psiPow T (2 * (k : ℤ)) (u₂ - j)) ≤
    2 * (∑ a ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) (k : ℤ), psiPow T (2 * (k : ℤ)) a) +
      psiPow T (2 * (k : ℤ)) (u₂ - j₀) := by
  let I := puncturedIcc (-((k - 1 : ℕ) : ℤ)) (k : ℤ)
  let I_lo := puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ)
  have hs1 := sum_psiPow_sub_le (T := T) (by rw [mem_puncturedIcc]; omega : (1 : ℤ) ∈ I)
    (S := I_lo.erase 1) fun j hj ↦ by
      obtain ⟨_, hj2⟩ := Finset.mem_erase.mp hj; have hj2' := mem_puncturedIcc.mp hj2
      exact ⟨hj2, by rw [mem_puncturedIcc]; omega⟩
  rw [← Finset.add_sum_erase (I_lo.erase u₂) (fun j ↦ psiPow T (2 * (k : ℤ)) (u₂ - j)) hj₀]
  have hsub := sum_psiPow_sub_le (T := T) hu₂ (S := (I_lo.erase u₂).erase j₀) fun j hj ↦ by
    obtain ⟨hj_ne, hj_rest⟩ := Finset.mem_erase.mp hj
    exact ⟨(Finset.mem_erase.mp hj_rest).2, hrest_mem j hj_rest hj_ne⟩
  linarith only [hs1, hsub]

private theorem sum_diag_psi_two_elems (h : IsBallTilingSet k (k - 1) T) (hk : 2 ≤ k)
    {u₂ j₀ : ℤ} (hj₀ : j₀ ∈ (puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ)).erase u₂)
    (hrest_mem : ∀ j ∈ (puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ)).erase u₂,
      j ≠ j₀ → u₂ - j ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) (k : ℤ)) :
    (∑ j ∈ (puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ)).erase 1,
        2 * psi T (1 - j) k k) +
      (∑ j ∈ (puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ)).erase u₂,
        2 * psi T (u₂ - j) k k) = 2 * psi T (u₂ - j₀) k k := by
  let I_lo := puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ)
  have hkI := mem_upperIcc_self (by omega : 2 ≤ k)
  have hs1 : ∑ j ∈ I_lo.erase 1, 2 * psi T (1 - j) k k = 0 := Finset.sum_eq_zero fun j hj ↦ by
    obtain ⟨hju, hjI⟩ := Finset.mem_erase.mp hj; have hj' := mem_puncturedIcc.mp hjI
    rw [h.psi_eq_zero_of_mem_puncturedIcc (mem_puncturedIcc.mpr (by omega)) hkI hkI, mul_zero]
  rw [← Finset.add_sum_erase (I_lo.erase u₂) _ hj₀]
  have hrest : ∑ j ∈ (I_lo.erase u₂).erase j₀, 2 * psi T (u₂ - j) k k = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      obtain ⟨hj_ne, hj_rest⟩ := Finset.mem_erase.mp hj
      rw [h.psi_eq_zero_of_mem_puncturedIcc (hrest_mem j hj_rest hj_ne) hkI hkI, mul_zero]
  rw [hs1, hrest, zero_add, add_zero]

/-- Combined upper bound on `|S(-k, 1) ∩ U| + |S(-k, u₂) ∩ U| + 2 * ψ(2k, k, k)` for
`u₂ ∈ [-k + 1, k - 1]^* \ {1}` when at most one index `j₀` has `u₂ - j₀ ∉ [-k + 1, k]^*`. -/
theorem ncard_inter_pair_sum_le (h : IsBallTilingSet k (k - 1) T) (hk : 2 ≤ k)
    (hm : 2 ≤ T.ncard) {u₂ j₀ : ℤ}
    (hu₂ : u₂ ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ)) (hu₂_ne1 : 1 ≠ u₂)
    (hj₀ : j₀ ∈ (puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ)).erase u₂)
    (hrest_mem : ∀ j ∈ (puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ)).erase u₂,
      j ≠ j₀ → u₂ - j ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) (k : ℤ)) :
    (pairPowerSet T (-(k : ℤ)) 1 ∩ diffOneUpperBlock T k).ncard +
      (pairPowerSet T (-(k : ℤ)) u₂ ∩ diffOneUpperBlock T k).ncard + 2 * psi T (2 * (k : ℤ)) k k ≤
    2 * T.ncard + 2 * (T.ncard - 2) * psiOne T (2 * (k : ℤ)) +
      2 * psi T (u₂ - j₀) k k + psiPow T (2 * (k : ℤ)) (u₂ - j₀) := by
  have hkI := mem_upperIcc_self hk; have h1_lo := one_mem_lowerIcc hk
  have hu₂' := mem_puncturedIcc.mp hu₂
  have hb1 := h.ncard_pairPowerSet_neg_k_inter_upperBlock_le hk h1_lo
  have hb2 := h.ncard_pairPowerSet_neg_k_inter_upperBlock_le hk hu₂
  have hpairs := sum_pair_psi_two_elems_general (T := T) hk 1 u₂ h1_lo hu₂ hu₂_ne1
    hkI hkI le_rfl (fun heq ↦ by have := congr_arg Prod.fst heq; omega)
    (fun heq ↦ by have := congr_arg Prod.fst heq; omega)
    (fun heq ↦ by have hfst := congr_arg Prod.fst heq; simp only [min_def] at hfst
                  split_ifs at hfst <;> omega)
  simp only [↓reduceIte] at hpairs
  have hpows := sum_psiPow_two_elems_le (T := T) hk (lowerIcc_subset_upperIcc hu₂) hj₀ hrest_mem
  have hdiags := sum_diag_psi_two_elems h hk hj₀ hrest_mem; have hsum := h.psi_sum_eq (2 * (k : ℤ))
  obtain ⟨m, hm_eq⟩ := Nat.exists_eq_add_of_le hm; set p := psiOne T (2 * (k : ℤ))
  have hmul_id : (T.ncard - 1) * p + (T.ncard - 1) * p = 2 * p + 2 * (T.ncard - 2) * p := by
    rw [hm_eq, show 2 + m - 2 = m by omega, show 2 + m - 1 = 1 + m by omega]; ring
  simp only [Finset.sum_add_distrib] at hb1 hb2
  linarith only [hb1, hb2, hpairs, hpows, hdiags, hsum, hmul_id]

/-- Strengthened upper bound on `|S(-k, 1) ∩ U| + |S(-k, u₂) ∩ U| + ψ(2k, i₀, j₀')` retaining an
off-corner counter `ψ(2k, i₀, j₀')` outside `{(1, 1), (u₂, u₂), (min u₂ 1, max u₂ 1)}`. -/
theorem ncard_inter_pair_sum_add_psi_le (h : IsBallTilingSet k (k - 1) T) (hk : 2 ≤ k)
    (hm : 2 ≤ T.ncard) {u₂ j₀ : ℤ}
    (hu₂ : u₂ ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ)) (hu₂_ne1 : 1 ≠ u₂)
    (hj₀ : j₀ ∈ (puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ)).erase u₂)
    (hrest_mem : ∀ j ∈ (puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ)).erase u₂,
      j ≠ j₀ → u₂ - j ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) (k : ℤ))
    {i₀ j₀' : ℤ} (hi₀ : i₀ ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) (k : ℤ))
    (hj₀' : j₀' ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) (k : ℤ)) (hij₀ : i₀ ≤ j₀')
    (hne1 : (i₀, j₀') ≠ (1, 1)) (hne2 : (i₀, j₀') ≠ (u₂, u₂))
    (hne12 : (i₀, j₀') ≠ (min u₂ 1, max u₂ 1)) :
    (pairPowerSet T (-(k : ℤ)) 1 ∩ diffOneUpperBlock T k).ncard +
      (pairPowerSet T (-(k : ℤ)) u₂ ∩ diffOneUpperBlock T k).ncard +
      psi T (2 * (k : ℤ)) i₀ j₀' ≤
    2 * T.ncard + 2 * (T.ncard - 2) * psiOne T (2 * (k : ℤ)) +
      2 * psi T (u₂ - j₀) k k + psiPow T (2 * (k : ℤ)) (u₂ - j₀) := by
  have h1_lo := one_mem_lowerIcc hk
  have hb1 := h.ncard_pairPowerSet_neg_k_inter_upperBlock_le hk h1_lo
  have hb2 := h.ncard_pairPowerSet_neg_k_inter_upperBlock_le hk hu₂
  have hpairs := sum_pair_psi_two_elems_general (T := T) hk 1 u₂ h1_lo hu₂ hu₂_ne1
    hi₀ hj₀' hij₀ hne1 hne2 hne12
  have h1le : psi T (2 * (k : ℤ)) i₀ j₀' ≤
      (if (i₀, j₀') = ((k : ℤ), (k : ℤ)) then 2 else 1) * psi T (2 * (k : ℤ)) i₀ j₀' := by
    split_ifs <;> linarith
  have hpows := sum_psiPow_two_elems_le (T := T) hk (lowerIcc_subset_upperIcc hu₂) hj₀ hrest_mem
  have hdiags := sum_diag_psi_two_elems h hk hj₀ hrest_mem; have hsum := h.psi_sum_eq (2 * (k : ℤ))
  obtain ⟨m, hm_eq⟩ := Nat.exists_eq_add_of_le hm; set p := psiOne T (2 * (k : ℤ))
  have hmul_id : (T.ncard - 1) * p + (T.ncard - 1) * p = 2 * p + 2 * (T.ncard - 2) * p := by
    rw [hm_eq, show 2 + m - 2 = m by omega, show 2 + m - 1 = 1 + m by omega]; ring
  simp only [Finset.sum_add_distrib] at hb1 hb2
  linarith only [hb1, hb2, hpairs, h1le, hpows, hdiags, hsum, hmul_id]

/-- Inclusion-exclusion lower bound `3 * |T|.choose 2 ≤ |S(-k, 1) ∩ U| + |S(-k, u₂) ∩ U|`
for any `u₂ ∈ [-k + 1, k - 1]^*` with `u₂ ≠ 1`. -/
theorem ncard_inter_pair_lower_bound (h : IsBallTilingSet k (k - 1) T) (hk : 2 ≤ k)
    {u₂ : ℤ} (hu₂ : u₂ ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) ((k - 1 : ℕ) : ℤ))
    (hu₂_ne1 : 1 ≠ u₂) :
    3 * T.ncard.choose 2 ≤ (pairPowerSet T (-(k : ℤ)) 1 ∩ diffOneUpperBlock T k).ncard +
        (pairPowerSet T (-(k : ℤ)) u₂ ∩ diffOneUpperBlock T k).ncard := by
  have := h.finite_group; have h1_lo := one_mem_lowerIcc hk
  obtain ⟨v, hv1, hv2⟩ := exists_two_mul_choose_two T.ncard
  have hsq_eq : T.ncard ^ 2 - T.ncard = 2 * v := by
    rw [← hv1]; rcases Nat.eq_zero_or_pos T.ncard with hm0 | hm1
    · simp [hm0]
    · obtain ⟨m, hm_eq⟩ := Nat.exists_eq_add_of_le hm1
      rw [hm_eq, show 1 + m - 1 = m by omega,
        show (1 + m) ^ 2 = (1 + m) + (m + m * m) by ring, Nat.add_sub_cancel_left]; ring
  let S1 := pairPowerSet T (-(k : ℤ)) 1; let S2 := pairPowerSet T (-(k : ℤ)) u₂
  let U := diffOneUpperBlock T k; have hS12 : (S1 ∪ S2).ncard = 4 * v := by
    rw [Set.ncard_union_eq (disjoint_neg_k_pair_of_ne h hk h1_lo hu₂ hu₂_ne1)
        (Set.toFinite _) (Set.toFinite _),
      ncard_pairPowerSet_neg_k_of_mem_lowerIcc h hk h1_lo,
      ncard_pairPowerSet_neg_k_of_mem_lowerIcc h hk hu₂, hsq_eq]; ring
  have hinter_le : ((S1 ∪ S2) ∩ U).ncard ≤ (S1 ∩ U).ncard + (S2 ∩ U).ncard :=
    Set.union_inter_distrib_right S1 S2 U ▸ Set.ncard_union_le (S1 ∩ U) (S2 ∩ U)
  have hunion_card := Set.ncard_union_add_ncard_inter (S1 ∪ S2) U (Set.toFinite _) (Set.toFinite _)
  have hunion_le : ((S1 ∪ S2) ∪ U).ncard ≤ Nat.card G :=
    Set.ncard_univ (α := G) ▸ Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  have hch_le : v ≤ Nat.card G := by
    rw [← hv2, h.card_group]; have := Nat.one_le_pow 2 (k + (k - 1)) (by omega); nlinarith
  have hU := h.ncard_diffOneUpperBlock hk; rw [hv2] at hU ⊢
  dsimp only [S1, S2, U] at hS12 hinter_le hunion_card hunion_le; omega

/-! ### 4. Parity and involution-subgroup bounds on `ψ(2k, 0)` -/

/-- For `2 ≤ k`, `ψ(-k, k, k) + ψ(2k, 0) ≤ |T|`. -/
theorem psi_neg_k_add_psiOne_le (h : IsBallTilingSet k (k - 1) T) (hk : 2 ≤ k) :
    psi T (-(k : ℤ)) k k + psiOne T (2 * (k : ℤ)) ≤ T.ncard := by
  have hkI := mem_upperIcc_self hk
  let A := {t ∈ T | t ^ (-(k : ℤ)) ∈ pairPowerSet T k k}
  let B := {t ∈ T | t ^ (2 * (k : ℤ)) = 1}
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun t ⟨ht, htA⟩ ⟨_, htB⟩ ↦ by
    have hpow : t ^ (-(k : ℤ)) = t ^ (k : ℤ) := by
      rw [← mul_one (t ^ (-(k : ℤ))), ← htB, ← zpow_add,
        show -(k : ℤ) + 2 * (k : ℤ) = k by omega]
    exact Set.disjoint_left.mp (h.disjoint_powerSet_pairPowerSet hkI hkI hkI) ⟨t, ht, hpow.symm⟩ htA
  rw [psi_def, psiOne_def, ← Set.ncard_union_eq hdisj (h.finite_set.subset fun _ hx ↦ hx.1)
    (h.finite_set.subset fun _ hx ↦ hx.1)]
  exact Set.ncard_le_ncard (Set.union_subset (fun _ hx ↦ hx.1) (fun _ hx ↦ hx.1)) h.finite_set

/-- For `2 ≤ k`, `ψ(2k, -k) + ψ(2k, 0) ≤ |T|`. -/
theorem psiPow_neg_k_add_psiOne_le (h : IsBallTilingSet k (k - 1) T) (hk : 2 ≤ k) :
    psiPow T (2 * (k : ℤ)) (-(k : ℤ)) + psiOne T (2 * (k : ℤ)) ≤ T.ncard := by
  have hkI := mem_upperIcc_self hk
  let A := {t ∈ T | t ^ (2 * (k : ℤ)) ∈ powerSet T (-(k : ℤ))}
  let B := {t ∈ T | t ^ (2 * (k : ℤ)) = 1}
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun t ⟨_, g, hg, hpow⟩ ⟨_, htB⟩ ↦ by
    rw [htB] at hpow; dsimp only at hpow
    have hinv := congr_arg Inv.inv hpow; rw [zpow_neg, inv_inv, inv_one] at hinv
    exact h.one_notMem_powerSet hkI ⟨g, hg, hinv⟩
  rw [psiPow_def, psiOne_def, ← Set.ncard_union_eq hdisj (h.finite_set.subset fun _ hx ↦ hx.1)
    (h.finite_set.subset fun _ hx ↦ hx.1)]
  exact Set.ncard_le_ncard (Set.union_subset (fun _ hx ↦ hx.1) (fun _ hx ↦ hx.1)) h.finite_set

/-- When `|G|` is odd and `2 ≤ k`, the map `x ↦ x^{2k}` is injective on `T`. -/
theorem injOn_zpow_two_k_of_odd_card (h : IsBallTilingSet k (k - 1) T) (hk : 2 ≤ k)
    (hodd : Nat.card G % 2 = 1) : Set.InjOn (fun x : G ↦ x ^ (2 * (k : ℤ))) T := by
  have := h.finite_group; have hkI := mem_upperIcc_self hk
  intro x₁ hx₁ x₂ hx₂ heq; dsimp only at heq
  refine h.injOn_zpow hkI hx₁ hx₂
    (eq_of_zpow_eq_of_coprime (m := 2) (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hodd)) ?_)
  rw [← zpow_mul, ← zpow_mul, show (k : ℤ) * 2 = 2 * (k : ℤ) by omega, heq]

/-- When `|G|` is odd and `2 ≤ k`, `ψ(2k, 0) = 0`. -/
theorem psiOne_eq_zero_of_odd_card (h : IsBallTilingSet k (k - 1) T) (hk : 2 ≤ k)
    (hodd : Nat.card G % 2 = 1) : psiOne T (2 * (k : ℤ)) = 0 := by
  have := h.finite_group; have hkI := mem_upperIcc_self hk
  have hemp : {t ∈ T | t ^ (2 * (k : ℤ)) = 1} = ∅ := by
    ext t; simp only [Set.mem_sep_iff, Set.mem_empty_iff_false, iff_false, not_and]; intro ht h2k
    exact h.one_notMem_powerSet hkI
      ⟨t, ht, eq_of_zpow_eq_of_coprime (m := 2)
        (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hodd)) (by
          rw [one_zpow, ← zpow_mul, show (k : ℤ) * 2 = 2 * (k : ℤ) by omega, h2k])⟩
  rw [psiOne_def, hemp, Set.ncard_empty]

/-- When `4 ∤ |G|` and `2 ≤ k`, `ψ(2k, 0) ≤ 1`. -/
theorem psiOne_le_one_of_not_four_dvd (h : IsBallTilingSet k (k - 1) T) (hk : 2 ≤ k)
    (hndvd : ¬ 4 ∣ Nat.card G) : psiOne T (2 * (k : ℤ)) ≤ 1 := by
  have := h.finite_group; have hkI := mem_upperIcc_self hk; by_contra hgt
  have hS_fin : {t ∈ T | t ^ (2 * (k : ℤ)) = 1}.Finite := h.finite_set.subset fun _ hx ↦ hx.1
  have h2 : 2 ≤ {t ∈ T | t ^ (2 * (k : ℤ)) = 1}.ncard := by rw [psiOne_def] at hgt; omega
  obtain ⟨t₁, ht₁, t₂, ht₂, ht12⟩ :=
    (Set.one_lt_ncard hS_fin).mp (by omega : 1 < {t ∈ T | t ^ (2 * (k : ℤ)) = 1}.ncard)
  let a := t₁ ^ (k : ℤ); let b := t₂ ^ (k : ℤ)
  have ha1 : a ≠ 1 := fun h1 ↦ h.one_notMem_powerSet hkI ⟨t₁, ht₁.1, h1⟩
  have hb1 : b ≠ 1 := fun h1 ↦ h.one_notMem_powerSet hkI ⟨t₂, ht₂.1, h1⟩
  have hab : a ≠ b := fun heq ↦ ht12 (h.injOn_zpow hkI ht₁.1 ht₂.1 heq)
  have ha2 : a * a = 1 := by
    dsimp [a]; rw [← zpow_add, show (k : ℤ) + (k : ℤ) = 2 * (k : ℤ) by omega]; exact ht₁.2
  have hb2 : b * b = 1 := by
    dsimp [b]; rw [← zpow_add, show (k : ℤ) + (k : ℤ) = 2 * (k : ℤ) by omega]; exact ht₂.2
  have hab1 : a * b ≠ 1 := fun h1 ↦ hab (by
    calc a = a * (b * b) := by rw [hb2, mul_one]
      _ = (a * b) * b := (mul_assoc _ _ _).symm
      _ = b := by rw [h1, one_mul])
  have hab_a : a * b ≠ a := fun h1 ↦ hb1 (mul_left_cancel (h1.trans (mul_one a).symm))
  have hab_b : a * b ≠ b := fun h1 ↦ ha1 (mul_right_cancel (h1.trans (one_mul b).symm))
  let H : Subgroup G :=
    { carrier := {1, a, b, a * b}
      mul_mem' := by
        intro x y hx hy; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ⊢
        rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> first
          | simp only [one_mul, mul_one, ha2, hb2, or_true, true_or]
          | (rw [mul_comm b a]; simp) | (rw [← mul_assoc, ha2, one_mul]; simp)
          | (rw [mul_right_comm, ha2, one_mul]; simp) | (rw [mul_left_comm, hb2, mul_one]; simp)
          | (rw [mul_assoc, hb2, mul_one]; simp) | (rw [mul_mul_mul_comm, ha2, hb2, mul_one]; simp)
      one_mem' := by simp
      inv_mem' := by
        intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl
        exacts [Or.inl inv_one, Or.inr (Or.inl (inv_eq_of_mul_eq_one_right ha2)),
          Or.inr (Or.inr (Or.inl (inv_eq_of_mul_eq_one_right hb2))),
          Or.inr (Or.inr (Or.inr (inv_eq_of_mul_eq_one_right
            (by rw [mul_mul_mul_comm, ha2, hb2, mul_one]))))] }
  have hH_card : Nat.card H = 4 := by
    change Nat.card (H : Set G) = 4; rw [Nat.card_coe_set_eq]
    change ({1, a, b, a * b} : Set G).ncard = 4
    rw [Set.ncard_insert_of_notMem (by simp [ha1.symm, hb1.symm, hab1.symm]),
      Set.ncard_insert_of_notMem (by simp [hab, hab_a.symm]),
      Set.ncard_insert_of_notMem (by simp [hab_b.symm]), Set.ncard_singleton]
  exact hndvd (hH_card ▸ Subgroup.card_subgroup_dvd_card H)

private theorem card_involutionSubgroup_ge (h : IsBallTilingSet k (k - 1) T) (hk : 2 ≤ k) :
    1 + psiOne T (2 * (k : ℤ)) + (psiOne T (2 * (k : ℤ))).choose 2 ≤
      Nat.card (involutionSubgroup G) := by
  classical
  have := h.finite_group; have hkI := mem_upperIcc_self hk
  have hS_fin : {t ∈ T | t ^ (2 * (k : ℤ)) = 1}.Finite := h.finite_set.subset fun _ hx ↦ hx.1
  let S := hS_fin.toFinset
  have hS_card : S.card = psiOne T (2 * (k : ℤ)) := by
    rw [← Set.ncard_coe_finset, psiOne_def]; simp [S]
  have hS_mem : ∀ t ∈ S, t ∈ T ∧ t ^ (2 * (k : ℤ)) = 1 :=
    fun t ht ↦ (Set.Finite.mem_toFinset _).mp ht
  let A1 : Finset G := S.image (fun t ↦ t ^ (k : ℤ))
  have hA1_card : A1.card = psiOne T (2 * (k : ℤ)) := by
    rw [Finset.card_image_of_injOn (fun x hx y hy heq ↦
      h.injOn_zpow hkI (hS_mem x hx).1 (hS_mem y hy).1 heq), hS_card]
  let A2 : Set G := (fun p : G × G ↦ p.1 ^ (k : ℤ) * p.2 ^ (k : ℤ)) '' (S.offDiag : Set (G × G))
  have hA2_card : 2 * A2.ncard = psiOne T (2 * (k : ℤ)) * (psiOne T (2 * (k : ℤ)) - 1) := by
    have hfib : ∀ y ∈ (Set.toFinite A2).toFinset,
        (S.offDiag.filter (fun p : G × G ↦ p.1 ^ (k : ℤ) * p.2 ^ (k : ℤ) = y)).card = 2 := by
      intro y hy; obtain ⟨⟨a, b⟩, hab_mem, rfl⟩ := (Set.Finite.mem_toFinset _).mp hy
      simp only [Finset.mem_coe, Finset.mem_offDiag] at hab_mem
      have hset : S.offDiag.filter
          (fun p : G × G ↦ p.1 ^ (k : ℤ) * p.2 ^ (k : ℤ) = a ^ (k : ℤ) * b ^ (k : ℤ)) =
          {(a, b), (b, a)} := by
        ext ⟨x, z⟩; simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        refine ⟨fun ⟨⟨hx, hz, hxz⟩, heq⟩ ↦ ?_, ?_⟩
        · have hpeq := h.pairPowerSet_inj_unordered hkI (hS_mem x hx).1 (hS_mem z hz).1
            (hS_mem a hab_mem.1).1 (hS_mem b hab_mem.2.1).1 hxz hab_mem.2.2 heq
          have hxm : x ∈ ({a, b} : Set G) := hpeq ▸ Set.mem_insert x {z}
          have hzm : z ∈ ({a, b} : Set G) :=
            hpeq ▸ Set.mem_insert_of_mem x (Set.mem_singleton z)
          rcases hxm with rfl | rfl <;> rcases hzm with rfl | rfl <;>
            first | exact absurd rfl hxz | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          exacts [⟨hab_mem, rfl⟩, ⟨⟨hab_mem.2.1, hab_mem.1, hab_mem.2.2.symm⟩, mul_comm _ _⟩]
      rw [hset, Finset.card_pair (fun hEq ↦ hab_mem.2.2 (congr_arg Prod.fst hEq))]
    have hsum := Finset.card_eq_sum_card_fiberwise
      (f := fun p : G × G ↦ p.1 ^ (k : ℤ) * p.2 ^ (k : ℤ))
      (s := S.offDiag) (t := (Set.toFinite A2).toFinset)
      (fun p hp ↦ (Set.Finite.mem_toFinset _).mpr ⟨p, hp, rfl⟩)
    rw [Finset.offDiag_card, hS_card, Finset.sum_congr rfl hfib, Finset.sum_const,
      smul_eq_mul, mul_comm, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset,
      mul_comm A2.ncard 2] at hsum
    rw [Nat.mul_sub_one]; exact hsum.symm
  obtain ⟨v, hv1, hv2⟩ := exists_two_mul_choose_two (psiOne T (2 * (k : ℤ)))
  have hA2_ch : A2.ncard = (psiOne T (2 * (k : ℤ))).choose 2 := by omega
  have hA1_sub : (A1 : Set G) ⊆ powerSet T k := by
    rintro _ hx1; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx1)
    exact ⟨t, (hS_mem t ht).1, rfl⟩
  have hA2_sub : A2 ⊆ pairPowerSet T k k := by
    rintro _ ⟨⟨a, b⟩, hab, rfl⟩; simp only [Finset.mem_coe, Finset.mem_offDiag] at hab
    exact ⟨a, (hS_mem a hab.1).1, b, (hS_mem b hab.2.1).1, hab.2.2, rfl⟩
  have hsubH : ({1} : Set G) ∪ (A1 : Set G) ∪ A2 ⊆ (involutionSubgroup G : Set G) := by
    rintro x ((rfl | hx1) | hx2)
    · exact (involutionSubgroup G).one_mem
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx1)
      change _ * _ = 1; rw [← zpow_add, show (k : ℤ) + (k : ℤ) = 2 * (k : ℤ) by omega]
      exact (hS_mem t ht).2
    · obtain ⟨⟨a, b⟩, hab, rfl⟩ := hx2; simp only [Finset.mem_coe, Finset.mem_offDiag] at hab
      change _ * _ = 1; rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add,
        show (k : ℤ) + (k : ℤ) = 2 * (k : ℤ) by omega,
        (hS_mem a hab.1).2, (hS_mem b hab.2.1).2, mul_one]
  have hd1 : Disjoint ({1} : Set G) (A1 : Set G) :=
    Set.disjoint_singleton_left.mpr fun h1 ↦ h.one_notMem_powerSet hkI (hA1_sub h1)
  have hd2 : Disjoint (({1} : Set G) ∪ (A1 : Set G)) A2 :=
    Set.disjoint_left.mpr fun x hx12 hx2 ↦ by
      rcases hx12 with rfl | hx1
      · exact h.one_notMem_pairPowerSet hkI hkI (hA2_sub hx2)
      · exact Set.disjoint_left.mp
          (h.disjoint_powerSet_pairPowerSet hkI hkI hkI) (hA1_sub hx1) (hA2_sub hx2)
  change 1 + psiOne T (2 * (k : ℤ)) + (psiOne T (2 * (k : ℤ))).choose 2 ≤
    Nat.card (involutionSubgroup G : Set G)
  rw [Nat.card_coe_set_eq, ← Set.ncard_singleton (1 : G), ← hA2_ch, ← hA1_card,
    ← Set.ncard_coe_finset, ← Set.ncard_union_eq hd1 (Set.toFinite _) (Set.toFinite _),
    ← Set.ncard_union_eq hd2 (Set.toFinite _) (Set.toFinite _)]
  exact Set.ncard_le_ncard hsubH (Set.toFinite _)

private theorem card_involutionSubgroup_mul_sq_le (h : IsBallTilingSet k (k - 1) T)
    (hk : 2 ≤ k) :
    Nat.card (involutionSubgroup G) *
      (1 + T.ncard * (k - 1) + T.ncard.choose 2 * (k - 1) ^ 2) ≤ Nat.card G := by
  classical
  have := h.finite_group; let fG : Fintype G := Fintype.ofFinite G
  let H := involutionSubgroup G
  let K : Set G := Set.range (fun x : G ↦ x * x)
  have hcard_mul : Nat.card G = Nat.card H * K.ncard := by
    let FK := (Set.toFinite K).toFinset
    have hFK_card : FK.card = K.ncard := by rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    have hfib : ∀ y ∈ FK, (Finset.univ.filter (fun x : G ↦ x * x = y)).card = Nat.card H := by
      intro y hy; obtain ⟨z, rfl⟩ := Set.mem_range.mp ((Set.Finite.mem_toFinset _).mp hy)
      have hbij : Set.BijOn (fun x : G ↦ x * z⁻¹)
          ((Finset.univ.filter (fun x : G ↦ x * x = z * z) : Finset G) : Set G) (H : Set G) := by
        refine ⟨fun x hx ↦ ?_, fun _ _ _ _ heq ↦ mul_right_cancel heq, fun u hu ↦ ?_⟩
        · have hxx : x * x = z * z := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
          change _ * _ = 1; rw [mul_mul_mul_comm, hxx, mul_mul_mul_comm, mul_inv_cancel, mul_one]
        · have huu : u * u = 1 := hu
          refine ⟨u * z, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩),
            mul_inv_cancel_right u z⟩; rw [mul_mul_mul_comm, huu, one_mul]
      change (Finset.univ.filter (fun x : G ↦ x * x = z * z)).card = Nat.card (H : Set G)
      rw [Nat.card_coe_set_eq, ← hbij.ncard_eq, Set.ncard_coe_finset]
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
      (f := fun x : G ↦ x * x) (t := FK) (fun x _ ↦ (Set.Finite.mem_toFinset _).mpr ⟨x, rfl⟩),
      Finset.sum_congr rfl hfib, Finset.sum_const, hFK_card, smul_eq_mul, mul_comm]
  let J := puncturedIcc (-(((k - 1) / 2 : ℕ) : ℤ)) (((k / 2 : ℕ) : ℤ))
  let I_even := J.image (fun m : ℤ ↦ 2 * m)
  have hIeven_card : I_even.card = k - 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h' ↦ by omega),
      card_puncturedIcc_neg_natCast_natCast]; omega
  have hIeven_mem : ∀ j ∈ I_even,
      j ∈ puncturedIcc (-((k - 1 : ℕ) : ℤ)) (k : ℤ) ∧ ∃ m : ℤ, j = 2 * m := fun j hj ↦ by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hj
    have hm' := mem_puncturedIcc.mp hm; exact ⟨by rw [mem_puncturedIcc]; omega, m, rfl⟩
  let U1 := ⋃ j ∈ I_even, powerSet T j; let U2 := ⋃ j ∈ I_even, pairPowerSet T j j
  let Joff := I_even.offDiag.filter fun q : ℤ × ℤ ↦ q.1 < q.2
  let U3 := ⋃ q ∈ Joff, pairPowerSet T q.1 q.2
  have hJoff_card : 2 * Joff.card = (k - 1) * (k - 2) := by
    have hunion : I_even.offDiag = Joff ∪ Joff.image Prod.swap := by
      ext q; simp only [Joff, Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag,
        Finset.mem_image, Prod.exists, Prod.swap_prod_mk]
      refine ⟨fun ⟨h1, h2, hne⟩ ↦ ?_, ?_⟩
      · rcases lt_trichotomy q.1 q.2 with hlt | heq | hgt
        exacts [Or.inl ⟨⟨h1, h2, hne⟩, hlt⟩, absurd heq hne,
          Or.inr ⟨q.2, q.1, ⟨⟨h2, h1, hne.symm⟩, hgt⟩, rfl⟩]
      · rintro (⟨h1, _⟩ | ⟨a, b, ⟨⟨h1, h2, hne⟩, _⟩, rfl⟩); exacts [h1, ⟨h2, h1, hne.symm⟩]
    have hdisj : Disjoint Joff (Joff.image Prod.swap) :=
      Finset.disjoint_left.mpr fun q hq1 hq2 ↦ by
        obtain ⟨_, _, hq2', rfl, rfl⟩ := by simpa [Prod.swap] using Finset.mem_image.mp hq2
        have := (Finset.mem_filter.mp hq1).2; have := (Finset.mem_filter.mp hq2').2; omega
    have hcard := congr_arg Finset.card hunion
    rw [Finset.offDiag_card, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Prod.swap_injective, hIeven_card] at hcard
    zify [show 1 ≤ k by omega, show 2 ≤ k by omega,
      show k - 1 ≤ (k - 1) * (k - 1) by nlinarith] at hcard ⊢; linarith only [hcard]
  have hU1 : U1.ncard = (k - 1) * T.ncard := by
    rw [ncard_biUnion_finset_eq I_even _ fun i hi j hj hij ↦
      h.disjoint_powerSet (hIeven_mem i hi).1 (hIeven_mem j hj).1 hij,
      Finset.sum_congr rfl fun j hj ↦ h.ncard_powerSet (hIeven_mem j hj).1,
      Finset.sum_const, hIeven_card, smul_eq_mul]
  have hU2 : U2.ncard = (k - 1) * T.ncard.choose 2 := by
    rw [ncard_biUnion_finset_eq I_even _ fun i hi j hj hij ↦
      h.disjoint_pairPowerSet (hIeven_mem i hi).1 (hIeven_mem i hi).1 le_rfl
        (hIeven_mem j hj).1 (hIeven_mem j hj).1 le_rfl (fun hEq ↦ hij (congr_arg Prod.fst hEq)),
      Finset.sum_congr rfl fun j hj ↦ h.ncard_pairPowerSet_diag (hIeven_mem j hj).1,
      Finset.sum_const, hIeven_card, smul_eq_mul]
  have hU3 : U3.ncard = Joff.card * (T.ncard * (T.ncard - 1)) := by
    rw [ncard_biUnion_finset_eq Joff _ fun q₁ hq₁ q₂ hq₂ hne ↦ by
      simp only [Joff, Finset.mem_coe, Finset.mem_filter, Finset.mem_offDiag] at hq₁ hq₂
      exact h.disjoint_pairPowerSet (hIeven_mem q₁.1 hq₁.1.1).1 (hIeven_mem q₁.2 hq₁.1.2.1).1
        hq₁.2.le (hIeven_mem q₂.1 hq₂.1.1).1 (hIeven_mem q₂.2 hq₂.1.2.1).1 hq₂.2.le hne,
      Finset.sum_congr rfl fun q hq ↦ by
        simp only [Joff, Finset.mem_filter, Finset.mem_offDiag] at hq
        exact h.ncard_pairPowerSet_of_ne (hIeven_mem q.1 hq.1.1).1 (hIeven_mem q.2 hq.1.2.1).1
          hq.2.ne, Finset.sum_const, smul_eq_mul]
  have hd1 : Disjoint ({1} : Set G) U1 := Set.disjoint_singleton_left.mpr fun h1 ↦ by
    simp only [U1, Set.mem_iUnion] at h1; obtain ⟨j, hj, h1'⟩ := h1
    exact h.one_notMem_powerSet (hIeven_mem j hj).1 h1'
  have hd2 : Disjoint (({1} : Set G) ∪ U1) U2 := Set.disjoint_left.mpr fun x hx12 hx2 ↦ by
    simp only [U2, Set.mem_iUnion] at hx2; obtain ⟨j, hj, hxj⟩ := hx2
    rcases hx12 with rfl | hx1
    · exact h.one_notMem_pairPowerSet (hIeven_mem j hj).1 (hIeven_mem j hj).1 hxj
    · simp only [U1, Set.mem_iUnion] at hx1; obtain ⟨l, hl, hxl⟩ := hx1
      exact Set.disjoint_left.mp (h.disjoint_powerSet_pairPowerSet (hIeven_mem l hl).1
        (hIeven_mem j hj).1 (hIeven_mem j hj).1) hxl hxj
  have hd3 : Disjoint (({1} : Set G) ∪ U1 ∪ U2) U3 := Set.disjoint_left.mpr fun x hx123 hx3 ↦ by
    simp only [U3, Joff, Set.mem_iUnion, Finset.mem_filter, Finset.mem_offDiag] at hx3
    obtain ⟨q, ⟨⟨hq1, hq2, _⟩, hlt⟩, hxq⟩ := hx3
    rcases hx123 with (rfl | hx1) | hx2
    · exact h.one_notMem_pairPowerSet (hIeven_mem q.1 hq1).1 (hIeven_mem q.2 hq2).1 hxq
    · simp only [U1, Set.mem_iUnion] at hx1; obtain ⟨l, hl, hxl⟩ := hx1
      exact Set.disjoint_left.mp (h.disjoint_powerSet_pairPowerSet (hIeven_mem l hl).1
        (hIeven_mem q.1 hq1).1 (hIeven_mem q.2 hq2).1) hxl hxq
    · simp only [U2, Set.mem_iUnion] at hx2; obtain ⟨j, hj, hxj⟩ := hx2
      exact Set.disjoint_left.mp (h.disjoint_pairPowerSet (hIeven_mem j hj).1 (hIeven_mem j hj).1
        le_rfl (hIeven_mem q.1 hq1).1 (hIeven_mem q.2 hq2).1 hlt.le
        (fun hEq ↦ hlt.ne ((Prod.mk.inj hEq).1.symm.trans (Prod.mk.inj hEq).2))) hxj hxq
  have hsubK : ({1} : Set G) ∪ U1 ∪ U2 ∪ U3 ⊆ K := by
    rintro x (((rfl | hx1) | hx2) | hx3)
    · exact ⟨1, mul_one 1⟩
    · simp only [U1, Set.mem_iUnion] at hx1; obtain ⟨j, hj, g, _, rfl⟩ := hx1
      obtain ⟨m, rfl⟩ := (hIeven_mem j hj).2
      exact ⟨g ^ m, by dsimp only; rw [show 2 * m = m + m by omega, zpow_add]⟩
    · simp only [U2, Set.mem_iUnion] at hx2; obtain ⟨j, hj, g, _, h', _, _, rfl⟩ := hx2
      obtain ⟨m, rfl⟩ := (hIeven_mem j hj).2; exact ⟨g ^ m * h' ^ m, by
        dsimp only; rw [show 2 * m = m + m by omega, zpow_add, zpow_add, mul_mul_mul_comm]⟩
    · simp only [U3, Joff, Set.mem_iUnion, Finset.mem_filter, Finset.mem_offDiag] at hx3
      obtain ⟨q, ⟨⟨hq1, hq2, _⟩, _⟩, g, _, h', _, _, rfl⟩ := hx3
      obtain ⟨m₁, hm₁⟩ := (hIeven_mem q.1 hq1).2; obtain ⟨m₂, hm₂⟩ := (hIeven_mem q.2 hq2).2
      exact ⟨g ^ m₁ * h' ^ m₂, by
        dsimp only; rw [hm₁, hm₂, show 2 * m₁ = m₁ + m₁ by omega, show 2 * m₂ = m₂ + m₂ by omega,
          zpow_add, zpow_add, mul_mul_mul_comm]⟩
  have hall : 1 + U1.ncard + U2.ncard + U3.ncard ≤ K.ncard := by
    rw [← Set.ncard_singleton (1 : G), ← Set.ncard_union_eq hd1 (Set.toFinite _) (Set.toFinite _),
      ← Set.ncard_union_eq hd2 (Set.toFinite _) (Set.toFinite _),
      ← Set.ncard_union_eq hd3 (Set.toFinite _) (Set.toFinite _)]
    exact Set.ncard_le_ncard hsubK (Set.toFinite _)
  obtain ⟨v, hv1, hv2⟩ := exists_two_mul_choose_two T.ncard
  have h23 : U2.ncard + U3.ncard = T.ncard.choose 2 * (k - 1) ^ 2 := by
    rw [hU2, hU3, hv1, hv2, show Joff.card * (2 * v) = (2 * Joff.card) * v by ring, hJoff_card]
    zify [show 1 ≤ k by omega, show 2 ≤ k by omega]; ring
  have hK_ge : 1 + T.ncard * (k - 1) + T.ncard.choose 2 * (k - 1) ^ 2 ≤ K.ncard := by
    linarith only [hall, hU1, h23, Nat.mul_comm (k - 1) T.ncard]
  exact hcard_mul ▸ Nat.mul_le_mul_left _ hK_ge

/-- For `2 ≤ k`, `ψ(2k, 0) ≤ 3`, and `ψ(2k, 0) ≤ 2` whenever `3 ≤ k`. -/
theorem psiOne_two_k_le_three (h : IsBallTilingSet k (k - 1) T) (hk : 2 ≤ k) :
    psiOne T (2 * (k : ℤ)) ≤ 3 ∧ (3 ≤ k → psiOne T (2 * (k : ℤ)) ≤ 2) := by
  have hH_ge := card_involutionSubgroup_ge h hk
  have hH_mul := card_involutionSubgroup_mul_sq_le h hk
  let B := 1 + T.ncard * (k - 1) + T.ncard.choose 2 * (k - 1) ^ 2
  have hB_pos : 0 < B := by dsimp [B]; omega
  have hG_eq := h.card_group; rw [show k + (k - 1) = 2 * k - 1 by omega] at hG_eq
  have hH_le8 : Nat.card (involutionSubgroup G) ≤ 8 := by
    have h2k : 2 * k - 1 ≤ 3 * (k - 1) := by omega
    have hsq : (2 * k - 1) ^ 2 ≤ 9 * (k - 1) ^ 2 := by nlinarith
    have hG_lt : Nat.card G < 9 * B := by
      dsimp [B] at hG_eq ⊢; nlinarith only [hG_eq, h2k, hsq, hB_pos]
    dsimp [B] at hH_mul hG_lt hB_pos; nlinarith only [hH_mul, hG_lt, hB_pos]
  refine ⟨?_, fun hk3 ↦ ?_⟩
  · by_contra hgt; have h4 : 4 ≤ psiOne T (2 * (k : ℤ)) := by omega
    obtain ⟨v, hv1, hv2⟩ := exists_two_mul_choose_two (psiOne T (2 * (k : ℤ)))
    rw [hv2] at hH_ge
    nlinarith only [hH_ge, hH_le8, hv1, h4, show 3 ≤ psiOne T (2 * (k : ℤ)) - 1 by omega]
  · have hH_le6 : Nat.card (involutionSubgroup G) ≤ 6 := by
      have h2k : 2 * (2 * k - 1) ≤ 5 * (k - 1) := by omega
      have hsq : 4 * (2 * k - 1) ^ 2 ≤ 25 * (k - 1) ^ 2 := by nlinarith
      have hG_lt : 4 * Nat.card G < 28 * B := by
        dsimp [B] at hG_eq ⊢; nlinarith only [hG_eq, h2k, hsq, hB_pos]
      have h4mul : 4 * (Nat.card (involutionSubgroup G) * B) ≤ 4 * Nat.card G :=
        Nat.mul_le_mul_left 4 hH_mul
      dsimp [B] at h4mul hG_lt hB_pos; nlinarith only [h4mul, hG_lt, hB_pos]
    by_contra hgt; have h3 : 3 ≤ psiOne T (2 * (k : ℤ)) := by omega
    obtain ⟨v, hv1, hv2⟩ := exists_two_mul_choose_two (psiOne T (2 * (k : ℤ)))
    rw [hv2] at hH_ge
    nlinarith only [hH_ge, hH_le6, hv1, h3, show 2 ≤ psiOne T (2 * (k : ℤ)) - 1 by omega]

end IsBallTilingSet

end Papers.arxiv_2505_08495
