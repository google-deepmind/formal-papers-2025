module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nicola Galesi, Tony Huynh, Arnaud Patey,
Fariba Ranjbar, "Cluster deletion in cographs, permutation graphs, and graphs with bounded
clique number" ("Cluster deletion and clique partitioning in graphs with bounded clique
number"), arXiv:2505.00922 (v2), https://arxiv.org/abs/2505.00922.
Original paper copyright (c) 2025 the author(s) (\Copyright{Unknown}), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00922.Restriction
public import PaperLib.Combinatorics.StructuralDecomposition.Cograph
public import Mathlib.Data.Multiset.Sort

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Majorization Partial Order on Clique Partitions and the Paw Cograph Counterexample

Formalization of the non-increasing prefix-sum majorization partial order on clique partitions,
monotonicity of internal edge count under majorization, and the `4`-vertex paw cograph
counterexample refuting the literal ascending-order statements of Lemma 4.2 and Theorem 4.3 in
Galesi, Huynh, Patey, and Ranjbar (`arXiv:2505.00922v2`, Section 4, lines 352–380).

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_00922.finsetTopCardSum`,
  `Papers.arxiv_2505_00922.finsetTopCardSum_succ_of_max`,
  `Papers.arxiv_2505_00922.finsetTopCardSum_add_le_union`,
  `Papers.arxiv_2505_00922.add_finsetTopCardSum_le_insert`,
  `Papers.arxiv_2505_00922.finsetTopCardSum_image_of_card_eq`:
  maximum sum of cardinalities of at most `j` finsets in a finite family and its structural API.
* `Papers.arxiv_2505_00922.CliquePartition.topSizesSum`,
  `Papers.arxiv_2505_00922.CliquePartition.Majorizes`,
  `Papers.arxiv_2505_00922.CliquePartition.edgeCount_le_of_majorizes`,
  `Papers.arxiv_2505_00922.CliquePartition.isOptimal_of_forall_majorizes`,
  `Papers.arxiv_2505_00922.CliquePartition.topSizesSum_cons_of_isMaximumClique`:
  the repaired non-increasing prefix-sum majorization order on clique partitions and monotonicity
  of internal edge count.
* `Papers.arxiv_2505_00922.CliquePartition.sortedSizesAsc`,
  `Papers.arxiv_2505_00922.CliquePartition.NonDecreasingLe`,
  `Papers.arxiv_2505_00922.pawCograph`,
  `Papers.arxiv_2505_00922.isCograph_pawCograph`,
  `Papers.arxiv_2505_00922.pawCographGreedyPartition`,
  `Papers.arxiv_2505_00922.pawCographTwoPairsPartition`,
  `Papers.arxiv_2505_00922.nonDecreasingLe_pawCographGreedy_twoPairs`,
  `Papers.arxiv_2505_00922.not_nonDecreasingLe_pawCographTwoPairs_greedy`,
  `Papers.arxiv_2505_00922.forall_nonDecreasingLe_pawCographTwoPairs`,
  `Papers.arxiv_2505_00922.isMaximal_nonDecreasingLe_pawCographTwoPairs`,
  `Papers.arxiv_2505_00922.not_isOptimal_pawCographTwoPairsPartition`:
  the literal ascending-order prefix-sum comparison and the `4`-vertex paw cograph counterexample
  showing that `pawCographTwoPairsPartition` is maximal (in fact greatest) under `NonDecreasingLe`
  while strictly suboptimal (`2 < 3` internal edges).

## Source correspondence

* Section 4 (lines 352–363, Lemma 4.2 `\label{lem:partialorder}`, repaired to non-increasing part
  sizes): `CliquePartition.topSizesSum`, `CliquePartition.Majorizes`,
  `CliquePartition.edgeCount_le_of_majorizes`, `CliquePartition.isOptimal_of_forall_majorizes`.
* Section 4 (lines 353–379, literal ascending-order counterexample to Lemma 4.2 and Theorem 4.3):
  `CliquePartition.sortedSizesAsc`, `CliquePartition.NonDecreasingLe`, `pawCograph`,
  `isCograph_pawCograph`, `pawCographGreedyPartition`, `pawCographTwoPairsPartition`,
  `nonDecreasingLe_pawCographGreedy_twoPairs`, `not_nonDecreasingLe_pawCographTwoPairs_greedy`,
  `forall_nonDecreasingLe_pawCographTwoPairs`, `isMaximal_nonDecreasingLe_pawCographTwoPairs`,
  `not_isOptimal_pawCographTwoPairsPartition`.

## Formalization Notes

* Section 4 (lines 353–379): Line 353 orders the clique sizes of a partition in non-decreasing
  order `|X₁| ≤ |X₂| ≤ ... ≤ |X_s|` when defining the prefix-sum partial order `X ≼ Y`, while
  citing `[GHN13]` (Gao, Hare, Nastos 2013) for Lemma 4.2 and treating the greedy maximum clique
  `X₁ = A₁ ∪ B₁` as the first part in the proof of Theorem 4.3 (line 373). Under the literal
  non-decreasing order, on the `4`-vertex paw cograph `(K₂ ⊔ K₁) ∨ K₁` (`pawCograph`), the
  suboptimal partition `{{0, 1}, {2, 3}}` (`pawCographTwoPairsPartition`, ascending sizes `[2, 2]`,
  `2` internal edges) dominates every clique partition of `pawCograph` under `NonDecreasingLe`
  (in particular strictly dominating the optimal greedy partition `{{2}, {0, 1, 3}}` with ascending
  sizes `[1, 3]` and `3` internal edges), directly refuting both literal Lemma 4.2 and literal
  Theorem 4.3. Repairing the part ordering to non-increasing (`topSizesSum`, `Majorizes`) restores
  Lemma 4.2 and Theorem 4.3.
-/

public section

namespace Papers.arxiv_2505_00922

open Finset Function SimpleGraph

/-! ### Top-`j` Cardinality Sums on Finite Families of Finsets -/

section FinsetTopCardSum

variable {V : Type*}

/-- The maximum sum of cardinalities of at most `j` finsets in a finite family `s`, equal to the
sum of the `j` largest cardinalities in `s`. -/
noncomputable def finsetTopCardSum (s : Finset (Finset V)) (j : ℕ) : ℕ :=
  ((s.powerset.filter (fun T ↦ T.card ≤ j)).image (fun T ↦ ∑ X ∈ T, X.card)).max'
    ⟨0, Finset.mem_image.mpr
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset s, by simp⟩, by simp⟩⟩

/-- Definitional expansion of `finsetTopCardSum`. -/
lemma finsetTopCardSum_def (s : Finset (Finset V)) (j : ℕ) :
    finsetTopCardSum s j =
      ((s.powerset.filter (fun T ↦ T.card ≤ j)).image (fun T ↦ ∑ X ∈ T, X.card)).max'
        ⟨0, Finset.mem_image.mpr
          ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset s, by simp⟩, by simp⟩⟩ := by
  rfl

/-- For any subfamily `T ⊆ s` of size at most `j`, the sum of cardinalities in `T` is at most
`finsetTopCardSum s j`. -/
theorem sum_card_le_finsetTopCardSum {s T : Finset (Finset V)} {j : ℕ}
    (hTs : T ⊆ s) (hcard : T.card ≤ j) :
    ∑ X ∈ T, X.card ≤ finsetTopCardSum s j :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem (fun T : Finset (Finset V) ↦ ∑ X ∈ T, X.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTs, hcard⟩))

/-- There exists a subfamily `T ⊆ s` of cardinality at most `j` achieving `finsetTopCardSum s j`. -/
theorem exists_subset_sum_eq_finsetTopCardSum (s : Finset (Finset V)) (j : ℕ) :
    ∃ T ⊆ s, T.card ≤ j ∧ ∑ X ∈ T, X.card = finsetTopCardSum s j := by
  have hmem := Finset.max'_mem
    ((s.powerset.filter (fun T ↦ T.card ≤ j)).image (fun T ↦ ∑ X ∈ T, X.card))
    ⟨0, Finset.mem_image.mpr
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset s, by simp⟩, by simp⟩⟩
  obtain ⟨T, hTf, hsum⟩ := Finset.mem_image.mp hmem
  obtain ⟨hTp, hTc⟩ := Finset.mem_filter.mp hTf
  exact ⟨T, Finset.mem_powerset.mp hTp, hTc, hsum⟩

/-- Characterization of upper bounds on `finsetTopCardSum s j`. -/
theorem finsetTopCardSum_le_iff {s : Finset (Finset V)} {j m : ℕ} :
    finsetTopCardSum s j ≤ m ↔ ∀ T ⊆ s, T.card ≤ j → ∑ X ∈ T, X.card ≤ m := by
  refine ⟨fun h T hTs hTc ↦ (sum_card_le_finsetTopCardSum hTs hTc).trans h, fun h ↦ ?_⟩
  obtain ⟨T, hTs, hTc, hsum⟩ := exists_subset_sum_eq_finsetTopCardSum s j
  rw [← hsum]
  exact h T hTs hTc

/-- For `j = 0`, `finsetTopCardSum s 0 = 0`. -/
@[simp]
theorem finsetTopCardSum_zero (s : Finset (Finset V)) : finsetTopCardSum s 0 = 0 := by
  refine le_antisymm (finsetTopCardSum_le_iff.mpr fun T _ hTc ↦ ?_) (Nat.zero_le _)
  rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hTc), Finset.sum_empty]

/-- For the empty family `∅`, `finsetTopCardSum ∅ j = 0`. -/
@[simp]
theorem finsetTopCardSum_empty (j : ℕ) : finsetTopCardSum (∅ : Finset (Finset V)) j = 0 := by
  refine le_antisymm (finsetTopCardSum_le_iff.mpr fun T hTs _ ↦ ?_) (Nat.zero_le _)
  rw [Finset.subset_empty.mp hTs, Finset.sum_empty]

/-- Monotonicity of `finsetTopCardSum s` in `j`. -/
theorem finsetTopCardSum_mono (s : Finset (Finset V)) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    finsetTopCardSum s j₁ ≤ finsetTopCardSum s j₂ :=
  finsetTopCardSum_le_iff.mpr fun _ hTs hTc ↦ sum_card_le_finsetTopCardSum hTs (hTc.trans h)

/-- When `s.card ≤ j`, `finsetTopCardSum s j` equals the total sum `∑ X ∈ s, X.card`. -/
theorem finsetTopCardSum_eq_sum_of_le {s : Finset (Finset V)} {j : ℕ} (hj : s.card ≤ j) :
    finsetTopCardSum s j = ∑ X ∈ s, X.card :=
  le_antisymm
    (finsetTopCardSum_le_iff.mpr fun _ hTs _ ↦ Finset.sum_le_sum_of_subset hTs)
    (sum_card_le_finsetTopCardSum Subset.rfl hj)

/-- Every nonempty finite family of finsets contains a member of maximum cardinality. -/
theorem exists_max_card_mem {s : Finset (Finset V)} (hs : s.Nonempty) :
    ∃ X ∈ s, ∀ Y ∈ s, Y.card ≤ X.card := by
  obtain ⟨X, hXs, hXmax⟩ := Finset.mem_image.mp (Finset.max'_mem (s.image Finset.card) (hs.image _))
  refine ⟨X, hXs, fun Y hY ↦ ?_⟩
  rw [hXmax]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hY)

/-- Applying an injective cardinality-preserving map to a finite family of finsets preserves
`finsetTopCardSum`. -/
theorem finsetTopCardSum_image_of_card_eq {W : Type*} [DecidableEq W]
    {s : Finset (Finset V)} {f : Finset V → Finset W}
    (hinj : Set.InjOn f s) (hcard : ∀ X ∈ s, (f X).card = X.card) (j : ℕ) :
    finsetTopCardSum (s.image f) j = finsetTopCardSum s j := by
  classical
  refine le_antisymm (finsetTopCardSum_le_iff.mpr fun T hT hTc ↦ ?_)
    (finsetTopCardSum_le_iff.mpr fun S hS hSc ↦ ?_)
  · let S := s.filter (fun X ↦ f X ∈ T)
    have hSsub : S ⊆ s := Finset.filter_subset _ _
    have hbij : T = S.image f := by
      ext Y
      simp only [S, Finset.mem_image, Finset.mem_filter]
      refine ⟨fun hYT ↦ ?_, ?_⟩
      · obtain ⟨X, hXs, rfl⟩ := Finset.mem_image.mp (hT hYT)
        exact ⟨X, ⟨hXs, hYT⟩, rfl⟩
      · rintro ⟨X, ⟨_, hXT⟩, rfl⟩
        exact hXT
    have hinjS : Set.InjOn f S := hinj.mono (Finset.coe_subset.mpr hSsub)
    have hSc : S.card ≤ j := by
      rw [← Finset.card_image_of_injOn hinjS, ← hbij]
      exact hTc
    rw [hbij, Finset.sum_image hinjS]
    have hsum : ∑ X ∈ S, (f X).card = ∑ X ∈ S, X.card :=
      Finset.sum_congr rfl fun X hX ↦ hcard X (hSsub hX)
    rw [hsum]
    exact sum_card_le_finsetTopCardSum hSsub hSc
  · let T := S.image f
    have hinjS : Set.InjOn f S := hinj.mono (Finset.coe_subset.mpr hS)
    have hTsub : T ⊆ s.image f := Finset.image_subset_image hS
    have hTc : T.card ≤ j := Finset.card_image_le.trans hSc
    have hsum : ∑ Y ∈ T, Y.card = ∑ X ∈ S, X.card := by
      rw [Finset.sum_image hinjS]
      exact Finset.sum_congr rfl fun X hX ↦ hcard X (hS hX)
    rw [← hsum]
    exact sum_card_le_finsetTopCardSum hTsub hTc

private noncomputable def maxCardElem (s : Finset (Finset V)) (hs : s.Nonempty) : Finset V :=
  Classical.choose (exists_max_card_mem hs)

private lemma maxCardElem_mem (s : Finset (Finset V)) (hs : s.Nonempty) :
    maxCardElem s hs ∈ s :=
  (Classical.choose_spec (exists_max_card_mem hs)).1

private lemma card_le_maxCardElem (s : Finset (Finset V)) (hs : s.Nonempty) {Y : Finset V}
    (hY : Y ∈ s) : Y.card ≤ (maxCardElem s hs).card :=
  (Classical.choose_spec (exists_max_card_mem hs)).2 Y hY

variable [DecidableEq V]

/-- Peeling off a maximum-cardinality element `X ∈ s` satisfies
`finsetTopCardSum s (j + 1) = X.card + finsetTopCardSum (s.erase X) j`. -/
theorem finsetTopCardSum_succ_of_max {s : Finset (Finset V)} {X : Finset V} (hXs : X ∈ s)
    (hmax : ∀ Y ∈ s, Y.card ≤ X.card) (j : ℕ) :
    finsetTopCardSum s (j + 1) = X.card + finsetTopCardSum (s.erase X) j := by
  refine le_antisymm (finsetTopCardSum_le_iff.mpr fun T hTs hTc ↦ ?_) ?_
  · by_cases hXT : X ∈ T
    · have hsub : T.erase X ⊆ s.erase X := Finset.erase_subset_erase X hTs
      have hcard : (T.erase X).card ≤ j := by
        rw [Finset.card_erase_of_mem hXT]
        omega
      rw [← Finset.add_sum_erase T Finset.card hXT]
      exact Nat.add_le_add_left (sum_card_le_finsetTopCardSum hsub hcard) X.card
    · by_cases hTe : T = ∅
      · subst hTe; simp
      · obtain ⟨Y₀, hY₀⟩ := Finset.nonempty_iff_ne_empty.mpr hTe
        have hsub : T.erase Y₀ ⊆ s.erase X := by
          intro Y hY
          obtain ⟨_, hYT⟩ := Finset.mem_erase.mp hY
          exact Finset.mem_erase.mpr ⟨fun hYX ↦ hXT (hYX ▸ hYT), hTs hYT⟩
        have hcard : (T.erase Y₀).card ≤ j := by
          rw [Finset.card_erase_of_mem hY₀]
          omega
        rw [← Finset.add_sum_erase T Finset.card hY₀]
        exact Nat.add_le_add (hmax Y₀ (hTs hY₀)) (sum_card_le_finsetTopCardSum hsub hcard)
  · obtain ⟨T', hT's, hT'c, hsum⟩ := exists_subset_sum_eq_finsetTopCardSum (s.erase X) j
    have hXT' : X ∉ T' := fun h ↦ (Finset.mem_erase.mp (hT's h)).1 rfl
    have hsub : insert X T' ⊆ s :=
      Finset.insert_subset_iff.mpr ⟨hXs, hT's.trans (Finset.erase_subset X s)⟩
    have hcard : (insert X T').card ≤ j + 1 := by
      rw [Finset.card_insert_of_notMem hXT']
      omega
    have hle := sum_card_le_finsetTopCardSum hsub hcard
    rwa [Finset.sum_insert hXT', hsum] at hle

/-- Superadditivity of `finsetTopCardSum` over disjoint unions of families. -/
theorem finsetTopCardSum_add_le_union {s₁ s₂ : Finset (Finset V)} (hdisj : Disjoint s₁ s₂)
    (j₁ j₂ : ℕ) :
    finsetTopCardSum s₁ j₁ + finsetTopCardSum s₂ j₂ ≤ finsetTopCardSum (s₁ ∪ s₂) (j₁ + j₂) := by
  obtain ⟨T₁, hT₁s, hT₁c, hsum₁⟩ := exists_subset_sum_eq_finsetTopCardSum s₁ j₁
  obtain ⟨T₂, hT₂s, hT₂c, hsum₂⟩ := exists_subset_sum_eq_finsetTopCardSum s₂ j₂
  have hdisjT : Disjoint T₁ T₂ := hdisj.mono hT₁s hT₂s
  have hsub : T₁ ∪ T₂ ⊆ s₁ ∪ s₂ := Finset.union_subset_union hT₁s hT₂s
  have hcard : (T₁ ∪ T₂).card ≤ j₁ + j₂ := by
    rw [Finset.card_union_of_disjoint hdisjT]
    omega
  rw [← hsum₁, ← hsum₂, ← Finset.sum_union hdisjT]
  exact sum_card_le_finsetTopCardSum hsub hcard

/-- Inserting a fresh finset `Y ∉ s` increases `finsetTopCardSum` by at least `Y.card` when `j`
increments by `1`. -/
theorem add_finsetTopCardSum_le_insert (s : Finset (Finset V)) {Y : Finset V} (hY : Y ∉ s)
    (j : ℕ) :
    Y.card + finsetTopCardSum s j ≤ finsetTopCardSum (insert Y s) (j + 1) := by
  obtain ⟨T, hTs, hTc, hsum⟩ := exists_subset_sum_eq_finsetTopCardSum s j
  have hYT : Y ∉ T := fun h ↦ hY (hTs h)
  have hsub : insert Y T ⊆ insert Y s := Finset.insert_subset_insert Y hTs
  have hcard : (insert Y T).card ≤ j + 1 := by
    rw [Finset.card_insert_of_notMem hYT]
    omega
  rw [← hsum, ← Finset.sum_insert hYT]
  exact sum_card_le_finsetTopCardSum hsub hcard

private noncomputable def dropMaxCard : ℕ → Finset (Finset V) → Finset (Finset V)
  | 0, s => s
  | i + 1, s =>
    if hs : s.Nonempty then dropMaxCard i (s.erase (maxCardElem s hs)) else ∅

@[simp]
private lemma dropMaxCard_empty (i : ℕ) :
    dropMaxCard i (∅ : Finset (Finset V)) = ∅ := by
  cases i <;> simp [dropMaxCard]

private noncomputable def seqOfFinset (s : Finset (Finset V)) (i : ℕ) : ℕ :=
  if hs : (dropMaxCard i s).Nonempty then
    (maxCardElem (dropMaxCard i s) hs).card
  else 0

@[simp]
private lemma seqOfFinset_empty (i : ℕ) :
    seqOfFinset (∅ : Finset (Finset V)) i = 0 := by
  simp [seqOfFinset]

private lemma seqOfFinset_zero_of_nonempty {s : Finset (Finset V)} (hs : s.Nonempty) :
    seqOfFinset s 0 = (maxCardElem s hs).card := by
  simp [seqOfFinset, dropMaxCard, hs]

private lemma seqOfFinset_succ_of_nonempty {s : Finset (Finset V)} (hs : s.Nonempty) (i : ℕ) :
    seqOfFinset s (i + 1) = seqOfFinset (s.erase (maxCardElem s hs)) i := by
  simp [seqOfFinset, dropMaxCard, hs]

private lemma seqOfFinset_antitone (s : Finset (Finset V)) (i : ℕ) :
    seqOfFinset s (i + 1) ≤ seqOfFinset s i := by
  induction i generalizing s with
  | zero =>
    by_cases hs : s.Nonempty
    · rw [seqOfFinset_zero_of_nonempty hs, seqOfFinset_succ_of_nonempty hs]
      by_cases hs' : (s.erase (maxCardElem s hs)).Nonempty
      · rw [seqOfFinset_zero_of_nonempty hs']
        exact card_le_maxCardElem s hs
          (Finset.erase_subset _ s (maxCardElem_mem _ hs'))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hs', seqOfFinset_empty]
        exact Nat.zero_le _
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs, seqOfFinset_empty, seqOfFinset_empty]
  | succ i ih =>
    by_cases hs : s.Nonempty
    · rw [seqOfFinset_succ_of_nonempty hs (i + 1), seqOfFinset_succ_of_nonempty hs i]
      exact ih (s.erase (maxCardElem s hs))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs, seqOfFinset_empty, seqOfFinset_empty]

private lemma sum_seqOfFinset_eq_finsetTopCardSum (s : Finset (Finset V)) (j : ℕ) :
    ∑ i ∈ Finset.range j, seqOfFinset s i = finsetTopCardSum s j := by
  induction j generalizing s with
  | zero => simp
  | succ j ih =>
    by_cases hs : s.Nonempty
    · rw [Finset.sum_range_succ', seqOfFinset_zero_of_nonempty hs]
      have hcon : ∀ i ∈ Finset.range j,
          seqOfFinset s (i + 1) = seqOfFinset (s.erase (maxCardElem s hs)) i :=
        fun i _ ↦ seqOfFinset_succ_of_nonempty hs i
      rw [Finset.sum_congr rfl hcon, ih (s.erase (maxCardElem s hs)), add_comm,
        finsetTopCardSum_succ_of_max (maxCardElem_mem s hs)
          (fun Y hY ↦ card_le_maxCardElem s hs hY)]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      simp

private lemma sum_sq_seqOfFinset (s : Finset (Finset V)) (n : ℕ) (hn : s.card ≤ n) :
    ∑ i ∈ Finset.range n, seqOfFinset s i * seqOfFinset s i =
      ∑ X ∈ s, X.card * X.card := by
  induction n generalizing s with
  | zero =>
    rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hn)]
    simp
  | succ n ih =>
    by_cases hs : s.Nonempty
    · rw [Finset.sum_range_succ', seqOfFinset_zero_of_nonempty hs]
      have hcon : ∀ i ∈ Finset.range n,
          seqOfFinset s (i + 1) * seqOfFinset s (i + 1) =
            seqOfFinset (s.erase (maxCardElem s hs)) i *
              seqOfFinset (s.erase (maxCardElem s hs)) i := by
        intro i _
        rw [seqOfFinset_succ_of_nonempty hs i]
      have hcard : (s.erase (maxCardElem s hs)).card ≤ n := by
        rw [Finset.card_erase_of_mem (maxCardElem_mem s hs)]
        omega
      rw [Finset.sum_congr rfl hcon, ih (s.erase (maxCardElem s hs)) hcard, add_comm,
        Finset.add_sum_erase s (fun X : Finset V ↦ X.card * X.card) (maxCardElem_mem s hs)]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      simp

private lemma abel_sum_eq {u w : ℕ → ℕ} (hw : ∀ i, w (i + 1) ≤ w i) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), u i * w i =
      (∑ i ∈ Finset.range (n + 1), u i) * w n +
        ∑ j ∈ Finset.range n, (∑ i ∈ Finset.range (j + 1), u i) * (w j - w (j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ (fun i ↦ u i * w i) (n + 1), ih,
      Finset.sum_range_succ (fun j ↦ (∑ i ∈ Finset.range (j + 1), u i) * (w j - w (j + 1))) n]
    have hle := hw n
    have hsplit : (∑ i ∈ Finset.range (n + 1), u i) * w n =
        (∑ i ∈ Finset.range (n + 1), u i) * w (n + 1) +
          (∑ i ∈ Finset.range (n + 1), u i) * (w n - w (n + 1)) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hle]
    rw [hsplit, Finset.sum_range_succ u (n + 1), Nat.add_mul]
    omega

private lemma sum_mul_le_of_antitone_of_prefix_le {u v w : ℕ → ℕ}
    (hw : ∀ i, w (i + 1) ≤ w i)
    (huv : ∀ j, ∑ i ∈ Finset.range j, u i ≤ ∑ i ∈ Finset.range j, v i) (n : ℕ) :
    ∑ i ∈ Finset.range n, u i * w i ≤ ∑ i ∈ Finset.range n, v i * w i := by
  rcases n with _ | n
  · simp
  · rw [abel_sum_eq hw n, abel_sum_eq hw n]
    refine Nat.add_le_add (Nat.mul_le_mul_right (w n) (huv (n + 1))) ?_
    exact Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_right (w j - w (j + 1)) (huv (j + 1))

end FinsetTopCardSum

/-! ### Majorization Partial Order and Edge-Count Monotonicity on Clique Partitions -/

section Majorization

namespace CliquePartition

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- The sum of the `j` largest part sizes of a clique partition `P`, defined as the maximum sum of
cardinalities of at most `j` parts of `P`. -/
noncomputable def topSizesSum (P : CliquePartition G) (j : ℕ) : ℕ :=
  finsetTopCardSum P.parts j

/-- Definitional expansion of `CliquePartition.topSizesSum`. -/
lemma topSizesSum_def (P : CliquePartition G) (j : ℕ) :
    P.topSizesSum j = finsetTopCardSum P.parts j := by
  rfl

/-- For `j = 0`, `P.topSizesSum 0 = 0`. -/
@[simp]
theorem topSizesSum_zero (P : CliquePartition G) : P.topSizesSum 0 = 0 :=
  finsetTopCardSum_zero P.parts

/-- For any subfamily `S ⊆ P.parts` with `S.card ≤ j`, `∑ X ∈ S, X.card ≤ P.topSizesSum j`. -/
theorem le_topSizesSum (P : CliquePartition G) {S : Finset (Finset V)} {j : ℕ}
    (hS : S ⊆ P.parts) (hcard : S.card ≤ j) :
    ∑ X ∈ S, X.card ≤ P.topSizesSum j :=
  sum_card_le_finsetTopCardSum hS hcard

/-- There exists a subfamily `S ⊆ P.parts` of cardinality at most `j` achieving
`P.topSizesSum j`. -/
theorem exists_subset_sum_eq_topSizesSum (P : CliquePartition G) (j : ℕ) :
    ∃ S ⊆ P.parts, S.card ≤ j ∧ ∑ X ∈ S, X.card = P.topSizesSum j :=
  exists_subset_sum_eq_finsetTopCardSum P.parts j

/-- Characterization of upper bounds on `P.topSizesSum j`. -/
theorem topSizesSum_le_iff (P : CliquePartition G) {j m : ℕ} :
    P.topSizesSum j ≤ m ↔ ∀ S ⊆ P.parts, S.card ≤ j → ∑ X ∈ S, X.card ≤ m :=
  finsetTopCardSum_le_iff

/-- Monotonicity of `P.topSizesSum` in `j`. -/
theorem topSizesSum_mono (P : CliquePartition G) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    P.topSizesSum j₁ ≤ P.topSizesSum j₂ :=
  finsetTopCardSum_mono P.parts h

/-- Every prefix sum `P.topSizesSum j` is bounded above by `Fintype.card V`. -/
theorem topSizesSum_le_card_univ (P : CliquePartition G) (j : ℕ) :
    P.topSizesSum j ≤ Fintype.card V := by
  rw [P.topSizesSum_le_iff, ← P.sum_card_parts]
  intro S hS _
  exact Finset.sum_le_sum_of_subset hS

/-- When `P.parts.card ≤ j`, `P.topSizesSum j = Fintype.card V`. -/
theorem topSizesSum_eq_card_of_le (P : CliquePartition G) {j : ℕ} (hj : P.parts.card ≤ j) :
    P.topSizesSum j = Fintype.card V := by
  rw [P.topSizesSum_def, finsetTopCardSum_eq_sum_of_le hj, P.sum_card_parts]

/-- Transporting a clique partition along a graph isomorphism preserves `topSizesSum`. -/
@[simp]
theorem topSizesSum_mapIso {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    (e : G ≃g H) (P : CliquePartition G) (j : ℕ) :
    (P.mapIso e).topSizesSum j = P.topSizesSum j := by
  rw [topSizesSum_def, topSizesSum_def]
  change finsetTopCardSum (P.parts.image (Finset.map e.toEmbedding.toEmbedding)) j =
    finsetTopCardSum P.parts j
  exact finsetTopCardSum_image_of_card_eq
    (fun _ _ _ _ hEq ↦ Finset.map_injective _ hEq)
    (fun X _ ↦ Finset.card_map _) j

/-- Prepending a clique `X` whose size is at least every part size of `P'` satisfies
`(CliquePartition.cons hX hXne P').topSizesSum (j + 1) = X.card + P'.topSizesSum j`. -/
theorem topSizesSum_cons_of_max {X : Finset V} (hX : G.IsClique (X : Set V))
    (hXne : X.Nonempty) (P' : CliquePartition (G.induce {v : V | v ∉ X}))
    (hmax : ∀ Z ∈ P'.parts, Z.card ≤ X.card) (j : ℕ) :
    (CliquePartition.cons hX hXne P').topSizesSum (j + 1) = X.card + P'.topSizesSum j := by
  let P := CliquePartition.cons hX hXne P'
  let f : Finset {v : V | v ∉ X} → Finset V := Finset.map (Embedding.subtype _)
  have hXin : X ∈ P.parts := (mem_cons_parts_iff hX hXne P').mpr (Or.inl rfl)
  have hmaxP : ∀ Y ∈ P.parts, Y.card ≤ X.card := by
    intro Y hY
    rcases (mem_cons_parts_iff hX hXne P').mp hY with rfl | ⟨Z, hZ, rfl⟩
    · exact le_rfl
    · rw [Finset.card_map]
      exact hmax Z hZ
  have hnot : X ∉ P'.parts.image f := by
    intro hmem
    obtain ⟨Z, _, hZX⟩ := Finset.mem_image.mp hmem
    obtain ⟨v, hv⟩ := hXne
    have hvZ : v ∈ f Z := by rw [hZX]; exact hv
    exact Finset.property_of_mem_map_subtype Z hvZ hv
  have herase : P.parts.erase X = P'.parts.image f := by
    ext Y
    rw [Finset.mem_erase, mem_cons_parts_iff, Finset.mem_image]
    exact ⟨fun ⟨hne, h⟩ ↦ h.resolve_left hne,
      fun ⟨a, ha, hfa⟩ ↦ ⟨fun hYX ↦ hnot (Finset.mem_image.mpr ⟨a, ha, hfa.trans hYX⟩),
        Or.inr ⟨a, ha, hfa⟩⟩⟩
  rw [P.topSizesSum_def, finsetTopCardSum_succ_of_max hXin hmaxP j, herase, P'.topSizesSum_def,
    finsetTopCardSum_image_of_card_eq
      (fun _ _ _ _ hEq ↦ Finset.map_injective _ hEq)
      (fun Z _ ↦ Finset.card_map _) j]

/-- When a maximum clique `X` of `G` is prepended to a clique partition `P'` of
`G.induce {v : V | v ∉ X}`, the `(j + 1)`-st prefix sum of part sizes equals
`X.card + P'.topSizesSum j`. -/
theorem topSizesSum_cons_of_isMaximumClique [Nonempty V] {X : Finset V}
    (hX : G.IsMaximumClique X) (P' : CliquePartition (G.induce {v : V | v ∉ X})) (j : ℕ) :
    (CliquePartition.cons hX.isClique (nonempty_of_isMaximumClique hX) P').topSizesSum (j + 1) =
      X.card + P'.topSizesSum j := by
  refine topSizesSum_cons_of_max hX.isClique (nonempty_of_isMaximumClique hX) P' (fun Z hZ ↦ ?_) j
  have hcl : G.IsClique ((Z.map (Embedding.subtype _) : Finset V) : Set V) := by
    rw [Finset.coe_map]
    exact isClique_induce_iff.mp (P'.isClique hZ)
  have hle : (Z.map (Embedding.subtype _)).card ≤ X.card := hX.2 _ hcl
  rwa [Finset.card_map] at hle

/-- A clique partition `P` *majorizes* `Q` if for every `j : ℕ`, the sum of the `j` largest part
sizes of `Q` is at most the sum of the `j` largest part sizes of `P`. -/
def Majorizes (P Q : CliquePartition G) : Prop :=
  ∀ j : ℕ, Q.topSizesSum j ≤ P.topSizesSum j

/-- Definitional expansion of `CliquePartition.Majorizes`. -/
lemma majorizes_def (P Q : CliquePartition G) :
    P.Majorizes Q = ∀ j : ℕ, Q.topSizesSum j ≤ P.topSizesSum j := by
  rfl

/-- Logical characterization of `CliquePartition.Majorizes`. -/
@[grind =]
theorem majorizes_iff {P Q : CliquePartition G} :
    P.Majorizes Q ↔ ∀ j : ℕ, Q.topSizesSum j ≤ P.topSizesSum j :=
  Iff.rfl

/-- Reflexivity of `CliquePartition.Majorizes`. -/
@[refl]
theorem majorizes_refl (P : CliquePartition G) : P.Majorizes P :=
  fun _ ↦ le_rfl

/-- Transitivity of `CliquePartition.Majorizes`. -/
theorem majorizes_trans {P Q R : CliquePartition G} (hPQ : P.Majorizes Q)
    (hQR : Q.Majorizes R) : P.Majorizes R :=
  fun j ↦ (hQR j).trans (hPQ j)

/-- Sum-of-squares identity for the part sizes of a clique partition `P`:
`∑ X ∈ P.parts, X.card * X.card = 2 * P.edgeCount + Fintype.card V`. -/
theorem sum_card_mul_card_parts (P : CliquePartition G) :
    ∑ X ∈ P.parts, X.card * X.card = 2 * P.edgeCount + Fintype.card V := by
  rw [P.two_mul_edgeCount, ← P.sum_card_parts, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun X hX ↦ ?_
  have hpos : 1 ≤ X.card := (P.nonempty hX).card_pos
  rcases h : X.card with _ | c
  · omega
  · simp [Nat.mul_add]

/-- If a clique partition `P` majorizes `Q`, then `Q.edgeCount ≤ P.edgeCount`. -/
theorem edgeCount_le_of_majorizes {P Q : CliquePartition G} (h : P.Majorizes Q) :
    Q.edgeCount ≤ P.edgeCount := by
  let n := max P.parts.card Q.parts.card
  let p := seqOfFinset P.parts
  let q := seqOfFinset Q.parts
  have hp_anti : ∀ i, p (i + 1) ≤ p i := seqOfFinset_antitone P.parts
  have hq_anti : ∀ i, q (i + 1) ≤ q i := seqOfFinset_antitone Q.parts
  have hqp : ∀ j, ∑ i ∈ Finset.range j, q i ≤ ∑ i ∈ Finset.range j, p i := by
    intro j
    rw [sum_seqOfFinset_eq_finsetTopCardSum, sum_seqOfFinset_eq_finsetTopCardSum]
    exact h j
  have h1 : ∑ i ∈ Finset.range n, q i * q i ≤ ∑ i ∈ Finset.range n, p i * q i :=
    sum_mul_le_of_antitone_of_prefix_le hq_anti hqp n
  have hcomm : ∑ i ∈ Finset.range n, p i * q i = ∑ i ∈ Finset.range n, q i * p i :=
    Finset.sum_congr rfl fun i _ ↦ Nat.mul_comm (p i) (q i)
  have h2 : ∑ i ∈ Finset.range n, q i * p i ≤ ∑ i ∈ Finset.range n, p i * p i :=
    sum_mul_le_of_antitone_of_prefix_le hp_anti hqp n
  have hsq : ∑ Y ∈ Q.parts, Y.card * Y.card ≤ ∑ X ∈ P.parts, X.card * X.card := by
    rw [← sum_sq_seqOfFinset Q.parts n (le_max_right _ _),
      ← sum_sq_seqOfFinset P.parts n (le_max_left _ _)]
    exact h1.trans (hcomm ▸ h2)
  rw [Q.sum_card_mul_card_parts, P.sum_card_mul_card_parts] at hsq
  omega

/-- If a clique partition `P` majorizes every clique partition of `G`, then `P` is optimal. -/
theorem isOptimal_of_forall_majorizes {P : CliquePartition G}
    (h : ∀ Q : CliquePartition G, P.Majorizes Q) : P.IsOptimal :=
  P.isOptimal_iff_forall_le.mpr fun Q ↦ edgeCount_le_of_majorizes (h Q)

end CliquePartition

end Majorization

/-! ### Errata Counterexample: Literal Ascending Part-Size Order on the Paw Cograph -/

section PawCographCounterexample

namespace CliquePartition

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- The list of part cardinalities of a clique partition `P` sorted in non-decreasing (ascending)
order. -/
def sortedSizesAsc (P : CliquePartition G) : List ℕ :=
  (P.parts.val.map Finset.card).sort (· ≤ ·)

/-- Definitional expansion of `CliquePartition.sortedSizesAsc`. -/
lemma sortedSizesAsc_def (P : CliquePartition G) :
    P.sortedSizesAsc = (P.parts.val.map Finset.card).sort (· ≤ ·) := by
  rfl

/-- The length of `P.sortedSizesAsc` equals `P.parts.card`. -/
theorem sortedSizesAsc_length (P : CliquePartition G) :
    P.sortedSizesAsc.length = P.parts.card := by
  rw [sortedSizesAsc_def, Multiset.length_sort, Multiset.card_map]
  rfl

/-- The entries of `P.sortedSizesAsc` sum to `Fintype.card V`. -/
theorem sortedSizesAsc_sum (P : CliquePartition G) :
    P.sortedSizesAsc.sum = Fintype.card V := by
  have hcoe : (P.sortedSizesAsc : Multiset ℕ) = P.parts.val.map Finset.card :=
    Multiset.sort_eq (r := (· ≤ ·)) (P.parts.val.map Finset.card)
  calc P.sortedSizesAsc.sum
      = ((P.sortedSizesAsc : Multiset ℕ)).sum := rfl
    _ = (P.parts.val.map Finset.card).sum := by rw [hcoe]
    _ = ∑ X ∈ P.parts, X.card := rfl
    _ = Fintype.card V := P.sum_card_parts

/-- The list `P.sortedSizesAsc` is sorted in non-decreasing order. -/
theorem sortedSizesAsc_pairwise (P : CliquePartition G) :
    P.sortedSizesAsc.Pairwise (· ≤ ·) :=
  Multiset.pairwise_sort (r := (· ≤ ·)) (P.parts.val.map Finset.card)

/-- The literal ascending-order prefix-sum comparison on clique partitions (comparing prefix sums
of `sortedSizesAsc` for `j ≤ max P.parts.card Q.parts.card`). -/
def NonDecreasingLe (P Q : CliquePartition G) : Prop :=
  ∀ j ≤ max P.parts.card Q.parts.card,
    (P.sortedSizesAsc.take j).sum ≤ (Q.sortedSizesAsc.take j).sum

/-- Definitional expansion of `CliquePartition.NonDecreasingLe`. -/
lemma nonDecreasingLe_def (P Q : CliquePartition G) :
    P.NonDecreasingLe Q =
      ∀ j ≤ max P.parts.card Q.parts.card,
        (P.sortedSizesAsc.take j).sum ≤ (Q.sortedSizesAsc.take j).sum := by
  rfl

/-- Logical characterization of `CliquePartition.NonDecreasingLe`. -/
@[grind =]
theorem nonDecreasingLe_iff {P Q : CliquePartition G} :
    P.NonDecreasingLe Q ↔
      ∀ j ≤ max P.parts.card Q.parts.card,
        (P.sortedSizesAsc.take j).sum ≤ (Q.sortedSizesAsc.take j).sum :=
  Iff.rfl

end CliquePartition

private lemma pairwiseDisjoint_coe_iff {α : Type*} (P : Finset (Finset α)) :
    (P : Set (Finset α)).PairwiseDisjoint id ↔
      ∀ X ∈ P, ∀ Y ∈ P, X ≠ Y → Disjoint X Y :=
  Iff.rfl

/-- The `4`-vertex paw cograph `(K₂ ⊔ K₁) ∨ K₁` on `Fin 4` with triangle `{0, 1, 3}` and pendant
edge `{2, 3}`. -/
@[expose] def pawCograph : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ (u = 3 ∨ v = 3 ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Decidability of adjacency in `pawCograph`. -/
instance instDecidableRelPawCographAdj : DecidableRel pawCograph.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (u ≠ v ∧ (u = 3 ∨ v = 3 ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0))))

/-- The edge set of `pawCograph` consists of `{0, 1}`, `{0, 3}`, `{1, 3}`, and `{2, 3}`. -/
theorem pawCograph_edgeFinset :
    pawCograph.edgeFinset = {s(0, 1), s(0, 3), s(1, 3), s(2, 3)} := by
  decide

/-- `pawCograph` has `4` edges. -/
theorem card_edgeFinset_pawCograph : pawCograph.edgeFinset.card = 4 := by
  decide

/-- `pawCograph` is a cograph (`P₄`-free). -/
theorem isCograph_pawCograph : pawCograph.IsCograph := by
  rw [SimpleGraph.isCograph_iff]
  refine ⟨fun e ↦ ?_⟩
  have hmem : (3 : Fin 4) ∈ Finset.univ.image e := by
    have hEq : Finset.univ.image e = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [Finset.card_image_of_injective _ e.injective])
    rw [hEq]
    exact Finset.mem_univ 3
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
  fin_cases i
  · have hadj : pawCograph.Adj (e 0) (e 2) :=
      ⟨e.injective.ne (by decide), Or.inl hi⟩
    exact (by decide : ¬ (pathGraph 4).Adj 0 2) (e.map_adj_iff.mp hadj)
  · have hadj : pawCograph.Adj (e 1) (e 3) :=
      ⟨e.injective.ne (by decide), Or.inl hi⟩
    exact (by decide : ¬ (pathGraph 4).Adj 1 3) (e.map_adj_iff.mp hadj)
  · have hadj : pawCograph.Adj (e 2) (e 0) :=
      ⟨e.injective.ne (by decide), Or.inl hi⟩
    exact (by decide : ¬ (pathGraph 4).Adj 2 0) (e.map_adj_iff.mp hadj)
  · have hadj : pawCograph.Adj (e 3) (e 0) :=
      ⟨e.injective.ne (by decide), Or.inl hi⟩
    exact (by decide : ¬ (pathGraph 4).Adj 3 0) (e.map_adj_iff.mp hadj)

/-- The greedy clique partition `{{2}, {0, 1, 3}}` of `pawCograph`. -/
@[expose] def pawCographGreedyPartition : CliquePartition pawCograph where
  parts := {{2}, {0, 1, 3}}
  nonempty := by
    change ∀ X ∈ ({{2}, {0, 1, 3}} : Finset (Finset (Fin 4))), X.Nonempty
    decide
  pairwiseDisjoint := by
    rw [pairwiseDisjoint_coe_iff]
    decide
  biUnion_eq_univ := by decide
  isClique := by
    change ∀ X ∈ ({{2}, {0, 1, 3}} : Finset (Finset (Fin 4))),
      pawCograph.IsClique (X : Set (Fin 4))
    decide

/-- `pawCographGreedyPartition` has `3` internal edges. -/
@[simp]
theorem edgeCount_pawCographGreedyPartition : pawCographGreedyPartition.edgeCount = 3 := by
  decide

/-- The suboptimal clique partition `{{0, 1}, {2, 3}}` of `pawCograph` into two disjoint edges. -/
@[expose] def pawCographTwoPairsPartition : CliquePartition pawCograph where
  parts := {{0, 1}, {2, 3}}
  nonempty := by
    change ∀ X ∈ ({{0, 1}, {2, 3}} : Finset (Finset (Fin 4))), X.Nonempty
    decide
  pairwiseDisjoint := by
    rw [pairwiseDisjoint_coe_iff]
    decide
  biUnion_eq_univ := by decide
  isClique := by
    change ∀ X ∈ ({{0, 1}, {2, 3}} : Finset (Finset (Fin 4))),
      pawCograph.IsClique (X : Set (Fin 4))
    decide

/-- `pawCographTwoPairsPartition` has `2` internal edges. -/
@[simp]
theorem edgeCount_pawCographTwoPairsPartition : pawCographTwoPairsPartition.edgeCount = 2 := by
  decide

/-- `pawCographTwoPairsPartition` is not an optimal clique partition of `pawCograph`, because
`pawCographGreedyPartition` achieves strictly more internal edges (`3 > 2`). -/
theorem not_isOptimal_pawCographTwoPairsPartition : ¬ pawCographTwoPairsPartition.IsOptimal := by
  rw [CliquePartition.isOptimal_iff_forall_le]
  push Not
  refine ⟨pawCographGreedyPartition, ?_⟩
  rw [edgeCount_pawCographTwoPairsPartition, edgeCount_pawCographGreedyPartition]
  omega

private lemma sort_pair_eq {a b : ℕ} (hab : a ≤ b) :
    ((a ::ₘ {b} : Multiset ℕ).sort (· ≤ ·)) = [a, b] := by
  set l := (a ::ₘ {b} : Multiset ℕ).sort (· ≤ ·)
  have hperm : l.Perm [a, b] :=
    Multiset.coe_eq_coe.mp (Multiset.sort_eq (r := (· ≤ ·)) (a ::ₘ {b}))
  have hpair : l.Pairwise (· ≤ ·) := Multiset.pairwise_sort (r := (· ≤ ·)) (a ::ₘ {b})
  exact hperm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₁ h₂) hpair (by simp [hab])

/-- The ascending part-size list of `pawCographGreedyPartition` is `[1, 3]`. -/
@[simp]
theorem sortedSizesAsc_pawCographGreedyPartition :
    pawCographGreedyPartition.sortedSizesAsc = [1, 3] := by
  rw [CliquePartition.sortedSizesAsc_def]
  have hval : pawCographGreedyPartition.parts.val =
      ({2} : Finset (Fin 4)) ::ₘ {({0, 1, 3} : Finset (Fin 4))} :=
    Finset.insert_val_of_notMem (by simp only [Finset.mem_singleton]; decide)
  rw [hval, Multiset.map_cons, Multiset.map_singleton]
  have hc1 : ({2} : Finset (Fin 4)).card = 1 := by decide
  have hc2 : ({0, 1, 3} : Finset (Fin 4)).card = 3 := by decide
  rw [hc1, hc2]
  exact sort_pair_eq (by decide)

/-- The ascending part-size list of `pawCographTwoPairsPartition` is `[2, 2]`. -/
@[simp]
theorem sortedSizesAsc_pawCographTwoPairsPartition :
    pawCographTwoPairsPartition.sortedSizesAsc = [2, 2] := by
  rw [CliquePartition.sortedSizesAsc_def]
  have hval : pawCographTwoPairsPartition.parts.val =
      ({0, 1} : Finset (Fin 4)) ::ₘ {({2, 3} : Finset (Fin 4))} :=
    Finset.insert_val_of_notMem (by simp only [Finset.mem_singleton]; decide)
  rw [hval, Multiset.map_cons, Multiset.map_singleton]
  have hc1 : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
  have hc2 : ({2, 3} : Finset (Fin 4)).card = 2 := by decide
  rw [hc1, hc2]
  exact sort_pair_eq (by decide)

/-- In ascending part-size order (`[1, 3]` vs `[2, 2]`), `pawCographGreedyPartition` has prefix
sums bounded above by those of `pawCographTwoPairsPartition` (`1 ≤ 2` and `1 + 3 ≤ 2 + 2`). -/
theorem nonDecreasingLe_pawCographGreedy_twoPairs :
    pawCographGreedyPartition.NonDecreasingLe pawCographTwoPairsPartition := by
  rw [CliquePartition.nonDecreasingLe_iff, sortedSizesAsc_pawCographGreedyPartition,
    sortedSizesAsc_pawCographTwoPairsPartition]
  have hmax : max pawCographGreedyPartition.parts.card
      pawCographTwoPairsPartition.parts.card = 2 := by decide
  rw [hmax]
  intro j hj
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> decide

/-- In ascending part-size order, `pawCographTwoPairsPartition` is not bounded above by
`pawCographGreedyPartition` (`2 > 1` at `j = 1`). -/
theorem not_nonDecreasingLe_pawCographTwoPairs_greedy :
    ¬ pawCographTwoPairsPartition.NonDecreasingLe pawCographGreedyPartition := by
  rw [CliquePartition.nonDecreasingLe_iff, sortedSizesAsc_pawCographGreedyPartition,
    sortedSizesAsc_pawCographTwoPairsPartition]
  intro h
  have h1 : 1 ≤ max pawCographTwoPairsPartition.parts.card
      pawCographGreedyPartition.parts.card := by decide
  exact absurd (h 1 h1) (by decide)

private lemma two_le_parts_card_pawCograph (Q : CliquePartition pawCograph) :
    2 ≤ Q.parts.card := by
  by_contra! hlt
  have hsum : ∑ X ∈ Q.parts, X.card = 4 := Q.sum_card_parts
  rcases (by omega : Q.parts.card = 0 ∨ Q.parts.card = 1) with h0 | h1
  · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty] at hsum
    omega
  · obtain ⟨X, hXeq⟩ := Finset.card_eq_one.mp h1
    rw [hXeq, Finset.sum_singleton] at hsum
    have hXuniv : X = Finset.univ := Finset.eq_univ_of_card X (by simpa using hsum)
    have hXcl : pawCograph.IsClique (X : Set (Fin 4)) :=
      Q.isClique (hXeq ▸ Finset.mem_singleton_self X)
    have hadj : pawCograph.Adj 0 2 := by
      refine hXcl ?_ ?_ (by decide) <;> simp [hXuniv]
    exact (by decide : ¬ pawCograph.Adj 0 2) hadj

private lemma list_sum_take_le (l : List ℕ) (j : ℕ) : (l.take j).sum ≤ l.sum := by
  have h := congrArg List.sum (List.take_append_drop j l)
  rw [List.sum_append] at h
  omega

/-- Every clique partition of `pawCograph` is bounded above by `pawCographTwoPairsPartition` under
the literal ascending-order prefix-sum comparison `NonDecreasingLe`. -/
theorem forall_nonDecreasingLe_pawCographTwoPairs (Q : CliquePartition pawCograph) :
    Q.NonDecreasingLe pawCographTwoPairsPartition := by
  rw [CliquePartition.nonDecreasingLe_iff, sortedSizesAsc_pawCographTwoPairsPartition]
  intro j _
  have hlen : 2 ≤ Q.sortedSizesAsc.length := by
    rw [Q.sortedSizesAsc_length]
    exact two_le_parts_card_pawCograph Q
  have hsum : Q.sortedSizesAsc.sum = 4 := Q.sortedSizesAsc_sum
  have hpair : Q.sortedSizesAsc.Pairwise (· ≤ ·) := Q.sortedSizesAsc_pairwise
  rcases j with _ | j
  · simp
  · rcases j with _ | j
    · rcases hlist : Q.sortedSizesAsc with _ | ⟨a, _ | ⟨b, rest⟩⟩
      · simp [hlist] at hlen
      · simp [hlist] at hlen
      · rw [hlist] at hsum hpair
        simp only [List.sum_cons] at hsum
        have hab : a ≤ b := (List.pairwise_cons.mp hpair).1 b (List.mem_cons_self ..)
        simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, add_zero]
        omega
    · have htake2 : ([2, 2].take (j + 2)).sum = 4 := by
        simp [List.take_of_length_le (show [2, 2].length ≤ j + 2 by simp)]
      rw [htake2]
      exact (list_sum_take_le Q.sortedSizesAsc (j + 2)).trans hsum.le

/-- `pawCographTwoPairsPartition` is maximal under the literal ascending-order comparison
`NonDecreasingLe`, despite having strictly fewer internal edges than `pawCographGreedyPartition`
(`2 < 3`). -/
theorem isMaximal_nonDecreasingLe_pawCographTwoPairs :
    ∀ Q : CliquePartition pawCograph,
      pawCographTwoPairsPartition.NonDecreasingLe Q →
      Q.NonDecreasingLe pawCographTwoPairsPartition :=
  fun Q _ ↦ forall_nonDecreasingLe_pawCographTwoPairs Q

end PawCographCounterexample

end Papers.arxiv_2505_00922
