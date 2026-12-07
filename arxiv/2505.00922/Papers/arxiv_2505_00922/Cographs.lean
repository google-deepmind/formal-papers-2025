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

public import Papers.arxiv_2505_00922.Greedy
public import Papers.arxiv_2505_00922.Majorization

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Exact Optimality of `Greedy` on Cographs and Counterexamples for Section 4

Formalization of exact optimality of `Greedy` on finite cographs via majorization, the `4`-vertex
paw cograph witness, and an `8`-vertex counterexample showing literal maximality (versus greatest
element) under `CliquePartition.Majorizes` fails in Lemma 4.2, from Galesi, Huynh, Patey, and
Ranjbar (`arXiv:2505.00922v2`, Sec. 1 & 4). All results use standard Lean axioms.

## Main declarations

* `Papers.arxiv_2505_00922.majorizes_of_isGreedyPartition`,
  `Papers.arxiv_2505_00922.isOptimal_of_isGreedyPartition`,
  `Papers.arxiv_2505_00922.majorizes_of_isGreedyCliquePartition`,
  `Papers.arxiv_2505_00922.isOptimal_of_isGreedyCliquePartition`:
  Theorems 4.3 and 1.1: every greedy clique partition of a cograph majorizes all others.
* `Papers.arxiv_2505_00922.isGreedyPartition_pawCographGreedyPartition`,
  `Papers.arxiv_2505_00922.isGreedyCliquePartition_pawCographGreedyPartition`,
  `Papers.arxiv_2505_00922.isOptimal_pawCographGreedyPartition`,
  `Papers.arxiv_2505_00922.optCliquePartitionEdges_pawCograph`:
  greedy optimality witness for `pawCographGreedyPartition` on `pawCograph` (`OPT_CP = 3`).
* `maximalNotOptimalGraph`, `maximalNotOptimalPartition`, `maximalNotOptimalBetterPartition`,
  `edgeCount_maximalNotOptimalPartition`, `edgeCount_maximalNotOptimalBetterPartition`,
  `not_isOptimal_maximalNotOptimalPartition`, `isMaximal_majorizes_maximalNotOptimalPartition`
  (in `Papers.arxiv_2505_00922`): `8`-vertex counterexample showing literal maximality under
  `CliquePartition.Majorizes` fails without a greatest element.

## Source correspondence

* Secs. 1 & 4 (Thms. 1.1, 4.3): `majorizes_of_isGreedyPartition`, `isOptimal_of_isGreedyPartition`,
  `majorizes_of_isGreedyCliquePartition`, `isOptimal_of_isGreedyCliquePartition`.
* Section 4 (lines 353–379, paw witness): `isGreedyPartition_pawCographGreedyPartition`,
  `isGreedyCliquePartition_pawCographGreedyPartition`, `isOptimal_pawCographGreedyPartition`,
  `optCliquePartitionEdges_pawCograph`.
* Section 4 (lines 355–357, Lemma 4.2 counterexample): `maximalNotOptimalGraph`,
  `maximalNotOptimalPartition`, `maximalNotOptimalBetterPartition`,
  `edgeCount_maximalNotOptimalPartition`, `edgeCount_maximalNotOptimalBetterPartition`,
  `not_isOptimal_maximalNotOptimalPartition`, `isMaximal_majorizes_maximalNotOptimalPartition`.

## Formalization notes

* See `Majorization.lean` for the `4`-vertex paw cograph counterexample (Section 4, lines 353–379).
* Under `CliquePartition.Majorizes`, literal maximality in Lemma 4.2 (lines 355–357) fails on
  `maximalNotOptimalGraph`: `maximalNotOptimalPartition` (`[5, 2, 1]`, `11` edges) is maximal, yet
  `maximalNotOptimalBetterPartition` (`[4, 4]`, `12` edges) has more (Thm. 4.3 requires greatest).
-/

public section

namespace Papers.arxiv_2505_00922

open Finset Function SimpleGraph

/-! ### Optimality of `Greedy` on Cographs (Theorems 4.3 and 1.1) -/

section CographHelpers

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

private structure IsCliquePartitionOn (G : SimpleGraph V) (U : Finset V)
    (s : Finset (Finset V)) : Prop where
  nonempty : ∀ ⦃Y : Finset V⦄, Y ∈ s → Y.Nonempty
  pairwiseDisjoint : (s : Set (Finset V)).PairwiseDisjoint id
  biUnion_eq : s.biUnion id = U
  isClique : ∀ ⦃Y : Finset V⦄, Y ∈ s → G.IsClique (Y : Set V)

private lemma IsCliquePartitionOn.subset {U : Finset V} {s : Finset (Finset V)}
    (hs : IsCliquePartitionOn G U s) {Y : Finset V} (hY : Y ∈ s) : Y ⊆ U := fun _ hv ↦
  hs.biUnion_eq ▸ Finset.mem_biUnion.mpr ⟨Y, hY, hv⟩

private lemma isCliquePartitionOn_empty (G : SimpleGraph V) : IsCliquePartitionOn G ∅ ∅ :=
  ⟨fun _ h ↦ (Finset.notMem_empty _ h).elim, by simp, by simp,
    fun _ h ↦ (Finset.notMem_empty _ h).elim⟩

private lemma IsCliquePartitionOn.eq_empty_of_empty {s : Finset (Finset V)}
    (hs : IsCliquePartitionOn G ∅ s) : s = ∅ := by
  by_contra hne; obtain ⟨Y, hYs⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  obtain ⟨v, hvY⟩ := hs.nonempty hYs; exact Finset.notMem_empty v (hs.subset hYs hvY)

private lemma IsCliquePartitionOn.erase {U : Finset V} {s : Finset (Finset V)}
    (hs : IsCliquePartitionOn G U s) {Y : Finset V} (hYs : Y ∈ s) :
    IsCliquePartitionOn G (U \ Y) (s.erase Y) where
  nonempty _ hZ := hs.nonempty (Finset.mem_of_mem_erase hZ)
  pairwiseDisjoint := hs.pairwiseDisjoint.subset (Finset.erase_subset Y s)
  biUnion_eq := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_erase, id_eq, Finset.mem_sdiff]
    refine ⟨fun ⟨Z, ⟨hZY, hZs⟩, hvZ⟩ ↦ ⟨hs.subset hZs hvZ, fun hvY ↦
      Finset.disjoint_left.mp (hs.pairwiseDisjoint hZs hYs hZY) hvZ hvY⟩, fun ⟨hvU, hvY⟩ ↦ ?_⟩
    obtain ⟨Z, hZs, hvZ⟩ := Finset.mem_biUnion.mp (hs.biUnion_eq.symm ▸ hvU)
    exact ⟨Z, ⟨fun hZY ↦ hvY (hZY ▸ hvZ), hZs⟩, hvZ⟩
  isClique _ hZ := hs.isClique (Finset.mem_of_mem_erase hZ)

private lemma IsCliquePartitionOn.union {A B : Finset V} {s₁ s₂ : Finset (Finset V)}
    (hs₁ : IsCliquePartitionOn G A s₁) (hs₂ : IsCliquePartitionOn G B s₂)
    (hdisj : Disjoint A B) :
    IsCliquePartitionOn G (A ∪ B) (s₁ ∪ s₂) ∧ Disjoint s₁ s₂ :=
  ⟨{ nonempty := fun _ hY ↦
      (Finset.mem_union.mp hY).elim (fun h ↦ hs₁.nonempty h) (fun h ↦ hs₂.nonempty h)
     pairwiseDisjoint := fun _ h₁ _ h₂ hne ↦ by
      rcases Finset.mem_union.mp h₁ with h₁A | h₁B <;>
        rcases Finset.mem_union.mp h₂ with h₂A | h₂B
      · exact hs₁.pairwiseDisjoint h₁A h₂A hne
      · exact hdisj.mono (hs₁.subset h₁A) (hs₂.subset h₂B)
      · exact hdisj.symm.mono (hs₂.subset h₁B) (hs₁.subset h₂A)
      · exact hs₂.pairwiseDisjoint h₁B h₂B hne
     biUnion_eq := by rw [Finset.union_biUnion, hs₁.biUnion_eq, hs₂.biUnion_eq]
     isClique := fun _ hY ↦
      (Finset.mem_union.mp hY).elim (fun h ↦ hs₁.isClique h) (fun h ↦ hs₂.isClique h) },
   Finset.disjoint_left.mpr fun Y hY₁ hY₂ ↦ by
    obtain ⟨v, hv⟩ := hs₁.nonempty hY₁
    exact Finset.disjoint_left.mp hdisj (hs₁.subset hY₁ hv) (hs₂.subset hY₂ hv)⟩

private lemma exists_join_combine {A B : Finset V} {s₁ s₂ : Finset (Finset V)}
    (hs₁ : IsCliquePartitionOn G A s₁) (hs₂ : IsCliquePartitionOn G B s₂)
    (hdisj : Disjoint A B) (hadj : ∀ u ∈ A, ∀ v ∈ B, G.Adj u v) :
    ∃ s : Finset (Finset V),
      IsCliquePartitionOn G (A ∪ B) s ∧
        ∀ j : ℕ, finsetTopCardSum s₁ j + finsetTopCardSum s₂ j ≤ finsetTopCardSum s j := by
  induction hcard : s₁.card + s₂.card using Nat.strongRecOn generalizing A B s₁ s₂ with
  | ind n ih =>
    by_cases h1 : s₁.Nonempty
    · by_cases h2 : s₂.Nonempty
      · obtain ⟨Y₁, hY₁s, hY₁max⟩ := exists_max_card_mem h1
        obtain ⟨Y₂, hY₂s, hY₂max⟩ := exists_max_card_mem h2
        have hY₁A : Y₁ ⊆ A := hs₁.subset hY₁s
        have hY₂B : Y₂ ⊆ B := hs₂.subset hY₂s
        have hlt : (s₁.erase Y₁).card + (s₂.erase Y₂).card < n := by
          rw [Finset.card_erase_of_mem hY₁s, Finset.card_erase_of_mem hY₂s]
          have := h1.card_pos; have := h2.card_pos; omega
        obtain ⟨s', hs', hsum'⟩ := ih _ hlt (hs₁.erase hY₁s) (hs₂.erase hY₂s)
          (hdisj.mono sdiff_subset sdiff_subset)
          (fun u hu v hv ↦ hadj u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1) rfl
        have hY₁₂_ne : (Y₁ ∪ Y₂).Nonempty := (hs₁.nonempty hY₁s).mono subset_union_left
        have hY₁₂_cl : G.IsClique ((Y₁ ∪ Y₂ : Finset V) : Set V) := by
          intro u hu v hv hne
          rcases Finset.mem_union.mp hu with hu₁ | hu₂ <;>
            rcases Finset.mem_union.mp hv with hv₁ | hv₂
          · exact hs₁.isClique hY₁s hu₁ hv₁ hne
          · exact hadj u (hY₁A hu₁) v (hY₂B hv₂)
          · exact (hadj v (hY₁A hv₁) u (hY₂B hu₂)).symm
          · exact hs₂.isClique hY₂s hu₂ hv₂ hne
        have hdisj_Y : Disjoint (Y₁ ∪ Y₂) ((A \ Y₁) ∪ (B \ Y₂)) := by
          refine Finset.disjoint_left.mpr fun v hv₁₂ hvAB ↦ ?_
          rcases Finset.mem_union.mp hv₁₂ with hv₁ | hv₂ <;>
            rcases Finset.mem_union.mp hvAB with hvA | hvB
          · exact (Finset.mem_sdiff.mp hvA).2 hv₁
          · exact Finset.disjoint_left.mp hdisj (hY₁A hv₁) (Finset.mem_sdiff.mp hvB).1
          · exact Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mp hvA).1 (hY₂B hv₂)
          · exact (Finset.mem_sdiff.mp hvB).2 hv₂
        have hunion_eq : (Y₁ ∪ Y₂) ∪ ((A \ Y₁) ∪ (B \ Y₂)) = A ∪ B := by
          ext v; have := @hY₁A v; have := @hY₂B v
          simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
        have hnotMem : Y₁ ∪ Y₂ ∉ s' := by
          intro hmem; obtain ⟨v, hv⟩ := hY₁₂_ne
          exact Finset.disjoint_left.mp hdisj_Y hv (hs'.subset hmem hv)
        have hs_ins : IsCliquePartitionOn G (A ∪ B) (insert (Y₁ ∪ Y₂) s') :=
          { nonempty := fun _ hZ ↦
              (Finset.mem_insert.mp hZ).elim (fun h ↦ h ▸ hY₁₂_ne) (fun h ↦ hs'.nonempty h)
            pairwiseDisjoint := by
              rw [Finset.coe_insert]
              exact Set.PairwiseDisjoint.insert hs'.pairwiseDisjoint fun Z hZs _ ↦
                hdisj_Y.mono_right (hs'.subset hZs)
            biUnion_eq := by rw [Finset.biUnion_insert, id_eq, hs'.biUnion_eq, hunion_eq]
            isClique := fun _ hZ ↦
              (Finset.mem_insert.mp hZ).elim (fun h ↦ h ▸ hY₁₂_cl) (fun h ↦ hs'.isClique h) }
        refine ⟨insert (Y₁ ∪ Y₂) s', hs_ins, fun j ↦ ?_⟩
        rcases j with _ | j
        · simp
        · rw [finsetTopCardSum_succ_of_max hY₁s hY₁max j,
            finsetTopCardSum_succ_of_max hY₂s hY₂max j]
          have hcard₁₂ : (Y₁ ∪ Y₂).card = Y₁.card + Y₂.card :=
            Finset.card_union_of_disjoint (hdisj.mono hY₁A hY₂B)
          calc (Y₁.card + finsetTopCardSum (s₁.erase Y₁) j) +
                (Y₂.card + finsetTopCardSum (s₂.erase Y₂) j)
              = (Y₁ ∪ Y₂).card +
                  (finsetTopCardSum (s₁.erase Y₁) j + finsetTopCardSum (s₂.erase Y₂) j) := by omega
            _ ≤ (Y₁ ∪ Y₂).card + finsetTopCardSum s' j :=
                Nat.add_le_add_left (hsum' j) (Y₁ ∪ Y₂).card
            _ ≤ finsetTopCardSum (insert (Y₁ ∪ Y₂) s') (j + 1) :=
                add_finsetTopCardSum_le_insert s' hnotMem j
      · rw [Finset.not_nonempty_iff_eq_empty] at h2; subst h2
        have hB : B = ∅ := by rw [← hs₂.biUnion_eq]; simp
        subst hB; exact ⟨s₁, by simpa using hs₁, fun j ↦ by simp⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at h1; subst h1
      have hA : A = ∅ := by rw [← hs₁.biUnion_eq]; simp
      subst hA; exact ⟨s₂, by simpa using hs₂, fun j ↦ by simp⟩

private lemma IsCliquePartitionOn.restrict_inter {U A : Finset V} {s : Finset (Finset V)}
    (hs : IsCliquePartitionOn G U s) (hAU : A ⊆ U) :
    IsCliquePartitionOn G A ((s.image (· ∩ A)).filter Finset.Nonempty) where
  nonempty _ hZ := (Finset.mem_filter.mp hZ).2
  pairwiseDisjoint _ h₁ _ h₂ hne := by
    obtain ⟨Y₁, hY₁s, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h₁).1
    obtain ⟨Y₂, hY₂s, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h₂).1
    exact (hs.pairwiseDisjoint hY₁s hY₂s (fun hEq ↦ hne (by rw [hEq]))).mono
      Finset.inter_subset_left Finset.inter_subset_left
  biUnion_eq := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image, id_eq]
    refine ⟨fun ⟨_, ⟨⟨Y, _, rfl⟩, _⟩, hv⟩ ↦ (Finset.mem_inter.mp hv).2, fun hvA ↦ ?_⟩
    obtain ⟨Y, hYs, hvY⟩ := Finset.mem_biUnion.mp (hs.biUnion_eq.symm ▸ hAU hvA)
    have hvYA := Finset.mem_inter.mpr ⟨hvY, hvA⟩
    exact ⟨Y ∩ A, ⟨⟨Y, hYs, rfl⟩, ⟨v, hvYA⟩⟩, hvYA⟩
  isClique _ hZ := by
    obtain ⟨Y, hYs, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hZ).1
    exact (hs.isClique hYs).subset (Finset.coe_subset.mpr Finset.inter_subset_left)

private lemma IsCliquePartitionOn.sum_inter_le_finsetTopCardSum {U : Finset V}
    {s : Finset (Finset V)} (hs : IsCliquePartitionOn G U s) (A : Finset V)
    {T : Finset (Finset V)} {j : ℕ} (hTs : T ⊆ s) (hTc : T.card ≤ j) :
    ∑ Y ∈ T, (Y ∩ A).card ≤ finsetTopCardSum ((s.image (· ∩ A)).filter Finset.Nonempty) j := by
  let T' := T.filter (fun Y ↦ (Y ∩ A).Nonempty)
  have hinj : Set.InjOn (· ∩ A) T' := fun Y₁ h₁ Y₂ h₂ hEq ↦ by
    dsimp only at hEq; obtain ⟨hY₁T, v, hv⟩ := Finset.mem_filter.mp h₁; by_contra hne
    exact Finset.disjoint_left.mp (hs.pairwiseDisjoint (hTs hY₁T)
      (hTs (Finset.mem_filter.mp h₂).1) hne)
      (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp (hEq ▸ hv)).1
  have hsum : ∑ Y ∈ T, (Y ∩ A).card = ∑ Z ∈ T'.image (· ∩ A), Z.card := by
    rw [Finset.sum_image hinj]
    refine (Finset.sum_subset (Finset.filter_subset _ T) fun Y hYT hnot ↦ ?_).symm
    have hemp : Y ∩ A = ∅ := by
      by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hYT, Finset.nonempty_iff_ne_empty.mpr hne⟩)
    simp [hemp]
  have hsub : T'.image (· ∩ A) ⊆ (s.image (· ∩ A)).filter Finset.Nonempty := fun Z hZ ↦ by
    obtain ⟨Y, hYT', rfl⟩ := Finset.mem_image.mp hZ
    obtain ⟨hYT, hne⟩ := Finset.mem_filter.mp hYT'
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (hTs hYT), hne⟩
  rw [hsum]
  exact sum_card_le_finsetTopCardSum hsub
    (Finset.card_image_le.trans ((Finset.card_le_card (Finset.filter_subset _ T)).trans hTc))

private lemma clique_subset_or_of_disjointUnion {A B Y : Finset V} (hdisj : Disjoint A B)
    (hYAB : Y ⊆ A ∪ B) (hYcl : G.IsClique (Y : Set V)) (hadj : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) :
    Y ⊆ A ∨ Y ⊆ B := by
  by_contra! hnot; obtain ⟨hnotA, hnotB⟩ := hnot
  have hexA : ∃ u ∈ Y, u ∈ A := by
    by_contra! hall
    exact hnotB fun v hvY ↦ (Finset.mem_union.mp (hYAB hvY)).resolve_left (hall v hvY)
  have hexB : ∃ v ∈ Y, v ∈ B := by
    by_contra! hall
    exact hnotA fun u huY ↦ (Finset.mem_union.mp (hYAB huY)).resolve_right (hall u huY)
  obtain ⟨u, huY, huA⟩ := hexA; obtain ⟨v, hvY, hvB⟩ := hexB
  exact hadj u huA v hvB (hYcl huY hvY fun heq ↦ Finset.disjoint_left.mp hdisj huA (heq ▸ hvB))

private lemma IsCliquePartitionOn.filter_subset_left {U A B : Finset V} {s : Finset (Finset V)}
    (hs : IsCliquePartitionOn G U s) (hdisj : Disjoint A B) (hunion : A ∪ B = U)
    (hadj : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v) :
    IsCliquePartitionOn G A (s.filter (· ⊆ A)) where
  nonempty _ hY := hs.nonempty (Finset.mem_filter.mp hY).1
  pairwiseDisjoint := hs.pairwiseDisjoint.subset (Finset.filter_subset _ s)
  biUnion_eq := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_filter, id_eq]
    refine ⟨fun ⟨_, ⟨_, hYA⟩, hvY⟩ ↦ hYA hvY, fun hvA ↦ ?_⟩
    obtain ⟨Y, hYs, hvY⟩ :=
      Finset.mem_biUnion.mp (hs.biUnion_eq.symm ▸ hunion ▸ Finset.mem_union_left B hvA)
    rcases clique_subset_or_of_disjointUnion hdisj (hunion ▸ hs.subset hYs)
      (hs.isClique hYs) hadj with hYA | hYB
    · exact ⟨Y, ⟨hYs, hYA⟩, hvY⟩
    · exact (Finset.disjoint_left.mp hdisj hvA (hYB hvY)).elim
  isClique _ hY := hs.isClique (Finset.mem_filter.mp hY).1

private lemma IsCliquePartitionOn.disjointUnion_step {U A B X : Finset V}
    {s : Finset (Finset V)} (hs : IsCliquePartitionOn G U s)
    (hdisj : Disjoint A B) (hunion : A ∪ B = U)
    (hadj : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)
    (hXA : X ⊆ A) (hXmax : ∀ Y ⊆ U, G.IsClique (Y : Set V) → Y.card ≤ X.card)
    {s_A' : Finset (Finset V)} (hs_A' : IsCliquePartitionOn G (A \ X) s_A')
    (hsum_A : ∀ j : ℕ,
      finsetTopCardSum (s.filter (· ⊆ A)) (j + 1) ≤ X.card + finsetTopCardSum s_A' j) :
    ∃ s' : Finset (Finset V),
      IsCliquePartitionOn G (U \ X) s' ∧
        ∀ j : ℕ, finsetTopCardSum s (j + 1) ≤ X.card + finsetTopCardSum s' j := by
  have hsplit : ∀ Y ∈ s, Y ⊆ A ∨ Y ⊆ B := fun Y hYs ↦
    clique_subset_or_of_disjointUnion hdisj (hunion ▸ hs.subset hYs) (hs.isClique hYs) hadj
  have hs_B := hs.filter_subset_left hdisj.symm (Finset.union_comm B A ▸ hunion)
    (fun u hu v hv h ↦ hadj v hv u hu h.symm)
  have hunion_UX : (A \ X) ∪ B = U \ X := by
    ext v; simp only [← hunion, Finset.mem_union, Finset.mem_sdiff]
    refine ⟨?_, fun ⟨hv, hvX⟩ ↦ hv.imp (fun hvA ↦ ⟨hvA, hvX⟩) id⟩
    rintro (⟨hvA, hvX⟩ | hvB)
    · exact ⟨Or.inl hvA, hvX⟩
    · exact ⟨Or.inr hvB, fun hvX ↦ Finset.disjoint_left.mp hdisj (hXA hvX) hvB⟩
  obtain ⟨hs', hdisj'⟩ := hs_A'.union hs_B (hdisj.mono_left sdiff_subset)
  refine ⟨s_A' ∪ s.filter (· ⊆ B), hunion_UX ▸ hs',
    fun j ↦ finsetTopCardSum_le_iff.mpr fun T hTs hTc ↦ ?_⟩
  let T_A := T.filter (· ⊆ A); let T_B := T.filter (· ⊆ B)
  have hdisjT : Disjoint T_A T_B := Finset.disjoint_left.mpr fun Y h₁ h₂ ↦ by
    obtain ⟨v, hv⟩ := hs.nonempty (hTs (Finset.mem_filter.mp h₁).1)
    exact Finset.disjoint_left.mp hdisj ((Finset.mem_filter.mp h₁).2 hv)
      ((Finset.mem_filter.mp h₂).2 hv)
  have hunionT : T_A ∪ T_B = T := by
    ext Y; simp only [T_A, T_B, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hYT ↦ (hsplit Y (hTs hYT)).imp (fun h ↦ ⟨hYT, h⟩) (fun h ↦ ⟨hYT, h⟩)⟩
  have hcardT : T_A.card + T_B.card ≤ j + 1 := by
    rw [← Finset.card_union_of_disjoint hdisjT, hunionT]; exact hTc
  rw [← hunionT, Finset.sum_union hdisjT]
  by_cases hTA : T_A.Nonempty
  · have hpos : 1 ≤ T_A.card := hTA.card_pos
    calc (∑ Y ∈ T_A, Y.card) + (∑ Y ∈ T_B, Y.card)
        ≤ finsetTopCardSum (s.filter (· ⊆ A)) ((T_A.card - 1) + 1) +
            finsetTopCardSum (s.filter (· ⊆ B)) T_B.card :=
          Nat.add_le_add
            (sum_card_le_finsetTopCardSum (Finset.filter_subset_filter _ hTs) (by omega))
            (sum_card_le_finsetTopCardSum (Finset.filter_subset_filter _ hTs) le_rfl)
      _ ≤ X.card + finsetTopCardSum s_A' (T_A.card - 1) +
            finsetTopCardSum (s.filter (· ⊆ B)) T_B.card :=
          Nat.add_le_add_right (hsum_A (T_A.card - 1)) _
      _ = X.card + (finsetTopCardSum s_A' (T_A.card - 1) +
            finsetTopCardSum (s.filter (· ⊆ B)) T_B.card) := by omega
      _ ≤ X.card + finsetTopCardSum (s_A' ∪ s.filter (· ⊆ B)) ((T_A.card - 1) + T_B.card) :=
          Nat.add_le_add_left (finsetTopCardSum_add_le_union hdisj' _ _) X.card
      _ ≤ X.card + finsetTopCardSum (s_A' ∪ s.filter (· ⊆ B)) j :=
          Nat.add_le_add_left (finsetTopCardSum_mono _ (by omega)) X.card
  · rw [Finset.not_nonempty_iff_eq_empty.mp hTA, Finset.sum_empty, zero_add]
    by_cases hTB : T_B.Nonempty
    · obtain ⟨Y₀, hY₀⟩ := hTB
      have hY₀s : Y₀ ∈ s := hTs (Finset.mem_filter.mp hY₀).1
      have herase_card : (T_B.erase Y₀).card ≤ j := by
        rw [Finset.card_erase_of_mem hY₀]
        have : T_A.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hTA)
        omega
      rw [← Finset.add_sum_erase T_B Finset.card hY₀]
      exact Nat.add_le_add (hXmax Y₀ (hs.subset hY₀s) (hs.isClique hY₀s))
        (sum_card_le_finsetTopCardSum ((Finset.erase_subset Y₀ T_B).trans
          ((Finset.filter_subset_filter _ hTs).trans subset_union_right)) herase_card)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hTB, Finset.sum_empty]; exact Nat.zero_le _

private lemma join_inter_max_left {U A B X : Finset V}
    (hAU : A ⊆ U) (hXU : X ⊆ U) (hdisj : Disjoint A B)
    (hadj : ∀ u ∈ A, ∀ v ∈ B, G.Adj u v) (hXcl : G.IsClique (X : Set V))
    (hXmax : ∀ Y ⊆ U, G.IsClique (Y : Set V) → Y.card ≤ X.card)
    (hX_card : X.card = (X ∩ A).card + (X ∩ B).card) :
    ∀ Y ⊆ A, G.IsClique (Y : Set V) → Y.card ≤ (X ∩ A).card := by
  intro Y hYA hYcl
  have hXB_cl : G.IsClique ((X ∩ B : Finset V) : Set V) :=
    hXcl.subset (Finset.coe_subset.mpr inter_subset_left)
  have hYXB_cl : G.IsClique ((Y ∪ (X ∩ B) : Finset V) : Set V) := by
    intro u hu v hv hne
    rcases Finset.mem_union.mp hu with huY | huB <;>
      rcases Finset.mem_union.mp hv with hvY | hvB
    · exact hYcl huY hvY hne
    · exact hadj u (hYA huY) v (Finset.mem_inter.mp hvB).2
    · exact (hadj v (hYA hvY) u (Finset.mem_inter.mp huB).2).symm
    · exact hXB_cl huB hvB hne
  have hle := hXmax (Y ∪ (X ∩ B))
    (Finset.union_subset (hYA.trans hAU) (inter_subset_left.trans hXU)) hYXB_cl
  rw [Finset.card_union_of_disjoint (hdisj.mono hYA inter_subset_right), hX_card] at hle; omega

private lemma map_subtype_partition {U : Finset V} {A' B' : Finset {v : V | v ∈ U}}
    {A B : Finset V} (hA : A = A'.map (Embedding.subtype _)) (hB : B = B'.map (Embedding.subtype _))
    (hAne : A'.Nonempty) (hBne : B'.Nonempty) (hdisj' : Disjoint A' B')
    (huniv' : A' ∪ B' = Finset.univ) :
    Disjoint A B ∧ A ∪ B = U ∧ A ⊆ U ∧ B ⊆ U ∧ A.card < U.card ∧ B.card < U.card := by
  subst hA hB
  have hAU : A'.map (Embedding.subtype _) ⊆ U := fun v hv ↦ by
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hv; exact u.2
  have hBU : B'.map (Embedding.subtype _) ⊆ U := fun v hv ↦ by
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hv; exact u.2
  have hunion : A'.map (Embedding.subtype _) ∪ B'.map (Embedding.subtype _) = U := by
    ext v; simp only [Finset.mem_union, Finset.mem_map, Embedding.coe_subtype]
    refine ⟨fun h ↦ h.elim (fun ⟨u, _, e⟩ ↦ e ▸ u.2) (fun ⟨u, _, e⟩ ↦ e ▸ u.2), fun hv ↦ ?_⟩
    exact (Finset.mem_union.mp (huniv' ▸ Finset.mem_univ (⟨v, hv⟩ : {v | v ∈ U}))).imp
      (fun h ↦ ⟨⟨v, hv⟩, h, rfl⟩) (fun h ↦ ⟨⟨v, hv⟩, h, rfl⟩)
  have hdisj : Disjoint (A'.map (Embedding.subtype _)) (B'.map (Embedding.subtype _)) :=
    (Finset.disjoint_map _).mpr hdisj'
  have hcardAB :
      (A'.map (Embedding.subtype _)).card + (B'.map (Embedding.subtype _)).card = U.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have := (hAne.map (f := Embedding.subtype _)).card_pos
  have := (hBne.map (f := Embedding.subtype _)).card_pos
  exact ⟨hdisj, hunion, hAU, hBU, by omega, by omega⟩

private lemma cograph_exists_sdiff_partition (hG : G.IsCograph) {U X : Finset V}
    {s : Finset (Finset V)} (hs : IsCliquePartitionOn G U s)
    (hXU : X ⊆ U) (hXcl : G.IsClique (X : Set V))
    (hXmax : ∀ Y ⊆ U, G.IsClique (Y : Set V) → Y.card ≤ X.card) :
    ∃ s' : Finset (Finset V),
      IsCliquePartitionOn G (U \ X) s' ∧
        ∀ j : ℕ, finsetTopCardSum s (j + 1) ≤ X.card + finsetTopCardSum s' j := by
  induction hcardU : U.card using Nat.strongRecOn generalizing U X s with
  | ind n ih =>
    by_cases hn2 : 2 ≤ n
    · have hcard_sub : 2 ≤ Fintype.card {v : V | v ∈ U} := by
        have hEq : Fintype.card {v : V | v ∈ U} = n := by
          rw [← hcardU]; exact Fintype.card_of_subtype U (fun _ ↦ Iff.rfl)
        omega
      obtain ⟨A', B', hAB'⟩ :=
        exists_isDisjointUnionPartition_or_isJoinPartition (hG.induce {v : V | v ∈ U}) hcard_sub
      let A : Finset V := A'.map (Embedding.subtype _)
      let B : Finset V := B'.map (Embedding.subtype _)
      rcases hAB' with hdu | hjn
      · obtain ⟨hA'ne, hB'ne, hdisj', huniv', hadj'⟩ := isDisjointUnionPartition_iff.mp hdu
        obtain ⟨hdisj, hunion, hAU, hBU, hcardA, hcardB⟩ :=
          map_subtype_partition rfl rfl hA'ne hB'ne hdisj' huniv'
        have hadj : ∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v := fun u hu v hv ↦ by
          obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
          obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv; exact hadj' u' hu' v' hv'
        rcases clique_subset_or_of_disjointUnion hdisj (by rw [hunion]; exact hXU) hXcl hadj with
          hXA | hXB
        · obtain ⟨s_A', hs_A', hsum_A⟩ := ih A.card (hcardU ▸ hcardA)
            (hs.filter_subset_left hdisj hunion hadj) hXA hXcl
            (fun Y hYA hYcl ↦ hXmax Y (hYA.trans hAU) hYcl) rfl
          exact hs.disjointUnion_step hdisj hunion hadj hXA hXmax hs_A' hsum_A
        · have hadjBA : ∀ u ∈ B, ∀ v ∈ A, ¬ G.Adj u v := fun u hu v hv h ↦ hadj v hv u hu h.symm
          obtain ⟨s_B', hs_B', hsum_B⟩ := ih B.card (hcardU ▸ hcardB)
            (hs.filter_subset_left hdisj.symm (Finset.union_comm B A ▸ hunion) hadjBA) hXB hXcl
            (fun Y hYB hYcl ↦ hXmax Y (hYB.trans hBU) hYcl) rfl
          exact hs.disjointUnion_step hdisj.symm (Finset.union_comm B A ▸ hunion)
            hadjBA hXB hXmax hs_B' hsum_B
      · obtain ⟨hA'ne, hB'ne, hdisj', huniv', hadj'⟩ := isJoinPartition_iff.mp hjn
        obtain ⟨hdisj, hunion, hAU, hBU, hcardA, hcardB⟩ :=
          map_subtype_partition rfl rfl hA'ne hB'ne hdisj' huniv'
        have hadj : ∀ u ∈ A, ∀ v ∈ B, G.Adj u v := fun u hu v hv ↦ by
          obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
          obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv; exact hadj' u' hu' v' hv'
        have hX_eq : (X ∩ A) ∪ (X ∩ B) = X := by
          rw [← Finset.inter_union_distrib_left, hunion, Finset.inter_eq_left.mpr hXU]
        have hX_card : X.card = (X ∩ A).card + (X ∩ B).card := by
          rw [← Finset.card_union_of_disjoint
            (hdisj.mono inter_subset_right inter_subset_right), hX_eq]
        obtain ⟨s_A', hs_A', hsum_A⟩ := ih A.card (hcardU ▸ hcardA) (hs.restrict_inter hAU)
          inter_subset_right (hXcl.subset (Finset.coe_subset.mpr inter_subset_left))
          (join_inter_max_left hAU hXU hdisj hadj hXcl hXmax hX_card) rfl
        obtain ⟨s_B', hs_B', hsum_B⟩ := ih B.card (hcardU ▸ hcardB) (hs.restrict_inter hBU)
          inter_subset_right (hXcl.subset (Finset.coe_subset.mpr inter_subset_left))
          (join_inter_max_left hBU hXU hdisj.symm
            (fun u hu v hv ↦ (hadj v hv u hu).symm) hXcl hXmax
            (by dsimp only [A, B] at hX_card ⊢; omega)) rfl
        obtain ⟨s', hs', hcomb⟩ := exists_join_combine hs_A' hs_B'
          (hdisj.mono sdiff_subset sdiff_subset)
          (fun u hu v hv ↦ hadj u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1)
        have hunion_UX : (A \ (X ∩ A)) ∪ (B \ (X ∩ B)) = U \ X := by
          ext v; simp only [← hunion, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
        refine ⟨s', hunion_UX ▸ hs', fun j ↦ finsetTopCardSum_le_iff.mpr fun T hTs hTc ↦ ?_⟩
        have hTsplit : ∑ Y ∈ T, Y.card =
            (∑ Y ∈ T, (Y ∩ A).card) + (∑ Y ∈ T, (Y ∩ B).card) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun Y hYT ↦ ?_
          have hYeq : (Y ∩ A) ∪ (Y ∩ B) = Y := by
            rw [← Finset.inter_union_distrib_left, hunion,
              Finset.inter_eq_left.mpr (hs.subset (hTs hYT))]
          rw [← Finset.card_union_of_disjoint
            (hdisj.mono inter_subset_right inter_subset_right), hYeq]
        rw [hTsplit]
        calc (∑ Y ∈ T, (Y ∩ A).card) + (∑ Y ∈ T, (Y ∩ B).card)
            ≤ finsetTopCardSum ((s.image (· ∩ A)).filter Finset.Nonempty) (j + 1) +
                finsetTopCardSum ((s.image (· ∩ B)).filter Finset.Nonempty) (j + 1) :=
              Nat.add_le_add (hs.sum_inter_le_finsetTopCardSum A hTs hTc)
                (hs.sum_inter_le_finsetTopCardSum B hTs hTc)
          _ ≤ ((X ∩ A).card + finsetTopCardSum s_A' j) +
                ((X ∩ B).card + finsetTopCardSum s_B' j) :=
              Nat.add_le_add (hsum_A j) (hsum_B j)
          _ = X.card + (finsetTopCardSum s_A' j + finsetTopCardSum s_B' j) := by omega
          _ ≤ X.card + finsetTopCardSum s' j := Nat.add_le_add_left (hcomb j) X.card
    · have hn1 : U.card ≤ 1 := by omega
      by_cases hU : U.Nonempty
      · obtain ⟨v, hvU⟩ := hU
        have h1 : 1 ≤ X.card := by
          have : ({v} : Finset V).card = 1 := Finset.card_singleton v
          rw [← this]; exact hXmax {v} (Finset.singleton_subset_iff.mpr hvU) (by simp)
        have hXeq : X = U := Finset.eq_of_subset_of_card_le hXU (by omega)
        subst hXeq
        refine ⟨∅, by simpa using isCliquePartitionOn_empty G,
          fun j ↦ finsetTopCardSum_le_iff.mpr fun T hTs _ ↦ ?_⟩
        have hsumU : ∑ Y ∈ s, Y.card = X.card := by
          rw [← hs.biUnion_eq, Finset.card_biUnion (fun _ h₁ _ h₂ hne ↦
            hs.pairwiseDisjoint h₁ h₂ hne)]; rfl
        have hle := Finset.sum_le_sum_of_subset (f := Finset.card) hTs; omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hU; subst hU
        rw [Finset.subset_empty.mp hXU, hs.eq_empty_of_empty]
        exact ⟨∅, by simpa using isCliquePartitionOn_empty G, fun _ ↦ by simp⟩

private lemma cograph_topSizesSum_succ_le [Fintype V] (hG : G.IsCograph) {X : Finset V}
    (hX : G.IsMaximumClique X) (Q : CliquePartition G) (j : ℕ) :
    ∃ Q' : CliquePartition (G.induce {v : V | v ∉ X}),
      Q.topSizesSum (j + 1) ≤ X.card + Q'.topSizesSum j := by
  obtain ⟨s', hs', hsum⟩ := cograph_exists_sdiff_partition hG
    ⟨Q.nonempty, Q.pairwiseDisjoint, Q.biUnion_eq_univ, Q.isClique⟩
    (Finset.subset_univ X) hX.isClique (fun Y _ hY ↦ hX.maximum Y hY)
  have hsub : ∀ Y ∈ s', ∀ v ∈ Y, v ∉ X := fun Y hY v hv ↦
    (Finset.mem_sdiff.mp (hs'.subset hY hv)).2
  let Q' : CliquePartition (G.induce {v : V | v ∉ X}) :=
    { parts := s'.image (fun Y ↦ Y.subtype (· ∉ X))
      nonempty := fun Z hZ ↦ by
        obtain ⟨Y, hYs', rfl⟩ := Finset.mem_image.mp hZ
        obtain ⟨v, hvY⟩ := hs'.nonempty hYs'
        exact ⟨⟨v, hsub Y hYs' v hvY⟩, Finset.mem_subtype.mpr hvY⟩
      pairwiseDisjoint := fun Z₁ h₁ Z₂ h₂ hne ↦ by
        obtain ⟨Y₁, hY₁, rfl⟩ := Finset.mem_image.mp h₁
        obtain ⟨Y₂, hY₂, rfl⟩ := Finset.mem_image.mp h₂
        refine Finset.disjoint_left.mpr fun ⟨v, _⟩ hv₁ hv₂ ↦ hne ?_
        dsimp only [id_eq] at hv₁ hv₂; rw [Finset.mem_subtype] at hv₁ hv₂
        have hYeq : Y₁ = Y₂ := by
          by_contra hYne
          exact Finset.disjoint_left.mp (hs'.pairwiseDisjoint hY₁ hY₂ hYne) hv₁ hv₂
        rw [hYeq]
      biUnion_eq_univ := by
        ext ⟨v, hvX⟩; simp only [Finset.mem_biUnion, Finset.mem_image, id_eq, Finset.mem_univ,
          iff_true]
        obtain ⟨Y, hYs', hvY⟩ := Finset.mem_biUnion.mp
          (hs'.biUnion_eq.symm ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvX⟩)
        exact ⟨Y.subtype (· ∉ X), ⟨Y, hYs', rfl⟩, Finset.mem_subtype.mpr hvY⟩
      isClique := fun Z hZ ↦ by
        obtain ⟨Y, hYs', rfl⟩ := Finset.mem_image.mp hZ
        intro ⟨u, _⟩ hu ⟨v, _⟩ hv hne
        rw [Finset.mem_coe, Finset.mem_subtype] at hu hv
        exact hs'.isClique hYs' hu hv (fun heq ↦ hne (Subtype.ext heq)) }
  rw [Q.topSizesSum_def]
  refine ⟨Q', (hsum j).trans (Nat.add_le_add_left ?_ X.card)⟩
  rw [Q'.topSizesSum_def]
  refine finsetTopCardSum_le_iff.mpr fun T hTs' hTc ↦ ?_
  have hinj : Set.InjOn (fun Y : Finset V ↦ Y.subtype (· ∉ X)) T := by
    intro Y₁ h₁ Y₂ h₂ hEq; dsimp only at hEq; ext v
    refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
    · have hv' : (⟨v, hsub Y₁ (hTs' h₁) v hv⟩ : {v : V | v ∉ X}) ∈ Y₁.subtype (· ∉ X) :=
        Finset.mem_subtype.mpr hv
      rw [hEq, Finset.mem_subtype] at hv'; exact hv'
    · have hv' : (⟨v, hsub Y₂ (hTs' h₂) v hv⟩ : {v : V | v ∉ X}) ∈ Y₂.subtype (· ∉ X) :=
        Finset.mem_subtype.mpr hv
      rw [← hEq, Finset.mem_subtype] at hv'; exact hv'
  have hsumT : ∑ Z ∈ T.image (fun Y ↦ Y.subtype (· ∉ X)), Z.card = ∑ Y ∈ T, Y.card := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun Y hYT ↦ ?_
    conv_rhs => rw [← Finset.subtype_map_of_mem (hsub Y (hTs' hYT)), Finset.card_map]
  rw [← hsumT]
  exact sum_card_le_finsetTopCardSum (Finset.image_subset_image hTs')
    (Finset.card_image_le.trans hTc)

end CographHelpers

section CographOptimality

/-- On a cograph `G`, every greedy clique partition `P` (`IsGreedyPartition G P`) majorizes every
clique partition `Q` of `G` (Theorem 4.3). -/
theorem majorizes_of_isGreedyPartition {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsCograph) {P : CliquePartition G}
    (hP : IsGreedyPartition G P) (Q : CliquePartition G) :
    P.Majorizes Q := by
  induction hP with
  | @empty W _ _ H _ P =>
    rw [CliquePartition.majorizes_iff]; intro j
    have hle := Q.topSizesSum_le_card_univ j
    have hcard : Fintype.card W = 0 := Fintype.card_eq_zero
    omega
  | @cons W _ _ H _ X hX P' _ ih =>
    rw [CliquePartition.majorizes_iff]; rintro (_ | j)
    · simp
    · obtain ⟨Q', hQ'⟩ := cograph_topSizesSum_succ_le hG hX Q j
      rw [CliquePartition.topSizesSum_cons_of_isMaximumClique hX P' j]
      have hih := CliquePartition.majorizes_iff.mp (ih (hG.induce _) Q') j
      exact hQ'.trans (Nat.add_le_add_left hih X.card)

/-- On a cograph `G`, every greedy clique partition `P` is optimal (maximizes internal edges and
minimizes deleted edges; Theorem 1.1 and Theorem 4.3). -/
theorem isOptimal_of_isGreedyPartition {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsCograph) {P : CliquePartition G}
    (hP : IsGreedyPartition G P) :
    P.IsOptimal :=
  CliquePartition.isOptimal_of_forall_majorizes (majorizes_of_isGreedyPartition hG hP)

/-- On a cograph `G`, the clique partition induced by any canonical ordered greedy clique
partition `L` (`SimpleGraph.IsGreedyCliquePartition`) majorizes every clique partition `Q` of
`G`. -/
theorem majorizes_of_isGreedyCliquePartition {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsCograph) {L : List (Finset V)}
    (hL : G.IsGreedyCliquePartition L) (Q : CliquePartition G) :
    (toCliquePartition hL).Majorizes Q :=
  majorizes_of_isGreedyPartition hG (isGreedyPartition_toCliquePartition hL) Q

/-- On a cograph `G`, the clique partition induced by any canonical ordered greedy clique
partition `L` (`SimpleGraph.IsGreedyCliquePartition`) is optimal. -/
theorem isOptimal_of_isGreedyCliquePartition {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.IsCograph) {L : List (Finset V)}
    (hL : G.IsGreedyCliquePartition L) :
    (toCliquePartition hL).IsOptimal :=
  isOptimal_of_isGreedyPartition hG (isGreedyPartition_toCliquePartition hL)

end CographOptimality

/-! ### Paw Cograph Greedy Witness -/

section PawCographGreedyWitness

/-- `pawCographGreedyPartition` arises from the canonical ordered greedy clique partition
`[{0, 1, 3}, {2}]` of `pawCograph`. -/
theorem isGreedyCliquePartition_pawCographGreedyPartition :
    ∃ L : List (Finset (Fin 4)),
      pawCograph.IsGreedyCliquePartition L ∧ pawCographGreedyPartition.parts = L.toFinset := by
  refine ⟨[{0, 1, 3}, {2}], ⟨?_, ?_, ?_, ?_, ?_⟩, by decide⟩
  · intro A hA
    rcases List.mem_cons.mp hA with rfl | hA
    · decide
    · rw [List.mem_singleton.mp hA]; decide
  · intro A hA
    rcases List.mem_cons.mp hA with rfl | hA
    · decide
    · rw [List.mem_singleton.mp hA]; decide
  · decide
  · intro v; fin_cases v <;> decide
  · intro i C hdisj hC
    fin_cases i
    · have hmax : ∀ t : Finset (Fin 4),
          (∀ u ∈ t, ∀ v ∈ t, u ≠ v → pawCograph.Adj u v) → t.card ≤ 3 := by decide
      exact hmax C fun u hu v hv hne ↦ hC hu hv hne
    · have hdj : Disjoint C ({0, 1, 3} : Finset (Fin 4)) := by
        simpa using hdisj ⟨0, by decide⟩ (by decide)
      have hsub : C ⊆ ({2} : Finset (Fin 4)) := fun x hx ↦ by
        have hx' := Finset.disjoint_left.mp hdj hx
        fin_cases x <;> simp at hx' ⊢
      exact (Finset.card_le_card hsub).trans (by decide)

/-- `pawCographGreedyPartition` is a greedy clique partition of `pawCograph`. -/
theorem isGreedyPartition_pawCographGreedyPartition :
    IsGreedyPartition pawCograph pawCographGreedyPartition :=
  (isGreedyPartition_iff_exists_isGreedyCliquePartition pawCographGreedyPartition).mpr
    isGreedyCliquePartition_pawCographGreedyPartition

/-- `pawCographGreedyPartition` is an optimal clique partition of `pawCograph`. -/
theorem isOptimal_pawCographGreedyPartition : pawCographGreedyPartition.IsOptimal :=
  isOptimal_of_isGreedyPartition isCograph_pawCograph
    isGreedyPartition_pawCographGreedyPartition

/-- The optimal clique partition of `pawCograph` has `3` internal edges. -/
theorem optCliquePartitionEdges_pawCograph : optCliquePartitionEdges pawCograph = 3 := by
  rw [← pawCographGreedyPartition.isOptimal_iff.mp isOptimal_pawCographGreedyPartition,
    edgeCount_pawCographGreedyPartition]

end PawCographGreedyWitness

/-! ### Maximal-vs-Maximum Counterexample for Lemma 4.2 -/

section MaximalNotOptimalCounterexample

/-- The `8`-vertex graph formed as the union of `{0, 1, 2, 3, 4}`, `{0, 1, 5, 6}`, and
`{2, 3, 4, 7}`. -/
@[expose] def maximalNotOptimalGraph : SimpleGraph (Fin 8) where
  Adj u v := u ≠ v ∧ ((u.val < 5 ∧ v.val < 5) ∨
    ((u.val ≤ 1 ∨ u.val = 5 ∨ u.val = 6) ∧ (v.val ≤ 1 ∨ v.val = 5 ∨ v.val = 6)) ∨
    ((u.val = 2 ∨ u.val = 3 ∨ u.val = 4 ∨ u.val = 7) ∧
      (v.val = 2 ∨ v.val = 3 ∨ v.val = 4 ∨ v.val = 7)))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.elim (fun ⟨a, b⟩ ↦ Or.inl ⟨b, a⟩)
    (fun h ↦ Or.inr (h.elim (fun ⟨a, b⟩ ↦ Or.inl ⟨b, a⟩) (fun ⟨a, b⟩ ↦ Or.inr ⟨b, a⟩)))⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Decidability of adjacency in `maximalNotOptimalGraph`. -/
instance instDecidableRelMaximalNotOptimalGraphAdj : DecidableRel maximalNotOptimalGraph.Adj :=
  fun _ _ ↦ by dsimp only [maximalNotOptimalGraph]; infer_instance

/-- The clique partition `{{0, 1, 2, 3, 4}, {5, 6}, {7}}` of `maximalNotOptimalGraph` (`[5, 2, 1]`,
`11` edges). -/
@[expose] def maximalNotOptimalPartition : CliquePartition maximalNotOptimalGraph where
  parts := {{0, 1, 2, 3, 4}, {5, 6}, {7}}
  nonempty := by simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]; simp
  pairwiseDisjoint := by simp only [Finset.coe_insert, Finset.coe_singleton,
    Set.pairwiseDisjoint_insert, Set.pairwiseDisjoint_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff, ne_eq, forall_eq_or_imp, forall_eq, true_and]; decide
  biUnion_eq_univ := by decide
  isClique := by
    have h5 : ∀ x ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)), x.val < 5 := by decide
    have h56 : ∀ x ∈ ({5, 6} : Finset (Fin 8)), x.val ≤ 1 ∨ x.val = 5 ∨ x.val = 6 := by decide
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    refine ⟨fun _ hu _ hv h ↦ ⟨h, Or.inl ⟨h5 _ hu, h5 _ hv⟩⟩,
      fun _ hu _ hv h ↦ ⟨h, Or.inr (Or.inl ⟨h56 _ hu, h56 _ hv⟩)⟩,
      fun _ hu _ hv h ↦ (h (by simp at hu hv; exact hu.trans hv.symm)).elim⟩

/-- `maximalNotOptimalPartition` has `11` internal edges. -/
@[simp] theorem edgeCount_maximalNotOptimalPartition :
    maximalNotOptimalPartition.edgeCount = 11 := by decide

/-- The clique partition `{{0, 1, 5, 6}, {2, 3, 4, 7}}` of `maximalNotOptimalGraph` (`[4, 4]`,
`12` edges). -/
@[expose] def maximalNotOptimalBetterPartition : CliquePartition maximalNotOptimalGraph where
  parts := {{0, 1, 5, 6}, {2, 3, 4, 7}}
  nonempty := by simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]; simp
  pairwiseDisjoint := by simp only [Finset.coe_insert, Finset.coe_singleton,
    Set.pairwiseDisjoint_insert, Set.pairwiseDisjoint_singleton, Set.mem_singleton_iff,
    ne_eq, forall_eq, true_and]; decide
  biUnion_eq_univ := by decide
  isClique := by
    have h1 : ∀ x ∈ ({0, 1, 5, 6} : Finset (Fin 8)), x.val ≤ 1 ∨ x.val = 5 ∨ x.val = 6 := by decide
    have h2 : ∀ x ∈ ({2, 3, 4, 7} : Finset (Fin 8)),
        x.val = 2 ∨ x.val = 3 ∨ x.val = 4 ∨ x.val = 7 := by decide
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    exact ⟨fun _ hu _ hv h ↦ ⟨h, Or.inr (Or.inl ⟨h1 _ hu, h1 _ hv⟩)⟩,
      fun _ hu _ hv h ↦ ⟨h, Or.inr (Or.inr ⟨h2 _ hu, h2 _ hv⟩)⟩⟩

/-- `maximalNotOptimalBetterPartition` has `12` internal edges. -/
@[simp] theorem edgeCount_maximalNotOptimalBetterPartition :
    maximalNotOptimalBetterPartition.edgeCount = 12 := by decide

/-- `maximalNotOptimalPartition` is not optimal (`11 < 12`). -/
theorem not_isOptimal_maximalNotOptimalPartition : ¬ maximalNotOptimalPartition.IsOptimal := by
  rw [CliquePartition.isOptimal_iff_forall_le]; push Not
  exact ⟨maximalNotOptimalBetterPartition, by
    rw [edgeCount_maximalNotOptimalPartition, edgeCount_maximalNotOptimalBetterPartition]; omega⟩

private lemma clique_eq_k5_of_five_le {X : Finset (Fin 8)}
    (hX : maximalNotOptimalGraph.IsClique (X : Set (Fin 8))) (hcard : 5 ≤ X.card) :
    X = {0, 1, 2, 3, 4} := by
  have h567 : ∀ v ∈ ({5, 6, 7} : Finset (Fin 8)), v ∉ X := fun v hv hvX ↦ by
    let S : Finset (Fin 8) := if v = 7 then {2, 3, 4, 7} else {0, 1, 5, 6}
    have hnb : ∀ w : Fin 8, w = v ∨ maximalNotOptimalGraph.Adj v w → w ∈ S := by
      fin_cases v <;> simp at hv <;> decide
    have : S.card ≤ 4 := by fin_cases v <;> simp at hv <;> decide
    have := Finset.card_le_card fun w hw ↦
      hnb w (if hwv : w = v then Or.inl hwv else Or.inr (hX hvX hw (Ne.symm hwv)))
    omega
  exact Finset.eq_of_subset_of_card_le (fun u hu ↦ by
    fin_cases u <;> first | decide | exact absurd hu (h567 _ (by decide))) (by simpa using hcard)

/-- `maximalNotOptimalPartition` is maximal under `CliquePartition.Majorizes`. -/
theorem isMaximal_majorizes_maximalNotOptimalPartition :
    ∀ Q : CliquePartition maximalNotOptimalGraph, Q.Majorizes maximalNotOptimalPartition →
      maximalNotOptimalPartition.Majorizes Q := fun Q hQ ↦ by
  have hk5c : ({0, 1, 2, 3, 4} : Finset (Fin 8)).card = 5 := by decide
  have h5p : 5 ≤ maximalNotOptimalPartition.topSizesSum 1 := by
    simpa [hk5c] using
      maximalNotOptimalPartition.le_topSizesSum (S := {{0, 1, 2, 3, 4}}) (by decide) (by decide)
  have hs7 : ∑ X ∈ ({{0, 1, 2, 3, 4}, {5, 6}} : Finset (Finset (Fin 8))), X.card = 7 := by decide
  have h7p : 7 ≤ maximalNotOptimalPartition.topSizesSum 2 := hs7 ▸
    maximalNotOptimalPartition.le_topSizesSum (S := {{0, 1, 2, 3, 4}, {5, 6}})
      (by decide) (by decide)
  obtain ⟨S₁, hS₁Q, hS₁c, hS₁sum⟩ := Q.exists_subset_sum_eq_topSizesSum 1
  have hQ1 : 5 ≤ ∑ X ∈ S₁, X.card :=
    hS₁sum.symm ▸ h5p.trans ((CliquePartition.majorizes_iff.mp hQ) 1)
  obtain ⟨X₀, rfl⟩ := Finset.card_eq_one.mp (show S₁.card = 1 by
    by_contra h; have : S₁ = ∅ := Finset.card_eq_zero.mp (by omega); simp [this] at hQ1)
  have hX₀ : X₀ ∈ Q.parts := hS₁Q (Finset.mem_singleton_self X₀)
  have hk5Q : ({0, 1, 2, 3, 4} : Finset (Fin 8)) ∈ Q.parts :=
    clique_eq_k5_of_five_le (Q.isClique hX₀) (by simpa using hQ1) ▸ hX₀
  have hle5 : ∀ Y ∈ Q.parts, Y.card ≤ 5 := fun Y hY ↦ by
    by_contra! h5; have := clique_eq_k5_of_five_le (Q.isClique hY) (by omega); subst this; omega
  have hadj7 : ∀ u : Fin 8, maximalNotOptimalGraph.Adj 7 u →
      u ∈ ({0, 1, 2, 3, 4} : Finset (Fin 8)) := by decide
  have hle2 : ∀ Y ∈ Q.parts, Y ≠ {0, 1, 2, 3, 4} → Y.card ≤ 2 := fun Y hY hYne ↦ by
    have hdj := Finset.disjoint_left.mp (Q.pairwiseDisjoint hY hk5Q hYne)
    by_cases h7 : (7 : Fin 8) ∈ Y
    · exact (Finset.card_le_card (t := {7}) fun u hu ↦ Finset.mem_singleton.mpr (by_contra fun h ↦
        hdj hu (hadj7 u (Q.isClique hY h7 hu (Ne.symm h))))).trans (by decide)
    · exact (Finset.card_le_card (t := {5, 6}) fun u hu ↦ by
        have := hdj hu; have : u ≠ 7 := fun h ↦ h7 (h ▸ hu); fin_cases u <;> simp_all).trans
        (by decide)
  rw [CliquePartition.majorizes_iff]; rintro (_ | _ | _ | j)
  · simp
  · exact (Q.topSizesSum_le_iff.mpr fun S hSQ hSc ↦ (Finset.sum_le_sum fun Y hY ↦
      hle5 Y (hSQ hY)).trans (by simpa using Nat.mul_le_mul_right 5 hSc)).trans h5p
  · refine (Q.topSizesSum_le_iff.mpr fun S hSQ hSc ↦ ?_).trans h7p
    have he : ∑ Y ∈ S.erase {0, 1, 2, 3, 4}, Y.card ≤ (S.erase {0, 1, 2, 3, 4}).card * 2 :=
      (Finset.sum_le_sum fun Y hY ↦ hle2 Y (hSQ (Finset.mem_of_mem_erase hY))
        (Finset.ne_of_mem_erase hY)).trans (by simp)
    by_cases hk : ({0, 1, 2, 3, 4} : Finset (Fin 8)) ∈ S
    · rw [← Finset.add_sum_erase S Finset.card hk, hk5c]
      have := Finset.card_erase_of_mem hk; omega
    · rw [Finset.erase_eq_of_notMem hk] at he; omega
  · simpa [maximalNotOptimalPartition.topSizesSum_eq_card_of_le (Nat.le_trans (by decide)
      (Nat.le_add_left 3 j))] using Q.topSizesSum_le_card_univ (j + 3)

end MaximalNotOptimalCounterexample

end Papers.arxiv_2505_00922
