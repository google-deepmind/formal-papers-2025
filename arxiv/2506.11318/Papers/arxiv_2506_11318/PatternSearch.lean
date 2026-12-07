module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Monteiro, Vinicius dos Santos,
   "String Matching with a Dynamic Pattern", arXiv:2506.11318, https://arxiv.org/abs/2506.11318.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Query.BinarySearch
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Card
public import Papers.arxiv_2506_11318.FastRangeSearch
import Mathlib.Order.Interval.Finset.Nat

/-!
# Greedy Occurrence Partition and Pattern Search (`lem:greedy`, Section 5)

This module formalizes Section 5 of Bruno Monteiro and Vinicius dos Santos,
*"String Matching with a Dynamic Pattern"* (`arXiv:2506.11318`):

## Main definitions

* `Papers.arxiv_2506_11318.greedyPartition`: greedy occurrence partition (`lem:greedy`,
  `main.tex:522-529`).
* `Papers.arxiv_2506_11318.greedySearchWithCost`: `O(|P| + |P|_T log |T|)` pattern search
  algorithm combining `srFastFirst` and `extendSuffixRange` (`main.tex:540`).
* `Papers.arxiv_2506_11318.childTable`, `childTableLookup`, `childTableLookupQ`,
  `childTableSearch`, `greedyChildSearch`: `O(log |Σ|)` character extension and
  `O(|P| log |Σ|)` pattern search (both suffix-range and greedy occurrence-partition forms) over
  sorted suffix-tree child tables (`main.tex:542`, `tab:complexities_static`).

## Main results

* `greedyPartition_isOccurrencePartition`, `greedyPartition_length_le_of_weak`,
  `greedyPartition_length_eq_minPartitionSize` (`lem:greedy`, `main.tex:522-525`).
* `greedySearchWithCost_spec`, `greedySearchWithCost_bound` (`main.tex:540`).
* `laminar_card_le`, `distinctSuffixRanges_card_le`: `≤ 2 * |T|` bound on distinct nonempty
  suffix ranges (`main.tex:542`).
* `childTableLookup_eq`, `childTableLookupQ_queries_le`, `childTableSearch_spec`,
  `greedyChildSearch_spec`, `greedyChildSearch_bound` (`main.tex:542`, `tab:complexities_static`).
-/

public section

namespace Papers.arxiv_2506_11318

open Cslib (FreeM)
open Cslib.Algorithms.Lean (lowerBound lowerBound_spec)
open Cslib.Query (lowerBoundQ countQueries_lowerBoundQ_le)

/-! ## Lemma 9: Greedy Partition Optimality and `O(|P| + |P|_T log |T|)` Search -/

section GreedySearch

variable {α : Type*} [LinearOrder α]

/-- Greedy occurrence partition (`lem:greedy`, `main.tex:522-529`):
repeatedly takes the longest occurring prefix of the remaining pattern (or a single character
if the leading character does not occur in `T`). -/
def greedyPartition (T P : List α) : List (List α) :=
  if h : P = [] then
    []
  else
    let g := max 1 (longestOccurringPrefix T P)
    P.take g :: greedyPartition T (P.drop g)
termination_by P.length
decreasing_by
  have hpos : 0 < P.length := List.length_pos_of_ne_nil h
  simp only [List.length_drop]
  omega

/-- `greedyPartition T P` is a valid occurrence partition of `P` with respect to `T`. -/
theorem greedyPartition_isOccurrencePartition (T P : List α) :
    IsOccurrencePartition T P (greedyPartition T P) := by
  fun_induction greedyPartition T P with
  | case1 =>
    exact
      { nonempty := fun _ h => nomatch h
        flatten_eq := rfl
        occurs_or_single := fun _ h => nomatch h
        maximal := fun _ hi => by simp at hi }
  | case2 P hP g ih =>
    have hpos : 0 < P.length := List.length_pos_of_ne_nil hP
    have hg1 : 1 ≤ g := le_max_left 1 _
    have hgle : g ≤ P.length := max_le hpos (longestOccurringPrefix_le T P)
    have htake_ne : P.take g ≠ [] := by
      intro hnil
      have := congrArg List.length hnil
      rw [List.length_take_of_le hgle, List.length_nil] at this
      omega
    have htake_occ : Occurs (P.take g) T ∨ ((P.take g).length = 1 ∧ ¬ Occurs (P.take g) T) := by
      rcases Nat.eq_zero_or_pos (longestOccurringPrefix T P) with h0 | hlp
      · have hg_eq : g = 1 := by dsimp only [g]; omega
        rw [hg_eq]
        right
        refine ⟨List.length_take_of_le hpos, fun hocc => ?_⟩
        have := le_longestOccurringPrefix_of_occurs T P hpos hocc
        omega
      · left
        have hg_eq : g = longestOccurringPrefix T P := by dsimp only [g]; omega
        rw [hg_eq]
        exact occurs_take_longestOccurringPrefix T P hlp
    refine
      { nonempty := fun R hR => by
          rcases List.mem_cons.mp hR with rfl | hR'
          · exact htake_ne
          · exact ih.nonempty R hR'
        flatten_eq := by
          simp only [List.flatten_cons, ih.flatten_eq, List.take_append_drop]
        occurs_or_single := fun R hR => by
          rcases List.mem_cons.mp hR with rfl | hR'
          · exact htake_occ
          · exact ih.occurs_or_single R hR'
        maximal := fun i hi => ?_ }
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ]
      intro hocc
      have hlen_next : 0 < (greedyPartition T (P.drop g)).length := by
        simp only [List.length_cons] at hi; omega
      set Q := (greedyPartition T (P.drop g))[0]'hlen_next
      have hQ_ne : Q ≠ [] := ih.nonempty Q (List.getElem_mem hlen_next)
      have hQ_pre : Q <+: P.drop g := by
        rw [← ih.flatten_eq]
        cases hgp : greedyPartition T (P.drop g) with
        | nil => simp [hgp] at hlen_next
        | cons hd tl =>
          have hQeq : Q = hd := by simp [Q, hgp]
          rw [hQeq, List.flatten_cons]
          exact List.prefix_append hd tl.flatten
      have hpre : P.take g ++ Q <+: P := by
        have := (List.prefix_append_right_inj (P.take g)).mpr hQ_pre
        rwa [List.take_append_drop] at this
      have hlen_gt : g < (P.take g ++ Q).length := by
        have hQp : 0 < Q.length := List.length_pos_of_ne_nil hQ_ne
        simp only [List.length_append, List.length_take_of_le hgle]
        omega
      have htake_eq : P.take (P.take g ++ Q).length = P.take g ++ Q :=
        (List.prefix_iff_eq_take.mp hpre).symm
      have hle_lp := le_longestOccurringPrefix_of_occurs T P hpre.length_le
        (htake_eq.symm ▸ hocc)
      have : g ≥ longestOccurringPrefix T P := le_max_right 1 _
      omega
    | succ i =>
      simp only [List.getElem_cons_succ]
      exact ih.maximal i (by simp only [List.length_cons] at hi; omega)

/-- Helper for Lemma 9: dropping `d` characters from the left of a weak occurrence partition
yields a weak occurrence partition of `(parts.flatten).drop d` with no more pieces. -/
private def dropFromParts (d : ℕ) : List (List α) → List (List α)
  | [] => []
  | Q :: rest =>
    if d = 0 then Q :: rest
    else if Q.length ≤ d then dropFromParts (d - Q.length) rest
    else Q.drop d :: rest

private theorem dropFromParts_spec (T : List α) (d : ℕ) (parts : List (List α))
    (h : IsWeakOccurrencePartition T parts.flatten parts) :
    IsWeakOccurrencePartition T (parts.flatten.drop d) (dropFromParts d parts) ∧
      (dropFromParts d parts).length ≤ parts.length := by
  induction parts generalizing d with
  | nil =>
    exact ⟨{ nonempty := fun _ hm => nomatch hm
             flatten_eq := by simp [dropFromParts]
             occurs_or_single := fun _ hm => nomatch hm }, le_rfl⟩
  | cons Q rest ih =>
    dsimp only [dropFromParts]
    split_ifs with hd hle
    · subst hd
      exact ⟨by simpa only [List.drop_zero] using h, le_rfl⟩
    · have hw : IsWeakOccurrencePartition T rest.flatten rest :=
        { nonempty := fun R hR => h.nonempty R (List.mem_cons_of_mem _ hR)
          flatten_eq := rfl
          occurs_or_single := fun R hR => h.occurs_or_single R (List.mem_cons_of_mem _ hR) }
      obtain ⟨hw', hlen⟩ := ih (d - Q.length) hw
      have hdrop : (Q :: rest).flatten.drop d = rest.flatten.drop (d - Q.length) := by
        simp only [List.flatten_cons, List.drop_append]
        rw [List.drop_eq_nil_of_le hle, List.nil_append]
      rw [hdrop]
      exact ⟨hw', by simp only [List.length_cons]; omega⟩
    · have hQdrop_ne : Q.drop d ≠ [] := by
        intro hnil
        have := congrArg List.length hnil
        rw [List.length_drop, List.length_nil] at this
        omega
      have hQ_occ : Occurs Q T := by
        rcases h.occurs_or_single Q List.mem_cons_self with ho | ⟨h1, _⟩
        · exact ho
        · omega
      have hQdrop_occ : Occurs (Q.drop d) T :=
        hQ_occ.of_suffix hQdrop_ne (List.drop_suffix d Q)
      refine ⟨{
        nonempty := fun R hR => by
          rcases List.mem_cons.mp hR with rfl | hR'
          · exact hQdrop_ne
          · exact h.nonempty R (List.mem_cons_of_mem _ hR')
        flatten_eq := by
          simp only [List.flatten_cons, List.drop_append]
          rw [show d - Q.length = 0 by omega, List.drop_zero]
        occurs_or_single := fun R hR => by
          rcases List.mem_cons.mp hR with rfl | hR'
          · exact Or.inl hQdrop_occ
          · exact h.occurs_or_single R (List.mem_cons_of_mem _ hR')
      }, by simp⟩

/-- **Lemma 9 (strong form)** (`lem:greedy`, `main.tex:522-529`):
the greedy partition has size at most that of any weak occurrence partition of `P`. -/
theorem greedyPartition_length_le_of_weak (T P : List α) {parts : List (List α)}
    (h : IsWeakOccurrencePartition T P parts) :
    (greedyPartition T P).length ≤ parts.length := by
  fun_induction greedyPartition T P generalizing parts with
  | case1 => exact Nat.zero_le _
  | case2 P hP g ih =>
    cases parts with
    | nil =>
      have := h.flatten_eq
      simp only [List.flatten_nil] at this
      exact (hP this.symm).elim
    | cons Q rest =>
      have hQ_le_g : Q.length ≤ g := by
        have hQpre : Q <+: P := by
          rw [← h.flatten_eq, List.flatten_cons]
          exact List.prefix_append Q rest.flatten
        have hQtake : P.take Q.length = Q := (List.prefix_iff_eq_take.mp hQpre).symm
        rcases h.occurs_or_single Q List.mem_cons_self with ho | ⟨h1, _⟩
        · exact (le_longestOccurringPrefix_of_occurs T P hQpre.length_le (hQtake.symm ▸ ho)).trans
            (le_max_right 1 _)
        · rw [h1]; exact le_max_left 1 _
      have hw_rest : IsWeakOccurrencePartition T rest.flatten rest :=
        { nonempty := fun R hR => h.nonempty R (List.mem_cons_of_mem _ hR)
          flatten_eq := rfl
          occurs_or_single := fun R hR => h.occurs_or_single R (List.mem_cons_of_mem _ hR) }
      obtain ⟨hw_drop, hlen_drop⟩ := dropFromParts_spec T (g - Q.length) rest hw_rest
      have hdrop_eq : rest.flatten.drop (g - Q.length) = P.drop g := by
        rw [← h.flatten_eq, List.flatten_cons, List.drop_append,
          List.drop_eq_nil_of_le hQ_le_g, List.nil_append]
      rw [hdrop_eq] at hw_drop
      have hrec := ih hw_drop
      simp only [List.length_cons]
      omega

/-- **Lemma 9** (`lem:greedy`, `main.tex:522-525`):
greedily taking the largest occurring prefix (or single non-occurring character) produces an
occurrence partition of minimum size `|P|_T`. -/
theorem greedyPartition_length_eq_minPartitionSize (T P : List α) :
    (greedyPartition T P).length = minPartitionSize T P := by
  apply le_antisymm
  · obtain ⟨parts, hp, hlen⟩ := exists_minPartitionSize T P
    rw [← hlen]
    exact greedyPartition_length_le_of_weak T P hp.toIsWeakOccurrencePartition
  · exact minPartitionSize_le (greedyPartition_isOccurrencePartition T P)

/-- Section 5 greedy pattern search algorithm (`main.tex:540`):
repeatedly runs `srFastFirst` and `extendSuffixRange` to build the greedy occurrence partition
paired with every piece's suffix range, tracking total step cost. -/
def greedySearchWithCost (T P : List α) : List (List α × (ℕ × ℕ)) × ℕ :=
  match P with
  | [] => ([], 0)
  | c :: cs =>
    let res := srFastFirst T (c :: cs)
    if h0 : res.plcp = 0 then
      let tail := greedySearchWithCost T ((c :: cs).drop 1)
      (((c :: cs).take 1, (0, 0)) :: tail.1, res.cost + 1 + tail.2)
    else
      let sr := extendSuffixRange T res.witnessIdx res.plcp
      let stepCost := res.cost + 2 * (Nat.log 2 T.length + 1)
      let tail := greedySearchWithCost T ((c :: cs).drop res.plcp)
      (((c :: cs).take res.plcp, sr) :: tail.1, stepCost + tail.2)
termination_by P.length
decreasing_by
  · simp only [List.length_drop, List.length_cons]; omega
  · simp only [List.length_drop, List.length_cons]
    have hpos : 0 < (srFastFirst T (c :: cs)).plcp := Nat.pos_of_ne_zero h0
    omega

/-- **Section 5 Pattern Search (correctness)** (`main.tex:540`):
for nonempty `T`, `greedySearchWithCost T P` computes the exact greedy occurrence partition
`greedyPartition T P` together with `suffixRange T Q` for every piece `Q`. -/
theorem greedySearchWithCost_spec (T P : List α) (hT : T ≠ []) :
    (greedySearchWithCost T P).1.map Prod.fst = greedyPartition T P ∧
      ∀ entry ∈ (greedySearchWithCost T P).1, entry.2 = suffixRange T entry.1 := by
  fun_induction greedySearchWithCost T P with
  | case1 =>
    rw [greedyPartition, dite_eq_left rfl]
    exact ⟨rfl, fun _ h => nomatch h⟩
  | case2 c cs res h0 tail ih =>
    have hP : c :: cs ≠ [] := List.cons_ne_nil c cs
    obtain ⟨hplcp, _, _, _, _⟩ := srFastFirst_spec T (c :: cs) hT
    dsimp only [res, tail] at h0 ih ⊢
    have hlp0 : longestOccurringPrefix T (c :: cs) = 0 := hplcp.symm.trans h0
    have hg : max 1 (longestOccurringPrefix T (c :: cs)) = 1 := by omega
    rw [greedyPartition, dite_eq_right hP]
    simp only [hg, List.map_cons]
    refine ⟨congrArg ((c :: cs).take 1 :: ·) ih.1, fun entry hentry => ?_⟩
    rcases List.mem_cons.mp hentry with rfl | hmem
    · symm
      apply suffixRange_eq_zero_of_not_occurs
      intro hocc
      have := le_longestOccurringPrefix_of_occurs T (c :: cs) (List.length_pos_of_ne_nil hP) hocc
      omega
    · exact ih.2 entry hmem
  | case3 c cs res hne sr stepCost tail ih =>
    have hP : c :: cs ≠ [] := List.cons_ne_nil c cs
    obtain ⟨hplcp, hwit_lt, hwit_lcp, _, _⟩ := srFastFirst_spec T (c :: cs) hT
    dsimp only [res, sr, tail] at hne ih ⊢
    have hpos : 0 < longestOccurringPrefix T (c :: cs) := by omega
    have hg : max 1 (longestOccurringPrefix T (c :: cs)) = (srFastFirst T (c :: cs)).plcp := by
      omega
    rw [greedyPartition, dite_eq_right hP]
    simp only [hg, List.map_cons]
    refine ⟨congrArg ((c :: cs).take (srFastFirst T (c :: cs)).plcp :: ·) ih.1,
      fun entry hentry => ?_⟩
    rcases List.mem_cons.mp hentry with rfl | hmem
    · have hle : (srFastFirst T (c :: cs)).plcp ≤ (c :: cs).length :=
        hplcp ▸ longestOccurringPrefix_le T (c :: cs)
      have hlen : ((c :: cs).take (srFastFirst T (c :: cs)).plcp).length =
          (srFastFirst T (c :: cs)).plcp := List.length_take_of_le hle
      rw [getElem!_pos (suffixArray T) (srFastFirst T (c :: cs)).witnessIdx
        (by rw [length_sa]; exact hwit_lt)] at hwit_lcp
      have hpre : (c :: cs).take (srFastFirst T (c :: cs)).plcp <+:
          T.drop ((suffixArray T)[(srFastFirst T (c :: cs)).witnessIdx]'(by
            rw [length_sa]; exact hwit_lt)) := by
        obtain ⟨_, _, htake⟩ := List.le_lcpLen_iff.mp hwit_lcp.ge
        rw [List.prefix_iff_eq_take, hlen]
        exact htake
      have hmain := extendSuffixRange_eq_suffixRange T
        ((c :: cs).take (srFastFirst T (c :: cs)).plcp) hwit_lt hpre
      rwa [hlen] at hmain
    · exact ih.2 entry hmem

/-- **Section 5 Pattern Search (`O(|P| + |P|_T log |T|)` bound)** (`main.tex:540`,
`tab:complexities_static`):
for nonempty `T`, `greedySearchWithCost T P` runs in at most
`3 * |P| + (4 * Nat.log 2 |T| + 6) * |P|_T` steps. -/
theorem greedySearchWithCost_bound (T P : List α) (hT : T ≠ []) :
    (greedySearchWithCost T P).2 ≤
      3 * P.length + (4 * Nat.log 2 T.length + 6) * minPartitionSize T P := by
  rw [← greedyPartition_length_eq_minPartitionSize T P]
  fun_induction greedySearchWithCost T P with
  | case1 => simp [greedyPartition]
  | case2 c cs res h0 tail ih =>
    have hP : c :: cs ≠ [] := List.cons_ne_nil c cs
    obtain ⟨hplcp, _, _, _, _⟩ := srFastFirst_spec T (c :: cs) hT
    have hcost := srFastFirst_cost_le T (c :: cs)
    dsimp only [res, tail] at h0 ih ⊢
    have hlp0 : longestOccurringPrefix T (c :: cs) = 0 := hplcp.symm.trans h0
    have hpos : 0 < (c :: cs).length := List.length_pos_of_ne_nil hP
    have hgp :
        (greedyPartition T (c :: cs)).length =
          (greedyPartition T ((c :: cs).drop 1)).length + 1 := by
      rw [greedyPartition, dite_eq_right hP]
      have hg : max 1 (longestOccurringPrefix T (c :: cs)) = 1 := by omega
      simp [hg]
    rw [List.length_drop] at ih
    rw [hgp, Nat.mul_succ (4 * Nat.log 2 T.length + 6)]
    omega
  | case3 c cs res hne sr stepCost tail ih =>
    have hP : c :: cs ≠ [] := List.cons_ne_nil c cs
    obtain ⟨hplcp, _, _, _, _⟩ := srFastFirst_spec T (c :: cs) hT
    have hcost := srFastFirst_cost_le T (c :: cs)
    dsimp only [res, stepCost, tail] at hne ih ⊢
    have hle : (srFastFirst T (c :: cs)).plcp ≤ (c :: cs).length :=
      hplcp ▸ longestOccurringPrefix_le T (c :: cs)
    have hgp :
        (greedyPartition T (c :: cs)).length =
          (greedyPartition T ((c :: cs).drop (srFastFirst T (c :: cs)).plcp)).length + 1 := by
      rw [greedyPartition, dite_eq_right hP]
      have hg : max 1 (longestOccurringPrefix T (c :: cs)) = (srFastFirst T (c :: cs)).plcp := by
        omega
      simp [hg]
    rw [List.length_drop] at ih
    rw [hgp, Nat.mul_succ (4 * Nat.log 2 T.length + 6)]
    omega

end GreedySearch

/-! ## Section 5: Suffix-Tree Range Count (`O(|T|)`) and `O(|P| log |Σ|)` Child-Table Search -/

section ChildTableSearch

/-- Tight laminar family bound on a nonempty finite set `V`: `|𝒢| + 1 ≤ 2 * |V|`. -/
private theorem laminar_card_add_one_le {β : Type*} (V : Finset β)
    (𝒢 : Finset (Finset β)) (hVne : V.Nonempty)
    (hGne : ∀ A ∈ 𝒢, A.Nonempty) (hGsub : ∀ A ∈ 𝒢, A ⊆ V)
    (hGlam : ∀ A ∈ 𝒢, ∀ B ∈ 𝒢, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A) :
    𝒢.card + 1 ≤ 2 * V.card := by
  classical
  induction hn : V.card using Nat.strong_induction_on generalizing V 𝒢 with
  | ind m ihm =>
    let 𝒢' := 𝒢.erase V
    by_cases hG' : 𝒢' = ∅
    · have hle : 𝒢.card ≤ 1 := by
        by_cases hVin : V ∈ 𝒢
        · have := Finset.card_erase_add_one hVin
          rw [show 𝒢.erase V = ∅ from hG', Finset.card_empty] at this
          omega
        · have : 𝒢 = ∅ := by simpa [𝒢', Finset.erase_eq_of_notMem hVin] using hG'
          simp [this]
      have hVpos : 0 < V.card := Finset.card_pos.mpr hVne
      omega
    · have hG'ne : 𝒢'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hG'
      obtain ⟨K, hK, hKmax⟩ := Finset.exists_max_image 𝒢' Finset.card hG'ne
      have hK_in : K ∈ 𝒢 := Finset.mem_of_mem_erase hK
      have hK_ssub : K ⊂ V :=
        ssubset_iff_subset_ne.mpr ⟨hGsub K hK_in, Finset.ne_of_mem_erase hK⟩
      have hKne : K.Nonempty := hGne K hK_in
      let V₂ := V \ K
      have hV2ne : V₂.Nonempty := Finset.sdiff_nonempty.mpr (not_subset_of_ssubset hK_ssub)
      have hsum : V₂.card + K.card = V.card := Finset.card_sdiff_add_card_eq_card hK_ssub.subset
      have hKpos : 0 < K.card := Finset.card_pos.mpr hKne
      have hV2pos : 0 < V₂.card := Finset.card_pos.mpr hV2ne
      let 𝒢₁ := 𝒢'.filter fun A => A ⊆ K
      let 𝒢₂ := 𝒢'.filter fun A => Disjoint A K
      have hGpart : 𝒢' ⊆ 𝒢₁ ∪ 𝒢₂ := by
        intro A hA
        have hA_in : A ∈ 𝒢 := Finset.mem_of_mem_erase hA
        rcases hGlam A hA_in K hK_in with hdisj | hAK | hKA
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hA, hdisj⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hA, hAK⟩)
        · have hEq : K = A := Finset.eq_of_subset_of_card_le hKA (hKmax A hA)
          exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hA, hEq ▸ Finset.Subset.refl K⟩)
      have ht1 := ihm K.card (by omega) K 𝒢₁ hKne
        (fun A hA => hGne A (Finset.mem_of_mem_erase (Finset.mem_filter.mp hA).1))
        (fun A hA => (Finset.mem_filter.mp hA).2)
        (fun A hA B hB =>
          hGlam A (Finset.mem_of_mem_erase (Finset.mem_filter.mp hA).1)
            B (Finset.mem_of_mem_erase (Finset.mem_filter.mp hB).1))
        rfl
      have ht2 := ihm V₂.card (by omega) V₂ 𝒢₂ hV2ne
        (fun A hA => hGne A (Finset.mem_of_mem_erase (Finset.mem_filter.mp hA).1))
        (fun A hA => Finset.subset_sdiff.mpr
          ⟨hGsub A (Finset.mem_of_mem_erase (Finset.mem_filter.mp hA).1),
            (Finset.mem_filter.mp hA).2⟩)
        (fun A hA B hB =>
          hGlam A (Finset.mem_of_mem_erase (Finset.mem_filter.mp hA).1)
            B (Finset.mem_of_mem_erase (Finset.mem_filter.mp hB).1))
        rfl
      have hGc : 𝒢.card ≤ 𝒢'.card + 1 := by
        dsimp only [𝒢']
        by_cases hVin : V ∈ 𝒢
        · have := Finset.card_erase_add_one hVin; omega
        · rw [Finset.erase_eq_of_notMem hVin]; omega
      have hG'c : 𝒢'.card ≤ 𝒢₁.card + 𝒢₂.card :=
        (Finset.card_le_card hGpart).trans (Finset.card_union_le 𝒢₁ 𝒢₂)
      omega

/-- A laminar family of nonempty subsets of a finite ground set `U` has cardinality at most
`2 * |U|` (standard tree-size bound underlying the `O(|T|)` distinct suffix ranges count at
`main.tex:542`). -/
theorem laminar_card_le {β : Type*} (U : Finset β)
    (ℱ : Finset (Finset β))
    (hne : ∀ A ∈ ℱ, A.Nonempty)
    (hsub : ∀ A ∈ ℱ, A ⊆ U)
    (hlam : ∀ A ∈ ℱ, ∀ B ∈ ℱ, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A) :
    ℱ.card ≤ 2 * U.card := by
  classical
  by_cases hU : U.Nonempty
  · have := laminar_card_add_one_le U ℱ hU hne hsub hlam; omega
  · have hUempty : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU
    have hFempty : ℱ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro A hA
      obtain ⟨x, hx⟩ := hne A hA
      have := hsub A hA hx
      simp [hUempty] at this
    simp [hFempty]

/-- **Section 5 `O(|T|)` Suffix-Range Count** (`main.tex:542`):
every finite collection of distinct nonempty suffix ranges `SR(P, T)` of a text `T` has
cardinality at most `2 * |T|`. -/
theorem distinctSuffixRanges_card_le {α : Type*} [LinearOrder α] (T : List α)
    (pats : Finset (List α)) (hocc : ∀ P ∈ pats, Occurs P T) :
    (pats.image (suffixRange T)).card ≤ 2 * T.length := by
  let toSet : ℕ × ℕ → Finset ℕ := fun r => Finset.Ico r.1 r.2
  have hinj : ∀ r₁ ∈ pats.image (suffixRange T), ∀ r₂ ∈ pats.image (suffixRange T),
      toSet r₁ = toSet r₂ → r₁ = r₂ := by
    intro r₁ hr₁ r₂ hr₂ heq
    obtain ⟨P₁, hP₁, rfl⟩ := Finset.mem_image.mp hr₁
    obtain ⟨P₂, hP₂, rfl⟩ := Finset.mem_image.mp hr₂
    have hlt1 := (occurs_iff_suffixRange_lt T P₁).mp (hocc P₁ hP₁)
    have hlt2 := (occurs_iff_suffixRange_lt T P₂).mp (hocc P₂ hP₂)
    have hm1 : (suffixRange T P₁).1 ∈ toSet (suffixRange T P₂) := by
      rw [← heq]; exact Finset.mem_Ico.mpr ⟨le_rfl, hlt1⟩
    have hm2 : (suffixRange T P₂).1 ∈ toSet (suffixRange T P₁) := by
      rw [heq]; exact Finset.mem_Ico.mpr ⟨le_rfl, hlt2⟩
    have hm3 : (suffixRange T P₁).2 - 1 ∈ toSet (suffixRange T P₂) := by
      rw [← heq]; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hm4 : (suffixRange T P₂).2 - 1 ∈ toSet (suffixRange T P₁) := by
      rw [heq]; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    rw [Finset.mem_Ico] at hm1 hm2 hm3 hm4
    ext <;> omega
  have hcard_eq : (pats.image (suffixRange T)).card =
      ((pats.image (suffixRange T)).image toSet).card :=
    (Finset.card_image_of_injOn fun a ha b hb hab => hinj a ha b hb hab).symm
  rw [hcard_eq]
  have hlam_bound := laminar_card_le (Finset.range T.length)
    ((pats.image (suffixRange T)).image toSet)
    (fun A hA => by
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hr
      exact ⟨(suffixRange T P).1,
        Finset.mem_Ico.mpr ⟨le_rfl, (occurs_iff_suffixRange_lt T P).mp (hocc P hP)⟩⟩)
    (fun A hA => by
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hr
      intro k hk
      rw [Finset.mem_Ico] at hk
      rw [Finset.mem_range]
      have h2 := (suffixRange_spec T P).2.1
      omega)
    (fun A hA B hB => by
      obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨P₁, hP₁, rfl⟩ := Finset.mem_image.mp hr₁
      obtain ⟨r₂, hr₂, rfl⟩ := Finset.mem_image.mp hB
      obtain ⟨P₂, hP₂, rfl⟩ := Finset.mem_image.mp hr₂
      by_cases hdisj : Disjoint (toSet (suffixRange T P₁)) (toSet (suffixRange T P₂))
      · exact Or.inl hdisj
      · right
        rw [Finset.not_disjoint_iff] at hdisj
        obtain ⟨k, hk1, hk2⟩ := hdisj
        rw [Finset.mem_Ico] at hk1 hk2
        have hk : k < T.length := by
          have := (suffixRange_spec T P₁).2.1
          omega
        have hp1 := ((suffixRange_spec T P₁).2.2 k hk).mpr hk1
        have hp2 := ((suffixRange_spec T P₂).2.2 k hk).mpr hk2
        rcases le_total P₁.length P₂.length with hle | hle
        · have hsub12 : P₁ <+: P₂ := by
            have h1 := List.prefix_iff_eq_take.mp hp1
            have h2 := List.prefix_iff_eq_take.mp hp2
            rw [List.prefix_iff_eq_take, h2, List.take_take, Nat.min_eq_left hle, ← h1]
          right
          intro j hj
          rw [Finset.mem_Ico] at hj ⊢
          have hj_lt : j < T.length := by have := (suffixRange_spec T P₂).2.1; omega
          exact ((suffixRange_spec T P₁).2.2 j hj_lt).mp
            (hsub12.trans (((suffixRange_spec T P₂).2.2 j hj_lt).mpr hj))
        · have hsub21 : P₂ <+: P₁ := by
            have h1 := List.prefix_iff_eq_take.mp hp1
            have h2 := List.prefix_iff_eq_take.mp hp2
            rw [List.prefix_iff_eq_take, h1, List.take_take, Nat.min_eq_left hle, ← h2]
          left
          intro j hj
          rw [Finset.mem_Ico] at hj ⊢
          have hj_lt : j < T.length := by have := (suffixRange_spec T P₁).2.1; omega
          exact ((suffixRange_spec T P₂).2.2 j hj_lt).mp
            (hsub21.trans (((suffixRange_spec T P₁).2.2 j hj_lt).mpr hj)))
  simpa only [Finset.card_range] using hlam_bound

/-- Sorted child-transition table for a suffix-tree node corresponding to pattern `P`:
lists `(c, SR(P ++ [c], T))` in strictly increasing order of character `c` for all `c : α` such
that `P ++ [c]` occurs in `T` (`main.tex:542`). -/
def childTable {α : Type*} [LinearOrder α] [Fintype α] (T P : List α) : List (α × (ℕ × ℕ)) :=
  ((Finset.univ : Finset α).sort (· ≤ ·)).filterMap fun c =>
    let sr := suffixRange T (P ++ [c])
    if sr.1 < sr.2 then some (c, sr) else none

/-- The child table has at most `|Σ|` entries (`main.tex:542`). -/
theorem length_childTable_le {α : Type*} [LinearOrder α] [Fintype α] (T P : List α) :
    (childTable T P).length ≤ Fintype.card α := by
  dsimp only [childTable]
  exact (List.length_filterMap_le _ _).trans (by
    rw [Finset.length_sort]
    rfl)

/-- Binary-search lookup of character `c` in a sorted child table `tbl`. -/
def childTableLookup {α : Type*} [LinearOrder α] (tbl : List (α × (ℕ × ℕ))) (c : α) : ℕ × ℕ :=
  let idx := lowerBound (fun i =>
    match tbl[i]? with
    | some e => decide (e.1 < c)
    | none => false) 0 tbl.length
  match tbl[idx]? with
  | some e => if e.1 = c then e.2 else (0, 0)
  | none => (0, 0)

/-- Query-monad version of child-table lookup (`≤ Nat.log 2 |Σ| + 1` comparisons). -/
def childTableLookupQ (tblLen : ℕ) : FreeM Cslib.Query.ProbeQuery ℕ :=
  lowerBoundQ 0 tblLen

/-- **Section 5 Child-Table Lookup (correctness)** (`main.tex:542`):
binary searching `childTable T P` returns `SR(P ++ [c], T)` exactly. -/
theorem childTableLookup_eq {α : Type*} [LinearOrder α] [Fintype α] (T P : List α) (c : α) :
    childTableLookup (childTable T P) c = suffixRange T (P ++ [c]) := by
  set tbl := childTable T P
  have hsort_strict : ((Finset.univ : Finset α).sort (· ≤ ·)).Pairwise (· < ·) := by
    have hle := Finset.pairwise_sort (Finset.univ : Finset α) (· ≤ ·)
    have hnd := Finset.sort_nodup (Finset.univ : Finset α) (· ≤ ·)
    exact (hle.and hnd).imp fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2
  have htbl_strict : tbl.Pairwise (fun a b => a.1 < b.1) := by
    have aux : ∀ (l : List α), l.Pairwise (· < ·) →
        (l.filterMap fun x =>
          let sr := suffixRange T (P ++ [x])
          if sr.1 < sr.2 then some (x, sr) else none).Pairwise (fun a b => a.1 < b.1) := by
      intro l hl
      induction l with
      | nil => simp
      | cons x xs ih =>
        rw [List.pairwise_cons] at hl
        simp only [List.filterMap_cons]
        split_ifs
        · rw [List.pairwise_cons]
          refine ⟨fun e he => ?_, ih hl.2⟩
          obtain ⟨y, hy, hyEq⟩ := List.mem_filterMap.mp he
          split_ifs at hyEq
          obtain rfl := Option.some.inj hyEq
          exact hl.1 y hy
        · exact ih hl.2
    exact aux _ hsort_strict
  have hmono : ∀ i j (hi : i < tbl.length) (hj : j < tbl.length), i ≤ j →
      tbl[i].1 ≤ tbl[j].1 := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (List.pairwise_iff_getElem.mp htbl_strict i j hi hj hlt).le
  have hanti : ∀ m m', 0 ≤ m → m ≤ m' → m' < tbl.length →
      (match tbl[m']? with | some e => decide (e.1 < c) | none => false) = true →
      (match tbl[m]? with | some e => decide (e.1 < c) | none => false) = true := by
    intro m m' _ hmm' hm' ht
    rw [List.getElem?_eq_getElem hm', decide_eq_true_eq] at ht
    rw [List.getElem?_eq_getElem (by omega : m < tbl.length), decide_eq_true_eq]
    exact lt_of_le_of_lt (hmono m m' (by omega) hm' hmm') ht
  have hs := lowerBound_spec (fun i =>
      match tbl[i]? with | some e => decide (e.1 < c) | none => false)
    (lo := 0) (hi := tbl.length) hanti
  set idx := lowerBound (fun i =>
      match tbl[i]? with | some e => decide (e.1 < c) | none => false) 0 tbl.length
  have hmax : max 0 tbl.length = tbl.length := max_eq_right (Nat.zero_le _)
  rw [hmax] at hs
  have hmem_iff : ∀ x r, (x, r) ∈ tbl ↔ r = suffixRange T (P ++ [x]) ∧ r.1 < r.2 := by
    intro x r
    dsimp only [tbl, childTable]
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨y, _, hy⟩
      split_ifs at hy with hlt
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hy)
        exact ⟨rfl, hlt⟩
    · rintro ⟨rfl, hlt⟩
      refine ⟨x, by simp, ?_⟩
      simp [hlt]
  dsimp only [childTableLookup]
  change (match tbl[idx]? with | some e => if e.1 = c then e.2 else (0, 0) | none => (0, 0)) =
    suffixRange T (P ++ [c])
  by_cases hocc : Occurs (P ++ [c]) T
  · have hlt_sr : (suffixRange T (P ++ [c])).1 < (suffixRange T (P ++ [c])).2 :=
      (occurs_iff_suffixRange_lt T (P ++ [c])).mp hocc
    have hmem : (c, suffixRange T (P ++ [c])) ∈ tbl := (hmem_iff c _).mpr ⟨rfl, hlt_sr⟩
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hmem
    have hidx_eq : idx = k := by
      apply le_antisymm
      · by_contra hgt
        have ht := hs.2.2.1 k (Nat.zero_le _) (by omega)
        rw [List.getElem?_eq_getElem hk, hkeq, decide_eq_true_eq] at ht
        exact lt_irrefl c ht
      · by_contra hlt
        have hlt_k := List.pairwise_iff_getElem.mp htbl_strict idx k (by omega) hk (by omega)
        rw [hkeq] at hlt_k
        have hf' := hs.2.2.2 idx le_rfl (by omega)
        rw [List.getElem?_eq_getElem (by omega : idx < tbl.length), decide_eq_false_iff_not] at hf'
        exact hf' hlt_k
    rw [hidx_eq, List.getElem?_eq_getElem hk, hkeq]
    simp
  · rw [suffixRange_eq_zero_of_not_occurs hocc]
    cases hget : tbl[idx]? with
    | none => rfl
    | some e =>
      dsimp only
      split_ifs with heq
      · have hmem : e ∈ tbl := List.mem_of_getElem? hget
        obtain ⟨hr_eq, hr_lt⟩ := (hmem_iff e.1 e.2).mp hmem
        rw [heq] at hr_eq
        have hocc' := (occurs_iff_suffixRange_lt T (P ++ [c])).mpr (hr_eq ▸ hr_lt)
        exact (hocc hocc').elim
      · rfl

/-- **Section 5 Child-Table Lookup (`O(log |Σ|)` query bound)** (`main.tex:542`):
each character extension via `childTableLookupQ` makes at most `Nat.log 2 |Σ| + 1` comparisons. -/
theorem childTableLookupQ_queries_le {α : Type*} [LinearOrder α] [Fintype α] (T P : List α)
    (oracle : {ι : Type} → Cslib.Query.ProbeQuery ι → ι) :
    (childTableLookupQ (childTable T P).length).countQueries oracle ≤
      Nat.log 2 (Fintype.card α) + 1 := by
  dsimp only [childTableLookupQ]
  have h1 := countQueries_lowerBoundQ_le oracle 0 (childTable T P).length
  have h2 := Nat.log_mono_right (b := 2) (length_childTable_le T P)
  simp only [Nat.sub_zero] at h1
  omega

/-- Iterated `O(|P| log |Σ|)` child-table pattern search (`main.tex:542`,
`tab:complexities_static`): extends from `[]` one character at a time using `childTableLookup`,
returning `(SR(P, T), totalComparisons)`. -/
def childTableSearch {α : Type*} [LinearOrder α] [Fintype α] (T P : List α) : (ℕ × ℕ) × ℕ :=
  go [] (suffixRange T []) P 0
where
  go (pref : List α) (sr : ℕ × ℕ) : List α → ℕ → (ℕ × ℕ) × ℕ
    | [], acc => (sr, acc)
    | c :: rest, acc =>
      let tbl := childTable T pref
      let sr' := childTableLookup tbl c
      go (pref ++ [c]) sr' rest (acc + (Nat.log 2 tbl.length + 1))

private theorem childTableSearch_go_spec {α : Type*} [LinearOrder α] [Fintype α]
    (T pref rest : List α) (acc : ℕ) :
    (childTableSearch.go T pref (suffixRange T pref) rest acc).1 = suffixRange T (pref ++ rest) ∧
      (childTableSearch.go T pref (suffixRange T pref) rest acc).2 ≤
        acc + rest.length * (Nat.log 2 (Fintype.card α) + 1) := by
  induction rest generalizing pref acc with
  | nil => simp [childTableSearch.go]
  | cons c rest ih =>
    dsimp only [childTableSearch.go]
    rw [childTableLookup_eq T pref c]
    obtain ⟨hsr, hcost⟩ := ih (pref ++ [c]) (acc + (Nat.log 2 (childTable T pref).length + 1))
    have hlog : Nat.log 2 (childTable T pref).length ≤ Nat.log 2 (Fintype.card α) :=
      Nat.log_mono_right (length_childTable_le T pref)
    refine ⟨by simpa only [List.append_assoc, List.singleton_append] using hsr, ?_⟩
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hcost ⊢
    omega

/-- **Section 5 Suffix-Tree Pattern Search (`O(|P| log |Σ|)` correctness and complexity)**
(`main.tex:542`, `tab:complexities_static`):
`childTableSearch T P` computes `SR(P, T)` in at most `|P| * (Nat.log 2 |Σ| + 1)` comparisons. -/
theorem childTableSearch_spec {α : Type*} [LinearOrder α] [Fintype α] (T P : List α) :
    (childTableSearch T P).1 = suffixRange T P ∧
      (childTableSearch T P).2 ≤ P.length * (Nat.log 2 (Fintype.card α) + 1) := by
  simpa only [childTableSearch, List.nil_append, Nat.zero_add] using
    childTableSearch_go_spec T [] P 0

private def greedyChildSearchGo {α : Type*} [LinearOrder α] [Fintype α]
    (T : List α) (pref : List α) (sr : ℕ × ℕ) (rest : List α) (acc : ℕ) :
    List (List α × (ℕ × ℕ)) × ℕ :=
  match rest with
  | [] => if pref = [] then ([], acc) else ([(pref, sr)], acc)
  | c :: cs =>
    let tbl := childTable T pref
    let sr' := childTableLookup tbl c
    let stepCost := Nat.log 2 tbl.length + 1
    if sr'.1 < sr'.2 then
      greedyChildSearchGo T (pref ++ [c]) sr' cs (acc + stepCost)
    else if pref = [] then
      let tail := greedyChildSearchGo T [] (0, T.length) cs (acc + stepCost)
      (([c], (0, 0)) :: tail.1, tail.2)
    else
      let tail := greedyChildSearchGo T [] (0, T.length) (c :: cs) (acc + stepCost)
      ((pref, sr) :: tail.1, tail.2)
termination_by 2 * rest.length + if pref = [] then 0 else 1
decreasing_by
  · simp only [List.length_cons, List.append_eq_nil_iff, List.cons_ne_nil, and_false, ite_false]
    split_ifs <;> omega
  · simp only [List.length_cons, ite_true]; omega
  · simp_all only [List.length_cons, ite_true, ite_false]; omega

private theorem greedyChildSearchGo_spec {α : Type*} [LinearOrder α] [Fintype α]
    (T pref : List α) (sr : ℕ × ℕ) (rest : List α) (acc : ℕ)
    (hpref : pref = [] ∨ Occurs pref T) (hsr : sr = suffixRange T pref) :
    let res := greedyChildSearchGo T pref sr rest acc
    res.1.map Prod.fst = greedyPartition T (pref ++ rest) ∧
      (∀ entry ∈ res.1, entry.2 = suffixRange T entry.1) ∧
      res.2 ≤ acc + (2 * rest.length + if pref = [] then 0 else 1) *
        (Nat.log 2 (Fintype.card α) + 1) := by
  fun_induction greedyChildSearchGo T pref sr rest acc with
  | case1 sr acc =>
    rw [List.nil_append, greedyPartition, dite_eq_left rfl]
    dsimp only
    exact ⟨rfl, by simp, Nat.le_add_right _ _⟩
  | case2 pref sr acc hne =>
    have hocc : Occurs pref T := hpref.resolve_left hne
    have hT : T ≠ [] := by
      obtain ⟨i, hi, _⟩ := occurs_iff.mp hocc
      exact List.ne_nil_of_length_pos (by omega)
    have hlcp : longestOccurringPrefix T pref = pref.length :=
      (longestOccurringPrefix_eq_length_iff T pref hT).mpr hocc
    have hg : max 1 (longestOccurringPrefix T pref) = pref.length := by
      have := List.length_pos_of_ne_nil hne
      omega
    rw [List.append_nil, greedyPartition, dite_eq_right hne, hg]
    dsimp only
    have hgp : greedyPartition T (pref.drop pref.length) = [] := by
      rw [List.drop_length, greedyPartition, dite_eq_left rfl]
    rw [List.take_length, hgp]
    refine ⟨by simp, ?_, ?_⟩
    · intro entry hentry
      simp only [List.mem_singleton] at hentry
      rw [hentry, hsr]
    · simp [hne]
  | case3 pref sr acc c cs tbl sr' stepCost hlt ih =>
    have hsr' : sr' = suffixRange T (pref ++ [c]) := childTableLookup_eq T pref c
    have hocc' : Occurs (pref ++ [c]) T :=
      (occurs_iff_suffixRange_lt T (pref ++ [c])).mpr (hsr' ▸ hlt)
    obtain ⟨hpart, hmap, hcost⟩ := ih (Or.inr hocc') hsr'
    have hlog : Nat.log 2 tbl.length ≤ Nat.log 2 (Fintype.card α) :=
      Nat.log_mono_right (length_childTable_le T pref)
    have hne' : pref ++ [c] ≠ [] := by simp
    simp only [hne', ite_false] at hcost
    refine ⟨?_, hmap, ?_⟩
    · simpa only [List.append_assoc, List.singleton_append] using hpart
    · have hstep : stepCost ≤ Nat.log 2 (Fintype.card α) + 1 := by
        dsimp only [stepCost]; omega
      have hmul :
          (2 * cs.length + 1) * (Nat.log 2 (Fintype.card α) + 1) +
            (Nat.log 2 (Fintype.card α) + 1) ≤
          (2 * (c :: cs).length + if pref = [] then 0 else 1) *
            (Nat.log 2 (Fintype.card α) + 1) := by
        rw [← Nat.succ_mul]
        apply Nat.mul_le_mul_right
        simp only [List.length_cons]
        split_ifs <;> omega
      omega
  | case4 sr acc c cs tbl sr' stepCost hnot tail ih =>
    have hsr' : sr' = suffixRange T [c] := by
      simpa only [List.nil_append] using childTableLookup_eq T [] c
    have hnocc : ¬ Occurs [c] T := by
      rw [occurs_iff_suffixRange_lt T [c], ← hsr']
      exact hnot
    have hlcp0 : longestOccurringPrefix T (c :: cs) = 0 := by
      by_contra hpos
      have hocc := occurs_take_longestOccurringPrefix T (c :: cs) (Nat.pos_of_ne_zero hpos)
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos
      have hpre : [c] <+: (c :: cs).take (longestOccurringPrefix T (c :: cs)) := by
        rw [hk, List.take_succ_cons]
        exact ⟨cs.take k, rfl⟩
      exact hnocc (hocc.of_prefix hpre)
    have hg : max 1 (longestOccurringPrefix T (c :: cs)) = 1 := by omega
    obtain ⟨hpart, hmap, hcost⟩ := ih (Or.inl rfl) (suffixRange_nil T).symm
    rw [List.nil_append] at hpart
    simp only [ite_true, Nat.add_zero] at hcost
    rw [List.nil_append, greedyPartition, dite_eq_right (List.cons_ne_nil c cs), hg]
    dsimp only [tail]
    simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
      List.map_cons, hpart, true_and]
    refine ⟨?_, ?_⟩
    · intro entry hentry
      rcases List.mem_cons.mp hentry with rfl | hmem
      · exact (suffixRange_eq_zero_of_not_occurs hnocc).symm
      · exact hmap entry hmem
    · have hlog : Nat.log 2 tbl.length ≤ Nat.log 2 (Fintype.card α) :=
        Nat.log_mono_right (length_childTable_le T [])
      have hstep : stepCost ≤ Nat.log 2 (Fintype.card α) + 1 := by
        dsimp only [stepCost]; omega
      have hmul :
          2 * cs.length * (Nat.log 2 (Fintype.card α) + 1) +
            (Nat.log 2 (Fintype.card α) + 1) ≤
          2 * (c :: cs).length * (Nat.log 2 (Fintype.card α) + 1) := by
        rw [← Nat.succ_mul]
        apply Nat.mul_le_mul_right
        simp only [List.length_cons]
        omega
      simp only [ite_true, Nat.add_zero]
      omega
  | case5 pref sr acc c cs tbl sr' stepCost hnot hne tail ih =>
    have hocc : Occurs pref T := hpref.resolve_left hne
    have hsr' : sr' = suffixRange T (pref ++ [c]) := childTableLookup_eq T pref c
    have hnocc : ¬ Occurs (pref ++ [c]) T := by
      rw [occurs_iff_suffixRange_lt T (pref ++ [c]), ← hsr']
      exact hnot
    have hlcp_eq : longestOccurringPrefix T (pref ++ c :: cs) = pref.length := by
      apply Nat.le_antisymm
      · by_contra hgt
        have hlt : pref.length < longestOccurringPrefix T (pref ++ c :: cs) := by omega
        have hoccl := occurs_take_longestOccurringPrefix T (pref ++ c :: cs) (by omega)
        obtain ⟨k, hk⟩ : ∃ k, longestOccurringPrefix T (pref ++ c :: cs) = pref.length + (k + 1) :=
          ⟨longestOccurringPrefix T (pref ++ c :: cs) - pref.length - 1, by omega⟩
        have hpre : pref ++ [c] <+:
            (pref ++ c :: cs).take (longestOccurringPrefix T (pref ++ c :: cs)) := by
          rw [hk, List.take_append, List.take_of_length_le (by omega),
            Nat.add_sub_cancel_left, List.take_succ_cons]
          exact ⟨cs.take k, by simp⟩
        exact hnocc (hoccl.of_prefix hpre)
      · have hpre : (pref ++ c :: cs).take pref.length = pref :=
          List.take_left' rfl
        exact le_longestOccurringPrefix_of_occurs T (pref ++ c :: cs)
          (by simp) (by rwa [hpre])
    have hg : max 1 (longestOccurringPrefix T (pref ++ c :: cs)) = pref.length := by
      have := List.length_pos_of_ne_nil hne
      omega
    have hne_full : pref ++ c :: cs ≠ [] := by simp
    obtain ⟨hpart, hmap, hcost⟩ := ih (Or.inl rfl) (suffixRange_nil T).symm
    rw [List.nil_append] at hpart
    simp only [ite_true, Nat.add_zero] at hcost
    rw [greedyPartition, dite_eq_right hne_full, hg]
    dsimp only [tail]
    rw [List.take_left' rfl, List.drop_left' rfl]
    refine ⟨by simp [hpart], ?_, ?_⟩
    · intro entry hentry
      rcases List.mem_cons.mp hentry with rfl | hmem
      · exact hsr
      · exact hmap entry hmem
    · have hlog : Nat.log 2 tbl.length ≤ Nat.log 2 (Fintype.card α) :=
        Nat.log_mono_right (length_childTable_le T pref)
      have hstep : stepCost ≤ Nat.log 2 (Fintype.card α) + 1 := by
        dsimp only [stepCost]; omega
      have hmul :
          2 * (c :: cs).length * (Nat.log 2 (Fintype.card α) + 1) +
            (Nat.log 2 (Fintype.card α) + 1) ≤
          (2 * (c :: cs).length + if pref = [] then 0 else 1) *
            (Nat.log 2 (Fintype.card α) + 1) := by
        rw [← Nat.succ_mul]
        apply Nat.mul_le_mul_right
        simp only [hne, ite_false]
        omega
      omega

/-- **Section 5 Child-Table Greedy Search (`O(|P| log |Σ|)` occurrence partition)**
(`main.tex:542`, `tab:complexities_static`):
repeatedly extends the current occurring prefix via `childTableLookup` (and emits a maximal
greedy piece whenever extension fails), producing the exact greedy occurrence partition paired
with suffix ranges in `O(|P| log |Σ|)` comparisons even when `P` does not occur in `T`. -/
def greedyChildSearch {α : Type*} [LinearOrder α] [Fintype α] (T P : List α) :
    List (List α × (ℕ × ℕ)) × ℕ :=
  greedyChildSearchGo T [] (0, T.length) P 0

/-- **Section 5 Child-Table Greedy Search (correctness)** (`main.tex:542`,
`tab:complexities_static`):
`greedyChildSearch T P` produces the exact greedy occurrence partition `greedyPartition T P`
together with `suffixRange T Q` for every piece `Q`. -/
theorem greedyChildSearch_spec {α : Type*} [LinearOrder α] [Fintype α] (T P : List α) :
    (greedyChildSearch T P).1.map Prod.fst = greedyPartition T P ∧
      ∀ entry ∈ (greedyChildSearch T P).1, entry.2 = suffixRange T entry.1 := by
  have h := greedyChildSearchGo_spec T [] (0, T.length) P 0 (Or.inl rfl) (suffixRange_nil T).symm
  simpa only [greedyChildSearch, List.nil_append] using ⟨h.1, h.2.1⟩

/-- **Section 5 Child-Table Greedy Search (`O(|P| log |Σ|)` bound)** (`main.tex:542`,
`tab:complexities_static`):
`greedyChildSearch T P` performs at most `2 * |P| * (Nat.log 2 |Σ| + 1)` comparisons. -/
theorem greedyChildSearch_bound {α : Type*} [LinearOrder α] [Fintype α] (T P : List α) :
    (greedyChildSearch T P).2 ≤ 2 * P.length * (Nat.log 2 (Fintype.card α) + 1) := by
  have h := greedyChildSearchGo_spec T [] (0, T.length) P 0 (Or.inl rfl) (suffixRange_nil T).symm
  simpa only [greedyChildSearch, ite_true, Nat.add_zero, Nat.zero_add] using h.2.2

end ChildTableSearch

end Papers.arxiv_2506_11318
