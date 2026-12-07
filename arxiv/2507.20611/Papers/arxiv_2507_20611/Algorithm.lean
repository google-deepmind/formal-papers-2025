module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Leib, Till Heller, Raphael Kühn,
   "Computing an optimal single machine schedule with sequence dependent setup times using
   shortest path computations", arXiv:2507.20611 (v2), https://arxiv.org/abs/2507.20611v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_20611.Complexity
public import Papers.arxiv_2507_20611.PathCompleteness
public import Papers.arxiv_2507_20611.RationalOptimality
public import Papers.arxiv_2507_20611.ShortestPathDAG

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Solvability (Corollary 4.1) and Section 4 Errata

Formalization of Corollary 4.1 (`algorithm.tex`, lines 44–46, polynomial-time solvability of
two-color single-machine scheduling with sequence-dependent temperature setup times via shortest
paths) and an explicit counterexample witnessing the Section 4 indexing and transition-weight
discrepancies (`algorithm.tex`, lines 30 and 42; Figure 5).

## Main declarations

- `zeroChangeCandidate`, `oneChangeCandidates`, `solveTwoColorScheduling`: explicit optimal
  schedule construction combining the `0`-change candidate, the `8` two-block (`1`-change)
  candidates, and the constructive topological DAG walk `shortestPathDAG` (without
  `Classical.choose` on `Quiver.shortestPathDist`) in the clamped layered card digraph.
- `corollary_polynomial_time_solvable` (Corollary 4.1, `algorithm.tex`, lines 44–46): whenever
  `(P, kHat)` admits a feasible schedule, `solveTwoColorScheduling P kHat` is an optimal
  schedule (`IsOptimalSchedule P kHat`), the clamped layered shortest-path graph has at most
  `(min kHat P.card + 1) * (2 * P.card ^ 2 + 2 * P.card + 2)` vertices (`O(N^3)`) and at most
  `3 * |V|` directed edges (`O((min kHat P.card) * N^2)`) with conservative nonnegative arc
  weights (`Quiver.IsConservativeWeight`), and the computable rational solver `solveTwoColorRat`
  is optimal for duplicate-free rational instances and runs in formal multi-tape Turing machine
  polynomial time (`Turing.MultiTapeTM.ComputableInPolyTime`).
- `paperLiteralCardTransitionWeight`, `section4_errata_counterexample`: concrete 4-job
  counterexample witnessing the Section 4 card-transition indexing/weight discrepancies.

## Source correspondence

- `algorithm.tex` (lines 44–46): `solveTwoColorScheduling`, `corollary_polynomial_time_solvable`.
- `algorithm.tex` (lines 30, 42) and `algorithm-cardtransition.pdf`:
  `paperLiteralCardTransitionWeight`, `section4_errata_counterexample`.

## Formalization Notes

See `section4_errata_counterexample` below and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2507_20611

open Finset List Quiver Turing.MultiTapeTM

/-! ### Corollary 4.1: Polynomial-Time Solvability (`algorithm.tex`, lines 44–46) -/

/-- The `0`-color-change candidate schedule `sortedColorJobs P false ++ sortedColorJobs P true`,
covering instances whose optimal schedule has at most `1` monochromatic block. -/
noncomputable def zeroChangeCandidate (P : Finset (Job Bool)) : List (Job Bool) :=
  sortedColorJobs P false ++ sortedColorJobs P true

/-- The `8` two-block (`1`-color-change) candidate schedules obtained by ordering white and black
blocks in either order and orienting each block either increasingly or decreasingly. -/
noncomputable def oneChangeCandidates (P : Finset (Job Bool)) : List (List (Job Bool)) :=
  [ sortBlockAsc (sortedColorJobs P false) ++ sortBlockAsc (sortedColorJobs P true),
    sortBlockAsc (sortedColorJobs P false) ++ sortBlockDesc (sortedColorJobs P true),
    sortBlockDesc (sortedColorJobs P false) ++ sortBlockAsc (sortedColorJobs P true),
    sortBlockDesc (sortedColorJobs P false) ++ sortBlockDesc (sortedColorJobs P true),
    sortBlockAsc (sortedColorJobs P true) ++ sortBlockAsc (sortedColorJobs P false),
    sortBlockAsc (sortedColorJobs P true) ++ sortBlockDesc (sortedColorJobs P false),
    sortBlockDesc (sortedColorJobs P true) ++ sortBlockAsc (sortedColorJobs P false),
    sortBlockDesc (sortedColorJobs P true) ++ sortBlockDesc (sortedColorJobs P false) ]

private lemma orient_block_eq_of_isInternallySorted {P : Finset (Job Bool)}
    {B : List (Job Bool)} {c : Bool}
    (hperm : B.Perm (sortedColorJobs P c)) (hsort : IsInternallySorted B) :
    ∃ asc : Bool,
      (if asc then sortBlockAsc (sortedColorJobs P c)
       else sortBlockDesc (sortedColorJobs P c)) = B := by
  have hdist : (sortedColorJobs P c).Pairwise (fun p q ↦ p.temp ≠ q.temp) :=
    (isInternallySortedInc_iff.mp (sortedColorJobs_pairwise_lt P c)).imp (fun h ↦ ne_of_lt h)
  rcases isInternallySorted_iff.mp hsort with hinc | hdec
  · refine ⟨true, ?_⟩
    simp only [↓reduceIte]
    exact (sortBlockAsc_perm (sortedColorJobs P c)).trans hperm.symm |>.eq_of_pairwise'
      (isInternallySortedInc_iff.mp (isInternallySortedInc_sortBlockAsc hdist))
      (isInternallySortedInc_iff.mp hinc)
  · refine ⟨false, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact (sortBlockDesc_perm (sortedColorJobs P c)).trans hperm.symm |>.eq_of_pairwise'
      (isInternallySortedDec_iff.mp (isInternallySortedDec_sortBlockDesc hdist))
      (isInternallySortedDec_iff.mp hdec)

private lemma mem_oneChangeCandidates {P : Finset (Job Bool)} (c : Bool) (b₁ b₂ : Bool) :
    (if b₁ then sortBlockAsc (sortedColorJobs P c)
     else sortBlockDesc (sortedColorJobs P c)) ++
    (if b₂ then sortBlockAsc (sortedColorJobs P (!c))
     else sortBlockDesc (sortedColorJobs P (!c))) ∈ oneChangeCandidates P := by
  cases c <;> cases b₁ <;> cases b₂ <;> simp [oneChangeCandidates]

private lemma zero_change_candidate_optimal_of_len_le_one {P : Finset (Job Bool)} {kHat : ℕ}
    {S_star : List (Job Bool)} (hopt : IsOptimalSchedule P kHat S_star)
    (hlen : (blocks S_star).length ≤ 1) :
    IsOptimalSchedule P kHat (zeroChangeCandidate P) := by
  obtain ⟨hfeas, hmin⟩ := isOptimalSchedule_iff.mp hopt
  obtain ⟨hsched, _⟩ := isFeasibleSchedule_iff.mp hfeas
  have hzero_sched : IsSchedule P (zeroChangeCandidate P) :=
    isSchedule_def P _ ▸ sortedColorJobs_append_perm P
  cases hS : S_star with
  | nil =>
    have hP_empty : P.toList = [] :=
      List.length_eq_zero_iff.mp ((isSchedule_def P [] ▸ (hS ▸ hsched)).length_eq.symm)
    have hzero_nil : zeroChangeCandidate P = [] :=
      List.length_eq_zero_iff.mp ((sortedColorJobs_append_perm P).length_eq.trans
        (by simp [hP_empty]))
    rwa [hzero_nil, ← hS]
  | cons x xs =>
    have hBs_len : (blocks (x :: xs)).length = 1 := by
      have hpos : 0 < (blocks (x :: xs)).length :=
        List.length_pos_of_ne_nil (blocks_ne_nil_of_ne_nil (cons_ne_nil x xs))
      rw [hS] at hlen; omega
    obtain ⟨B, hB_eq⟩ := List.length_eq_one_iff.mp hBs_len
    have hflat : B = x :: xs := by
      have := blocks_flatten (x :: xs); rw [hB_eq, List.flatten_singleton] at this; exact this
    obtain ⟨c, hc⟩ := blocks_mem_monochromatic
      (by rw [hB_eq]; exact mem_cons_self : B ∈ blocks (x :: xs))
    rw [hflat] at hc
    have hmono : ∀ p ∈ x :: xs, p.color = x.color :=
      fun p hp ↦ (hc p hp).trans (hc x mem_cons_self).symm
    have hother_nil : sortedColorJobs P (!x.color) = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro q hq
      obtain ⟨hqP, hqc⟩ := mem_sortedColorJobs.mp hq
      have hqS : q ∈ x :: xs := (isSchedule_def P _ ▸ (hS ▸ hsched)).mem_iff.mpr
        (Finset.mem_toList.mpr hqP)
      have := hmono q hqS
      rw [this] at hqc
      cases x.color <;> simp at hqc
    have hzero_eq : zeroChangeCandidate P = sortedColorJobs P x.color := by
      cases hx : x.color
      · rw [hx] at hother_nil
        simp only [Bool.not_false] at hother_nil
        simp [zeroChangeCandidate, hother_nil]
      · rw [hx] at hother_nil
        simp only [Bool.not_true] at hother_nil
        simp [zeroChangeCandidate, hother_nil]
    have hperm_x : (sortedColorJobs P x.color).Perm (x :: xs) := by
      refine (sortedColorJobs_perm_filter P x.color).trans ?_
      refine ((isSchedule_def P _ ▸ (hS ▸ hsched)).symm.filter _).trans ?_
      rw [List.filter_eq_self.mpr (fun q hq ↦ decide_eq_true_iff.mpr (hmono q hq))]
    have hzero_col : totalColorChange (zeroChangeCandidate P) = 0 := by
      have hmono_zero : ∀ q ∈ zeroChangeCandidate P, q.color = x.color := by
        rw [hzero_eq]; exact fun _ hq ↦ sortedColorJobs_color hq
      have hsub : ∀ {L : List (Job Bool)},
          (∀ q ∈ L, q.color = x.color) → totalColorChange L = 0 := by
        intro L
        induction L with
        | nil => intro _; exact totalColorChange_nil
        | cons a rest ih =>
          intro hL
          cases rest with
          | nil => exact totalColorChange_singleton a
          | cons b rest' =>
            rw [totalColorChange_cons_cons,
              ite_eq_left_iff.mpr (fun hne ↦ absurd ((hL a mem_cons_self).trans
                (hL b (mem_cons_of_mem a mem_cons_self)).symm) hne),
              zero_add]
            exact ih (fun q hq ↦ hL q (mem_cons_of_mem a hq))
      exact hsub hmono_zero
    have hzero_feas : IsFeasibleSchedule P kHat (zeroChangeCandidate P) :=
      isFeasibleSchedule_iff.mpr ⟨hzero_sched, by omega⟩
    have hzero_inc : IsInternallySortedInc (zeroChangeCandidate P) := by
      rw [hzero_eq]; exact sortedColorJobs_pairwise_lt P x.color
    have hzero_ne : zeroChangeCandidate P ≠ [] := by
      intro hnil
      have := (hzero_eq ▸ hperm_x).length_eq
      simp [hnil] at this
    have hle_temp : totalTempChange (zeroChangeCandidate P) ≤ totalTempChange S_star := by
      have hzero_perm_S : (zeroChangeCandidate P).Perm S_star := by
        rw [hS]; exact hzero_eq ▸ hperm_x
      have hS_ne : S_star ≠ [] := by rw [hS]; exact cons_ne_nil x xs
      rw [lemma_internal_ordering_block_a_eq hzero_ne
          (isInternallySorted_iff.mpr (Or.inl hzero_inc)),
        blockMaxTemp_eq_of_perm hzero_perm_S, blockMinTemp_eq_of_perm hzero_perm_S]
      exact lemma_internal_ordering_block_a hS_ne
    exact isOptimalSchedule_iff.mpr ⟨hzero_feas, fun S' hS' ↦ hle_temp.trans (hmin S' hS')⟩

private lemma one_change_candidate_optimal_of_len_two {P : Finset (Job Bool)} {kHat : ℕ}
    {S_star : List (Job Bool)} (hopt : IsOptimalSchedule P kHat S_star)
    (hsort : ∀ B ∈ blocks S_star, IsInternallySorted B)
    (hlen : (blocks S_star).length = 2) :
    ∃ S_cand ∈ oneChangeCandidates P, IsOptimalSchedule P kHat S_cand := by
  obtain ⟨hfeas, _⟩ := isOptimalSchedule_iff.mp hopt
  obtain ⟨hsched, _⟩ := isFeasibleSchedule_iff.mp hfeas
  obtain ⟨B₁, B₂, hBs⟩ := List.length_eq_two.mp hlen
  have hS_eq : S_star = B₁ ++ B₂ := by
    have := blocks_flatten S_star; rw [hBs] at this; simpa using this.symm
  have hB₁_mem : B₁ ∈ blocks S_star := by rw [hBs]; exact mem_cons_self
  have hB₂_mem : B₂ ∈ blocks S_star := by rw [hBs]; exact mem_cons_of_mem _ mem_cons_self
  have hB₁_ne : B₁ ≠ [] := blocks_mem_ne_nil hB₁_mem
  have hB₂_ne : B₂ ≠ [] := blocks_mem_ne_nil hB₂_mem
  have hchain := blocks_isChain_color_ne S_star
  rw [hBs] at hchain
  have hcol_ne : blockColor B₁ hB₁_ne ≠ blockColor B₂ hB₂_ne :=
    (List.isChain_cons_cons.mp hchain).1 hB₁_ne hB₂_ne
  set c := blockColor B₁ hB₁_ne
  have hc₂ : blockColor B₂ hB₂_ne = !c := by
    cases hc : c <;> cases hc2 : blockColor B₂ hB₂_ne <;> simp_all
  have hmono₁ : ∀ p ∈ B₁, p.color = c := by
    obtain ⟨c', hc'⟩ := blocks_mem_monochromatic hB₁_mem
    have hhead : (B₁.head hB₁_ne).color = c := (blockColor_apply B₁ hB₁_ne).symm
    exact fun p hp ↦ (hc' p hp).trans ((hc' _ (head_mem hB₁_ne)).symm.trans hhead)
  have hmono₂ : ∀ p ∈ B₂, p.color = !c := by
    obtain ⟨c', hc'⟩ := blocks_mem_monochromatic hB₂_mem
    have hhead : (B₂.head hB₂_ne).color = !c := (blockColor_apply B₂ hB₂_ne).symm.trans hc₂
    exact fun p hp ↦ (hc' p hp).trans ((hc' _ (head_mem hB₂_ne)).symm.trans hhead)
  have hperm_S : (B₁ ++ B₂).Perm P.toList := by rw [← hS_eq]; exact isSchedule_def P S_star ▸ hsched
  have hperm₁ : B₁.Perm (sortedColorJobs P c) := by
    refine (List.Perm.trans ?_ (sortedColorJobs_perm_filter P c).symm)
    have hf := hperm_S.filter (fun p ↦ p.color = c)
    rw [List.filter_append,
      List.filter_eq_self.mpr (fun p hp ↦ decide_eq_true_iff.mpr (hmono₁ p hp)),
      List.filter_eq_nil_iff.mpr (fun p hp ↦ by rw [hmono₂ p hp]; cases c <;> simp),
      append_nil] at hf
    exact hf
  have hperm₂ : B₂.Perm (sortedColorJobs P (!c)) := by
    refine (List.Perm.trans ?_ (sortedColorJobs_perm_filter P (!c)).symm)
    have hf := hperm_S.filter (fun p ↦ p.color = !c)
    rw [List.filter_append,
      List.filter_eq_nil_iff.mpr (fun p hp ↦ by rw [hmono₁ p hp]; cases c <;> simp),
      List.filter_eq_self.mpr (fun p hp ↦ decide_eq_true_iff.mpr (hmono₂ p hp)),
      nil_append] at hf
    exact hf
  obtain ⟨b₁, hb₁⟩ := orient_block_eq_of_isInternallySorted hperm₁ (hsort B₁ hB₁_mem)
  obtain ⟨b₂, hb₂⟩ := orient_block_eq_of_isInternallySorted hperm₂ (hsort B₂ hB₂_mem)
  refine ⟨_, mem_oneChangeCandidates c b₁ b₂, ?_⟩
  rw [hb₁, hb₂, ← hS_eq]
  exact hopt

private noncomputable def bestFeasibleCandidate (P : Finset (Job Bool)) (kHat : ℕ) :
    List (List (Job Bool)) → List (Job Bool)
  | [] => zeroChangeCandidate P
  | [S] => S
  | S₁ :: S₂ :: rest => by
      classical
      let tailBest := bestFeasibleCandidate P kHat (S₂ :: rest)
      exact if ¬ IsFeasibleSchedule P kHat S₁ then tailBest
        else if ¬ IsFeasibleSchedule P kHat tailBest then S₁
        else if totalTempChange S₁ ≤ totalTempChange tailBest then S₁ else tailBest

private lemma bestFeasibleCandidate_spec (P : Finset (Job Bool)) (kHat : ℕ) :
    ∀ (L : List (List (Job Bool))) {S_cand : List (Job Bool)},
      S_cand ∈ L → IsFeasibleSchedule P kHat S_cand →
      IsFeasibleSchedule P kHat (bestFeasibleCandidate P kHat L) ∧
        totalTempChange (bestFeasibleCandidate P kHat L) ≤ totalTempChange S_cand
  | [], _, hmem, _ => by simp at hmem
  | [S], S_cand, hmem, hfeas => by
    rw [List.mem_singleton] at hmem
    subst hmem
    exact ⟨hfeas, le_rfl⟩
  | S₁ :: S₂ :: rest, S_cand, hmem, hfeas => by
    simp only [bestFeasibleCandidate]
    set tailBest := bestFeasibleCandidate P kHat (S₂ :: rest)
    by_cases h1 : IsFeasibleSchedule P kHat S₁
    · rw [ite_eq_right (not_not.mpr h1)]
      by_cases h2 : IsFeasibleSchedule P kHat tailBest
      · rw [ite_eq_right (not_not.mpr h2)]
        by_cases h3 : totalTempChange S₁ ≤ totalTempChange tailBest
        · rw [ite_eq_left h3]
          refine ⟨h1, ?_⟩
          rcases mem_cons.mp hmem with rfl | hmem_tail
          · exact le_rfl
          · exact h3.trans (bestFeasibleCandidate_spec P kHat (S₂ :: rest) hmem_tail hfeas).2
        · rw [ite_eq_right h3]
          rcases mem_cons.mp hmem with rfl | hmem_tail
          · exact ⟨h2, by linarith⟩
          · exact bestFeasibleCandidate_spec P kHat (S₂ :: rest) hmem_tail hfeas
      · rw [ite_eq_left h2]
        refine ⟨h1, ?_⟩
        rcases mem_cons.mp hmem with rfl | hmem_tail
        · exact le_rfl
        · exact absurd (bestFeasibleCandidate_spec P kHat (S₂ :: rest) hmem_tail hfeas).1 h2
    · rw [ite_eq_left h1]
      have hmem_tail : S_cand ∈ S₂ :: rest :=
        (mem_cons.mp hmem).resolve_left (by rintro rfl; exact h1 hfeas)
      exact bestFeasibleCandidate_spec P kHat (S₂ :: rest) hmem_tail hfeas

/-- **Two-color scheduling algorithm** (`algorithm.tex`, lines 44–46): evaluates the `0`-change
candidate, the `8` two-block (`1`-change) candidates, and (when `.target` is reachable in the
clamped layered card digraph with budget `min kHat P.card`) the constructive topological DAG
shortest-path walk `shortestPathDAG` (without `Classical.choose` on `Quiver.shortestPathDist`),
returning the feasible candidate of minimum total temperature change. Note that as a function of
arbitrary real-valued `Finset (Job Bool)`, `P.toList` and real comparisons remain noncomputable;
for the computable polynomial-time Turing machine solver on rational temperatures, see
`solveTwoColorRat`. -/
noncomputable def solveTwoColorScheduling (P : Finset (Job Bool)) (kHat : ℕ) : List (Job Bool) :=
  let kEff := min kHat P.card
  let baseCands := zeroChangeCandidate P :: oneChangeCandidates P
  let allCands :=
    match shortestPathDAG (scheduleEdgeWeight P kEff) .source .target with
    | some (_, p_min) => pathJobs P kEff p_min :: baseCands
    | none => baseCands
  bestFeasibleCandidate P kHat allCands

/-- **Corollary 4.1** (`algorithm.tex`, lines 44–46): for every two-color instance `(P, kHat)`
admitting a feasible schedule:
1. `solveTwoColorScheduling P kHat` produces a provably optimal schedule
   (`IsOptimalSchedule P kHat`);
2. the clamped layered shortest-path digraph `ScheduleGraphVertex N₀ N₁ (min kHat P.card)` has
   at most `(min kHat P.card + 1) * (2 * P.card ^ 2 + 2 * P.card + 2)` vertices (`O(N^3)`);
3. its directed edge count satisfies `|E| ≤ 3 * |V| ≤ 3 * ((min kHat P.card + 1) * ...)`
   (explicit `O((min kHat P.card) * N^2)` edge bound);
4. its arc weights are conservative (`Quiver.IsConservativeWeight`);
5. for every duplicate-free rational-temperature instance `jobs : List (ℚ × Bool)`, the computable
   solver `solveTwoColorRat` (`ℚ × Bool` inputs, no `noncomputable`, no `Classical.choose`)
   produces an optimal schedule;
6. `solveTwoColorRat` runs in formal multi-tape Turing machine polynomial time
   (`Turing.MultiTapeTM.ComputableInPolyTime`). -/
theorem corollary_polynomial_time_solvable {P : Finset (Job Bool)} {kHat : ℕ}
    (hfeas : ∃ S, IsFeasibleSchedule P kHat S) :
    IsOptimalSchedule P kHat (solveTwoColorScheduling P kHat) ∧
      Fintype.card (ScheduleGraphVertex (sortedColorJobs P false).length
        (sortedColorJobs P true).length (min kHat P.card)) ≤
        (min kHat P.card + 1) * (2 * P.card ^ 2 + 2 * P.card + 2) ∧
      (scheduleGraphEdgeCount (sortedColorJobs P false).length
        (sortedColorJobs P true).length (min kHat P.card) ≤
        3 * Fintype.card (ScheduleGraphVertex (sortedColorJobs P false).length
          (sortedColorJobs P true).length (min kHat P.card)) ∧
      scheduleGraphEdgeCount (sortedColorJobs P false).length
        (sortedColorJobs P true).length (min kHat P.card) ≤
        3 * ((min kHat P.card + 1) * (2 * P.card ^ 2 + 2 * P.card + 2))) ∧
      Quiver.IsConservativeWeight (scheduleEdgeWeight P (min kHat P.card)) ∧
      (∀ (jobs : List (ℚ × Bool)) (k : ℕ), jobs.Nodup →
        (∃ S, IsFeasibleSchedule (jobs.map toRealJob).toFinset k S) →
        IsOptimalSchedule (jobs.map toRealJob).toFinset k
          ((solveTwoColorRat jobs k).map toRealJob)) ∧
      ComputableInPolyTime
        (fun p : List (ℚ × Bool) × ℕ ↦ solveTwoColorRat p.1 p.2)
        (encPair (encList (encPair encRat encBool)) encNat)
        (encList (encPair encRat encBool)) := by
  have h0_le : (sortedColorJobs P false).length ≤ P.card := by
    rw [(sortedColorJobs_perm_filter P false).length_eq]
    exact (List.length_filter_le _ _).trans (by simp)
  have h1_le : (sortedColorJobs P true).length ≤ P.card := by
    rw [(sortedColorJobs_perm_filter P true).length_eq]
    exact (List.length_filter_le _ _).trans (by simp)
  refine ⟨?_, scheduleGraphVertex_card_le h0_le h1_le,
    scheduleGraphEdgeCount_le h0_le h1_le,
    scheduleGraph_isConservativeWeight P (min kHat P.card),
    fun jobs k hnd hf ↦ solveTwoColorRat_optimal jobs k hnd hf,
    solveTwoColorRat_computableInPolyTime⟩
  let kEff := min kHat P.card
  obtain ⟨S_star, hopt, hsort, _, hext, hinner⟩ := theorem_main hfeas
  have hopt_eff : IsOptimalSchedule P kEff S_star :=
    (isOptimalSchedule_min_card_iff P kHat S_star).mpr hopt
  obtain ⟨_, hS_min⟩ := isOptimalSchedule_iff.mp hopt
  let allCands :=
    match shortestPathDAG (scheduleEdgeWeight P kEff) .source .target with
    | some (_, p_min) => pathJobs P kEff p_min :: (zeroChangeCandidate P :: oneChangeCandidates P)
    | none => zeroChangeCandidate P :: oneChangeCandidates P
  have hex_cand : ∃ S_cand ∈ allCands, IsOptimalSchedule P kHat S_cand := by
    rcases Nat.lt_trichotomy (blocks S_star).length 2 with hlt2 | heq2 | hgt2
    · refine ⟨zeroChangeCandidate P, ?_,
        zero_change_candidate_optimal_of_len_le_one hopt (by omega)⟩
      dsimp only [allCands]
      cases shortestPathDAG (scheduleEdgeWeight P kEff) .source .target <;> simp
    · obtain ⟨S_cand, hmem1, hopt1⟩ := one_change_candidate_optimal_of_len_two hopt hsort heq2
      refine ⟨S_cand, ?_, hopt1⟩
      dsimp only [allCands]
      cases shortestPathDAG (scheduleEdgeWeight P kEff) .source .target <;> simp [hmem1]
    · obtain ⟨hS_feas_eff, _⟩ := isOptimalSchedule_iff.mp hopt_eff
      obtain ⟨hS_sched, hS_col⟩ := isFeasibleSchedule_iff.mp hS_feas_eff
      have hS_ne : S_star ≠ [] := by
        intro hnil; rw [hnil, blocks_nil, List.length_nil] at hgt2; omega
      have hcol_eq : (blocks S_star).length = totalColorChange S_star + 1 :=
        blocks_length_eq_succ_totalColorChange hS_ne
      set m := (blocks S_star).length - 3
      have hlen_m : (blocks S_star).length = m + 3 := by omega
      have hm_lt : m < kEff - 1 := by omega
      obtain ⟨p_sink, hp_sink_w⟩ :=
        exists_path_of_canonical_schedule hS_sched hsort hext hinner hm_lt hlen_m
      let p_tgt : Quiver.Path
          (V := ScheduleGraphVertex (sortedColorJobs P false).length
            (sortedColorJobs P true).length kEff)
          .source .target :=
        p_sink.cons (.layerSinkToTarget ⟨m, hm_lt⟩)
      obtain ⟨d, p_min, hdag_eq, hdag_le⟩ :=
        shortestPathDAG_le (scheduleEdgeWeight P kEff) p_tgt
      have hp_min_eq : p_min.addWeight (scheduleEdgeWeight P kEff) = d :=
        shortestPathDAG_sound (scheduleEdgeWeight P kEff) hdag_eq
      obtain ⟨hpath_feas_eff, hpath_temp⟩ := target_path_to_schedule_sound p_min
      have hpath_feas : IsFeasibleSchedule P kHat (pathJobs P kEff p_min) :=
        (isFeasibleSchedule_min_card_iff P kHat _).mp hpath_feas_eff
      have hp_tgt_w : p_tgt.addWeight (scheduleEdgeWeight P kEff) =
          p_sink.addWeight (scheduleEdgeWeight P kEff) := by
        simp [p_tgt, Path.addWeight_cons]
      refine ⟨pathJobs P kEff p_min, ?_,
        isOptimalSchedule_iff.mpr ⟨hpath_feas, fun S' hS' ↦ ?_⟩⟩
      · dsimp only [allCands]; rw [hdag_eq]; exact mem_cons_self
      · linarith [hpath_temp, hp_min_eq, hdag_le, hp_tgt_w, hp_sink_w, hS_min S' hS']
  obtain ⟨S_cand, hcand_mem, hcand_opt⟩ := hex_cand
  obtain ⟨hcand_feas, hcand_min⟩ := isOptimalSchedule_iff.mp hcand_opt
  obtain ⟨hsol_feas, hsol_le⟩ := bestFeasibleCandidate_spec P kHat allCands hcand_mem hcand_feas
  exact isOptimalSchedule_iff.mpr ⟨hsol_feas, fun S' hS' ↦ hsol_le.trans (hcand_min S' hS')⟩

/-! ### Section 4 Errata Counterexample (`algorithm.tex`, lines 30 & 42) -/

/-- Literal card-transition weight formula printed in `algorithm.tex` (line 30) and
`algorithm-cardtransition.pdf`, which uses
`|t(p_j^1) - t(p_i^0)|` (the *previous* block's terminal job index) instead of the entering
job `p_{j+1}^1` or `p_{i+1}^0`. -/
noncomputable def paperLiteralCardTransitionWeight (P : Finset (Job Bool))
    (i : Fin (sortedColorJobs P false).length) (j : Fin (sortedColorJobs P true).length) : ℝ :=
  |(sortedColorJobs P true)[j.1].temp - (sortedColorJobs P false)[i.1].temp|

/-- **Section 4 Errata Counterexample** (`algorithm.tex`, lines 30 and 42): on the 4-job instance
`P = {(1, false), (4, true), (6, false), (15, true)}` with `kHat = 3`:
1. Both schedules `S_opt = [(1, false), (4, true), (6, false), (15, true)]` (`totalTempChange = 14`)
   and `S_alt = [(4, true), (1, false), (15, true), (6, false)]` (`totalTempChange = 26`) are
   feasible with `3` color changes (`4` blocks);
2. Under the paper's literal card-transition weight `|t(p_j^1) - t(p_i^0)|` at `(i, j) = (0, 0)`,
   both schedules receive the identical path weight `15` (`15 ≠ 14` and `15 ≠ 26`), so shortest
   paths under the literal formula fail to track schedule temperature change;
3. Under the corrected entering-job weights `scheduleEdgeWeight`, `solveTwoColorScheduling`
   recovers an optimal schedule of cost `14`. -/
theorem section4_errata_counterexample :
    let j0 : Job Bool := ⟨1, false⟩
    let j1 : Job Bool := ⟨4, true⟩
    let j2 : Job Bool := ⟨6, false⟩
    let j3 : Job Bool := ⟨15, true⟩
    let P : Finset (Job Bool) := {j0, j1, j2, j3}
    let S_opt : List (Job Bool) := [j0, j1, j2, j3]
    let S_alt : List (Job Bool) := [j1, j0, j3, j2]
    IsFeasibleSchedule P 3 S_opt ∧
      IsFeasibleSchedule P 3 S_alt ∧
      totalColorChange S_opt = 3 ∧
      totalTempChange S_opt = 14 ∧
      totalTempChange S_alt = 26 ∧
      |j1.temp - j0.temp| + |j1.temp - j0.temp| + |j3.temp - j2.temp| = 15 ∧
      |j0.temp - j1.temp| + |j1.temp - j0.temp| + |j2.temp - j3.temp| = 15 ∧
      totalTempChange (solveTwoColorScheduling P 3) = 14 := by
  intro j0 j1 j2 j3 P S_opt S_alt
  have h01 : j0 ≠ j1 := by simp [j0, j1]
  have h02 : j0 ≠ j2 := by intro h; have := congrArg Prod.fst h; norm_num [j0, j2] at this
  have h03 : j0 ≠ j3 := by simp [j0, j3]
  have h12 : j1 ≠ j2 := by simp [j1, j2]
  have h13 : j1 ≠ j3 := by intro h; have := congrArg Prod.fst h; norm_num [j1, j3] at this
  have h23 : j2 ≠ j3 := by simp [j2, j3]
  have hperm_opt : S_opt.Perm P.toList := by
    have hnd : S_opt.Nodup := by simp [S_opt, h01, h02, h03, h12, h13, h23]
    refine (List.perm_ext_iff_of_nodup hnd (Finset.nodup_toList P)).mpr ?_
    intro x; simp [S_opt, P]
  have hperm_alt : S_alt.Perm P.toList := by
    have hperm_ab : S_alt.Perm S_opt := by
      have h1 : [j1, j0, j3, j2].Perm [j0, j1, j3, j2] := List.Perm.swap j0 j1 [j3, j2]
      have h2 : [j0, j1, j3, j2].Perm [j0, j1, j2, j3] :=
        List.Perm.cons j0 (List.Perm.cons j1 (List.Perm.swap j2 j3 []))
      exact h1.trans h2
    exact hperm_ab.trans hperm_opt
  have hcol_opt : totalColorChange S_opt = 3 := by
    simp [S_opt, j0, j1, j2, j3, totalColorChange_cons_cons, totalColorChange_singleton]
  have hcol_alt : totalColorChange S_alt = 3 := by
    simp [S_alt, j0, j1, j2, j3, totalColorChange_cons_cons, totalColorChange_singleton]
  have hfeas_opt : IsFeasibleSchedule P 3 S_opt :=
    isFeasibleSchedule_iff.mpr ⟨isSchedule_def P S_opt ▸ hperm_opt, by omega⟩
  have hfeas_alt : IsFeasibleSchedule P 3 S_alt :=
    isFeasibleSchedule_iff.mpr ⟨isSchedule_def P S_alt ▸ hperm_alt, by omega⟩
  have htemp_opt : totalTempChange S_opt = 14 := by
    simp only [S_opt, j0, j1, j2, j3, totalTempChange_cons_cons, totalTempChange_singleton,
      job_temp_apply]
    norm_num
  have htemp_alt : totalTempChange S_alt = 26 := by
    simp only [S_alt, j0, j1, j2, j3, totalTempChange_cons_cons, totalTempChange_singleton,
      job_temp_apply]
    norm_num
  have hlit1 : |j1.temp - j0.temp| + |j1.temp - j0.temp| + |j3.temp - j2.temp| = 15 := by
    simp only [j0, j1, j2, j3, job_temp_apply]; norm_num
  have hlit2 : |j0.temp - j1.temp| + |j1.temp - j0.temp| + |j2.temp - j3.temp| = 15 := by
    simp only [j0, j1, j2, j3, job_temp_apply]; norm_num
  refine ⟨hfeas_opt, hfeas_alt, hcol_opt, htemp_opt, htemp_alt, hlit1, hlit2, ?_⟩
  obtain ⟨hsol_opt, _⟩ := corollary_polynomial_time_solvable ⟨S_opt, hfeas_opt⟩
  obtain ⟨hsol_feas, hsol_min⟩ := isOptimalSchedule_iff.mp hsol_opt
  have hle14 : totalTempChange (solveTwoColorScheduling P 3) ≤ 14 :=
    htemp_opt ▸ hsol_min S_opt hfeas_opt
  have hge14 : 14 ≤ totalTempChange (solveTwoColorScheduling P 3) := by
    have hsol_perm : (solveTwoColorScheduling P 3).Perm S_opt :=
      (isSchedule_def P _ ▸ (isFeasibleSchedule_iff.mp hsol_feas).1).trans hperm_opt.symm
    have hmem0 : j0 ∈ solveTwoColorScheduling P 3 := hsol_perm.mem_iff.mpr (by simp [S_opt])
    have hmem3 : j3 ∈ solveTwoColorScheduling P 3 := hsol_perm.mem_iff.mpr (by simp [S_opt])
    have hdiff := abs_temp_sub_le_totalTempChange hmem0 hmem3
    simp only [j0, j3, job_temp_apply] at hdiff
    norm_num at hdiff
    linarith
  linarith

attribute [nolint defsWithUnderscore]
  zeroChangeCandidate
  oneChangeCandidates
  solveTwoColorScheduling
  paperLiteralCardTransitionWeight

end Papers.arxiv_2507_20611
