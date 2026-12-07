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

public import Papers.arxiv_2507_20611.RationalDP

import Mathlib.Tactic.Linarith

/-!
# Optimality of the Computable Rational Solver `solveTwoColorRat`

Connects the computable rational dynamic programming solver `solveTwoColorRat`
(`Papers/arxiv_2507_20611/RationalSolver.lean` and `RationalDP.lean`) with the real-valued
layered shortest-path graph (`ShortestPathGraph.lean` and `PathCompleteness.lean`) and proves
`solveTwoColorRat_optimal`: for every duplicate-free rational job list `jobs : List (ℚ × Bool)`
and color-change budget `kHat : ℕ` admitting a feasible schedule for
`P := (jobs.map toRealJob).toFinset`, `(solveTwoColorRat jobs kHat).map toRealJob` is an optimal
schedule (`IsOptimalSchedule P kHat`).

## Main declarations

- `solveTwoColorRat_optimal`: optimality theorem for `solveTwoColorRat`.

## Source correspondence

- `algorithm.tex` (lines 44–46, Corollary 4.1): `solveTwoColorRat_optimal`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2507_20611

open Finset List Quiver

private lemma dpStateRat_whiteToBlackExit {W B : List (ℚ × Bool)} {r j : ℕ}
    {s : List (ℚ × Bool)}
    (hW_col : ∀ q ∈ W, q.2 = false) (hB_col : ∀ q ∈ B, q.2 = true)
    (hW_pos : 0 < W.length) (hj : j + 1 < B.length)
    (hcell : cellAt (dpStateRat W B r).1 (W.length - 1) j = some s) :
    ∃ s', (dpStateRat W B (r + 1)).2.2 = some s' ∧
      totalTempChangeRat s' ≤
        totalTempChangeRat (s ++ orientLastBlockRat (B.drop (j + 1)) W[W.length - 1]) := by
  have hdW := (dpStateRat_tables_sound hW_col hB_col r).1.dims
  have hW_ne : W ≠ [] := List.length_pos_iff_ne_nil.mp hW_pos
  have hB_pos : 0 < B.length := by omega
  have hB_ne : B ≠ [] := List.length_pos_iff_ne_nil.mp hB_pos
  have hwLast : W.reverse.headD (0, false) = W[W.length - 1] := by
    have hrev : W.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hW_ne
    rw [headD_eq_head hrev, List.head_reverse hrev, List.getLast_eq_getElem]
  have hcurW_ne : (dpStateRat W B r).1 ≠ [] := by
    rw [← List.length_pos_iff_ne_nil, hdW.len]; exact hW_pos
  have hcurW_last : (dpStateRat W B r).1.reverse.headD [] =
      (dpStateRat W B r).1[W.length - 1]'(by rw [hdW.len]; omega) := by
    have hrev : (dpStateRat W B r).1.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hcurW_ne
    rw [headD_eq_head hrev, List.head_reverse hrev, List.getLast_eq_getElem]
    congr 1; rw [hdW.len]
  have hcell_get : ((dpStateRat W B r).1[W.length - 1]'(by rw [hdW.len]; omega))[j]'(by
      rw [hdW.row_len (W.length - 1) (by omega)]; omega) = some s := by
    rw [← cellAt_eq_getElem (by rw [hdW.len]; omega)
      (by rw [hdW.row_len (W.length - 1) (by omega)]; omega)]
    exact hcell
  have hmem_zip : ((some s : Option (List (ℚ × Bool))), j) ∈
      ((dpStateRat W B r).1.reverse.headD []).zipIdx := by
    rw [hcurW_last]
    refine List.mem_iff_getElem.mpr ⟨j, ?_, ?_⟩
    · rw [List.length_zipIdx, hdW.row_len (W.length - 1) (by omega)]; omega
    · simp [hcell_get]
  have hcol_le : ∃ s₁,
      collectLayerExit W B (dpStateRat W B r).1 (dpStateRat W B r).2.1 = some s₁ ∧
      totalTempChangeRat s₁ ≤
        totalTempChangeRat (s ++ orientLastBlockRat (B.drop (j + 1)) W[W.length - 1]) := by
    rw [collectLayerExit_def]; dsimp only
    have hEmpty : (W.isEmpty || B.isEmpty) = false := by simp [hW_ne, hB_ne]
    rw [ite_eq_right (by simp [hEmpty])]
    refine foldl_pickCheaperOpt_le_mem _ none (List.mem_append_left _ ?_)
    exact List.mem_map.mpr
      ⟨(some s, j), hmem_zip,
        by simp only [decide_eq_true hj, ↓reduceIte, Option.map_some, hwLast]⟩
  obtain ⟨s₁, hs₁, hle₁⟩ := hcol_le
  rw [dpStateRat_succ, dpLayerStep_def]; dsimp only
  obtain ⟨s₂, hs₂, hle₂⟩ := pickCheaperOpt_le_right hs₁
  exact ⟨s₂, hs₂, hle₂.trans hle₁⟩

private lemma dpStateRat_blackToWhiteExit {W B : List (ℚ × Bool)} {r i : ℕ}
    {s : List (ℚ × Bool)}
    (hW_col : ∀ q ∈ W, q.2 = false) (hB_col : ∀ q ∈ B, q.2 = true)
    (hi : i + 1 < W.length) (hB_pos : 0 < B.length)
    (hcell : cellAt (dpStateRat W B r).2.1 i (B.length - 1) = some s) :
    ∃ s', (dpStateRat W B (r + 1)).2.2 = some s' ∧
      totalTempChangeRat s' ≤
        totalTempChangeRat (s ++ orientLastBlockRat (W.drop (i + 1)) B[B.length - 1]) := by
  have hdB := (dpStateRat_tables_sound hW_col hB_col r).2.dims
  have hW_pos : 0 < W.length := by omega
  have hW_ne : W ≠ [] := List.length_pos_iff_ne_nil.mp hW_pos
  have hB_ne : B ≠ [] := List.length_pos_iff_ne_nil.mp hB_pos
  have hbLast : B.reverse.headD (0, true) = B[B.length - 1] := by
    have hrev : B.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hB_ne
    rw [headD_eq_head hrev, List.head_reverse hrev, List.getLast_eq_getElem]
  have hrow_ne : (dpStateRat W B r).2.1[i]'(by rw [hdB.len]; omega) ≠ [] := by
    rw [← List.length_pos_iff_ne_nil, hdB.row_len i (by omega)]; exact hB_pos
  have hcell_get : ((dpStateRat W B r).2.1[i]'(by rw [hdB.len]; omega))[B.length - 1]'(by
      rw [hdB.row_len i (by omega)]; omega) = some s := by
    rw [← cellAt_eq_getElem (by rw [hdB.len]; omega) (by rw [hdB.row_len i (by omega)]; omega)]
    exact hcell
  have hrow_last : ((dpStateRat W B r).2.1[i]'(by rw [hdB.len]; omega)).reverse.headD none =
      some s := by
    have hrev : ((dpStateRat W B r).2.1[i]'(by rw [hdB.len]; omega)).reverse ≠ [] :=
      List.reverse_ne_nil_iff.mpr hrow_ne
    have hlen_r : ((dpStateRat W B r).2.1[i]'(by rw [hdB.len]; omega)).length = B.length :=
      hdB.row_len i (by omega)
    rw [headD_eq_head hrev, List.head_reverse hrev, List.getLast_eq_getElem]
    simpa only [hlen_r] using hcell_get
  have hi_zip : i < (dpStateRat W B r).2.1.zipIdx.length := by
    rw [List.length_zipIdx, hdB.len]; omega
  have hmem_zip : ((dpStateRat W B r).2.1[i]'(by rw [hdB.len]; omega), i) ∈
      (dpStateRat W B r).2.1.zipIdx :=
    List.mem_iff_getElem.mpr ⟨i, hi_zip, by simp⟩
  have hcol_le : ∃ s₁,
      collectLayerExit W B (dpStateRat W B r).1 (dpStateRat W B r).2.1 = some s₁ ∧
      totalTempChangeRat s₁ ≤
        totalTempChangeRat (s ++ orientLastBlockRat (W.drop (i + 1)) B[B.length - 1]) := by
    rw [collectLayerExit_def]; dsimp only
    have hEmpty : (W.isEmpty || B.isEmpty) = false := by simp [hW_ne, hB_ne]
    rw [ite_eq_right (by simp [hEmpty])]
    refine foldl_pickCheaperOpt_le_mem _ none (List.mem_append_right _ ?_)
    exact List.mem_map.mpr
      ⟨(_, i), hmem_zip,
        by simp only [decide_eq_true hi, ↓reduceIte, hrow_last, Option.map_some, hbLast]⟩
  obtain ⟨s₁, hs₁, hle₁⟩ := hcol_le
  rw [dpStateRat_succ, dpLayerStep_def]; dsimp only
  obtain ⟨s₂, hs₂, hle₂⟩ := pickCheaperOpt_le_right hs₁
  exact ⟨s₂, hs₂, hle₂.trans hle₁⟩

private lemma entry_path_addWeight {P : Finset (Job Bool)} {kEff : ℕ} :
    ∀ {v : ScheduleGraphVertex (sortedColorJobs P false).length
        (sortedColorJobs P true).length kEff} (p : Quiver.Path .source v),
      (∀ i, v = .whiteEntry i → p.addWeight (scheduleEdgeWeight P kEff) =
        (sortedColorJobs P false)[i.1].temp -
          ((sortedColorJobs P false)[0]'(Nat.zero_lt_of_lt i.2)).temp) ∧
      (∀ j, v = .blackEntry j → p.addWeight (scheduleEdgeWeight P kEff) =
        (sortedColorJobs P true)[j.1].temp -
          ((sortedColorJobs P true)[0]'(Nat.zero_lt_of_lt j.2)).temp)
  | _, .nil => ⟨fun _ h ↦ (by cases h), fun _ h ↦ (by cases h)⟩
  | _, .cons p e => by
    have ih := entry_path_addWeight p
    cases e with
    | sourceToWhite h0 =>
      refine ⟨fun i hi ↦ ?_, fun _ h ↦ (by cases h)⟩
      have hi' : i = ⟨0, h0⟩ := (ScheduleGraphVertex.whiteEntry.inj hi).symm
      subst hi'
      cases p with
      | nil => simp [Path.addWeight_cons, Path.addWeight_nil, scheduleEdgeWeight_sourceToWhite]
      | cons _ e' => cases e'
    | sourceToBlack h1 =>
      refine ⟨fun _ h ↦ (by cases h), fun j hj ↦ ?_⟩
      have hj' : j = ⟨0, h1⟩ := (ScheduleGraphVertex.blackEntry.inj hj).symm
      subst hj'
      cases p with
      | nil => simp [Path.addWeight_cons, Path.addWeight_nil, scheduleEdgeWeight_sourceToBlack]
      | cons _ e' => cases e'
    | whiteEntryStep i' hi' =>
      refine ⟨fun i hi ↦ ?_, fun _ h ↦ (by cases h)⟩
      have hi'' : i = ⟨i' + 1, hi'⟩ := (ScheduleGraphVertex.whiteEntry.inj hi).symm
      subst hi''
      have ihw := ih.1 ⟨i', by omega⟩ rfl
      have hle := sortedColorJobs_getElem_le hi' (Nat.le_succ i')
      rw [Path.addWeight_cons, scheduleEdgeWeight_whiteEntryStep, ihw,
        abs_of_nonneg (sub_nonneg.mpr hle)]
      ring
    | blackEntryStep j' hj' =>
      refine ⟨fun _ h ↦ (by cases h), fun j hj ↦ ?_⟩
      have hj'' : j = ⟨j' + 1, hj'⟩ := (ScheduleGraphVertex.blackEntry.inj hj).symm
      subst hj''
      have ihb := ih.2 ⟨j', by omega⟩ rfl
      have hle := sortedColorJobs_getElem_le hj' (Nat.le_succ j')
      rw [Path.addWeight_cons, scheduleEdgeWeight_blackEntryStep, ihb,
        abs_of_nonneg (sub_nonneg.mpr hle)]
      ring
    | _ => exact ⟨fun _ h ↦ (by cases h), fun _ h ↦ (by cases h)⟩

private def DPPathGoal (P : Finset (Job Bool)) (W B : List (ℚ × Bool)) (kEff : ℕ) :
    ∀ (v : ScheduleGraphVertex (sortedColorJobs P false).length
      (sortedColorJobs P true).length kEff),
      Quiver.Path .source v → Prop
  | .source, _ => True
  | .whiteEntry _, _ => True
  | .blackEntry _, _ => True
  | .card r false i j, p =>
      ∃ s, cellAt (dpStateRat W B r.1).1 i.1 j.1 = some s ∧
        (totalTempChangeRat s : ℝ) ≤ p.addWeight (scheduleEdgeWeight P kEff)
  | .card r true i j, p =>
      ∃ s, cellAt (dpStateRat W B r.1).2.1 i.1 j.1 = some s ∧
        (totalTempChangeRat s : ℝ) ≤ p.addWeight (scheduleEdgeWeight P kEff)
  | .whiteExit r i, p =>
      have h0 : 0 < (sortedColorJobs P false).length := Nat.zero_lt_of_lt i.2
      ∃ s, (dpStateRat W B (r.1 + 1)).2.2 = some s ∧
        (totalTempChangeRat s : ℝ) ≤ p.addWeight (scheduleEdgeWeight P kEff) +
          ((sortedColorJobs P false)[(sortedColorJobs P false).length - 1].temp -
            (sortedColorJobs P false)[i.1].temp)
  | .blackExit r j, p =>
      have h1 : 0 < (sortedColorJobs P true).length := Nat.zero_lt_of_lt j.2
      ∃ s, (dpStateRat W B (r.1 + 1)).2.2 = some s ∧
        (totalTempChangeRat s : ℝ) ≤ p.addWeight (scheduleEdgeWeight P kEff) +
          ((sortedColorJobs P true)[(sortedColorJobs P true).length - 1].temp -
            (sortedColorJobs P true)[j.1].temp)
  | .layerSink r, p =>
      ∃ s, (dpStateRat W B (r.1 + 1)).2.2 = some s ∧
        (totalTempChangeRat s : ℝ) ≤ p.addWeight (scheduleEdgeWeight P kEff)
  | .target, p =>
      ∃ s, dpBestExitWB W B kEff = some s ∧
        (totalTempChangeRat s : ℝ) ≤ p.addWeight (scheduleEdgeWeight P kEff)

private lemma dp_path_complete {P : Finset (Job Bool)} {W B : List (ℚ × Bool)} {kEff : ℕ}
    (hW_col : ∀ q ∈ W, q.2 = false) (hB_col : ∀ q ∈ B, q.2 = true)
    (hW_map : W.map toRealJob = sortedColorJobs P false)
    (hB_map : B.map toRealJob = sortedColorJobs P true) :
    ∀ {v : ScheduleGraphVertex (sortedColorJobs P false).length
      (sortedColorJobs P true).length kEff} (p : Quiver.Path .source v),
      DPPathGoal P W B kEff v p := by
  have hW_len : W.length = (sortedColorJobs P false).length := by rw [← hW_map, List.length_map]
  have hB_len : B.length = (sortedColorJobs P true).length := by rw [← hB_map, List.length_map]
  intro v p
  induction p with
  | nil => simp [DPPathGoal]
  | cons p e ih =>
    rename_i u w
    cases e with
    | sourceToWhite _ | sourceToBlack _ | whiteEntryStep _ _ | blackEntryStep _ _ =>
      simp [DPPathGoal]
    | whiteEntryToBlackCard hk i h1 =>
      simp only [DPPathGoal]
      have hiW : i.1 < W.length := hW_len.symm ▸ i.2
      have hB0 : 0 < B.length := hB_len.symm ▸ h1
      obtain ⟨_, h0_spec, _, _⟩ := initBlackTable_spec W B hW_col hB_col
      refine ⟨orientFirstBlockRat (W.take (i.1 + 1)) B[0] ++ [B[0]], ?_, ?_⟩
      · rw [dpStateRat_zero_right]; exact h0_spec i.1 hiW hB0
      · have hne_take : W.take (i.1 + 1) ≠ [] := by
          rw [← List.length_pos_iff_ne_nil, List.length_take]; omega
        have hinc_take : IsInternallySortedInc ((W.take (i.1 + 1)).map toRealJob) := by
          rw [List.map_take, hW_map]
          exact isInternallySortedInc_iff.mpr ((isInternallySortedInc_iff.mp
            (sortedColorJobs_pairwise_lt P false)).take)
        have hcost := orientFirstBlockRat_tempCost hne_take hinc_take B[0]
        have htake_map : (W.take (i.1 + 1)).map toRealJob =
            (sortedColorJobs P false).take (i.1 + 1) := by rw [List.map_take, hW_map]
        have hb0_eq : toRealJob B[0] = (sortedColorJobs P true)[0] := by
          simp only [← hB_map, List.getElem_map]
        have hw_eq := (entry_path_addWeight p).1 i rfl
        rw [hcost, htake_map, hb0_eq, sortedColorJobs_take_minTemp i.2,
          sortedColorJobs_take_maxTemp i.2, Path.addWeight_cons, hw_eq,
          scheduleEdgeWeight_whiteEntryToBlackCard, min_comm]
    | blackEntryToWhiteCard hk j h0 =>
      simp only [DPPathGoal]
      have hjB : j.1 < B.length := hB_len.symm ▸ j.2
      have hW0 : 0 < W.length := hW_len.symm ▸ h0
      obtain ⟨_, h0_spec, _, _⟩ := initWhiteTable_spec W B hW_col hB_col
      refine ⟨orientFirstBlockRat (B.take (j.1 + 1)) W[0] ++ [W[0]], ?_, ?_⟩
      · rw [dpStateRat_zero_left]; exact h0_spec hW0 j.1 hjB
      · have hne_take : B.take (j.1 + 1) ≠ [] := by
          rw [← List.length_pos_iff_ne_nil, List.length_take]; omega
        have hinc_take : IsInternallySortedInc ((B.take (j.1 + 1)).map toRealJob) := by
          rw [List.map_take, hB_map]
          exact isInternallySortedInc_iff.mpr ((isInternallySortedInc_iff.mp
            (sortedColorJobs_pairwise_lt P true)).take)
        have hcost := orientFirstBlockRat_tempCost hne_take hinc_take W[0]
        have htake_map : (B.take (j.1 + 1)).map toRealJob =
            (sortedColorJobs P true).take (j.1 + 1) := by rw [List.map_take, hB_map]
        have hw0_eq : toRealJob W[0] = (sortedColorJobs P false)[0] := by
          simp only [← hW_map, List.getElem_map]
        have hw_eq := (entry_path_addWeight p).2 j rfl
        rw [hcost, htake_map, hw0_eq, sortedColorJobs_take_minTemp j.2,
          sortedColorJobs_take_maxTemp j.2, Path.addWeight_cons, hw_eq,
          scheduleEdgeWeight_blackEntryToWhiteCard, min_comm]
    | whiteCardStep r i hi j =>
      simp only [DPPathGoal] at ih ⊢
      obtain ⟨s, hs, hle⟩ := ih
      have hiW : i + 1 < W.length := hW_len.symm ▸ hi
      have hjB : j.1 < B.length := hB_len.symm ▸ j.2
      have hcs := (dpStateRat_tables_sound hW_col hB_col r.1).1.cell (by omega) hjB hs
      obtain ⟨hne, hlast, _, _⟩ := hcs
      simp only [Bool.false_eq_true, ↓reduceIte] at hlast
      obtain ⟨s', hs', hle'⟩ := dpStateRat_whiteCardStep hW_col hB_col hiW hjB hs
      refine ⟨s', hs', ?_⟩
      have htemp := totalTempChangeRat_append_singleton hne W[i + 1]
      have hw_i : toRealJob W[i] = (sortedColorJobs P false)[i] := by
        simp only [← hW_map, List.getElem_map]
      have hw_i1 : toRealJob W[i + 1] = (sortedColorJobs P false)[i + 1] := by
        simp only [← hW_map, List.getElem_map]
      have hle'_r : (totalTempChangeRat s' : ℝ) ≤ (totalTempChangeRat (s ++ [W[i + 1]]) : ℝ) :=
        Rat.cast_le.mpr hle'
      rw [htemp, hlast] at hle'_r
      have hsub : |(W[i + 1].1 : ℝ) - (W[i].1 : ℝ)| =
          |(sortedColorJobs P false)[i + 1].temp - (sortedColorJobs P false)[i].temp| := by
        rw [← toRealJob_temp W[i + 1], ← toRealJob_temp W[i], hw_i, hw_i1]
      rw [Path.addWeight_cons, scheduleEdgeWeight_whiteCardStep, ← hsub]
      linarith
    | blackCardStep r i j hj =>
      simp only [DPPathGoal] at ih ⊢
      obtain ⟨s, hs, hle⟩ := ih
      have hiW : i.1 < W.length := hW_len.symm ▸ i.2
      have hjB : j + 1 < B.length := hB_len.symm ▸ hj
      have hcs := (dpStateRat_tables_sound hW_col hB_col r.1).2.cell hiW (by omega) hs
      obtain ⟨hne, hlast, _, _⟩ := hcs
      simp only [↓reduceIte] at hlast
      obtain ⟨s', hs', hle'⟩ := dpStateRat_blackCardStep hW_col hB_col hiW hjB hs
      refine ⟨s', hs', ?_⟩
      have htemp := totalTempChangeRat_append_singleton hne B[j + 1]
      have hb_j : toRealJob B[j] = (sortedColorJobs P true)[j] := by
        simp only [← hB_map, List.getElem_map]
      have hb_j1 : toRealJob B[j + 1] = (sortedColorJobs P true)[j + 1] := by
        simp only [← hB_map, List.getElem_map]
      have hle'_r : (totalTempChangeRat s' : ℝ) ≤ (totalTempChangeRat (s ++ [B[j + 1]]) : ℝ) :=
        Rat.cast_le.mpr hle'
      rw [htemp, hlast] at hle'_r
      have hsub : |(B[j + 1].1 : ℝ) - (B[j].1 : ℝ)| =
          |(sortedColorJobs P true)[j + 1].temp - (sortedColorJobs P true)[j].temp| := by
        rw [← toRealJob_temp B[j + 1], ← toRealJob_temp B[j], hb_j, hb_j1]
      rw [Path.addWeight_cons, scheduleEdgeWeight_blackCardStep, ← hsub]
      linarith
    | whiteCardToBlackCard r hl i j hj =>
      simp only [DPPathGoal] at ih ⊢
      obtain ⟨s, hs, hle⟩ := ih
      have hiW : i.1 < W.length := hW_len.symm ▸ i.2
      have hjB : j + 1 < B.length := hB_len.symm ▸ hj
      have hcs := (dpStateRat_tables_sound hW_col hB_col r).1.cell hiW (by omega) hs
      obtain ⟨hne, hlast, _, _⟩ := hcs
      simp only [Bool.false_eq_true, ↓reduceIte] at hlast
      obtain ⟨s', hs', hle'⟩ := dpStateRat_whiteToBlackCard hW_col hB_col hiW hjB hs
      refine ⟨s', hs', ?_⟩
      have htemp := totalTempChangeRat_append_singleton hne B[j + 1]
      have hw_i : toRealJob W[i.1] = (sortedColorJobs P false)[i.1] := by
        simp only [← hW_map, List.getElem_map]
      have hb_j1 : toRealJob B[j + 1] = (sortedColorJobs P true)[j + 1] := by
        simp only [← hB_map, List.getElem_map]
      have hle'_r : (totalTempChangeRat s' : ℝ) ≤ (totalTempChangeRat (s ++ [B[j + 1]]) : ℝ) :=
        Rat.cast_le.mpr hle'
      rw [htemp, hlast] at hle'_r
      have hsub : |(B[j + 1].1 : ℝ) - (W[i.1].1 : ℝ)| =
          |(sortedColorJobs P true)[j + 1].temp - (sortedColorJobs P false)[i.1].temp| := by
        rw [← toRealJob_temp B[j + 1], ← toRealJob_temp W[i.1], hw_i, hb_j1]
      rw [Path.addWeight_cons, scheduleEdgeWeight_whiteCardToBlackCard, ← hsub]
      linarith
    | blackCardToWhiteCard r hl i hi j =>
      simp only [DPPathGoal] at ih ⊢
      obtain ⟨s, hs, hle⟩ := ih
      have hiW : i + 1 < W.length := hW_len.symm ▸ hi
      have hjB : j.1 < B.length := hB_len.symm ▸ j.2
      have hcs := (dpStateRat_tables_sound hW_col hB_col r).2.cell (by omega) hjB hs
      obtain ⟨hne, hlast, _, _⟩ := hcs
      simp only [↓reduceIte] at hlast
      obtain ⟨s', hs', hle'⟩ := dpStateRat_blackToWhiteCard hW_col hB_col hiW hjB hs
      refine ⟨s', hs', ?_⟩
      have htemp := totalTempChangeRat_append_singleton hne W[i + 1]
      have hb_j : toRealJob B[j.1] = (sortedColorJobs P true)[j.1] := by
        simp only [← hB_map, List.getElem_map]
      have hw_i1 : toRealJob W[i + 1] = (sortedColorJobs P false)[i + 1] := by
        simp only [← hW_map, List.getElem_map]
      have hle'_r : (totalTempChangeRat s' : ℝ) ≤ (totalTempChangeRat (s ++ [W[i + 1]]) : ℝ) :=
        Rat.cast_le.mpr hle'
      rw [htemp, hlast] at hle'_r
      have hsub : |(W[i + 1].1 : ℝ) - (B[j.1].1 : ℝ)| =
          |(sortedColorJobs P false)[i + 1].temp - (sortedColorJobs P true)[j.1].temp| := by
        rw [← toRealJob_temp W[i + 1], ← toRealJob_temp B[j.1], hb_j, hw_i1]
      rw [Path.addWeight_cons, scheduleEdgeWeight_blackCardToWhiteCard, ← hsub]
      linarith
    | blackCardToWhiteExit r i hi h1 =>
      simp only [DPPathGoal] at ih ⊢
      obtain ⟨s, hs, hle⟩ := ih
      have hiW : i + 1 < W.length := hW_len.symm ▸ hi
      have hB_pos : 0 < B.length := hB_len.symm ▸ h1
      have hs_conv : cellAt (dpStateRat W B r.1).2.1 i (B.length - 1) = some s := by
        simpa [hB_len] using hs
      have hcs := (dpStateRat_tables_sound hW_col hB_col r.1).2.cell
        (by omega) (by omega : B.length - 1 < B.length) hs_conv
      obtain ⟨hne, hlast, _, _⟩ := hcs
      simp only [↓reduceIte] at hlast
      obtain ⟨s', hs', hle'⟩ := dpStateRat_blackToWhiteExit hW_col hB_col hiW hB_pos hs_conv
      refine ⟨s', hs', ?_⟩
      have hne_drop : W.drop (i + 1) ≠ [] := by
        rw [← List.length_pos_iff_ne_nil, List.length_drop]; omega
      have hinc_drop : IsInternallySortedInc ((W.drop (i + 1)).map toRealJob) := by
        rw [List.map_drop, hW_map]
        exact isInternallySortedInc_iff.mpr ((isInternallySortedInc_iff.mp
          (sortedColorJobs_pairwise_lt P false)).drop)
      have hcost := orientLastBlockRat_tempCost hne_drop hinc_drop hne hlast
      have hdrop_map : (W.drop (i + 1)).map toRealJob =
          (sortedColorJobs P false).drop (i + 1) := by rw [List.map_drop, hW_map]
      have hblast : toRealJob B[B.length - 1] =
          (sortedColorJobs P true)[(sortedColorJobs P true).length - 1] := by
        simp only [← hB_map, List.getElem_map, List.length_map]
      have hle'_r : (totalTempChangeRat s' : ℝ) ≤
          (totalTempChangeRat (s ++ orientLastBlockRat (W.drop (i + 1)) B[B.length - 1]) : ℝ) :=
        Rat.cast_le.mpr hle'
      rw [hcost, hdrop_map, hblast, sortedColorJobs_drop_minTemp hi,
        sortedColorJobs_drop_maxTemp hi] at hle'_r
      rw [Path.addWeight_cons, scheduleEdgeWeight_blackCardToWhiteExit]
      linarith
    | whiteCardToBlackExit r h0 j hj =>
      simp only [DPPathGoal] at ih ⊢
      obtain ⟨s, hs, hle⟩ := ih
      have hW_pos : 0 < W.length := hW_len.symm ▸ h0
      have hjB : j + 1 < B.length := hB_len.symm ▸ hj
      have hs_conv : cellAt (dpStateRat W B r.1).1 (W.length - 1) j = some s := by
        simpa [hW_len] using hs
      have hcs := (dpStateRat_tables_sound hW_col hB_col r.1).1.cell
        (by omega : W.length - 1 < W.length) (by omega) hs_conv
      obtain ⟨hne, hlast, _, _⟩ := hcs
      simp only [Bool.false_eq_true, ↓reduceIte] at hlast
      obtain ⟨s', hs', hle'⟩ := dpStateRat_whiteToBlackExit hW_col hB_col hW_pos hjB hs_conv
      refine ⟨s', hs', ?_⟩
      have hne_drop : B.drop (j + 1) ≠ [] := by
        rw [← List.length_pos_iff_ne_nil, List.length_drop]; omega
      have hinc_drop : IsInternallySortedInc ((B.drop (j + 1)).map toRealJob) := by
        rw [List.map_drop, hB_map]
        exact isInternallySortedInc_iff.mpr ((isInternallySortedInc_iff.mp
          (sortedColorJobs_pairwise_lt P true)).drop)
      have hcost := orientLastBlockRat_tempCost hne_drop hinc_drop hne hlast
      have hdrop_map : (B.drop (j + 1)).map toRealJob =
          (sortedColorJobs P true).drop (j + 1) := by rw [List.map_drop, hB_map]
      have hwlast : toRealJob W[W.length - 1] =
          (sortedColorJobs P false)[(sortedColorJobs P false).length - 1] := by
        simp only [← hW_map, List.getElem_map, List.length_map]
      have hle'_r : (totalTempChangeRat s' : ℝ) ≤
          (totalTempChangeRat (s ++ orientLastBlockRat (B.drop (j + 1)) W[W.length - 1]) : ℝ) :=
        Rat.cast_le.mpr hle'
      rw [hcost, hdrop_map, hwlast, sortedColorJobs_drop_minTemp hj,
        sortedColorJobs_drop_maxTemp hj] at hle'_r
      rw [Path.addWeight_cons, scheduleEdgeWeight_whiteCardToBlackExit]
      linarith
    | whiteExitStep r i hi =>
      simp only [DPPathGoal] at ih ⊢
      obtain ⟨s, hs, hle⟩ := ih
      refine ⟨s, hs, ?_⟩
      have hstep_le : (sortedColorJobs P false)[i].temp ≤ (sortedColorJobs P false)[i + 1].temp :=
        sortedColorJobs_getElem_le hi (Nat.le_succ i)
      rw [Path.addWeight_cons, scheduleEdgeWeight_whiteExitStep,
        abs_of_nonneg (sub_nonneg.mpr hstep_le)]
      linarith
    | blackExitStep r j hj =>
      simp only [DPPathGoal] at ih ⊢
      obtain ⟨s, hs, hle⟩ := ih
      refine ⟨s, hs, ?_⟩
      have hstep_le : (sortedColorJobs P true)[j].temp ≤ (sortedColorJobs P true)[j + 1].temp :=
        sortedColorJobs_getElem_le hj (Nat.le_succ j)
      rw [Path.addWeight_cons, scheduleEdgeWeight_blackExitStep,
        abs_of_nonneg (sub_nonneg.mpr hstep_le)]
      linarith
    | whiteExitToSink r h0 =>
      simp only [DPPathGoal] at ih ⊢
      obtain ⟨s, hs, hle⟩ := ih
      refine ⟨s, hs, ?_⟩
      rw [Path.addWeight_cons, scheduleEdgeWeight_whiteExitToSink]
      linarith
    | blackExitToSink r h1 =>
      simp only [DPPathGoal] at ih ⊢
      obtain ⟨s, hs, hle⟩ := ih
      refine ⟨s, hs, ?_⟩
      rw [Path.addWeight_cons, scheduleEdgeWeight_blackExitToSink]
      linarith
    | layerSinkToTarget r =>
      simp only [DPPathGoal] at ih ⊢
      obtain ⟨s, hs, hle⟩ := ih
      obtain ⟨s', hs', hle'⟩ := dpStateRat_exit_mono W B (Nat.succ_le_of_lt r.2) hs
      refine ⟨s', ?_, ?_⟩
      · rw [dpBestExitWB_eq]; exact hs'
      · have hle'_r : (totalTempChangeRat s' : ℝ) ≤ (totalTempChangeRat s : ℝ) :=
          Rat.cast_le.mpr hle'
        rw [Path.addWeight_cons, scheduleEdgeWeight_layerSinkToTarget]
        linarith

/-! ### Optimality of `solveTwoColorRat` -/

private lemma oneChangeCandidatesRat_perm {W B S : List (ℚ × Bool)}
    (hS : S ∈ oneChangeCandidatesRat W B) : S.Perm (W ++ B) := by
  rw [oneChangeCandidatesRat_def] at hS
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact List.Perm.refl _
  · exact List.Perm.append_left W (List.reverse_perm B)
  · exact List.Perm.append_right B (List.reverse_perm W)
  · exact (List.reverse_perm W).append (List.reverse_perm B)
  · exact List.perm_append_comm
  · exact ((List.reverse_perm W).append_left B).trans List.perm_append_comm
  · exact ((List.reverse_perm B).append_right W).trans List.perm_append_comm
  · exact ((List.reverse_perm B).append (List.reverse_perm W)).trans List.perm_append_comm

private lemma candStep_sound {P : Finset (Job Bool)} {kHat kEff : ℕ}
    (hkEff : kEff ≤ kHat)
    (cands : List (List (ℚ × Bool)))
    (hcands : ∀ S ∈ cands, IsSchedule P (S.map toRealJob))
    {init : Option (List (ℚ × Bool))}
    (hinit : ∀ s, init = some s → IsFeasibleSchedule P kHat (s.map toRealJob)) :
    let step := fun acc (S : List (ℚ × Bool)) ↦
      if decide (totalColorChangeRat S ≤ kEff) then pickCheaperOpt acc (some S) else acc
    ∀ s, cands.foldl step init = some s → IsFeasibleSchedule P kHat (s.map toRealJob) := by
  intro step
  induction cands generalizing init with
  | nil => exact hinit
  | cons a rest ih =>
    intro s hs
    simp only [List.foldl_cons] at hs
    refine ih (fun u hu ↦ hcands u (mem_cons_of_mem a hu)) ?_ s hs
    intro s₀ hs₀
    dsimp only [step] at hs₀
    split_ifs at hs₀ with hc
    · simp only [decide_eq_true_eq] at hc
      rcases pickCheaperOpt_eq_left_or_right init (some a) with heq | heq
      · rw [heq] at hs₀; exact hinit s₀ hs₀
      · rw [heq, Option.some.injEq] at hs₀; subst hs₀
        refine isFeasibleSchedule_iff.mpr ⟨hcands a mem_cons_self, ?_⟩
        rw [← totalColorChangeRat_eq]; exact hc.trans hkEff
    · exact hinit s₀ hs₀

private lemma candStep_foldl_le_init (kEff : ℕ) :
    ∀ (xs : List (List (ℚ × Bool))) {init : Option (List (ℚ × Bool))} {s₀ : List (ℚ × Bool)},
      init = some s₀ →
      let step := fun acc (S : List (ℚ × Bool)) ↦
        if decide (totalColorChangeRat S ≤ kEff) then pickCheaperOpt acc (some S) else acc
      ∃ s, xs.foldl step init = some s ∧ totalTempChangeRat s ≤ totalTempChangeRat s₀
  | [], _, s₀, hinit => ⟨s₀, hinit, le_rfl⟩
  | a :: rest, init, s₀, hinit => by
    intro step
    simp only [List.foldl_cons]
    have hstep1 : ∃ s₁, step init a = some s₁ ∧
        totalTempChangeRat s₁ ≤ totalTempChangeRat s₀ := by
      dsimp only [step]
      split_ifs
      · exact pickCheaperOpt_le_left hinit
      · exact ⟨s₀, hinit, le_rfl⟩
    obtain ⟨s₁, h1, hle1⟩ := hstep1
    obtain ⟨s₂, h2, hle2⟩ := candStep_foldl_le_init kEff rest h1
    exact ⟨s₂, h2, hle2.trans hle1⟩

private lemma candStep_foldl_le_mem (kEff : ℕ) :
    ∀ (xs : List (List (ℚ × Bool))) (init : Option (List (ℚ × Bool))) {S_cand : List (ℚ × Bool)},
      S_cand ∈ xs → totalColorChangeRat S_cand ≤ kEff →
      let step := fun acc (S : List (ℚ × Bool)) ↦
        if decide (totalColorChangeRat S ≤ kEff) then pickCheaperOpt acc (some S) else acc
      ∃ s, xs.foldl step init = some s ∧ totalTempChangeRat s ≤ totalTempChangeRat S_cand
  | [], _, _, hmem, _ => by cases hmem
  | a :: rest, init, S_cand, hmem, hc => by
    intro step
    simp only [List.foldl_cons]
    rcases mem_cons.mp hmem with rfl | hrest
    · have hstep1 : ∃ s₁, step init S_cand = some s₁ ∧
          totalTempChangeRat s₁ ≤ totalTempChangeRat S_cand := by
        dsimp only [step]
        rw [ite_eq_left (by simp [hc])]
        exact pickCheaperOpt_le_right rfl
      obtain ⟨s₁, h1, hle1⟩ := hstep1
      obtain ⟨s₂, h2, hle2⟩ := candStep_foldl_le_init kEff rest h1
      exact ⟨s₂, h2, hle2.trans hle1⟩
    · exact candStep_foldl_le_mem kEff rest (step init a) hrest hc

private lemma block_eq_rat_of_isInternallySorted {P : Finset (Job Bool)} {X : List (ℚ × Bool)}
    {B : List (Job Bool)} {c : Bool}
    (hX : X.map toRealJob = sortedColorJobs P c)
    (hperm : B.Perm (sortedColorJobs P c)) (hsort : IsInternallySorted B) :
    (X.map toRealJob = B) ∨ (X.reverse.map toRealJob = B) := by
  have hpw_inc : IsInternallySortedInc (sortedColorJobs P c) := sortedColorJobs_pairwise_lt P c
  rcases isInternallySorted_iff.mp hsort with hinc | hdec
  · left
    rw [hX]
    exact hperm.symm.eq_of_pairwise' (isInternallySortedInc_iff.mp hpw_inc)
      (isInternallySortedInc_iff.mp hinc)
  · right
    rw [List.map_reverse, hX]
    exact (List.reverse_perm _ |>.trans hperm.symm).eq_of_pairwise'
      (isInternallySortedDec_iff.mp hpw_inc.reverse) (isInternallySortedDec_iff.mp hdec)

private lemma solveTwoColorRat_oneChange_exists {P : Finset (Job Bool)}
    {W B : List (ℚ × Bool)} {kEff : ℕ}
    (hW_map : W.map toRealJob = sortedColorJobs P false)
    (hB_map : B.map toRealJob = sortedColorJobs P true)
    {S_star : List (Job Bool)} (hopt : IsOptimalSchedule P kEff S_star)
    (hsort : ∀ blk ∈ blocks S_star, IsInternallySorted blk)
    (hlen : (blocks S_star).length ≤ 2) :
    ∃ S_cand ∈ oneChangeCandidatesRat W B,
      totalColorChangeRat S_cand ≤ kEff ∧
      (totalTempChangeRat S_cand : ℝ) ≤ totalTempChange S_star := by
  obtain ⟨hfeas, _⟩ := isOptimalSchedule_iff.mp hopt
  obtain ⟨hsched, hcol_le⟩ := isFeasibleSchedule_iff.mp hfeas
  rcases Nat.lt_or_eq_of_le hlen with hlt2 | heq2
  · refine ⟨W ++ B, ?_, ?_, ?_⟩
    · simp [oneChangeCandidatesRat_def]
    · cases hS : S_star with
      | nil =>
        have hP_empty : P.toList = [] :=
          List.length_eq_zero_iff.mp ((isSchedule_def P [] ▸ (hS ▸ hsched)).length_eq.symm)
        have hWB_nil : W ++ B = [] := by
          rw [← List.length_eq_zero_iff, ← List.length_map (f := toRealJob)]
          rw [(by rw [List.map_append, hW_map, hB_map]; exact sortedColorJobs_append_perm P :
            ((W ++ B).map toRealJob).Perm P.toList).length_eq, hP_empty, List.length_nil]
        simp [hWB_nil, totalColorChangeRat_def]
      | cons x xs =>
        have hBs_len : (blocks (x :: xs)).length = 1 := by
          have hpos : 0 < (blocks (x :: xs)).length :=
            List.length_pos_of_ne_nil (blocks_ne_nil_of_ne_nil (cons_ne_nil x xs))
          rw [hS] at hlt2; omega
        obtain ⟨blk, hblk⟩ := List.length_eq_one_iff.mp hBs_len
        have hflat : blk = x :: xs := by
          have := blocks_flatten (x :: xs); rw [hblk, List.flatten_singleton] at this; exact this
        obtain ⟨c, hc⟩ := blocks_mem_monochromatic (by rw [hblk]; exact mem_cons_self)
        rw [hflat] at hc
        have hmono : ∀ p ∈ x :: xs, p.color = x.color :=
          fun p hp ↦ (hc p hp).trans (hc x mem_cons_self).symm
        have hother_nil : sortedColorJobs P (!x.color) = [] := by
          rw [List.eq_nil_iff_forall_not_mem]
          intro q hq
          obtain ⟨hqP, hqc⟩ := mem_sortedColorJobs.mp hq
          have hqS : q ∈ x :: xs := (isSchedule_def P _ ▸ (hS ▸ hsched)).mem_iff.mpr
            (Finset.mem_toList.mpr hqP)
          have hqx := hmono q hqS
          rw [hqx] at hqc
          cases x.color <;> simp at hqc
        have hmono_WB : ∀ q ∈ W ++ B, q.2 = x.color := by
          intro q hq
          have hqr : toRealJob q ∈ (W ++ B).map toRealJob := List.mem_map_of_mem hq
          rw [List.map_append, hW_map, hB_map] at hqr
          cases hxc : x.color with
          | false =>
            rw [hxc, Bool.not_false] at hother_nil
            simp only [hother_nil, List.mem_append, List.not_mem_nil, or_false] at hqr
            exact (toRealJob_color q).symm.trans (sortedColorJobs_color hqr)
          | true =>
            rw [hxc, Bool.not_true] at hother_nil
            simp only [hother_nil, List.mem_append, List.not_mem_nil, false_or] at hqr
            exact (toRealJob_color q).symm.trans (sortedColorJobs_color hqr)
        rw [totalColorChangeRat_mono hmono_WB]; omega
    · cases hS : S_star with
      | nil =>
        have hP_empty : P.toList = [] :=
          List.length_eq_zero_iff.mp ((isSchedule_def P [] ▸ (hS ▸ hsched)).length_eq.symm)
        have hWB_nil : W ++ B = [] := by
          rw [← List.length_eq_zero_iff, ← List.length_map (f := toRealJob)]
          rw [(by rw [List.map_append, hW_map, hB_map]; exact sortedColorJobs_append_perm P :
            ((W ++ B).map toRealJob).Perm P.toList).length_eq, hP_empty, List.length_nil]
        simp [hWB_nil, totalTempChangeRat_def]
      | cons x xs =>
        have hBs_len : (blocks (x :: xs)).length = 1 := by
          have hpos : 0 < (blocks (x :: xs)).length :=
            List.length_pos_of_ne_nil (blocks_ne_nil_of_ne_nil (cons_ne_nil x xs))
          rw [hS] at hlt2; omega
        obtain ⟨blk, hblk⟩ := List.length_eq_one_iff.mp hBs_len
        have hflat : blk = x :: xs := by
          have := blocks_flatten (x :: xs); rw [hblk, List.flatten_singleton] at this; exact this
        obtain ⟨c, hc⟩ := blocks_mem_monochromatic (by rw [hblk]; exact mem_cons_self)
        rw [hflat] at hc
        have hmono : ∀ p ∈ x :: xs, p.color = x.color :=
          fun p hp ↦ (hc p hp).trans (hc x mem_cons_self).symm
        have hother_nil : sortedColorJobs P (!x.color) = [] := by
          rw [List.eq_nil_iff_forall_not_mem]
          intro q hq
          obtain ⟨hqP, hqc⟩ := mem_sortedColorJobs.mp hq
          have hqS : q ∈ x :: xs := (isSchedule_def P _ ▸ (hS ▸ hsched)).mem_iff.mpr
            (Finset.mem_toList.mpr hqP)
          have hqx := hmono q hqS
          rw [hqx] at hqc
          cases x.color <;> simp at hqc
        have hWB_eq : (W ++ B).map toRealJob = sortedColorJobs P x.color := by
          rw [List.map_append, hW_map, hB_map]
          cases hxc : x.color
          · rw [hxc, Bool.not_false] at hother_nil; simp [hother_nil]
          · rw [hxc, Bool.not_true] at hother_nil; simp [hother_nil]
        have hWB_perm_S : ((W ++ B).map toRealJob).Perm (x :: xs) := by
          refine (hWB_eq ▸ sortedColorJobs_perm_filter P x.color).trans ?_
          refine ((isSchedule_def P _ ▸ (hS ▸ hsched)).symm.filter _).trans ?_
          rw [List.filter_eq_self.mpr (fun q hq ↦ decide_eq_true_iff.mpr (hmono q hq))]
        have hWB_ne : (W ++ B).map toRealJob ≠ [] := by
          intro hnil
          have := hWB_perm_S.length_eq
          simp [hnil] at this
        rw [totalTempChangeRat_cast,
          lemma_internal_ordering_block_a_eq hWB_ne
            (isInternallySorted_iff.mpr (Or.inl (hWB_eq ▸ sortedColorJobs_pairwise_lt P x.color))),
          blockMaxTemp_eq_of_perm hWB_perm_S, blockMinTemp_eq_of_perm hWB_perm_S]
        exact lemma_internal_ordering_block_a (cons_ne_nil x xs)
  · obtain ⟨B₁, B₂, hBs⟩ := List.length_eq_two.mp heq2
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
    have hperm_S : (B₁ ++ B₂).Perm P.toList := by
      rw [← hS_eq]; exact isSchedule_def P S_star ▸ hsched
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
    have hex_pair : ∃ S_cand ∈ oneChangeCandidatesRat W B, S_cand.map toRealJob = S_star := by
      cases hc_eq : c with
      | false =>
        rw [hc_eq] at hperm₁ hperm₂
        simp only [Bool.not_false] at hperm₂
        rcases block_eq_rat_of_isInternallySorted hW_map hperm₁ (hsort B₁ hB₁_mem) with h1 | h1 <;>
        rcases block_eq_rat_of_isInternallySorted hB_map hperm₂ (hsort B₂ hB₂_mem) with h2 | h2
        · exact ⟨W ++ B, by simp [oneChangeCandidatesRat_def], by simp [h1, h2, hS_eq]⟩
        · exact ⟨W ++ B.reverse, by simp [oneChangeCandidatesRat_def], by simp [h1, h2, hS_eq]⟩
        · exact ⟨W.reverse ++ B, by simp [oneChangeCandidatesRat_def], by simp [h1, h2, hS_eq]⟩
        · exact ⟨W.reverse ++ B.reverse, by simp [oneChangeCandidatesRat_def],
            by simp [h1, h2, hS_eq]⟩
      | true =>
        rw [hc_eq] at hperm₁ hperm₂
        simp only [Bool.not_true] at hperm₂
        rcases block_eq_rat_of_isInternallySorted hB_map hperm₁ (hsort B₁ hB₁_mem) with h1 | h1 <;>
        rcases block_eq_rat_of_isInternallySorted hW_map hperm₂ (hsort B₂ hB₂_mem) with h2 | h2
        · exact ⟨B ++ W, by simp [oneChangeCandidatesRat_def], by simp [h1, h2, hS_eq]⟩
        · exact ⟨B ++ W.reverse, by simp [oneChangeCandidatesRat_def], by simp [h1, h2, hS_eq]⟩
        · exact ⟨B.reverse ++ W, by simp [oneChangeCandidatesRat_def], by simp [h1, h2, hS_eq]⟩
        · exact ⟨B.reverse ++ W.reverse, by simp [oneChangeCandidatesRat_def],
            by simp [h1, h2, hS_eq]⟩
    obtain ⟨S_cand, hcand_mem, hcand_eq⟩ := hex_pair
    refine ⟨S_cand, hcand_mem, ?_, ?_⟩
    · rw [totalColorChangeRat_eq, hcand_eq]; exact hcol_le
    · rw [totalTempChangeRat_cast, hcand_eq]

/-- **Optimality of the computable rational scheduling solver** (`algorithm.tex`, lines 44–46,
Corollary 4.1): for every duplicate-free list `jobs : List (ℚ × Bool)` of rational-temperature jobs
and color-change budget `kHat : ℕ` admitting a feasible schedule for
`P := (jobs.map toRealJob).toFinset`, `(solveTwoColorRat jobs kHat).map toRealJob` is an optimal
schedule (`IsOptimalSchedule P kHat`). -/
theorem solveTwoColorRat_optimal (jobs : List (ℚ × Bool)) (kHat : ℕ)
    (hnodup : jobs.Nodup)
    (hfeas : ∃ S, IsFeasibleSchedule (jobs.map toRealJob).toFinset kHat S) :
    IsOptimalSchedule (jobs.map toRealJob).toFinset kHat
      ((solveTwoColorRat jobs kHat).map toRealJob) := by
  let P := (jobs.map toRealJob).toFinset
  let kEff := min kHat jobs.length
  let W := sortByTempAscRat (jobs.filter fun p ↦ !p.2)
  let B := sortByTempAscRat (jobs.filter fun p ↦ p.2)
  have hP_card : P.card = jobs.length := by
    dsimp only [P]
    rw [List.toFinset_card_of_nodup (hnodup.map toRealJob_injective), List.length_map]
  have hkEff_eq : kEff = min kHat P.card := by dsimp only [kEff]; rw [hP_card]
  have hkEff_le : kEff ≤ kHat := Nat.min_le_left _ _
  have hW_flt : (jobs.filter fun p ↦ !p.2) = jobs.filter (fun p ↦ p.2 == false) :=
    List.filter_congr fun p _ ↦ by cases p.2 <;> simp
  have hB_flt : (jobs.filter fun p ↦ p.2) = jobs.filter (fun p ↦ p.2 == true) :=
    List.filter_congr fun p _ ↦ by cases p.2 <;> simp
  have hW_map : W.map toRealJob = sortedColorJobs P false := by
    dsimp only [W]; rw [hW_flt]; exact sortByTempAscRat_map_eq jobs hnodup false
  have hB_map : B.map toRealJob = sortedColorJobs P true := by
    dsimp only [B]; rw [hB_flt]; exact sortByTempAscRat_map_eq jobs hnodup true
  have hW_col : ∀ q ∈ W, q.2 = false := by
    intro q hq
    have hq_flt : q ∈ jobs.filter fun p ↦ !p.2 := by
      have hp : W.Perm (jobs.filter fun p ↦ !p.2) := by
        dsimp only [W]; rw [sortByTempAscRat_def]; exact List.mergeSort_perm _ _
      exact hp.mem_iff.mp hq
    simpa using (List.mem_filter.mp hq_flt).2
  have hB_col : ∀ q ∈ B, q.2 = true := by
    intro q hq
    have hq_flt : q ∈ jobs.filter fun p ↦ p.2 := by
      have hp : B.Perm (jobs.filter fun p ↦ p.2) := by
        dsimp only [B]; rw [sortByTempAscRat_def]; exact List.mergeSort_perm _ _
      exact hp.mem_iff.mp hq
    simpa using (List.mem_filter.mp hq_flt).2
  have hWB_perm : ((W ++ B).map toRealJob).Perm P.toList := by
    rw [List.map_append, hW_map, hB_map]; exact sortedColorJobs_append_perm P
  let cands := oneChangeCandidatesRat W B ++ (dpBestExitWB W B kEff).elim [] (fun s ↦ [s])
  have hcands_sched : ∀ S ∈ cands, IsSchedule P (S.map toRealJob) := by
    intro S hS
    rcases List.mem_append.mp hS with h1 | h2
    · exact isSchedule_def P _ ▸ (((oneChangeCandidatesRat_perm h1).map toRealJob).trans hWB_perm)
    · cases hdp : dpBestExitWB W B kEff with
      | none => rw [hdp] at h2; simp at h2
      | some s₀ =>
        rw [hdp, Option.elim_some, List.mem_singleton] at h2; subst h2
        rw [dpBestExitWB_eq] at hdp
        exact (dpStateRat_sound hW_col hB_col hWB_perm (kEff - 1)).spec hdp |>.1
  obtain ⟨S_star, hopt, hsort, _, hext, hinner⟩ := theorem_main hfeas
  have hopt_eff : IsOptimalSchedule P kEff S_star :=
    hkEff_eq.symm ▸ (isOptimalSchedule_min_card_iff P kHat S_star).mpr hopt
  obtain ⟨_, hS_min⟩ := isOptimalSchedule_iff.mp hopt
  have hex_cand : ∃ S_cand ∈ cands, totalColorChangeRat S_cand ≤ kEff ∧
      (totalTempChangeRat S_cand : ℝ) ≤ totalTempChange S_star := by
    rcases Nat.lt_or_ge 2 (blocks S_star).length with hgt2 | hle2
    · obtain ⟨hS_feas, _⟩ := isOptimalSchedule_iff.mp hopt_eff
      obtain ⟨hS_sched, hS_col⟩ := isFeasibleSchedule_iff.mp hS_feas
      have hS_ne : S_star ≠ [] := by
        intro hnil; rw [hnil, blocks_nil, List.length_nil] at hgt2; omega
      have hcol_eq : (blocks S_star).length = totalColorChange S_star + 1 :=
        blocks_length_eq_succ_totalColorChange hS_ne
      set m := (blocks S_star).length - 3
      have hlen_m : (blocks S_star).length = m + 3 := by omega
      have hm_lt : m < kEff - 1 := by omega
      obtain ⟨p_sink, hp_sink_w⟩ :=
        exists_path_of_canonical_schedule hS_sched hsort hext hinner hm_lt hlen_m
      let p_tgt : Quiver.Path (V := ScheduleGraphVertex (sortedColorJobs P false).length
          (sortedColorJobs P true).length kEff) .source .target :=
        p_sink.cons (.layerSinkToTarget ⟨m, hm_lt⟩)
      obtain ⟨s_dp, hdp_eq, hdp_le⟩ := dp_path_complete hW_col hB_col hW_map hB_map p_tgt
      have hs_col : totalColorChangeRat s_dp ≤ kEff := by
        rw [dpBestExitWB_eq] at hdp_eq
        cases hk_eq : kEff - 1 with
        | zero => omega
        | succ k' =>
          rw [hk_eq] at hdp_eq
          have hs_sound := (dpStateRat_sound hW_col hB_col hWB_perm (k' + 1)).spec hdp_eq
          omega
      have hp_tgt_w : p_tgt.addWeight (scheduleEdgeWeight P kEff) =
          p_sink.addWeight (scheduleEdgeWeight P kEff) := by
        simp [p_tgt, Path.addWeight_cons]
      refine ⟨s_dp, List.mem_append_right _ (by simp [hdp_eq]), hs_col, ?_⟩
      linarith [hdp_le, hp_tgt_w, hp_sink_w]
    · obtain ⟨S_cand, hmem1, hc1, hle1⟩ :=
        solveTwoColorRat_oneChange_exists hW_map hB_map hopt_eff hsort hle2
      exact ⟨S_cand, List.mem_append_left _ hmem1, hc1, hle1⟩
  obtain ⟨S_cand, hcand_mem, hcand_col, hcand_temp⟩ := hex_cand
  let step := fun acc (S : List (ℚ × Bool)) ↦
    if decide (totalColorChangeRat S ≤ kEff) then pickCheaperOpt acc (some S) else acc
  obtain ⟨s_out, hs_out, hs_le⟩ := candStep_foldl_le_mem kEff cands none hcand_mem hcand_col
  have hs_feas : IsFeasibleSchedule P kHat (s_out.map toRealJob) :=
    candStep_sound hkEff_le cands hcands_sched (fun _ h ↦ by simp at h) s_out hs_out
  have hsol_eq : solveTwoColorRat jobs kHat = s_out := by
    rw [solveTwoColorRat_def]; dsimp only
    change (cands.foldl step none).getD (W ++ B) = s_out
    rw [hs_out, Option.getD_some]
  rw [hsol_eq]
  refine isOptimalSchedule_iff.mpr ⟨hs_feas, fun S' hS' ↦ ?_⟩
  have hle_temp : totalTempChange (s_out.map toRealJob) ≤ totalTempChange S_star := by
    rw [← totalTempChangeRat_cast]
    exact (Rat.cast_le.mpr hs_le).trans hcand_temp
  exact hle_temp.trans (hS_min S' hS')

end Papers.arxiv_2507_20611
