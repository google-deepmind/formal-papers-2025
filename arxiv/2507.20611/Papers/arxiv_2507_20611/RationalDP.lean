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

public import Papers.arxiv_2507_20611.RationalSolver
public import Papers.arxiv_2507_20611.PathCompleteness

import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

/-!
# Dynamic Programming Invariants for `solveTwoColorRat`

Exact table specifications, cell invariants (`TableCellSound`), layer-exit soundness
(`ExitSound`), and one-step DP optimality bounds for `dpBestExitWB` (`RationalSolver.lean`).

## Main declarations

- `toRealJob_injective`, `totalTempChangeRat_cast`, `totalColorChangeRat_eq`
- `sortByTempAscRat_map_eq`, `orientFirstBlockRat_tempCost`, `orientLastBlockRat_tempCost`
- `dpStateRat`, `dpStateRat_sound`, `dpStateRat_exit_mono`
- `dpStateRat_whiteCardStep`, `dpStateRat_blackCardStep`
- `dpStateRat_whiteToBlackCard`, `dpStateRat_blackToWhiteCard`
- `dpStateRat_whiteToBlackExit`, `dpStateRat_blackToWhiteExit`

## Source correspondence

- `algorithm.tex` (lines 44–46, Corollary 4.1): DP table invariants supporting
  `solveTwoColorRat_optimal` (`Papers/arxiv_2507_20611/RationalOptimality.lean`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2507_20611

open Finset List Quiver

/-! ### Rational-to-Real Correspondence -/

/-- Lifting rational jobs `(ℚ × Bool)` to `Job Bool := ℝ × Bool` is injective. -/
theorem toRealJob_injective : Function.Injective toRealJob := by
  intro ⟨t₁, c₁⟩ ⟨t₂, c₂⟩ h
  simp only [toRealJob_def, Prod.mk.injEq, Rat.cast_inj] at h
  exact Prod.ext h.1 h.2

lemma toRealJob_temp (q : ℚ × Bool) : (toRealJob q).temp = (q.1 : ℝ) := by
  rw [job_temp_apply, toRealJob_def]

lemma toRealJob_color (q : ℚ × Bool) : (toRealJob q).color = q.2 := by
  rw [job_color_apply, toRealJob_def]

private lemma ratAbs_cast (q : ℚ) : (ratAbs q : ℝ) = |(q : ℝ)| := by
  rw [ratAbs_def]
  split_ifs with h
  · simp only [decide_eq_true_eq] at h
    have hr : (q : ℝ) < 0 := Rat.cast_lt_zero.mpr h
    rw [Rat.cast_neg, abs_of_neg hr]
  · simp only [decide_eq_true_eq, not_lt] at h
    have hr : 0 ≤ (q : ℝ) := Rat.cast_nonneg.mpr h
    rw [abs_of_nonneg hr]

private lemma foldl_add_rat (a : ℚ) :
    ∀ (l : List ℚ), l.foldl (· + ·) a = a + l.sum
  | [] => by simp
  | x :: xs => by
    simp only [List.foldl_cons, List.sum_cons, foldl_add_rat (a + x) xs, add_assoc]

/-- Casting `totalTempChangeRat S` to `ℝ` equals `totalTempChange (S.map toRealJob)`. -/
theorem totalTempChangeRat_cast :
    ∀ (S : List (ℚ × Bool)), (totalTempChangeRat S : ℝ) = totalTempChange (S.map toRealJob)
  | [] => by simp [totalTempChangeRat_def]
  | [x] => by simp [totalTempChangeRat_def]
  | x :: y :: rest => by
    have ih := totalTempChangeRat_cast (y :: rest)
    rw [totalTempChangeRat_def] at ih ⊢
    simp only [List.tail_cons, List.zip_cons_cons, List.map_cons, foldl_add_rat, zero_add,
      List.sum_cons, Rat.cast_add, totalTempChange_cons_cons, toRealJob_temp]
      at ih ⊢
    rw [ratAbs_cast, Rat.cast_sub, ih]

/-- `totalColorChangeRat S` equals `totalColorChange (S.map toRealJob)`. -/
theorem totalColorChangeRat_eq :
    ∀ (S : List (ℚ × Bool)), totalColorChangeRat S = totalColorChange (S.map toRealJob)
  | [] => by simp [totalColorChangeRat_def]
  | [x] => by simp [totalColorChangeRat_def]
  | x :: y :: rest => by
    have ih := totalColorChangeRat_eq (y :: rest)
    rw [totalColorChangeRat_def] at ih ⊢
    simp only [List.tail_cons, List.zip_cons_cons, List.countP_cons, bne_iff_ne, ne_eq,
      List.map_cons, totalColorChange_cons_cons, toRealJob_color] at ih ⊢
    split_ifs with h <;> omega

lemma totalColorChangeRat_mono {c : Bool} {L : List (ℚ × Bool)} (h : ∀ q ∈ L, q.2 = c) :
    totalColorChangeRat L = 0 := by
  rw [totalColorChangeRat_eq]
  induction L with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b rest' =>
      rw [List.map_cons, List.map_cons, totalColorChange_cons_cons]
      have ha : a.2 = c := h a mem_cons_self
      have hb : b.2 = c := h b (mem_cons_of_mem a mem_cons_self)
      simp only [toRealJob_color, ha, hb, ↓reduceIte, zero_add]
      exact ih (fun q hq ↦ h q (mem_cons_of_mem a hq))

lemma totalColorChangeRat_append_singleton {L : List (ℚ × Bool)} (hL : L ≠ [])
    (y : ℚ × Bool) :
    totalColorChangeRat (L ++ [y]) =
      totalColorChangeRat L + (if (L.getLast hL).2 = y.2 then 0 else 1) := by
  rw [totalColorChangeRat_eq, List.map_append, List.map_singleton, totalColorChange_append,
    totalColorChange_singleton, add_zero, ← totalColorChangeRat_eq,
    colorJunctionCost_eq_of_ne_nil (by simp [hL]) (cons_ne_nil _ _)]
  simp [List.getLast_map, toRealJob_def]

lemma totalTempChangeRat_append_singleton {L : List (ℚ × Bool)} (hL : L ≠ [])
    (y : ℚ × Bool) :
    (totalTempChangeRat (L ++ [y]) : ℝ) =
      (totalTempChangeRat L : ℝ) + |(y.1 : ℝ) - ((L.getLast hL).1 : ℝ)| := by
  rw [totalTempChangeRat_cast, List.map_append, List.map_singleton, totalTempChange_append,
    totalTempChange_singleton, add_zero, ← totalTempChangeRat_cast,
    tempJunctionCost_eq_of_ne_nil (by simp [hL]) (cons_ne_nil _ _)]
  simp [List.getLast_map, toRealJob_def]

private lemma sortByTempAscRat_perm (xs : List (ℚ × Bool)) :
    (sortByTempAscRat xs).Perm xs := by
  rw [sortByTempAscRat_def]
  exact List.mergeSort_perm xs _

private lemma sortByTempAscRat_pairwise (xs : List (ℚ × Bool)) :
    (sortByTempAscRat xs).Pairwise (fun a b ↦ a.1 ≤ b.1) := by
  rw [sortByTempAscRat_def]
  have h := List.pairwise_mergeSort (le := fun a b : ℚ × Bool ↦ decide (a.1 ≤ b.1))
    (fun a b c ↦ by simp only [decide_eq_true_eq]; exact le_trans)
    (fun a b ↦ by simp only [decide_eq_true_eq, Bool.or_eq_true]; exact le_total a.1 b.1) xs
  exact h.imp (by intro a b hab; simpa using hab)

/-- Sorting duplicate-free rational jobs of color `c` and lifting to `Job Bool` produces
`sortedColorJobs P c` identically. -/
theorem sortByTempAscRat_map_eq (jobs : List (ℚ × Bool)) (hnodup : jobs.Nodup) (c : Bool) :
    (sortByTempAscRat (jobs.filter fun p ↦ p.2 == c)).map toRealJob =
      sortedColorJobs (jobs.map toRealJob).toFinset c := by
  set P := (jobs.map toRealJob).toFinset
  have hmap_nodup : (jobs.map toRealJob).Nodup := hnodup.map toRealJob_injective
  have hperm_P : (jobs.map toRealJob).Perm P.toList :=
    (List.perm_ext_iff_of_nodup hmap_nodup (Finset.nodup_toList P)).mpr fun x ↦ by simp [P]
  have hflt_eq : ∀ xs : List (ℚ × Bool),
      (xs.filter fun p ↦ p.2 == c).map toRealJob =
        (xs.map toRealJob).filter fun q ↦ decide (q.color = c) := by
    intro xs
    induction xs with
    | nil => simp
    | cons a rest ih =>
      simp only [List.filter_cons, List.map_cons]
      by_cases ha : a.2 = c
      · simp only [ha, beq_self_eq_true, toRealJob_color, decide_true]
        exact congrArg (toRealJob a :: ·) ih
      · simp only [beq_iff_eq, ha, toRealJob_color, decide_eq_true_eq]
        simpa [ha] using ih
  have hperm_out :
      ((sortByTempAscRat (jobs.filter fun p ↦ p.2 == c)).map toRealJob).Perm
        (sortedColorJobs P c) := by
    refine ((sortByTempAscRat_perm _).map toRealJob).trans ?_
    rw [hflt_eq jobs]
    exact (hperm_P.filter _).trans (sortedColorJobs_perm_filter P c).symm
  have hnod_out : ((sortByTempAscRat (jobs.filter fun p ↦ p.2 == c)).map toRealJob).Nodup :=
    hperm_out.nodup_iff.mpr (sortedColorJobs_nodup P c)
  have hpw_le :
      ((sortByTempAscRat (jobs.filter fun p ↦ p.2 == c)).map toRealJob).Pairwise
        (fun a b ↦ a.temp ≤ b.temp) := by
    rw [List.pairwise_map]
    exact (sortByTempAscRat_pairwise _).imp (fun h ↦ by
      simp only [toRealJob_temp]; exact Rat.cast_le.mpr h)
  have hpw1 :
      ((sortByTempAscRat (jobs.filter fun p ↦ p.2 == c)).map toRealJob).Pairwise
        (fun a b ↦ a.temp < b.temp) := by
    refine (hpw_le.and hnod_out).imp_of_mem (fun {a b} ha hb ⟨hle, hne⟩ ↦ ?_)
    refine lt_of_le_of_ne hle (fun heq ↦ hne ?_)
    have hca : a.color = c := sortedColorJobs_color (hperm_out.mem_iff.mp ha)
    have hcb : b.color = c := sortedColorJobs_color (hperm_out.mem_iff.mp hb)
    exact Prod.ext (by simpa [job_temp_apply] using heq)
      (by simpa [job_color_apply] using hca.trans hcb.symm)
  exact hperm_out.eq_of_pairwise' hpw1
    (isInternallySortedInc_iff.mp (sortedColorJobs_pairwise_lt P c))

lemma sortBlockAsc_eq_self_of_inc {α : Type*} {B : List (Job α)}
    (hinc : IsInternallySortedInc B) : sortBlockAsc B = B := by
  have hdist : B.Pairwise (fun a b ↦ a.temp ≠ b.temp) :=
    (isInternallySortedInc_iff.mp hinc).imp (fun h ↦ ne_of_lt h)
  exact (sortBlockAsc_perm B).eq_of_pairwise'
    (isInternallySortedInc_iff.mp (isInternallySortedInc_sortBlockAsc hdist))
    (isInternallySortedInc_iff.mp hinc)

lemma sortBlockDesc_eq_reverse_of_inc {α : Type*} {B : List (Job α)}
    (hinc : IsInternallySortedInc B) : sortBlockDesc B = B.reverse := by
  have hdist : B.Pairwise (fun a b ↦ a.temp ≠ b.temp) :=
    (isInternallySortedInc_iff.mp hinc).imp (fun h ↦ ne_of_lt h)
  have hperm : (sortBlockDesc B).Perm B.reverse :=
    (sortBlockDesc_perm B).trans (List.reverse_perm B).symm
  exact hperm.eq_of_pairwise'
    (isInternallySortedDec_iff.mp (isInternallySortedDec_sortBlockDesc hdist))
    (isInternallySortedDec_iff.mp hinc.reverse)

lemma headD_eq_head {α : Type*} {l : List α} (hne : l ≠ []) (d : α) :
    l.headD d = l.head hne := by
  cases l with
  | nil => contradiction
  | cons _ _ => rfl

lemma reverse_headD_eq_getLast' {α : Type*} {l : List α} (hne : l ≠ []) (d : α) :
    l.reverse.headD d = l.getLast hne := by
  have hrev_ne : l.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hne
  rw [headD_eq_head hrev_ne, List.head_reverse hrev_ne]

lemma orientFirstBlockRat_perm (xs : List (ℚ × Bool)) (next : ℚ × Bool) :
    (orientFirstBlockRat xs next).Perm xs := by
  rw [orientFirstBlockRat_def]; dsimp only
  split_ifs
  · exact List.Perm.refl _
  · exact List.reverse_perm _

lemma orientLastBlockRat_perm (xs : List (ℚ × Bool)) (prev : ℚ × Bool) :
    (orientLastBlockRat xs prev).Perm xs := by
  rw [orientLastBlockRat_def]; dsimp only
  split_ifs
  · exact List.Perm.refl _
  · exact List.reverse_perm _

lemma orientFirstBlockRat_tempCost {xs : List (ℚ × Bool)} (hne : xs ≠ [])
    (hinc : IsInternallySortedInc (xs.map toRealJob)) (next : ℚ × Bool) :
    (totalTempChangeRat (orientFirstBlockRat xs next ++ [next]) : ℝ) =
      (blockMaxTemp (xs.map toRealJob) - blockMinTemp (xs.map toRealJob)) +
        min |(toRealJob next).temp - blockMaxTemp (xs.map toRealJob)|
            |(toRealJob next).temp - blockMinTemp (xs.map toRealJob)| := by
  have hne_r : xs.map toRealJob ≠ [] := by simp [hne]
  have hmin : ((xs.headD next).1 : ℝ) = blockMinTemp (xs.map toRealJob) := by
    rw [← hinc.head_temp_eq hne_r, headD_eq_head hne, List.head_map, toRealJob_temp]
  have hmax : ((xs.reverse.headD next).1 : ℝ) = blockMaxTemp (xs.map toRealJob) := by
    rw [← hinc.getLast_temp_eq hne_r, reverse_headD_eq_getLast' hne, List.getLast_map,
      toRealJob_temp]
  have htot : totalTempChange (xs.map toRealJob) =
      blockMaxTemp (xs.map toRealJob) - blockMinTemp (xs.map toRealJob) :=
    lemma_internal_ordering_block_a_eq hne_r (isInternallySorted_iff.mpr (Or.inl hinc))
  rw [orientFirstBlockRat_def]; dsimp only
  split_ifs with h
  · have hlast : ((xs.map toRealJob).getLast hne_r).temp = blockMaxTemp (xs.map toRealJob) :=
      hinc.getLast_temp_eq hne_r
    have hle : |(toRealJob next).temp - blockMaxTemp (xs.map toRealJob)| ≤
        |(toRealJob next).temp - blockMinTemp (xs.map toRealJob)| := by
      have h' := Rat.cast_le (K := ℝ).mpr (decide_eq_true_eq.mp h)
      rw [ratAbs_cast, ratAbs_cast, Rat.cast_sub, Rat.cast_sub, hmax, hmin] at h'
      rw [toRealJob_temp]; exact h'
    rw [totalTempChangeRat_cast, List.map_append, List.map_singleton, totalTempChange_append,
      tempJunctionCost_eq_of_ne_nil hne_r (cons_ne_nil _ _), totalTempChange_singleton, add_zero,
      htot, List.head_singleton, hlast, min_eq_left hle]
  · have hrev_ne_r : xs.reverse.map toRealJob ≠ [] := by simp [hne]
    have htot_rev : totalTempChange (xs.reverse.map toRealJob) =
        blockMaxTemp (xs.map toRealJob) - blockMinTemp (xs.map toRealJob) := by
      rw [List.map_reverse, totalTempChange_reverse]; exact htot
    have hlast : ((xs.reverse.map toRealJob).getLast hrev_ne_r).temp =
        blockMinTemp (xs.map toRealJob) := by
      rw [List.getLast_map, List.getLast_reverse, ← List.head_map (f := toRealJob)]
      exact hinc.head_temp_eq hne_r
    have hgt : |(toRealJob next).temp - blockMinTemp (xs.map toRealJob)| ≤
        |(toRealJob next).temp - blockMaxTemp (xs.map toRealJob)| := by
      simp only [decide_eq_true_eq, not_le] at h
      have h' := (Rat.cast_lt (K := ℝ).mpr h).le
      rw [ratAbs_cast, ratAbs_cast, Rat.cast_sub, Rat.cast_sub, hmax, hmin] at h'
      rw [toRealJob_temp]; exact h'
    rw [totalTempChangeRat_cast, List.map_append, List.map_singleton, totalTempChange_append,
      tempJunctionCost_eq_of_ne_nil hrev_ne_r (cons_ne_nil _ _), totalTempChange_singleton,
      add_zero, htot_rev, List.head_singleton, hlast, min_eq_right hgt]

lemma orientLastBlockRat_tempCost {xs : List (ℚ × Bool)} (hne : xs ≠ [])
    (hinc : IsInternallySortedInc (xs.map toRealJob)) {s : List (ℚ × Bool)} (hs : s ≠ [])
    {prev : ℚ × Bool} (hlast : s.getLast hs = prev) :
    (totalTempChangeRat (s ++ orientLastBlockRat xs prev) : ℝ) =
      (totalTempChangeRat s : ℝ) +
        min |blockMinTemp (xs.map toRealJob) - (toRealJob prev).temp|
            |blockMaxTemp (xs.map toRealJob) - (toRealJob prev).temp| +
        (blockMaxTemp (xs.map toRealJob) - blockMinTemp (xs.map toRealJob)) := by
  have hne_r : xs.map toRealJob ≠ [] := by simp [hne]
  have hs_r : s.map toRealJob ≠ [] := by simp [hs]
  have hget : (s.map toRealJob).getLast hs_r = toRealJob prev := by
    rw [List.getLast_map, hlast]
  have hmin : ((xs.headD prev).1 : ℝ) = blockMinTemp (xs.map toRealJob) := by
    rw [← hinc.head_temp_eq hne_r, headD_eq_head hne, List.head_map, toRealJob_temp]
  have hmax : ((xs.reverse.headD prev).1 : ℝ) = blockMaxTemp (xs.map toRealJob) := by
    rw [← hinc.getLast_temp_eq hne_r, reverse_headD_eq_getLast' hne, List.getLast_map,
      toRealJob_temp]
  have htot : totalTempChange (xs.map toRealJob) =
      blockMaxTemp (xs.map toRealJob) - blockMinTemp (xs.map toRealJob) :=
    lemma_internal_ordering_block_a_eq hne_r (isInternallySorted_iff.mpr (Or.inl hinc))
  rw [orientLastBlockRat_def]; dsimp only
  split_ifs with h
  · have hhead : ((xs.map toRealJob).head hne_r).temp = blockMinTemp (xs.map toRealJob) :=
      hinc.head_temp_eq hne_r
    have hle : |blockMinTemp (xs.map toRealJob) - (toRealJob prev).temp| ≤
        |blockMaxTemp (xs.map toRealJob) - (toRealJob prev).temp| := by
      have h' := Rat.cast_le (K := ℝ).mpr (decide_eq_true_eq.mp h)
      rw [ratAbs_cast, ratAbs_cast, Rat.cast_sub, Rat.cast_sub, hmax, hmin] at h'
      rw [toRealJob_temp]; exact h'
    rw [totalTempChangeRat_cast, List.map_append, totalTempChange_append,
      totalTempChangeRat_cast, tempJunctionCost_eq_of_ne_nil hs_r hne_r, hget, hhead, htot,
      min_eq_left hle]
  · have hrev_ne_r : xs.reverse.map toRealJob ≠ [] := by simp [hne]
    have htot_rev : totalTempChange (xs.reverse.map toRealJob) =
        blockMaxTemp (xs.map toRealJob) - blockMinTemp (xs.map toRealJob) := by
      rw [List.map_reverse, totalTempChange_reverse]; exact htot
    have hhead : ((xs.reverse.map toRealJob).head hrev_ne_r).temp =
        blockMaxTemp (xs.map toRealJob) := by
      rw [List.head_map, List.head_reverse, ← List.getLast_map (f := toRealJob)]
      exact hinc.getLast_temp_eq hne_r
    have hgt : |blockMaxTemp (xs.map toRealJob) - (toRealJob prev).temp| ≤
        |blockMinTemp (xs.map toRealJob) - (toRealJob prev).temp| := by
      simp only [decide_eq_true_eq, not_le] at h
      have h' := (Rat.cast_lt (K := ℝ).mpr h).le
      rw [ratAbs_cast, ratAbs_cast, Rat.cast_sub, Rat.cast_sub, hmax, hmin] at h'
      rw [toRealJob_temp]; exact h'
    rw [totalTempChangeRat_cast, List.map_append, totalTempChange_append,
      totalTempChangeRat_cast, tempJunctionCost_eq_of_ne_nil hs_r hrev_ne_r, hget, hhead,
      htot_rev, min_eq_right hgt]

/-! ### DP History and Selection Helpers -/

private lemma histEmit_take_spec {α β γ : Type*} (xs : List α)
    (init : γ) (step : γ → α → γ) (emit : γ → β) :
    let fn := fun (acc : γ × List β) x ↦ (step acc.1 x, emit (step acc.1 x) :: acc.2)
    ∀ (n : ℕ) (hn : n ≤ xs.length),
      let res := (xs.take n).foldl fn (init, [emit init])
      res.2.reverse.length = n + 1 ∧
      (∃ (hn_lt : n < res.2.reverse.length), res.2.reverse[n]'hn_lt = emit res.1) ∧
      (∃ (h0_lt : 0 < res.2.reverse.length), res.2.reverse[0]'h0_lt = emit init) ∧
      ∀ m (hm : m < n), ∃ g_m, ∃ (hm_lt : m < res.2.reverse.length),
        ∃ (hm1_lt : m + 1 < res.2.reverse.length),
          res.2.reverse[m]'hm_lt = emit g_m ∧
          res.2.reverse[m + 1]'hm1_lt = emit (step g_m (xs[m]'(by omega))) := by
  intro fn n hn
  induction n with
  | zero =>
    refine ⟨by simp, ⟨by simp, by simp⟩, ⟨by simp, by simp⟩, fun m hm ↦ by omega⟩
  | succ k ih =>
    have ih' := ih (Nat.le_of_lt hn)
    set prev := (xs.take k).foldl fn (init, [emit init])
    have htake : xs.take (k + 1) = xs.take k ++ [xs[k]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hn, Option.toList_some]
    have hstep : (xs.take (k + 1)).foldl fn (init, [emit init]) =
        (step prev.1 xs[k], emit (step prev.1 xs[k]) :: prev.2) := by
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hrev : ((xs.take (k + 1)).foldl fn (init, [emit init])).2.reverse =
        prev.2.reverse ++ [emit (step prev.1 xs[k])] := by
      rw [hstep, List.reverse_cons]
    have hlen : ((xs.take (k + 1)).foldl fn (init, [emit init])).2.reverse.length = k + 2 := by
      rw [hrev, List.length_append, ih'.1]; simp
    refine ⟨hlen, ⟨by omega, ?_⟩, ⟨by omega, ?_⟩, fun m hm ↦ ?_⟩
    · have hk1 : k + 1 < (prev.2.reverse ++ [emit (step prev.1 xs[k])]).length := by
        rw [List.length_append, ih'.1]; simp
      have heq1 : ((xs.take (k + 1)).foldl fn (init, [emit init])).2.reverse[k + 1]'(by omega) =
          (prev.2.reverse ++ [emit (step prev.1 xs[k])])[k + 1]'hk1 := by
        simp only [hrev]
      rw [heq1, List.getElem_append_right (by rw [ih'.1])]
      simp [ih'.1, hstep]
    · have h0 : 0 < (prev.2.reverse ++ [emit (step prev.1 xs[k])]).length := by
        rw [List.length_append, ih'.1]; simp
      have heq0 : ((xs.take (k + 1)).foldl fn (init, [emit init])).2.reverse[0]'(by omega) =
          (prev.2.reverse ++ [emit (step prev.1 xs[k])])[0]'h0 := by
        simp only [hrev]
      rw [heq0, List.getElem_append_left (by rw [ih'.1]; omega)]
      exact ih'.2.2.1.2
    · by_cases hmk : m < k
      · obtain ⟨gm, hm_lt, hm1_lt, hgm1, hgm2⟩ := ih'.2.2.2 m hmk
        refine ⟨gm, by omega, by omega, ?_, ?_⟩
        · have heq : ((xs.take (k + 1)).foldl fn (init, [emit init])).2.reverse[m]'(by omega) =
              (prev.2.reverse ++ [emit (step prev.1 xs[k])])[m]'(by
                rw [List.length_append, ih'.1]; simp; omega) := by simp only [hrev]
          rw [heq, List.getElem_append_left (by rw [ih'.1]; omega)]
          exact hgm1
        · have heq : ((xs.take (k + 1)).foldl fn (init, [emit init])).2.reverse[m + 1]'(by
              omega) = (prev.2.reverse ++ [emit (step prev.1 xs[k])])[m + 1]'(by
                rw [List.length_append, ih'.1]; simp; omega) := by simp only [hrev]
          rw [heq, List.getElem_append_left (by rw [ih'.1]; omega)]
          exact hgm2
      · have hmk_eq : m = k := by omega
        subst hmk_eq
        refine ⟨prev.1, by omega, by omega, ?_, ?_⟩
        · have heq : ((xs.take (m + 1)).foldl fn (init, [emit init])).2.reverse[m]'(by omega) =
              (prev.2.reverse ++ [emit (step prev.1 xs[m])])[m]'(by
                rw [List.length_append, ih'.1]; simp) := by simp only [hrev]
          rw [heq, List.getElem_append_left (by rw [ih'.1]; omega)]
          exact ih'.2.1.2
        · have heq : ((xs.take (m + 1)).foldl fn (init, [emit init])).2.reverse[m + 1]'(by
              omega) = (prev.2.reverse ++ [emit (step prev.1 xs[m])])[m + 1]'(by
                rw [List.length_append, ih'.1]; simp) := by simp only [hrev]
          rw [heq, List.getElem_append_right (by rw [ih'.1])]
          simp [ih'.1]

private lemma histEmit_spec {α β γ : Type*} (xs : List α)
    (init : γ) (step : γ → α → γ) (emit : γ → β) :
    let res := (xs.foldl (fun (acc : γ × List β) x ↦
      (step acc.1 x, emit (step acc.1 x) :: acc.2)) (init, [emit init])).2.reverse
    res.length = xs.length + 1 ∧
    (∃ (h0 : 0 < res.length), res[0]'h0 = emit init) ∧
    ∀ m (hm : m < xs.length), ∃ g_m, ∃ (hm_lt : m < res.length),
      ∃ (hm1_lt : m + 1 < res.length),
        res[m]'hm_lt = emit g_m ∧ res[m + 1]'hm1_lt = emit (step g_m xs[m]) := by
  have h := histEmit_take_spec xs init step emit xs.length le_rfl
  rw [List.take_length] at h
  exact ⟨h.1, h.2.2.1, fun m hm ↦ h.2.2.2 m hm⟩

private lemma histEmit_id_spec {α γ : Type*} (xs : List α)
    (init : γ) (step : γ → α → γ) :
    let res := (xs.foldl (fun (acc : γ × List γ) x ↦
      (step acc.1 x, step acc.1 x :: acc.2)) (init, [init])).2.reverse
    res.length = xs.length + 1 ∧
    (∃ (h0 : 0 < res.length), res[0]'h0 = init) ∧
    ∀ m (hm : m < xs.length), ∃ (hm_lt : m < res.length),
      ∃ (hm1_lt : m + 1 < res.length),
        res[m + 1]'hm1_lt = step (res[m]'hm_lt) xs[m] := by
  have h := histEmit_spec xs init step id
  refine ⟨h.1, h.2.1, fun m hm ↦ ?_⟩
  obtain ⟨gm, hm_lt, hm1_lt, h1, h2⟩ := h.2.2 m hm
  exact ⟨hm_lt, hm1_lt, by simpa [id] using h2.trans (congrArg (step · xs[m]) h1.symm)⟩


lemma pickCheaperOpt_le_left {a b : Option (List (ℚ × Bool))} {sa : List (ℚ × Bool)}
    (ha : a = some sa) :
    ∃ s, pickCheaperOpt a b = some s ∧ totalTempChangeRat s ≤ totalTempChangeRat sa := by
  subst ha
  cases b with
  | none => exact ⟨sa, by simp [pickCheaperOpt_def], le_rfl⟩
  | some sb =>
    simp only [pickCheaperOpt_def, Option.elim_some]
    split_ifs with h
    · exact ⟨sa, rfl, le_rfl⟩
    · simp only [decide_eq_true_eq, not_le] at h
      exact ⟨sb, rfl, h.le⟩

lemma pickCheaperOpt_le_right {a b : Option (List (ℚ × Bool))} {sb : List (ℚ × Bool)}
    (hb : b = some sb) :
    ∃ s, pickCheaperOpt a b = some s ∧ totalTempChangeRat s ≤ totalTempChangeRat sb := by
  subst hb
  cases a with
  | none => exact ⟨sb, by simp [pickCheaperOpt_def], le_rfl⟩
  | some sa =>
    simp only [pickCheaperOpt_def, Option.elim_some]
    split_ifs with h
    · simp only [decide_eq_true_eq] at h
      exact ⟨sa, rfl, h⟩
    · exact ⟨sb, rfl, le_rfl⟩

lemma foldl_pickCheaperOpt_le_init (xs : List (Option (List (ℚ × Bool))))
    {init : Option (List (ℚ × Bool))} {s₀ : List (ℚ × Bool)} (hinit : init = some s₀) :
    ∃ s, xs.foldl pickCheaperOpt init = some s ∧
      totalTempChangeRat s ≤ totalTempChangeRat s₀ := by
  induction xs generalizing init s₀ with
  | nil => exact ⟨s₀, hinit, le_rfl⟩
  | cons a rest ih =>
    simp only [List.foldl_cons]
    obtain ⟨s₁, h1, hle1⟩ := pickCheaperOpt_le_left (b := a) hinit
    obtain ⟨s₂, h2, hle2⟩ := ih h1
    exact ⟨s₂, h2, hle2.trans hle1⟩

lemma foldl_pickCheaperOpt_le_mem (xs : List (Option (List (ℚ × Bool))))
    (init : Option (List (ℚ × Bool))) {s₀ : List (ℚ × Bool)} (hmem : some s₀ ∈ xs) :
    ∃ s, xs.foldl pickCheaperOpt init = some s ∧
      totalTempChangeRat s ≤ totalTempChangeRat s₀ := by
  induction xs generalizing init with
  | nil => cases hmem
  | cons a rest ih =>
    simp only [List.foldl_cons, List.mem_cons] at hmem ⊢
    rcases hmem with rfl | hrest
    · obtain ⟨s₁, h1, hle1⟩ := pickCheaperOpt_le_right (a := init) rfl
      obtain ⟨s₂, h2, hle2⟩ := foldl_pickCheaperOpt_le_init rest h1
      exact ⟨s₂, h2, hle2.trans hle1⟩
    · exact ih _ hrest

lemma foldl_pickCheaperOpt_sound
    (xs : List (Option (List (ℚ × Bool)))) (init : Option (List (ℚ × Bool)))
    {Inv : List (ℚ × Bool) → Prop}
    (hinit : ∀ s, init = some s → Inv s)
    (hxs : ∀ o ∈ xs, ∀ s, o = some s → Inv s) :
    ∀ s, xs.foldl pickCheaperOpt init = some s → Inv s := by
  intro s hs
  rcases foldl_pickCheaperOpt_mem_or_eq xs init with heq | ⟨o, ho, heq⟩
  · rw [heq] at hs
    exact hinit s hs
  · rw [heq] at hs
    exact hxs o ho s hs

/-! ### Exact Table Specifications and DP Soundness -/

/-- DP table entry at row `i` and column `j`, defaulting to `none`. -/
def cellAt (T : List (List (Option (List (ℚ × Bool))))) (i j : ℕ) : Option (List (ℚ × Bool)) :=
  (T.getD i []).getD j none

lemma cellAt_eq_getElem {T : List (List (Option (List (ℚ × Bool))))} {i j : ℕ}
    (hi : i < T.length) (hj : j < T[i].length) : cellAt T i j = T[i][j] := by
  simp only [cellAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    Option.getD_some, List.getElem?_eq_getElem hj]

/-- Dimensions invariant for a DP table indexed by white list `W` and black list `B`. -/
def TableDims (W B : List (ℚ × Bool)) (T : List (List (Option (List (ℚ × Bool))))) : Prop :=
  T.length = W.length ∧ ∀ i (hi : i < T.length), T[i].length = B.length

lemma TableDims.len {W B : List (ℚ × Bool)} {T : List (List (Option (List (ℚ × Bool))))}
    (hd : TableDims W B T) : T.length = W.length := hd.1

lemma TableDims.row_len {W B : List (ℚ × Bool)} {T : List (List (Option (List (ℚ × Bool))))}
    (hd : TableDims W B T) (i : ℕ) (hi : i < W.length) :
    (T[i]'(by rw [hd.1]; exact hi)).length = B.length := hd.2 i (by rw [hd.1]; exact hi)

/-- Soundness invariant for each DP table cell `(i, j)` at layer `r` and terminal color `c`. -/
def TableCellSound (W B : List (ℚ × Bool)) (r : ℕ) (c : Bool)
    (T : List (List (Option (List (ℚ × Bool))))) : Prop :=
  TableDims W B T ∧ ∀ i (_hi : i < W.length) j (_hj : j < B.length) s, cellAt T i j = some s →
    ∃ (hne : s ≠ []), s.getLast hne = (if c then B[j] else W[i]) ∧
      s.Perm (W.take (i + 1) ++ B.take (j + 1)) ∧ totalColorChangeRat s = r + 1

lemma TableCellSound.dims {W B : List (ℚ × Bool)} {r : ℕ} {c : Bool}
    {T : List (List (Option (List (ℚ × Bool))))} (h : TableCellSound W B r c T) :
    TableDims W B T := h.1

lemma TableCellSound.cell {W B : List (ℚ × Bool)} {r : ℕ} {c : Bool}
    {T : List (List (Option (List (ℚ × Bool))))} (h : TableCellSound W B r c T)
    {i : ℕ} (hi : i < W.length) {j : ℕ} (hj : j < B.length) {s : List (ℚ × Bool)}
    (hs : cellAt T i j = some s) :
    ∃ (hne : s ≠ []), s.getLast hne = (if c then B[j] else W[i]) ∧
      s.Perm (W.take (i + 1) ++ B.take (j + 1)) ∧ totalColorChangeRat s = r + 1 :=
  h.2 i hi j hj s hs

/-- Soundness invariant for an optional layer-exit schedule of `P` with color-change bound. -/
def ExitSound (P : Finset (Job Bool)) (rBound : ℕ) (o : Option (List (ℚ × Bool))) : Prop :=
  ∀ s, o = some s → IsSchedule P (s.map toRealJob) ∧ totalColorChangeRat s ≤ rBound

lemma ExitSound.spec {P : Finset (Job Bool)} {rBound : ℕ} {o : Option (List (ℚ × Bool))}
    (h : ExitSound P rBound o) {s : List (ℚ × Bool)} (hs : o = some s) :
    IsSchedule P (s.map toRealJob) ∧ totalColorChangeRat s ≤ rBound := h s hs

lemma initBlackTable_length (W B : List (ℚ × Bool)) : (initBlackTable W B).length = W.length := by
  simp [initBlackTable_def]

lemma initBlackRow_length (W B : List (ℚ × Bool)) (i : ℕ) :
    (initBlackRow W B i).length = B.length := by
  rw [initBlackRow_def]
  cases B with
  | nil => simp
  | cons bh bt =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
      List.tail_cons, List.length_cons]
    set initC := orientFirstBlockRat (W.take (i + 1)) bh ++ [bh]
    have hhist := histEmit_spec bt initC (fun acc b ↦ acc ++ [b]) some
    dsimp only at hhist ⊢
    rw [hhist.1]

private lemma getElem_row_congr {α : Type*} {r₁ r₂ : List α} (h : r₁ = r₂)
    {j : ℕ} (hj₁ : j < r₁.length) (hj₂ : j < r₂.length) : r₁[j]'hj₁ = r₂[j]'hj₂ := by
  subst h; rfl

private lemma initBlackRow_getElem_zero (W B : List (ℚ × Bool)) (i : ℕ) (hB : 0 < B.length) :
    (initBlackRow W B i)[0]'(by rw [initBlackRow_length]; exact hB) =
      some (orientFirstBlockRat (W.take (i + 1)) B[0] ++ [B[0]]) := by
  cases B with
  | nil => simp at hB
  | cons bh bt =>
    set initC := orientFirstBlockRat (W.take (i + 1)) bh ++ [bh]
    have hrow : initBlackRow W (bh :: bt) i =
        (bt.foldl (fun (acc : List (ℚ × Bool) × List (Option (List (ℚ × Bool)))) b ↦
          (acc.1 ++ [b], some (acc.1 ++ [b]) :: acc.2)) (initC, [some initC])).2.reverse := by
      rw [initBlackRow_def]; rfl
    have hhist := histEmit_spec bt initC (fun acc b ↦ acc ++ [b]) some
    simpa [hrow] using hhist.2.1.2

private lemma initBlackRow_getElem_succ (W B : List (ℚ × Bool)) (i j : ℕ)
    (hj : j + 1 < B.length) {s : List (ℚ × Bool)}
    (hs : (initBlackRow W B i)[j]'(by rw [initBlackRow_length]; omega) = some s) :
    (initBlackRow W B i)[j + 1]'(by rw [initBlackRow_length]; exact hj) =
      some (s ++ [B[j + 1]]) := by
  cases B with
  | nil => simp at hj
  | cons bh bt =>
    set initC := orientFirstBlockRat (W.take (i + 1)) bh ++ [bh]
    have hrow : initBlackRow W (bh :: bt) i =
        (bt.foldl (fun (acc : List (ℚ × Bool) × List (Option (List (ℚ × Bool)))) b ↦
          (acc.1 ++ [b], some (acc.1 ++ [b]) :: acc.2)) (initC, [some initC])).2.reverse := by
      rw [initBlackRow_def]; rfl
    simp only [List.length_cons] at hj
    have hhist := histEmit_spec bt initC (fun acc b ↦ acc ++ [b]) some
    obtain ⟨gm, _, _, hgm1, hgm2⟩ := hhist.2.2 j (by omega)
    simp only [hrow] at hs ⊢
    rw [hgm1, Option.some.injEq] at hs; subst hs; simpa using hgm2

lemma initBlackTable_spec (W B : List (ℚ × Bool))
    (hW_col : ∀ q ∈ W, q.2 = false) (hB_col : ∀ q ∈ B, q.2 = true) :
    TableDims W B (initBlackTable W B) ∧
    (∀ i (_hi : i < W.length) (hB : 0 < B.length),
      cellAt (initBlackTable W B) i 0 =
        some (orientFirstBlockRat (W.take (i + 1)) B[0] ++ [B[0]])) ∧
    (∀ i (_hi : i < W.length) j (hj : j + 1 < B.length) s,
      cellAt (initBlackTable W B) i j = some s →
      cellAt (initBlackTable W B) i (j + 1) = some (s ++ [B[j + 1]])) ∧
    (∀ i (_hi : i < W.length) j (hj : j < B.length), ∃ (s : List (ℚ × Bool)) (hne : s ≠ []),
      cellAt (initBlackTable W B) i j = some s ∧
      s.getLast hne = B[j] ∧
      s.Perm (W.take (i + 1) ++ B.take (j + 1)) ∧
      totalColorChangeRat s ≤ 1) := by
  have hrow_eq : ∀ i (_hi : i < W.length),
      (initBlackTable W B)[i]'(by rw [initBlackTable_length]; exact _hi) =
        initBlackRow W B i := fun i _ ↦ by simp [initBlackTable_def]
  have hrow_len : ∀ i (hi : i < (initBlackTable W B).length),
      (initBlackTable W B)[i].length = B.length := by
    intro i hi; rw [initBlackTable_length] at hi; rw [hrow_eq i hi, initBlackRow_length]
  have hdims : TableDims W B (initBlackTable W B) := ⟨initBlackTable_length W B, hrow_len⟩
  have h0_spec : ∀ i (hi : i < W.length) (hB : 0 < B.length),
      cellAt (initBlackTable W B) i 0 =
        some (orientFirstBlockRat (W.take (i + 1)) B[0] ++ [B[0]]) := fun i hi hB ↦ by
    rw [cellAt_eq_getElem (by rw [initBlackTable_length]; exact hi)
      (by rw [hdims.row_len i hi]; exact hB)]
    exact (getElem_row_congr (hrow_eq i hi) _ (by rw [initBlackRow_length]; exact hB)).trans
      (initBlackRow_getElem_zero W B i hB)
  have hstep_spec : ∀ i (hi : i < W.length) j (hj : j + 1 < B.length) s,
      cellAt (initBlackTable W B) i j = some s →
      cellAt (initBlackTable W B) i (j + 1) = some (s ++ [B[j + 1]]) := fun i hi j hj s hs ↦ by
    rw [cellAt_eq_getElem (by rw [initBlackTable_length]; exact hi)
      (by rw [hdims.row_len i hi]; omega)] at hs
    rw [cellAt_eq_getElem (by rw [initBlackTable_length]; exact hi)
      (by rw [hdims.row_len i hi]; exact hj)]
    rw [getElem_row_congr (hrow_eq i hi) _ (by rw [initBlackRow_length]; omega)] at hs
    exact (getElem_row_congr (hrow_eq i hi) _ (by rw [initBlackRow_length]; exact hj)).trans
      (initBlackRow_getElem_succ W B i j hj hs)
  refine ⟨hdims, h0_spec, hstep_spec, fun i hi j hj ↦ ?_⟩
  induction j with
  | zero =>
    set initC := orientFirstBlockRat (W.take (i + 1)) B[0] ++ [B[0]]
    refine ⟨initC, by simp [initC], h0_spec i hi hj, by simp [initC], ?_, ?_⟩
    · have hB1 : B.take 1 = [B[0]] := by
        rw [List.take_add_one, List.take_zero, List.getElem?_eq_getElem hj, Option.toList_some]; rfl
      rw [hB1]; exact (orientFirstBlockRat_perm _ _).append_right [B[0]]
    · have hW_or : ∀ q ∈ orientFirstBlockRat (W.take (i + 1)) B[0], q.2 = false := fun q hq ↦
        hW_col q (List.mem_of_mem_take ((orientFirstBlockRat_perm _ _).mem_iff.mp hq))
      cases h0 : orientFirstBlockRat (W.take (i + 1)) B[0] with
      | nil => simp [initC, h0, totalColorChangeRat_def]
      | cons a rest =>
        have hne_or : orientFirstBlockRat (W.take (i + 1)) B[0] ≠ [] := by simp [h0]
        rw [show initC = orientFirstBlockRat (W.take (i + 1)) B[0] ++ [B[0]] from rfl,
          totalColorChangeRat_append_singleton hne_or, totalColorChangeRat_mono hW_or]
        split_ifs <;> omega
  | succ k ih =>
    obtain ⟨s, hne, hs, hlast, hperm, hcol⟩ := ih (by omega)
    have hs1 := hstep_spec i hi k hj s hs
    refine ⟨s ++ [B[k + 1]], by simp, hs1, by simp, ?_, ?_⟩
    · have htake : B.take (k + 2) = B.take (k + 1) ++ [B[k + 1]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some]
      rw [htake, ← List.append_assoc]; exact hperm.append_right _
    · rw [totalColorChangeRat_append_singleton hne, hlast]
      have hc1 : B[k].2 = true := hB_col _ (List.getElem_mem _)
      have hc2 : B[k + 1].2 = true := hB_col _ (List.getElem_mem _)
      simp [hc1, hc2, hcol]

lemma initWhiteTable_length (W B : List (ℚ × Bool)) :
    (initWhiteTable W B).length = W.length := by
  rw [initWhiteTable_def]
  cases W with
  | nil => simp
  | cons wh wt =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
      List.tail_cons, List.length_cons]
    have hhist := histEmit_id_spec wt
      ((List.range B.length).map fun j ↦ some (orientFirstBlockRat (B.take (j + 1)) wh ++ [wh]))
      (fun (acc : List (Option (List (ℚ × Bool)))) w ↦ acc.map fun o ↦ o.map fun s ↦ s ++ [w])
    dsimp only at hhist ⊢
    rw [hhist.1]

lemma initWhiteTable_spec (W B : List (ℚ × Bool))
    (hW_col : ∀ q ∈ W, q.2 = false) (hB_col : ∀ q ∈ B, q.2 = true) :
    TableDims W B (initWhiteTable W B) ∧
    (∀ (hW : 0 < W.length) j (_hj : j < B.length),
      cellAt (initWhiteTable W B) 0 j =
        some (orientFirstBlockRat (B.take (j + 1)) W[0] ++ [W[0]])) ∧
    (∀ i' (hi' : i' + 1 < W.length) j (_hj : j < B.length) s,
      cellAt (initWhiteTable W B) i' j = some s →
      cellAt (initWhiteTable W B) (i' + 1) j = some (s ++ [W[i' + 1]])) ∧
    (∀ i (hi : i < W.length) j (_hj : j < B.length), ∃ (s : List (ℚ × Bool)) (hne : s ≠ []),
      cellAt (initWhiteTable W B) i j = some s ∧
      s.getLast hne = W[i] ∧
      s.Perm (W.take (i + 1) ++ B.take (j + 1)) ∧
      totalColorChangeRat s ≤ 1) := by
  cases W with
  | nil =>
    refine ⟨⟨by simp [initWhiteTable_def], fun i hi ↦ by
      simp [initWhiteTable_def] at hi⟩,
      fun hW ↦ by simp at hW, fun i' hi' ↦ by simp at hi', fun i hi ↦ by simp at hi⟩
  | cons wh wt =>
    set row0 : List (Option (List (ℚ × Bool))) :=
      (List.range B.length).map fun j ↦ some (orientFirstBlockRat (B.take (j + 1)) wh ++ [wh])
    have hhist := histEmit_id_spec wt row0
      (fun (acc : List (Option (List (ℚ × Bool)))) w ↦ acc.map fun o ↦ o.map fun s ↦ s ++ [w])
    have hres_eq : initWhiteTable (wh :: wt) B =
        (wt.foldl (fun (acc : List (Option (List (ℚ × Bool))) ×
            List (List (Option (List (ℚ × Bool))))) w ↦
          (acc.1.map fun o ↦ o.map fun s ↦ s ++ [w],
            (acc.1.map fun o ↦ o.map fun s ↦ s ++ [w]) :: acc.2))
          (row0, [row0])).2.reverse := by
      rw [initWhiteTable_def]; rfl
    have hres_len : (initWhiteTable (wh :: wt) B).length = (wh :: wt).length :=
      initWhiteTable_length (wh :: wt) B
    have h0_row : (initWhiteTable (wh :: wt) B)[0]'(by rw [hres_len]; simp) = row0 := by
      simpa [hres_eq] using hhist.2.1.2
    have hrow_step : ∀ i' (hi' : i' + 1 < (wh :: wt).length),
        (initWhiteTable (wh :: wt) B)[i' + 1]'(by rw [hres_len]; exact hi') =
          ((initWhiteTable (wh :: wt) B)[i']'(by rw [hres_len]; omega)).map
            fun o ↦ o.map fun s ↦ s ++ [(wh :: wt)[i' + 1]] := by
      intro i' hi'
      simp only [List.length_cons] at hi'
      obtain ⟨_, _, hgm⟩ := hhist.2.2 i' (by omega)
      simpa [hres_eq] using hgm
    have hrow_len : ∀ i (hi : i < (wh :: wt).length),
        ((initWhiteTable (wh :: wt) B)[i]'(by rw [hres_len]; exact hi)).length = B.length := by
      intro i hi
      induction i with
      | zero => simp [h0_row, row0]
      | succ k ih =>
        rw [hrow_step k hi, List.length_map]
        exact ih (by omega)
    have hdims : TableDims (wh :: wt) B (initWhiteTable (wh :: wt) B) :=
      ⟨hres_len, fun i hi ↦ hrow_len i (by rw [hres_len] at hi; exact hi)⟩
    have hrow0_get : ∀ (_ : 0 < (wh :: wt).length) j (hj : j < B.length),
        cellAt (initWhiteTable (wh :: wt) B) 0 j =
          some (orientFirstBlockRat (B.take (j + 1)) wh ++ [wh]) := by
      intro _ j hj
      rw [cellAt_eq_getElem (by rw [hres_len]; simp) (by rw [hrow_len 0 (by simp)]; exact hj)]
      simp [h0_row, row0]
    have hstep_cell : ∀ i' (hi' : i' + 1 < (wh :: wt).length) j (hj : j < B.length) s,
        cellAt (initWhiteTable (wh :: wt) B) i' j = some s →
        cellAt (initWhiteTable (wh :: wt) B) (i' + 1) j = some (s ++ [(wh :: wt)[i' + 1]]) := by
      intro i' hi' j hj s hs
      rw [cellAt_eq_getElem (by rw [hres_len]; omega)
        (by rw [hrow_len i' (by omega)]; exact hj)] at hs
      rw [cellAt_eq_getElem (by rw [hres_len]; exact hi')
        (by rw [hrow_len (i' + 1) hi']; exact hj)]
      simp only [hrow_step i' hi', List.getElem_map, hs, Option.map_some]
    refine ⟨hdims, hrow0_get, hstep_cell, fun i hi j hj ↦ ?_⟩
    induction i with
    | zero =>
      refine ⟨orientFirstBlockRat (B.take (j + 1)) wh ++ [wh], by simp,
        hrow0_get (by simp) j hj, by simp, ?_, ?_⟩
      · simp only [List.take_succ_cons, List.take_zero]
        exact ((orientFirstBlockRat_perm (B.take (j + 1)) wh).append_right [wh]).trans
          List.perm_append_comm
      · have hB_or : ∀ q ∈ orientFirstBlockRat (B.take (j + 1)) wh, q.2 = true := fun q hq ↦
          hB_col q (List.mem_of_mem_take ((orientFirstBlockRat_perm _ _).mem_iff.mp hq))
        cases h0 : orientFirstBlockRat (B.take (j + 1)) wh with
        | nil => simp [totalColorChangeRat_def]
        | cons a rest =>
          have hne_or : orientFirstBlockRat (B.take (j + 1)) wh ≠ [] := by simp [h0]
          rw [← h0, totalColorChangeRat_append_singleton hne_or,
            totalColorChangeRat_mono hB_or]
          split_ifs <;> omega
    | succ k ih =>
      obtain ⟨s, hne, hs, hlast, hperm, hcol⟩ := ih (by omega)
      have hs1 := hstep_cell k hi j hj s hs
      refine ⟨s ++ [(wh :: wt)[k + 1]], by simp, hs1, by simp, ?_, ?_⟩
      · have htake : (wh :: wt).take (k + 2) =
            (wh :: wt).take (k + 1) ++ [(wh :: wt)[k + 1]] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
        rw [htake, List.append_assoc]
        exact (hperm.append_right _).trans (by
          rw [List.append_assoc]
          exact List.Perm.append_left _ List.perm_append_comm)
      · rw [totalColorChangeRat_append_singleton hne, hlast]
        have hc1 : (wh :: wt)[k].2 = false := hW_col _ (List.getElem_mem _)
        have hc2 : (wh :: wt)[k + 1].2 = false := hW_col _ (List.getElem_mem _)
        rw [hc1, hc2]
        simpa using hcol

lemma stepBlackRow_length (B : List (ℚ × Bool))
    (prevRow : List (Option (List (ℚ × Bool)))) (hprev : prevRow.length = B.length) :
    (stepBlackRow B prevRow).length = B.length := by
  rw [stepBlackRow_def]
  cases B with
  | nil => simp
  | cons bh bt =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons,
      List.length_cons]
    have hhist := histEmit_id_spec (bt.zip prevRow) none
      (fun acc p ↦ pickCheaperOpt (p.2.map fun s ↦ s ++ [p.1]) (acc.map fun s ↦ s ++ [p.1]))
    dsimp only at hhist ⊢
    rw [hhist.1, List.length_zip, hprev, List.length_cons]
    omega

lemma stepBlackRow_getElem_zero (B : List (ℚ × Bool))
    (prevRow : List (Option (List (ℚ × Bool)))) (hprev : prevRow.length = B.length)
    (hB : 0 < B.length) :
    (stepBlackRow B prevRow)[0]'(by rw [stepBlackRow_length B prevRow hprev]; exact hB) =
      none := by
  cases B with
  | nil => simp at hB
  | cons bh bt =>
    have hstep_eq : stepBlackRow (bh :: bt) prevRow =
        ((bt.zip prevRow).foldl (fun (acc : Option (List (ℚ × Bool)) ×
            List (Option (List (ℚ × Bool)))) p ↦
          (pickCheaperOpt (p.2.map fun s ↦ s ++ [p.1]) (acc.1.map fun s ↦ s ++ [p.1]),
            pickCheaperOpt (p.2.map fun s ↦ s ++ [p.1]) (acc.1.map fun s ↦ s ++ [p.1]) ::
              acc.2)) (none, [none])).2.reverse := by
      rw [stepBlackRow_def]; rfl
    have hhist := histEmit_id_spec (bt.zip prevRow) none
      (fun acc p ↦ pickCheaperOpt (p.2.map fun s ↦ s ++ [p.1]) (acc.map fun s ↦ s ++ [p.1]))
    simpa [hstep_eq] using hhist.2.1.2

lemma stepBlackRow_getElem_succ (B : List (ℚ × Bool))
    (prevRow : List (Option (List (ℚ × Bool)))) (hprev : prevRow.length = B.length)
    (j : ℕ) (hj : j + 1 < B.length) :
    (stepBlackRow B prevRow)[j + 1]'(by rw [stepBlackRow_length B prevRow hprev]; exact hj) =
      pickCheaperOpt
        ((prevRow[j]'(by omega)).map fun s ↦ s ++ [B[j + 1]])
        (((stepBlackRow B prevRow)[j]'(by
          rw [stepBlackRow_length B prevRow hprev]; omega)).map fun s ↦ s ++ [B[j + 1]]) := by
  cases B with
  | nil => simp at hj
  | cons bh bt =>
    simp only [List.length_cons] at hprev hj
    have hzip_len : (bt.zip prevRow).length = bt.length := by
      rw [List.length_zip, hprev]; omega
    have hhist := histEmit_id_spec (bt.zip prevRow) none
      (fun acc p ↦ pickCheaperOpt (p.2.map fun s ↦ s ++ [p.1]) (acc.map fun s ↦ s ++ [p.1]))
    obtain ⟨_, _, hgm⟩ := hhist.2.2 j (by rw [hzip_len]; omega)
    rw [List.getElem_zip] at hgm
    have hstep_eq : stepBlackRow (bh :: bt) prevRow =
        ((bt.zip prevRow).foldl (fun (acc : Option (List (ℚ × Bool)) ×
            List (Option (List (ℚ × Bool)))) p ↦
          (pickCheaperOpt (p.2.map fun s ↦ s ++ [p.1]) (acc.1.map fun s ↦ s ++ [p.1]),
            pickCheaperOpt (p.2.map fun s ↦ s ++ [p.1]) (acc.1.map fun s ↦ s ++ [p.1]) ::
              acc.2)) (none, [none])).2.reverse := by
      rw [stepBlackRow_def]; rfl
    simpa [hstep_eq] using hgm

lemma stepWhiteRow_length (w : ℚ × Bool)
    (prevBRow curWRow : List (Option (List (ℚ × Bool)))) :
    (stepWhiteRow w prevBRow curWRow).length = min prevBRow.length curWRow.length := by
  rw [stepWhiteRow_def, List.length_map, List.length_zip]

lemma stepWhiteRow_getElem (w : ℚ × Bool)
    (prevBRow curWRow : List (Option (List (ℚ × Bool))))
    {j : ℕ} (hj1 : j < prevBRow.length) (hj2 : j < curWRow.length) :
    (stepWhiteRow w prevBRow curWRow)[j]'(by
      rw [stepWhiteRow_length]; exact lt_min hj1 hj2) =
      pickCheaperOpt
        ((prevBRow[j]'hj1).map fun s ↦ s ++ [w])
        ((curWRow[j]'hj2).map fun s ↦ s ++ [w]) := by
  simp [stepWhiteRow_def, List.getElem_zip]

lemma stepWhiteTable_length (W B : List (ℚ × Bool))
    (prevB : List (List (Option (List (ℚ × Bool))))) (hprev_len : prevB.length = W.length) :
    (stepWhiteTable W B prevB).length = W.length := by
  rw [stepWhiteTable_def]
  cases W with
  | nil => simp
  | cons wh wt =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons,
      List.length_cons]
    have hhist := histEmit_id_spec (wt.zip prevB) (List.replicate B.length none)
      (fun acc p ↦ stepWhiteRow p.1 p.2 acc)
    dsimp only at hhist ⊢
    rw [hhist.1, List.length_zip, hprev_len, List.length_cons]
    omega

lemma stepWhiteTable_getElem_zero (W B : List (ℚ × Bool))
    (prevB : List (List (Option (List (ℚ × Bool))))) (hprev_len : prevB.length = W.length)
    (hW : 0 < W.length) :
    (stepWhiteTable W B prevB)[0]'(by rw [stepWhiteTable_length W B prevB hprev_len]; exact hW) =
      List.replicate B.length none := by
  cases W with
  | nil => simp at hW
  | cons wh wt =>
    have hstep_eq : stepWhiteTable (wh :: wt) B prevB =
        ((wt.zip prevB).foldl (fun (acc : List (Option (List (ℚ × Bool))) ×
            List (List (Option (List (ℚ × Bool))))) p ↦
          (stepWhiteRow p.1 p.2 acc.1, stepWhiteRow p.1 p.2 acc.1 :: acc.2))
          (List.replicate B.length none, [List.replicate B.length none])).2.reverse := by
      rw [stepWhiteTable_def]; rfl
    have hhist := histEmit_id_spec (wt.zip prevB) (List.replicate B.length none)
      (fun acc p ↦ stepWhiteRow p.1 p.2 acc)
    simpa [hstep_eq] using hhist.2.1.2

lemma stepWhiteTable_getElem_succ_row (W B : List (ℚ × Bool))
    (prevB : List (List (Option (List (ℚ × Bool))))) (hprev_len : prevB.length = W.length)
    (i : ℕ) (hi : i + 1 < W.length) :
    (stepWhiteTable W B prevB)[i + 1]'(by
      rw [stepWhiteTable_length W B prevB hprev_len]; exact hi) =
      stepWhiteRow W[i + 1] (prevB[i]'(by omega))
        ((stepWhiteTable W B prevB)[i]'(by
          rw [stepWhiteTable_length W B prevB hprev_len]; omega)) := by
  cases W with
  | nil => simp at hi
  | cons wh wt =>
    simp only [List.length_cons] at hprev_len hi
    have hzip_len : (wt.zip prevB).length = wt.length := by
      rw [List.length_zip, hprev_len]; omega
    have hhist := histEmit_id_spec (wt.zip prevB) (List.replicate B.length none)
      (fun acc p ↦ stepWhiteRow p.1 p.2 acc)
    obtain ⟨_, _, hgm⟩ := hhist.2.2 i (by rw [hzip_len]; omega)
    rw [List.getElem_zip] at hgm
    have hstep_eq : stepWhiteTable (wh :: wt) B prevB =
        ((wt.zip prevB).foldl (fun (acc : List (Option (List (ℚ × Bool))) ×
            List (List (Option (List (ℚ × Bool))))) p ↦
          (stepWhiteRow p.1 p.2 acc.1, stepWhiteRow p.1 p.2 acc.1 :: acc.2))
          (List.replicate B.length none, [List.replicate B.length none])).2.reverse := by
      rw [stepWhiteTable_def]; rfl
    simpa [hstep_eq] using hgm

lemma stepWhiteTable_row_length (W B : List (ℚ × Bool))
    (prevB : List (List (Option (List (ℚ × Bool))))) (hprev_len : prevB.length = W.length)
    (hprev_row : ∀ i (hi : i < W.length), (prevB[i]'(by omega)).length = B.length) :
    ∀ i (hi : i < W.length),
      ((stepWhiteTable W B prevB)[i]'(by
        rw [stepWhiteTable_length W B prevB hprev_len]; exact hi)).length = B.length := by
  intro i hi
  induction i with
  | zero =>
    rw [stepWhiteTable_getElem_zero W B prevB hprev_len hi, List.length_replicate]
  | succ k ih =>
    rw [stepWhiteTable_getElem_succ_row W B prevB hprev_len k hi, stepWhiteRow_length,
      hprev_row k (by omega), ih (by omega), min_self]

private lemma totalColorChangeRat_lastBlock_eq {xs : List (ℚ × Bool)} (hne : xs ≠ [])
    {c : Bool} (hxs : ∀ q ∈ xs, q.2 = c) {s : List (ℚ × Bool)} (hs : s ≠ [])
    {prev : ℚ × Bool} (hlast : s.getLast hs = prev) (hprev : prev.2 = !c) :
    totalColorChangeRat (s ++ orientLastBlockRat xs prev) = totalColorChangeRat s + 1 := by
  have hor_ne : orientLastBlockRat xs prev ≠ [] := by
    intro hnil
    have := (orientLastBlockRat_perm xs prev).length_eq
    rw [hnil, List.length_nil] at this
    exact hne (List.length_eq_zero_iff.mp this.symm)
  have hor_col : ∀ q ∈ orientLastBlockRat xs prev, q.2 = c := fun q hq ↦
    hxs q ((orientLastBlockRat_perm xs prev).mem_iff.mp hq)
  rw [totalColorChangeRat_eq, List.map_append, totalColorChange_append,
    colorJunctionCost_eq_of_ne_nil (by simp [hs]) (by simp [hor_ne]),
    ← totalColorChangeRat_eq, ← totalColorChangeRat_eq,
    totalColorChangeRat_mono hor_col, add_zero]
  have h1 : ((s.map toRealJob).getLast (by simp [hs])).color = !c := by
    rw [List.getLast_map, hlast, toRealJob_color]; exact hprev
  have h2 : (((orientLastBlockRat xs prev).map toRealJob).head (by simp [hor_ne])).color = c := by
    rw [List.head_map, toRealJob_color]; exact hor_col _ (List.head_mem hor_ne)
  rw [h1, h2]
  cases c <;> simp

private lemma one_le_totalColorChangeRat_of_mem :
    ∀ {s : List (ℚ × Bool)} {a b : ℚ × Bool},
      a ∈ s → b ∈ s → a.2 ≠ b.2 → 1 ≤ totalColorChangeRat s
  | [], _, _, ha, _, _ => by simp at ha
  | [x], a, b, ha, hb, hne => by
    simp only [List.mem_singleton] at ha hb
    subst ha hb
    exact absurd rfl hne
  | x :: y :: rest, a, b, ha, hb, hne => by
    rw [totalColorChangeRat_eq, List.map_cons, List.map_cons, totalColorChange_cons_cons,
      ← List.map_cons, ← totalColorChangeRat_eq]
    by_cases hxy : x.2 = y.2
    · have ha' : ∃ a' ∈ y :: rest, a'.2 = a.2 := by
        rcases List.mem_cons.mp ha with rfl | hrest
        · exact ⟨y, List.mem_cons_self, hxy.symm⟩
        · exact ⟨a, hrest, rfl⟩
      have hb' : ∃ b' ∈ y :: rest, b'.2 = b.2 := by
        rcases List.mem_cons.mp hb with rfl | hrest
        · exact ⟨y, List.mem_cons_self, hxy.symm⟩
        · exact ⟨b, hrest, rfl⟩
      obtain ⟨a', ha'mem, ha'eq⟩ := ha'
      obtain ⟨b', hb'mem, hb'eq⟩ := hb'
      have ih := one_le_totalColorChangeRat_of_mem ha'mem hb'mem (by rw [ha'eq, hb'eq]; exact hne)
      omega
    · simp only [toRealJob_color, hxy, ↓reduceIte]
      omega

lemma initBlackTable_cellSound (W B : List (ℚ × Bool))
    (hW_col : ∀ q ∈ W, q.2 = false) (hB_col : ∀ q ∈ B, q.2 = true) :
    TableCellSound W B 0 true (initBlackTable W B) := by
  obtain ⟨hdims, _, _, hspec⟩ := initBlackTable_spec W B hW_col hB_col
  refine ⟨hdims, fun i hi j hj s hs ↦ ?_⟩
  obtain ⟨s', hne, hs', hlast, hperm, hcol⟩ := hspec i hi j hj
  rw [hs] at hs'; injection hs' with hs_eq; subst hs_eq
  have ha : W[0] ∈ s := hperm.mem_iff.mpr (List.mem_append_left _ (by
    rw [← List.getElem_take (xs := W) (j := i + 1) (h := by rw [List.length_take]; omega)]
    exact List.getElem_mem _))
  have hb : B[0] ∈ s := hperm.mem_iff.mpr (List.mem_append_right _ (by
    rw [← List.getElem_take (xs := B) (j := j + 1) (h := by rw [List.length_take]; omega)]
    exact List.getElem_mem _))
  have h1 : 1 ≤ totalColorChangeRat s := one_le_totalColorChangeRat_of_mem ha hb
    (by rw [hW_col _ (List.getElem_mem _), hB_col _ (List.getElem_mem _)]; decide)
  exact ⟨hne, hlast, hperm, by omega⟩

lemma initWhiteTable_cellSound (W B : List (ℚ × Bool))
    (hW_col : ∀ q ∈ W, q.2 = false) (hB_col : ∀ q ∈ B, q.2 = true) :
    TableCellSound W B 0 false (initWhiteTable W B) := by
  obtain ⟨hdims, _, _, hspec⟩ := initWhiteTable_spec W B hW_col hB_col
  refine ⟨hdims, fun i hi j hj s hs ↦ ?_⟩
  obtain ⟨s', hne, hs', hlast, hperm, hcol⟩ := hspec i hi j hj
  rw [hs] at hs'; injection hs' with hs_eq; subst hs_eq
  have ha : W[0] ∈ s := hperm.mem_iff.mpr (List.mem_append_left _ (by
    rw [← List.getElem_take (xs := W) (j := i + 1) (h := by rw [List.length_take]; omega)]
    exact List.getElem_mem _))
  have hb : B[0] ∈ s := hperm.mem_iff.mpr (List.mem_append_right _ (by
    rw [← List.getElem_take (xs := B) (j := j + 1) (h := by rw [List.length_take]; omega)]
    exact List.getElem_mem _))
  have h1 : 1 ≤ totalColorChangeRat s := one_le_totalColorChangeRat_of_mem ha hb
    (by rw [hW_col _ (List.getElem_mem _), hB_col _ (List.getElem_mem _)]; decide)
  exact ⟨hne, hlast, hperm, by omega⟩

lemma stepBlackTable_cellSound {W B : List (ℚ × Bool)} {r : ℕ}
    {prevW : List (List (Option (List (ℚ × Bool))))}
    (hW_col : ∀ q ∈ W, q.2 = false) (hB_col : ∀ q ∈ B, q.2 = true)
    (hprev : TableCellSound W B r false prevW) :
    TableCellSound W B (r + 1) true (stepBlackTable B prevW) := by
  rcases hprev with ⟨hprev_dims, hprev_cell⟩
  have hlen : (stepBlackTable B prevW).length = W.length := by
    rw [stepBlackTable_def, List.length_map, hprev_dims.1]
  have hrow : ∀ i (hi : i < (stepBlackTable B prevW).length),
      (stepBlackTable B prevW)[i].length = B.length := by
    intro i hi; rw [hlen] at hi
    simpa [stepBlackTable_def] using stepBlackRow_length B _ (hprev_dims.row_len i hi)
  have hdims : TableDims W B (stepBlackTable B prevW) := ⟨hlen, hrow⟩
  refine ⟨hdims, fun i hi j hj s hs ↦ ?_⟩
  induction j generalizing s with
  | zero =>
    have hcell0 : cellAt (stepBlackTable B prevW) i 0 =
        (stepBlackRow B (prevW[i]'(by rw [hprev_dims.1]; exact hi)))[0]'(by
          rw [stepBlackRow_length B _ (hprev_dims.row_len i hi)]; exact hj) := by
      rw [cellAt_eq_getElem (by rw [hlen]; exact hi) (by rw [hdims.row_len i hi]; exact hj)]
      simp only [stepBlackTable_def, List.getElem_map]
    rw [hcell0, stepBlackRow_getElem_zero B _ (hprev_dims.row_len i hi) hj] at hs; simp at hs
  | succ k ih =>
    have hcell_succ : cellAt (stepBlackTable B prevW) i (k + 1) =
        (stepBlackRow B (prevW[i]'(by rw [hprev_dims.1]; exact hi)))[k + 1]'(by
          rw [stepBlackRow_length B _ (hprev_dims.row_len i hi)]; exact hj) := by
      rw [cellAt_eq_getElem (by rw [hlen]; exact hi) (by rw [hdims.row_len i hi]; exact hj)]
      simp only [stepBlackTable_def, List.getElem_map]
    rw [hcell_succ, stepBlackRow_getElem_succ B _ (hprev_dims.row_len i hi) k hj] at hs
    rcases pickCheaperOpt_eq_left_or_right
      (((prevW[i]'(by rw [hprev_dims.1]; exact hi))[k]'(by
        rw [hprev_dims.row_len i hi]; omega)).map fun u ↦ u ++ [B[k + 1]])
      (((stepBlackRow B (prevW[i]'(by rw [hprev_dims.1]; exact hi)))[k]'(by
        rw [stepBlackRow_length B _ (hprev_dims.row_len i hi)]; omega)).map
          fun u ↦ u ++ [B[k + 1]])
      with heq | heq
    · rw [heq] at hs
      cases ho : (prevW[i]'(by rw [hprev_dims.1]; exact hi))[k]'(by
          rw [hprev_dims.row_len i hi]; omega) with
      | none => simp [ho] at hs
      | some s₀ =>
        simp only [ho, Option.map_some, Option.some.injEq] at hs; subst hs
        have hcell₀ : cellAt prevW i k = some s₀ := by
          rw [cellAt_eq_getElem (by rw [hprev_dims.1]; exact hi)
            (by rw [hprev_dims.row_len i hi]; omega)]; exact ho
        obtain ⟨hne₀, hlast₀, hperm₀, hcol₀⟩ := hprev_cell i hi k (by omega) s₀ hcell₀
        simp only [Bool.false_eq_true, ↓reduceIte] at hlast₀
        refine ⟨by simp, by simp, ?_, ?_⟩
        · have htake : B.take (k + 2) = B.take (k + 1) ++ [B[k + 1]] := by
            rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some]
          rw [htake, ← List.append_assoc]; exact hperm₀.append_right _
        · rw [totalColorChangeRat_append_singleton hne₀, hlast₀,
            hW_col _ (List.getElem_mem _), hB_col _ (List.getElem_mem _)]; simp [hcol₀]
    · rw [heq] at hs
      have hsbr : (stepBlackRow B (prevW[i]'(by rw [hprev_dims.1]; exact hi)))[k]'(by
          rw [stepBlackRow_length B _ (hprev_dims.row_len i hi)]; omega) =
          cellAt (stepBlackTable B prevW) i k := by
        rw [cellAt_eq_getElem (by rw [hlen]; exact hi) (by rw [hdims.row_len i hi]; omega)]
        simp only [stepBlackTable_def, List.getElem_map]
      rw [hsbr] at hs
      cases ho : cellAt (stepBlackTable B prevW) i k with
      | none => simp [ho] at hs
      | some s₀ =>
        simp only [ho, Option.map_some, Option.some.injEq] at hs; subst hs
        obtain ⟨hne₀, hlast₀, hperm₀, hcol₀⟩ := ih (by omega) s₀ ho
        simp only [↓reduceIte] at hlast₀
        refine ⟨by simp, by simp, ?_, ?_⟩
        · have htake : B.take (k + 2) = B.take (k + 1) ++ [B[k + 1]] := by
            rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some]
          rw [htake, ← List.append_assoc]; exact hperm₀.append_right _
        · rw [totalColorChangeRat_append_singleton hne₀, hlast₀,
            hB_col _ (List.getElem_mem _), hB_col _ (List.getElem_mem _)]; simp [hcol₀]

lemma stepWhiteTable_cellSound {W B : List (ℚ × Bool)} {r : ℕ}
    {prevB : List (List (Option (List (ℚ × Bool))))}
    (hW_col : ∀ q ∈ W, q.2 = false) (hB_col : ∀ q ∈ B, q.2 = true)
    (hprev : TableCellSound W B r true prevB) :
    TableCellSound W B (r + 1) false (stepWhiteTable W B prevB) := by
  rcases hprev with ⟨hprev_dims, hprev_cell⟩
  have hlen : (stepWhiteTable W B prevB).length = W.length :=
    stepWhiteTable_length W B prevB hprev_dims.1
  have hrow_W : ∀ i (hi : i < W.length),
      ((stepWhiteTable W B prevB)[i]'(by rw [hlen]; exact hi)).length = B.length :=
    stepWhiteTable_row_length W B prevB hprev_dims.1 (fun i hi ↦ hprev_dims.row_len i hi)
  have hdims : TableDims W B (stepWhiteTable W B prevB) :=
    ⟨hlen, fun i hi ↦ hrow_W i (by rw [hlen] at hi; exact hi)⟩
  refine ⟨hdims, fun i hi j hj s hs ↦ ?_⟩
  induction i generalizing s with
  | zero =>
    have hcell0 : cellAt (stepWhiteTable W B prevB) 0 j =
        ((stepWhiteTable W B prevB)[0]'(by rw [hlen]; exact hi))[j]'(by
          rw [hdims.row_len 0 hi]; exact hj) :=
      cellAt_eq_getElem (by rw [hlen]; exact hi) (by rw [hdims.row_len 0 hi]; exact hj)
    rw [hcell0] at hs
    simp only [stepWhiteTable_getElem_zero W B prevB hprev_dims.1 hi, List.getElem_replicate] at hs
    simp at hs
  | succ k ih =>
    have hcell_succ : cellAt (stepWhiteTable W B prevB) (k + 1) j =
        ((stepWhiteTable W B prevB)[k + 1]'(by rw [hlen]; exact hi))[j]'(by
          rw [hdims.row_len (k + 1) hi]; exact hj) :=
      cellAt_eq_getElem (by rw [hlen]; exact hi) (by rw [hdims.row_len (k + 1) hi]; exact hj)
    rw [hcell_succ] at hs
    simp only [stepWhiteTable_getElem_succ_row W B prevB hprev_dims.1 k hi,
      stepWhiteRow_getElem W[k + 1] _ _ (by rw [hprev_dims.row_len k (by omega)]; exact hj)
        (by rw [hdims.row_len k (by omega)]; exact hj)] at hs
    rcases pickCheaperOpt_eq_left_or_right
      (((prevB[k]'(by rw [hprev_dims.1]; omega))[j]'(by
        rw [hprev_dims.row_len k (by omega)]; exact hj)).map fun u ↦ u ++ [W[k + 1]])
      (((stepWhiteTable W B prevB)[k][j]'(by rw [hdims.row_len k (by omega)]; exact hj)).map
        fun u ↦ u ++ [W[k + 1]]) with heq | heq
    · rw [heq] at hs
      cases ho : (prevB[k]'(by rw [hprev_dims.1]; omega))[j]'(by
          rw [hprev_dims.row_len k (by omega)]; exact hj) with
      | none => simp [ho] at hs
      | some s₀ =>
        simp only [ho, Option.map_some, Option.some.injEq] at hs; subst hs
        have hcell₀ : cellAt prevB k j = some s₀ := by
          rw [cellAt_eq_getElem (by rw [hprev_dims.1]; omega)
            (by rw [hprev_dims.row_len k (by omega)]; exact hj)]; exact ho
        obtain ⟨hne₀, hlast₀, hperm₀, hcol₀⟩ := hprev_cell k (by omega) j hj s₀ hcell₀
        simp only [↓reduceIte] at hlast₀
        refine ⟨by simp, by simp, ?_, ?_⟩
        · have htake : W.take (k + 2) = W.take (k + 1) ++ [W[k + 1]] := by
            rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
          rw [htake, List.append_assoc]
          exact (hperm₀.append_right _).trans (by
            rw [List.append_assoc]; exact List.Perm.append_left _ List.perm_append_comm)
        · rw [totalColorChangeRat_append_singleton hne₀, hlast₀,
            hB_col _ (List.getElem_mem _), hW_col _ (List.getElem_mem _)]; simp [hcol₀]
    · rw [heq] at hs
      have hscw :
          (stepWhiteTable W B prevB)[k][j]'(by rw [hdims.row_len k (by omega)]; exact hj) =
          cellAt (stepWhiteTable W B prevB) k j :=
        (cellAt_eq_getElem (by rw [hlen]; omega)
          (by rw [hdims.row_len k (by omega)]; exact hj)).symm
      rw [hscw] at hs
      cases ho : cellAt (stepWhiteTable W B prevB) k j with
      | none => simp [ho] at hs
      | some s₀ =>
        simp only [ho, Option.map_some, Option.some.injEq] at hs; subst hs
        obtain ⟨hne₀, hlast₀, hperm₀, hcol₀⟩ := ih (by omega) s₀ ho
        simp only [Bool.false_eq_true, ↓reduceIte] at hlast₀
        refine ⟨by simp, by simp, ?_, ?_⟩
        · have htake : W.take (k + 2) = W.take (k + 1) ++ [W[k + 1]] := by
            rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
          rw [htake, List.append_assoc]
          exact (hperm₀.append_right _).trans (by
            rw [List.append_assoc]; exact List.Perm.append_left _ List.perm_append_comm)
        · rw [totalColorChangeRat_append_singleton hne₀, hlast₀,
            hW_col _ (List.getElem_mem _), hW_col _ (List.getElem_mem _)]; simp [hcol₀]

lemma collectLayerExit_sound {P : Finset (Job Bool)} {W B : List (ℚ × Bool)} {r : ℕ}
    {curW curB : List (List (Option (List (ℚ × Bool))))}
    (hW_col : ∀ q ∈ W, q.2 = false) (hB_col : ∀ q ∈ B, q.2 = true)
    (hWB_perm : ((W ++ B).map toRealJob).Perm P.toList)
    (hcurW : TableCellSound W B r false curW) (hcurB : TableCellSound W B r true curB) :
    ExitSound P (r + 2) (collectLayerExit W B curW curB) := by
  rw [collectLayerExit_def]
  dsimp only
  split_ifs with hEmpty
  · intro s hs; simp at hs
  · simp only [Bool.or_eq_true, List.isEmpty_iff, not_or] at hEmpty
    have hW_pos : 0 < W.length := List.length_pos_of_ne_nil hEmpty.1
    have hB_pos : 0 < B.length := List.length_pos_of_ne_nil hEmpty.2
    have hwLast : W.reverse.headD (0, false) = W[W.length - 1] := by
      have hrev : W.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hEmpty.1
      rw [headD_eq_head hrev, List.head_reverse hrev, List.getLast_eq_getElem]
    have hbLast : B.reverse.headD (0, true) = B[B.length - 1] := by
      have hrev : B.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hEmpty.2
      rw [headD_eq_head hrev, List.head_reverse hrev, List.getLast_eq_getElem]
    intro s hs
    refine foldl_pickCheaperOpt_sound
      (Inv := fun u ↦ IsSchedule P (u.map toRealJob) ∧ totalColorChangeRat u ≤ r + 2)
      _ none (fun _ hs' ↦ by simp at hs') (fun o ho s₀ hs' ↦ ?_) s hs
    simp only [List.mem_append, List.mem_map] at ho
    rcases ho with ⟨⟨oW, j⟩, hmemW, ho_eq⟩ | ⟨⟨rowB, i⟩, hmemB, ho_eq⟩
    · dsimp only at ho_eq
      split_ifs at ho_eq with hj
      · simp only [decide_eq_true_eq] at hj
        have hcurW_last : curW.reverse.headD [] = curW[W.length - 1]'(by
            rw [hcurW.1.1]; omega) := by
          have hcurW_ne : curW ≠ [] := by
            rw [← List.length_pos_iff_ne_nil, hcurW.1.1]; exact hW_pos
          have hrev : curW.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hcurW_ne
          rw [headD_eq_head hrev, List.head_reverse hrev, List.getLast_eq_getElem]
          congr 1; rw [hcurW.1.1]
        have hmemW' := hmemW
        rw [hcurW_last] at hmemW'
        have hoW_in := List.mem_zipIdx hmemW'
        simp only [Nat.zero_le, Nat.sub_zero, zero_add, true_and] at hoW_in
        have hj_len : j < B.length := by
          rw [hcurW.1.row_len (W.length - 1) (by omega)] at hoW_in; exact hoW_in.1
        cases oW with
        | none => simp only [Option.map_none] at ho_eq; subst ho_eq; simp at hs'
        | some s₁ =>
          simp only [Option.map_some] at ho_eq
          rw [← ho_eq, Option.some.injEq] at hs'; subst hs'
          have hcell₀ : cellAt curW (W.length - 1) j = some s₁ := by
            rw [cellAt_eq_getElem (by rw [hcurW.1.1]; omega)
              (by rw [hcurW.1.row_len (W.length - 1) (by omega)]; exact hj_len)]
            exact hoW_in.2.symm
          obtain ⟨hne₀, hlast₀, hperm₀, hcol₀⟩ :=
            hcurW.2 (W.length - 1) (by omega) j hj_len s₁ hcell₀
          simp only [Bool.false_eq_true, ↓reduceIte] at hlast₀
          refine ⟨?_, ?_⟩
          · have hperm_s : (s₁ ++ orientLastBlockRat (B.drop (j + 1))
                (W.reverse.headD (0, false))).Perm (W ++ B) := by
              have hdrop : (orientLastBlockRat (B.drop (j + 1))
                  (W.reverse.headD (0, false))).Perm (B.drop (j + 1)) :=
                orientLastBlockRat_perm _ _
              have hWtake : W.take (W.length - 1 + 1) = W := by
                rw [show W.length - 1 + 1 = W.length by omega, List.take_length]
              rw [hWtake] at hperm₀
              exact (hperm₀.append hdrop).trans (by rw [List.append_assoc, List.take_append_drop])
            exact isSchedule_def P _ ▸ ((hperm_s.map toRealJob).trans hWB_perm)
          · have hdrop_ne : B.drop (j + 1) ≠ [] := by
              rw [← List.length_pos_iff_ne_nil, List.length_drop]; omega
            rw [hwLast, totalColorChangeRat_lastBlock_eq hdrop_ne
              (fun q hq ↦ hB_col q (List.mem_of_mem_drop hq)) hne₀ hlast₀
              (by rw [hW_col _ (List.getElem_mem _)]; decide)]
            omega
      · subst ho_eq; simp at hs'
    · dsimp only at ho_eq
      split_ifs at ho_eq with hi
      · simp only [decide_eq_true_eq] at hi
        have hmemB' := List.mem_zipIdx hmemB
        simp only [Nat.zero_le, Nat.sub_zero, zero_add, true_and] at hmemB'
        have hi_len : i < W.length := by rw [← hcurB.1.1]; exact hmemB'.1
        have hrowB_len : rowB.length = B.length := by
          rw [hmemB'.2]; exact hcurB.1.row_len i hi_len
        have hrowB_ne : rowB ≠ [] := by
          rw [← List.length_pos_iff_ne_nil, hrowB_len]; exact hB_pos
        have hrowB_last : rowB.reverse.headD none =
            curB[i][B.length - 1]'(by rw [hcurB.1.row_len i hi_len]; omega) := by
          have hrev : rowB.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hrowB_ne
          rw [headD_eq_head hrev, List.head_reverse hrev, List.getLast_eq_getElem]
          have h1 : rowB[rowB.length - 1]'(by omega) = rowB[B.length - 1]'(by omega) := by
            congr 1; rw [hrowB_len]
          exact h1.trans (getElem_row_congr hmemB'.2 _ _)
        rw [hrowB_last] at ho_eq
        cases hcell_eq : curB[i][B.length - 1]'(by rw [hcurB.1.row_len i hi_len]; omega) with
        | none =>
          rw [hcell_eq] at ho_eq; simp only [Option.map_none] at ho_eq; subst ho_eq; simp at hs'
        | some s₁ =>
          rw [hcell_eq] at ho_eq; simp only [Option.map_some] at ho_eq
          rw [← ho_eq, Option.some.injEq] at hs'; subst hs'
          have hcell₀ : cellAt curB i (B.length - 1) = some s₁ := by
            rw [cellAt_eq_getElem (by rw [hcurB.1.1]; exact hi_len)
              (by rw [hcurB.1.row_len i hi_len]; omega)]; exact hcell_eq
          obtain ⟨hne₀, hlast₀, hperm₀, hcol₀⟩ :=
            hcurB.2 i hi_len (B.length - 1) (by omega) s₁ hcell₀
          simp only [↓reduceIte] at hlast₀
          refine ⟨?_, ?_⟩
          · have hperm_s : (s₁ ++ orientLastBlockRat (W.drop (i + 1))
                (B.reverse.headD (0, true))).Perm (W ++ B) := by
              have hdrop : (orientLastBlockRat (W.drop (i + 1))
                  (B.reverse.headD (0, true))).Perm (W.drop (i + 1)) :=
                orientLastBlockRat_perm _ _
              have hBtake : B.take (B.length - 1 + 1) = B := by
                rw [show B.length - 1 + 1 = B.length by omega, List.take_length]
              rw [hBtake] at hperm₀
              have hperm1 : ((W.take (i + 1) ++ B) ++ W.drop (i + 1)).Perm (W ++ B) := by
                refine List.perm_append_comm.trans ?_
                rw [← List.append_assoc]
                exact (List.perm_append_comm.trans (by rw [List.take_append_drop])).append_right B
              exact (hperm₀.append hdrop).trans hperm1
            exact isSchedule_def P _ ▸ ((hperm_s.map toRealJob).trans hWB_perm)
          · have hdrop_ne : W.drop (i + 1) ≠ [] := by
              rw [← List.length_pos_iff_ne_nil, List.length_drop]; omega
            rw [hbLast, totalColorChangeRat_lastBlock_eq hdrop_ne
              (fun q hq ↦ hW_col q (List.mem_of_mem_drop hq)) hne₀ hlast₀
              (by rw [hB_col _ (List.getElem_mem _)]; decide)]; omega
      · subst ho_eq; simp at hs'

/-- DP state `(T_W, T_B, bestExit)` after `r` layers starting from layer 0. -/
def dpStateRat (W B : List (ℚ × Bool)) (r : ℕ) : DPState :=
  (dpLayerStep (W, B))^[r] (initWhiteTable W B, initBlackTable W B, none)

lemma dpStateRat_zero_left (W B : List (ℚ × Bool)) : (dpStateRat W B 0).1 = initWhiteTable W B :=
  by simp [dpStateRat]

lemma dpStateRat_zero_right (W B : List (ℚ × Bool)) :
    (dpStateRat W B 0).2.1 = initBlackTable W B := by simp [dpStateRat]

lemma dpBestExitWB_eq (W B : List (ℚ × Bool)) (kEff : ℕ) :
    dpBestExitWB W B kEff = (dpStateRat W B (kEff - 1)).2.2 := by rw [dpBestExitWB_def, dpStateRat]

lemma dpStateRat_succ (W B : List (ℚ × Bool)) (r : ℕ) :
    dpStateRat W B (r + 1) = dpLayerStep (W, B) (dpStateRat W B r) := by
  rw [dpStateRat, Function.iterate_succ_apply', dpStateRat]

lemma dpStateRat_tables_sound {W B : List (ℚ × Bool)}
    (hW_col : ∀ q ∈ W, q.2 = false) (hB_col : ∀ q ∈ B, q.2 = true) :
    ∀ r : ℕ,
      TableCellSound W B r false (dpStateRat W B r).1 ∧
      TableCellSound W B r true (dpStateRat W B r).2.1
  | 0 => by
    simp only [dpStateRat, Function.iterate_zero, id_eq]
    exact ⟨initWhiteTable_cellSound W B hW_col hB_col, initBlackTable_cellSound W B hW_col hB_col⟩
  | r + 1 => by
    obtain ⟨ihW, ihB⟩ := dpStateRat_tables_sound hW_col hB_col r
    rw [dpStateRat_succ, dpLayerStep_def]; dsimp only
    exact ⟨stepWhiteTable_cellSound hW_col hB_col ihB, stepBlackTable_cellSound hW_col hB_col ihW⟩

lemma dpStateRat_sound {P : Finset (Job Bool)} {W B : List (ℚ × Bool)}
    (hW_col : ∀ q ∈ W, q.2 = false) (hB_col : ∀ q ∈ B, q.2 = true)
    (hWB_perm : ((W ++ B).map toRealJob).Perm P.toList) :
    ∀ r : ℕ, ExitSound P (r + 1) (dpStateRat W B r).2.2
  | 0 => by simp only [dpStateRat, Function.iterate_zero, id_eq]; intro s hs; simp at hs
  | r + 1 => by
    have ihExit := dpStateRat_sound hW_col hB_col hWB_perm r
    obtain ⟨ihW, ihB⟩ := dpStateRat_tables_sound hW_col hB_col r
    rw [dpStateRat_succ, dpLayerStep_def]; dsimp only; intro s hs
    rcases pickCheaperOpt_eq_left_or_right (dpStateRat W B r).2.2
        (collectLayerExit W B (dpStateRat W B r).1 (dpStateRat W B r).2.1) with heq | heq
    · rw [heq] at hs; have h := ihExit s hs; exact ⟨h.1, by omega⟩
    · rw [heq] at hs; exact collectLayerExit_sound hW_col hB_col hWB_perm ihW ihB s hs

lemma dpStateRat_exit_mono (W B : List (ℚ × Bool)) :
    ∀ {r₁ r₂ : ℕ} {s₁ : List (ℚ × Bool)},
      r₁ ≤ r₂ → (dpStateRat W B r₁).2.2 = some s₁ →
      ∃ s₂, (dpStateRat W B r₂).2.2 = some s₂ ∧ totalTempChangeRat s₂ ≤ totalTempChangeRat s₁ := by
  intro r₁ r₂ s₁ hle hs₁; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle; clear hle
  induction d with
  | zero => exact ⟨s₁, hs₁, le_rfl⟩
  | succ k ih =>
    obtain ⟨sk, hsk, hlek⟩ := ih; rw [← add_assoc, dpStateRat_succ, dpLayerStep_def]; dsimp only
    obtain ⟨sk1, hsk1, hlek1⟩ := pickCheaperOpt_le_left
      (b := collectLayerExit W B (dpStateRat W B (r₁ + k)).1 (dpStateRat W B (r₁ + k)).2.1) hsk
    exact ⟨sk1, hsk1, hlek1.trans hlek⟩

lemma dpStateRat_whiteCardStep {W B : List (ℚ × Bool)} {r i j : ℕ} {s : List (ℚ × Bool)}
    (hW_col : ∀ q ∈ W, q.2 = false) (hB_col : ∀ q ∈ B, q.2 = true)
    (hi : i + 1 < W.length) (hj : j < B.length)
    (hcell : cellAt (dpStateRat W B r).1 i j = some s) :
    ∃ s', cellAt (dpStateRat W B r).1 (i + 1) j = some s' ∧
      totalTempChangeRat s' ≤ totalTempChangeRat (s ++ [W[i + 1]]) := by
  cases r with
  | zero =>
    obtain ⟨_, _, hstep, _⟩ := initWhiteTable_spec W B hW_col hB_col
    rw [dpStateRat, Function.iterate_zero, id_eq] at hcell ⊢
    exact ⟨s ++ [W[i + 1]], hstep i hi j hj s hcell, le_rfl⟩
  | succ k =>
    have hd_cur := (dpStateRat_tables_sound hW_col hB_col (k + 1)).1.1
    have hd_prevB := (dpStateRat_tables_sound hW_col hB_col k).2.1
    have hi_cur : i < (dpStateRat W B (k + 1)).1.length := by rw [hd_cur.1]; omega
    have hj_cur : j < ((dpStateRat W B (k + 1)).1[i]'hi_cur).length := by
      rw [hd_cur.row_len i (by omega)]; exact hj
    have hi1_cur : i + 1 < (dpStateRat W B (k + 1)).1.length := by rw [hd_cur.1]; exact hi
    have hj1_cur : j < ((dpStateRat W B (k + 1)).1[i + 1]'hi1_cur).length := by
      rw [hd_cur.row_len (i + 1) hi]; exact hj
    have hi_prev : i < (dpStateRat W B k).2.1.length := by rw [hd_prevB.1]; omega
    have hj_prev : j < ((dpStateRat W B k).2.1[i]'hi_prev).length := by
      rw [hd_prevB.row_len i (by omega)]; exact hj
    rw [cellAt_eq_getElem hi_cur hj_cur] at hcell; rw [cellAt_eq_getElem hi1_cur hj1_cur]
    have heq_row : (dpStateRat W B (k + 1)).1[i + 1]'hi1_cur =
        stepWhiteRow W[i + 1] ((dpStateRat W B k).2.1[i]'hi_prev)
          ((dpStateRat W B (k + 1)).1[i]'hi_cur) := by
      simp only [dpStateRat_succ, dpLayerStep_def]
      exact stepWhiteTable_getElem_succ_row W B _ hd_prevB.1 i hi
    have hsw_len : j < (stepWhiteRow W[i + 1] ((dpStateRat W B k).2.1[i]'hi_prev)
        ((dpStateRat W B (k + 1)).1[i]'hi_cur)).length := by
      rw [stepWhiteRow_length, hd_prevB.row_len i (by omega), hd_cur.row_len i (by omega),
        min_self]; exact hj
    have hcell_get : (stepWhiteRow W[i + 1] ((dpStateRat W B k).2.1[i]'hi_prev)
        ((dpStateRat W B (k + 1)).1[i]'hi_cur))[j]'hsw_len =
        pickCheaperOpt (((dpStateRat W B k).2.1[i][j]'hj_prev).map fun u ↦ u ++ [W[i + 1]])
          (some (s ++ [W[i + 1]])) := by
      rw [stepWhiteRow_getElem W[i + 1] _ _ hj_prev hj_cur, hcell, Option.map_some]
    rw [getElem_row_congr heq_row hj1_cur hsw_len, hcell_get]; exact pickCheaperOpt_le_right rfl

lemma dpStateRat_blackCardStep {W B : List (ℚ × Bool)} {r i j : ℕ} {s : List (ℚ × Bool)}
    (hW_col : ∀ q ∈ W, q.2 = false) (hB_col : ∀ q ∈ B, q.2 = true)
    (hi : i < W.length) (hj : j + 1 < B.length)
    (hcell : cellAt (dpStateRat W B r).2.1 i j = some s) :
    ∃ s', cellAt (dpStateRat W B r).2.1 i (j + 1) = some s' ∧
      totalTempChangeRat s' ≤ totalTempChangeRat (s ++ [B[j + 1]]) := by
  cases r with
  | zero =>
    obtain ⟨_, _, hstep, _⟩ := initBlackTable_spec W B hW_col hB_col
    rw [dpStateRat, Function.iterate_zero, id_eq] at hcell ⊢
    exact ⟨s ++ [B[j + 1]], hstep i hi j hj s hcell, le_rfl⟩
  | succ k =>
    have hd_cur := (dpStateRat_tables_sound hW_col hB_col (k + 1)).2.1
    have hd_prevW := (dpStateRat_tables_sound hW_col hB_col k).1.1
    have hi_cur : i < (dpStateRat W B (k + 1)).2.1.length := by rw [hd_cur.1]; exact hi
    have hj_cur : j < ((dpStateRat W B (k + 1)).2.1[i]'hi_cur).length := by
      rw [hd_cur.row_len i hi]; omega
    have hj1_cur : j + 1 < ((dpStateRat W B (k + 1)).2.1[i]'hi_cur).length := by
      rw [hd_cur.row_len i hi]; exact hj
    rw [cellAt_eq_getElem hi_cur hj_cur] at hcell; rw [cellAt_eq_getElem hi_cur hj1_cur]
    have heq_row : (dpStateRat W B (k + 1)).2.1[i]'hi_cur =
        stepBlackRow B ((dpStateRat W B k).1[i]'(by rw [hd_prevW.1]; exact hi)) := by
      simp only [dpStateRat_succ, dpLayerStep_def, stepBlackTable_def, List.getElem_map]
    have hprev_len : ((dpStateRat W B k).1[i]'(by rw [hd_prevW.1]; exact hi)).length = B.length :=
      hd_prevW.row_len i hi
    have hstep := stepBlackRow_getElem_succ B _ hprev_len j hj
    have hcell' : ((stepBlackRow B ((dpStateRat W B k).1[i]'(by rw [hd_prevW.1]; exact hi)))[j]'(
        by rw [stepBlackRow_length B _ hprev_len]; omega)) = some s := by
      simpa only [heq_row] using hcell
    have hgoal : (dpStateRat W B (k + 1)).2.1[i][j + 1]'hj1_cur =
        pickCheaperOpt ((((dpStateRat W B k).1[i]'(by rw [hd_prevW.1]; exact hi))[j]'(by
            rw [hprev_len]; omega)).map fun u ↦ u ++ [B[j + 1]])
          (some (s ++ [B[j + 1]])) := by
      simpa only [heq_row, hcell', Option.map_some] using hstep
    rw [hgoal]; exact pickCheaperOpt_le_right rfl

lemma dpStateRat_whiteToBlackCard {W B : List (ℚ × Bool)} {r i j : ℕ} {s : List (ℚ × Bool)}
    (hW_col : ∀ q ∈ W, q.2 = false) (hB_col : ∀ q ∈ B, q.2 = true)
    (hi : i < W.length) (hj : j + 1 < B.length)
    (hcell : cellAt (dpStateRat W B r).1 i j = some s) :
    ∃ s', cellAt (dpStateRat W B (r + 1)).2.1 i (j + 1) = some s' ∧
      totalTempChangeRat s' ≤ totalTempChangeRat (s ++ [B[j + 1]]) := by
  have hd_prevW := (dpStateRat_tables_sound hW_col hB_col r).1.1
  have hd_nxt := (dpStateRat_tables_sound hW_col hB_col (r + 1)).2.1
  have hi_prev : i < (dpStateRat W B r).1.length := by rw [hd_prevW.1]; exact hi
  have hj_prev : j < ((dpStateRat W B r).1[i]'hi_prev).length := by
    rw [hd_prevW.row_len i hi]; omega
  have hi_nxt : i < (dpStateRat W B (r + 1)).2.1.length := by rw [hd_nxt.1]; exact hi
  have hj1_nxt : j + 1 < ((dpStateRat W B (r + 1)).2.1[i]'hi_nxt).length := by
    rw [hd_nxt.row_len i hi]; exact hj
  rw [cellAt_eq_getElem hi_prev hj_prev] at hcell; rw [cellAt_eq_getElem hi_nxt hj1_nxt]
  have heq_row : (dpStateRat W B (r + 1)).2.1[i]'hi_nxt =
      stepBlackRow B ((dpStateRat W B r).1[i]'hi_prev) := by
    simp only [dpStateRat_succ, dpLayerStep_def, stepBlackTable_def, List.getElem_map]
  have hprev_len : ((dpStateRat W B r).1[i]'hi_prev).length = B.length := hd_prevW.row_len i hi
  have hstep := stepBlackRow_getElem_succ B _ hprev_len j hj
  have hgoal : (dpStateRat W B (r + 1)).2.1[i][j + 1]'hj1_nxt =
      pickCheaperOpt (some (s ++ [B[j + 1]]))
        (((stepBlackRow B ((dpStateRat W B r).1[i]'hi_prev))[j]'(by
          rw [stepBlackRow_length B _ hprev_len]; omega)).map fun u ↦ u ++ [B[j + 1]]) := by
    simpa only [heq_row, hcell, Option.map_some] using hstep
  rw [hgoal]; exact pickCheaperOpt_le_left rfl

lemma dpStateRat_blackToWhiteCard {W B : List (ℚ × Bool)} {r i j : ℕ} {s : List (ℚ × Bool)}
    (hW_col : ∀ q ∈ W, q.2 = false) (hB_col : ∀ q ∈ B, q.2 = true)
    (hi : i + 1 < W.length) (hj : j < B.length)
    (hcell : cellAt (dpStateRat W B r).2.1 i j = some s) :
    ∃ s', cellAt (dpStateRat W B (r + 1)).1 (i + 1) j = some s' ∧
      totalTempChangeRat s' ≤ totalTempChangeRat (s ++ [W[i + 1]]) := by
  have hd_prevB := (dpStateRat_tables_sound hW_col hB_col r).2.1
  have hd_nxt := (dpStateRat_tables_sound hW_col hB_col (r + 1)).1.1
  have hi_prev : i < (dpStateRat W B r).2.1.length := by rw [hd_prevB.1]; omega
  have hj_prev : j < ((dpStateRat W B r).2.1[i]'hi_prev).length := by
    rw [hd_prevB.row_len i (by omega)]; exact hj
  have hi_nxt : i < (dpStateRat W B (r + 1)).1.length := by rw [hd_nxt.1]; omega
  have hi1_nxt : i + 1 < (dpStateRat W B (r + 1)).1.length := by rw [hd_nxt.1]; exact hi
  have hj1_nxt : j < ((dpStateRat W B (r + 1)).1[i + 1]'hi1_nxt).length := by
    rw [hd_nxt.row_len (i + 1) hi]; exact hj
  rw [cellAt_eq_getElem hi_prev hj_prev] at hcell; rw [cellAt_eq_getElem hi1_nxt hj1_nxt]
  have heq_row : (dpStateRat W B (r + 1)).1[i + 1]'hi1_nxt = stepWhiteRow W[i + 1]
      ((dpStateRat W B r).2.1[i]'hi_prev) ((dpStateRat W B (r + 1)).1[i]'hi_nxt) := by
    simp only [dpStateRat_succ, dpLayerStep_def]
    exact stepWhiteTable_getElem_succ_row W B _ hd_prevB.1 i hi
  have hj_nxt : j < ((dpStateRat W B (r + 1)).1[i]'hi_nxt).length := by
    rw [hd_nxt.row_len i (by omega)]; exact hj
  have hsw_len : j < (stepWhiteRow W[i + 1] ((dpStateRat W B r).2.1[i]'hi_prev)
      ((dpStateRat W B (r + 1)).1[i]'hi_nxt)).length := by
    rw [stepWhiteRow_length, hd_prevB.row_len i (by omega), hd_nxt.row_len i (by omega), min_self]
    exact hj
  have hcell_get : (stepWhiteRow W[i + 1] ((dpStateRat W B r).2.1[i]'hi_prev)
      ((dpStateRat W B (r + 1)).1[i]'hi_nxt))[j]'hsw_len = pickCheaperOpt (some (s ++ [W[i + 1]]))
      (((dpStateRat W B (r + 1)).1[i][j]'hj_nxt).map fun u ↦ u ++ [W[i + 1]]) := by
    rw [stepWhiteRow_getElem W[i + 1] _ _ hj_prev hj_nxt, hcell, Option.map_some]
  rw [getElem_row_congr heq_row hj1_nxt hsw_len, hcell_get]; exact pickCheaperOpt_le_left rfl

attribute [nolint defsWithUnderscore]
  cellAt
  TableDims
  TableCellSound
  ExitSound
  dpStateRat

end Papers.arxiv_2507_20611
