/-
Copyright (c) 2026 Valentin N. Hartmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2503_03509.Completeness
public import Papers.arxiv_2503_03509.RRTStar

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Partial Shortcutting for Multi-Robot Paths (Section 3.2)

This module formalizes robot-subset partial shortcutting from Section 3.2 (*Postprocessing*) of
*Sampling-Based Multi-Modal Multi-Robot Multi-Goal Path Planning*
(Hartmann, Heinle, Huang, Coros; `arXiv:2503.03509v3`).

Given an in-mode polygonal path `q : Fin (k + 1) → CompositeRobotSpace Qr` and any subset of
robots `S : Finset (Fin N)`, `partialShortcut` replaces each robot `r ∈ S`'s trajectory by the
arc-length-parameterized straight line from `q 0 r` to `q (Fin.last k) r` while leaving all other
robots `r ∉ S` unchanged.

## Main Results

- `partialShortcut_start`, `partialShortcut_end`: endpoints (and hence mode-transition poses) are
  preserved identically.
- `partialShortcut_step_norm_le`: on every subsegment `j`, every robot's displacement decreases or
  stays equal.
- `partialShortcut_paperCost_le`: for **every** weight `w ∈ [0, 1]` in Eq. (2)'s regularized
  makespan cost (`paperCostSeminorm`) and **every** robot subset `S`, arc-length-parameterized
  partial shortcutting never increases total path cost.
- `partialShortcut_validPathCost`: whenever the shortcutted segments are collision-free, the
  shortcutted path yields a valid `ValidPathCost` with cost at most the original path cost.
-/

open scoped BigOperators

namespace Papers.arxiv_2503_03509

public section

section ArcLength

variable {N : ℕ} {Qr : Fin N → Type*} [∀ r, NormedAddCommGroup (Qr r)]

/-- Cumulative arc length of robot `r` along the first `idx` segments of a polygonal path `q`. -/
@[expose] noncomputable def robotArcLen {k : ℕ} (q : Fin (k + 1) → CompositeRobotSpace Qr)
    (r : Fin N) (idx : ℕ) : ℝ :=
  ∑ i ∈ Finset.range idx,
    if h : i < k then ‖q ⟨i + 1, by omega⟩ r - q ⟨i, by omega⟩ r‖ else 0

lemma robotArcLen_zero {k : ℕ} (q : Fin (k + 1) → CompositeRobotSpace Qr) (r : Fin N) :
    robotArcLen q r 0 = 0 := by
  simp [robotArcLen]

lemma robotArcLen_succ {k : ℕ} (q : Fin (k + 1) → CompositeRobotSpace Qr)
    (r : Fin N) (j : Fin k) :
    robotArcLen q r (j.val + 1) = robotArcLen q r j.val + ‖q j.succ r - q j.castSucc r‖ := by
  unfold robotArcLen
  rw [Finset.sum_range_succ]
  simp only [j.isLt, ↓reduceDIte]
  rfl

lemma robotArcLen_nonneg {k : ℕ} (q : Fin (k + 1) → CompositeRobotSpace Qr)
    (r : Fin N) (idx : ℕ) : 0 ≤ robotArcLen q r idx := by
  unfold robotArcLen
  apply Finset.sum_nonneg
  intro i _
  split_ifs
  · exact norm_nonneg _
  · exact le_refl 0

/-- Direct displacement between endpoints is bounded by the total arc length `robotArcLen q r k`. -/
lemma norm_endpoint_le_robotArcLen {k : ℕ} (q : Fin (k + 1) → CompositeRobotSpace Qr) (r : Fin N) :
    ‖q (Fin.last k) r - q 0 r‖ ≤ robotArcLen q r k := by
  have hgen : ∀ (idx : ℕ) (hidx : idx ≤ k),
      ‖q ⟨idx, Nat.lt_succ_of_le hidx⟩ r - q 0 r‖ ≤ robotArcLen q r idx := by
    intro idx
    induction idx with
    | zero =>
      intro _
      have h0 : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) = 0 := rfl
      rw [h0, sub_self, norm_zero, robotArcLen_zero]
    | succ idx ih =>
      intro hidx
      let j : Fin k := ⟨idx, by omega⟩
      have hstep : ‖q ⟨idx + 1, Nat.lt_succ_of_le hidx⟩ r - q 0 r‖ ≤
          ‖q ⟨idx, by omega⟩ r - q 0 r‖ + ‖q j.succ r - q j.castSucc r‖ := by
        have hEq : q ⟨idx + 1, Nat.lt_succ_of_le hidx⟩ r - q 0 r =
            (q ⟨idx, by omega⟩ r - q 0 r) + (q j.succ r - q j.castSucc r) := by
          change q ⟨idx + 1, _⟩ r - q 0 r =
            (q ⟨idx, _⟩ r - q 0 r) + (q ⟨idx + 1, _⟩ r - q ⟨idx, _⟩ r)
          abel
        rw [hEq]
        exact norm_add_le _ _
      have hih := ih (by omega)
      rw [robotArcLen_succ q r j]
      dsimp only [j] at hstep ⊢
      linarith
  simpa [Fin.last] using hgen k (le_refl k)

end ArcLength

section PartialShortcutting

variable {N : ℕ} {Qr : Fin N → Type*}
  [∀ r, NormedAddCommGroup (Qr r)] [∀ r, NormedSpace ℝ (Qr r)]

open Classical in
/-- Arc-length-parameterized robot-subset partial shortcutting (Section 3.2 of
`arXiv:2503.03509v3`): each robot `r ∈ S` moves along the straight line from `q 0 r` to
`q (Fin.last k) r` parameterized by its normalized cumulative arc length, while all robots `r ∉ S`
retain their original waypoints. -/
@[expose] noncomputable def partialShortcut {k : ℕ} (S : Finset (Fin N))
    (q : Fin (k + 1) → CompositeRobotSpace Qr) : Fin (k + 1) → CompositeRobotSpace Qr :=
  fun j r =>
    if r ∈ S then
      let L := robotArcLen q r k
      if L = 0 then q 0 r
      else
        let α := robotArcLen q r j.val / L
        (1 - α) • q 0 r + α • q (Fin.last k) r
    else q j r

/-- Partial shortcutting preserves the start waypoint identically. -/
lemma partialShortcut_start {k : ℕ} (S : Finset (Fin N))
    (q : Fin (k + 1) → CompositeRobotSpace Qr) :
    partialShortcut S q 0 = q 0 := by
  ext r
  unfold partialShortcut
  by_cases hr : r ∈ S
  · simp only [hr, ↓reduceIte, Fin.val_zero, robotArcLen_zero, zero_div, sub_zero, one_smul,
      zero_smul, add_zero, ite_self]
  · simp only [hr, ↓reduceIte]

/-- Partial shortcutting preserves the end waypoint identically. -/
lemma partialShortcut_end {k : ℕ} (S : Finset (Fin N))
    (q : Fin (k + 1) → CompositeRobotSpace Qr) :
    partialShortcut S q (Fin.last k) = q (Fin.last k) := by
  ext r
  unfold partialShortcut
  by_cases hr : r ∈ S
  · simp only [hr, ↓reduceIte, Fin.val_last]
    by_cases hL : robotArcLen q r k = 0
    · simp only [hL, ↓reduceIte]
      have hle := norm_endpoint_le_robotArcLen q r
      rw [hL] at hle
      have hzero : ‖q (Fin.last k) r - q 0 r‖ = 0 := le_antisymm hle (norm_nonneg _)
      exact (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm
    · simp only [hL, ↓reduceIte, div_self hL, sub_self, zero_smul, one_smul, zero_add]
  · simp only [hr, ↓reduceIte]

/-- Pointwise per-robot, per-subsegment contraction: arc-length-parameterized partial shortcutting
never increases any robot's displacement on any subsegment `j`. -/
lemma partialShortcut_step_norm_le {k : ℕ} (S : Finset (Fin N))
    (q : Fin (k + 1) → CompositeRobotSpace Qr) (j : Fin k) (r : Fin N) :
    ‖partialShortcut S q j.succ r - partialShortcut S q j.castSucc r‖ ≤
      ‖q j.succ r - q j.castSucc r‖ := by
  unfold partialShortcut
  by_cases hr : r ∈ S
  · simp only [hr, ↓reduceIte]
    set L := robotArcLen q r k
    by_cases hL : L = 0
    · simp only [hL, ↓reduceIte, sub_self, norm_zero]
      exact norm_nonneg _
    · simp only [hL, ↓reduceIte]
      have hL_pos : 0 < L := lt_of_le_of_ne (robotArcLen_nonneg q r k) (Ne.symm hL)
      set α₁ := robotArcLen q r j.castSucc.val / L
      set α₂ := robotArcLen q r j.succ.val / L
      have hdiff_α : α₂ - α₁ = ‖q j.succ r - q j.castSucc r‖ / L := by
        dsimp only [α₁, α₂]
        simp only [Fin.val_succ, Fin.val_castSucc, robotArcLen_succ]
        rw [add_div, add_sub_cancel_left]
      have hvec :
          ((1 - α₂) • q 0 r + α₂ • q (Fin.last k) r) -
          ((1 - α₁) • q 0 r + α₁ • q (Fin.last k) r) =
          (α₂ - α₁) • (q (Fin.last k) r - q 0 r) := by
        have h1 : (1 - α₂) • q 0 r + α₂ • q (Fin.last k) r =
            q 0 r + α₂ • (q (Fin.last k) r - q 0 r) := by
          rw [sub_smul, one_smul, smul_sub]; abel
        have h2 : (1 - α₁) • q 0 r + α₁ • q (Fin.last k) r =
            q 0 r + α₁ • (q (Fin.last k) r - q 0 r) := by
          rw [sub_smul, one_smul, smul_sub]; abel
        rw [h1, h2, sub_smul]; abel
      rw [hvec, hdiff_α, norm_smul, Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hL_pos.le)]
      have hratio : ‖q (Fin.last k) r - q 0 r‖ / L ≤ 1 :=
        (div_le_one hL_pos).mpr (norm_endpoint_le_robotArcLen q r)
      calc
        (‖q j.succ r - q j.castSucc r‖ / L) * ‖q (Fin.last k) r - q 0 r‖
            = ‖q j.succ r - q j.castSucc r‖ * (‖q (Fin.last k) r - q 0 r‖ / L) := by ring
        _ ≤ ‖q j.succ r - q j.castSucc r‖ * 1 :=
          mul_le_mul_of_nonneg_left hratio (norm_nonneg _)
        _ = ‖q j.succ r - q j.castSucc r‖ := mul_one _
  · simp only [hr, ↓reduceIte, le_refl]

/-- **Cost Monotonicity of Partial Shortcutting under Eq. (2)**:
For every weight `w ∈ [0, 1]` and every robot subset `S`, arc-length-parameterized partial
shortcutting never increases the total Eq. (2) regularized makespan cost of an in-mode polygonal
path. -/
theorem partialShortcut_paperCost_le {k : ℕ} (S : Finset (Fin N))
    (q : Fin (k + 1) → CompositeRobotSpace Qr)
    {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    let cost := paperCostSeminorm Qr w hw0 hw1
    ∑ j : Fin k, cost.dist (partialShortcut S q j.castSucc) (partialShortcut S q j.succ) ≤
      ∑ j : Fin k, cost.dist (q j.castSucc) (q j.succ) := by
  dsimp only
  apply Finset.sum_le_sum
  intro j _
  unfold CostSeminorm.dist paperCostSeminorm
  dsimp only
  have hpi : ‖partialShortcut S q j.succ - partialShortcut S q j.castSucc‖ ≤
      ‖q j.succ - q j.castSucc‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro r
    exact le_trans (partialShortcut_step_norm_le S q j r)
      (norm_le_pi_norm (q j.succ - q j.castSucc) r)
  have hsum : ∑ r : Fin N, ‖(partialShortcut S q j.succ - partialShortcut S q j.castSucc) r‖ ≤
      ∑ r : Fin N, ‖(q j.succ - q j.castSucc) r‖ :=
    Finset.sum_le_sum (fun r _ => partialShortcut_step_norm_le S q j r)
  have h1 : (1 - w) * ‖partialShortcut S q j.succ - partialShortcut S q j.castSucc‖ ≤
      (1 - w) * ‖q j.succ - q j.castSucc‖ :=
    mul_le_mul_of_nonneg_left hpi (sub_nonneg.mpr hw1)
  have h2 : w * ∑ r : Fin N, ‖(partialShortcut S q j.succ - partialShortcut S q j.castSucc) r‖ ≤
      w * ∑ r : Fin N, ‖(q j.succ - q j.castSucc) r‖ :=
    mul_le_mul_of_nonneg_left hsum hw0
  linarith

/-- **Soundness of Partial Shortcutting**:
If `(q 0, m)` is reachable with cost `C₀` and all shortcutted segments are collision-free in mode
`m`, then `(q (Fin.last k), m)` is reachable via the shortcutted path with exact cost at most
`C₀` plus the original subpath cost under Eq. (2). -/
theorem partialShortcut_validPathCost {M : Type*} {P : MRMGProblem (CompositeRobotSpace Qr) M}
    {k : ℕ} (S : Finset (Fin N)) (q : Fin (k + 1) → CompositeRobotSpace Qr)
    {m : M} {C₀ : ℝ} {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hStart : ValidPathCost P (paperCostSeminorm Qr w hw0 hw1) (q 0) m C₀)
    (hFree : ∀ j : Fin k,
      SegmentFree (P.free m) (partialShortcut S q j.castSucc) (partialShortcut S q j.succ)) :
    let cost := paperCostSeminorm Qr w hw0 hw1
    let Cnew := C₀ + ∑ j : Fin k, cost.dist (partialShortcut S q j.castSucc)
      (partialShortcut S q j.succ)
    ValidPathCost P cost (q (Fin.last k)) m Cnew ∧
    Cnew ≤ C₀ + ∑ j : Fin k, cost.dist (q j.castSucc) (q j.succ) := by
  dsimp only
  set cost := paperCostSeminorm Qr w hw0 hw1
  have hwalk : ∀ (idx : ℕ) (hidx : idx ≤ k),
      ValidPathCost P cost (partialShortcut S q ⟨idx, Nat.lt_succ_of_le hidx⟩) m
        (C₀ + ∑ i ∈ Finset.range idx,
          if _h : i < k then
            cost.dist (partialShortcut S q ⟨i, by omega⟩) (partialShortcut S q ⟨i + 1, by omega⟩)
          else 0) := by
    intro idx
    induction idx with
    | zero =>
      intro _
      have h0 : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) = 0 := rfl
      rw [h0, partialShortcut_start, Finset.range_zero, Finset.sum_empty, add_zero]
      exact hStart
    | succ idx ih =>
      intro hidx
      let j : Fin k := ⟨idx, by omega⟩
      have hlt : idx < k := by omega
      have hprev := ih (by omega)
      rw [Finset.sum_range_succ, ← add_assoc]
      simp only [hlt, ↓reduceDIte]
      exact ValidPathCost.move hprev (hFree j)
  have hlast := hwalk k (le_refl k)
  have hsum_eq :
      ∑ i ∈ Finset.range k,
        (if _h : i < k then
          cost.dist (partialShortcut S q ⟨i, by omega⟩) (partialShortcut S q ⟨i + 1, by omega⟩)
        else 0) =
      ∑ j : Fin k, cost.dist (partialShortcut S q j.castSucc) (partialShortcut S q j.succ) := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    simp only [j.isLt, ↓reduceDIte]
    rfl
  rw [hsum_eq] at hlast
  have hpt : partialShortcut S q ⟨k, Nat.lt_succ_self k⟩ = q (Fin.last k) :=
    partialShortcut_end S q
  rw [hpt] at hlast
  have hcost := partialShortcut_paperCost_le S q hw0 hw1
  exact ⟨hlast, by linarith⟩

end PartialShortcutting

end

end Papers.arxiv_2503_03509
