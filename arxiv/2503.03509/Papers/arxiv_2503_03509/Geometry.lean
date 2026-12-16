/-
Copyright (c) 2026 Valentin N. Hartmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2503_03509.Planner
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Geometric Ball-Chaining Lemmas for Multi-Modal RRT

This module proves the deterministic geometric core of the Kleinbort et al. (2019)
completeness argument in an arbitrary real normed vector space `Q`:

1. `segmentFree_of_ball`: any straight-line segment with both endpoints inside an
   obstacle-free open ball `B(x, δ)` is collision-free.
2. `ball_chain_exists`: any continuous path `σ : [0, 1] → Q` can be discretized into
   finitely many waypoints spaced by at most `r > 0`.
3. `rrtStep_advances_ball`: if the RRT tree in mode `m` contains a vertex in `B(x₁, r)`
   and `‖x₂ - x₁‖ ≤ r`, `3r ≤ η`, `4r ≤ δ`, then any sample `qRand ∈ B(x₂, r)` is
   connected collision-free and added to the tree in mode `m`.
4. `rrtStep_advances_transition`: if the tree in mode `m` contains a vertex in
   `B(xEnd, r)` and a transition sample `qTrans ∈ B(xEnd, r)` triggers `m' ∈ nextModes m qTrans`,
   then `(qTrans, m')` is added to the tree and `m'` is added to `reached`.
-/

namespace Papers.arxiv_2503_03509

public section

/-- Steering snaps exactly to `qRand` whenever `‖qRand - qNear‖ ≤ η`. -/
lemma steer_eq_self_of_norm_le {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {η : ℝ} {qNear qRand : Q} (h : ‖qRand - qNear‖ ≤ η) :
    steer η qNear qRand = qRand := by
  unfold steer
  simp only [h, ↓reduceIte]

/-- Any straight-line segment with endpoints in `B(x, δ) ⊆ free` is collision-free.
Holds in any real normed vector space (including the paper's max-of-per-robot-L2 metric). -/
lemma segmentFree_of_ball {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {free : Set Q} {x q₁ q₂ : Q} {δ : ℝ}
    (hq₁ : q₁ ∈ Metric.ball x δ) (hq₂ : q₂ ∈ Metric.ball x δ)
    (hball : Metric.ball x δ ⊆ free) :
    SegmentFree free q₁ q₂ := by
  intro t ht0 ht1
  apply hball
  rw [Metric.mem_ball, dist_eq_norm] at hq₁ hq₂ ⊢
  have hdecomp : (1 - t) • q₁ + t • q₂ - x = (1 - t) • (q₁ - x) + t • (q₂ - x) := by
    rw [smul_sub, smul_sub]
    have hx : (1 - t) • x + t • x = x := by
      rw [← add_smul]
      simp
    calc
      (1 - t) • q₁ + t • q₂ - x
          = (1 - t) • q₁ + t • q₂ - ((1 - t) • x + t • x) := by rw [hx]
      _ = (1 - t) • q₁ - (1 - t) • x + (t • q₂ - t • x) := by abel
  rw [hdecomp]
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  calc
    ‖(1 - t) • (q₁ - x) + t • (q₂ - x)‖
        ≤ ‖(1 - t) • (q₁ - x)‖ + ‖t • (q₂ - x)‖ := norm_add_le _ _
    _ = (1 - t) * ‖q₁ - x‖ + t * ‖q₂ - x‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg h1t, Real.norm_of_nonneg ht0]
    _ < (1 - t) * δ + t * δ := by
      by_cases ht : t = 0
      · subst ht; simpa using hq₁
      · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
        have hA : (1 - t) * ‖q₁ - x‖ ≤ (1 - t) * δ :=
          mul_le_mul_of_nonneg_left hq₁.le h1t
        have hB : t * ‖q₂ - x‖ < t * δ :=
          mul_lt_mul_of_pos_left hq₂ htpos
        linarith
    _ = δ := by ring

/-- Discretizing a continuous path `σ : [0, 1] → Q` into finitely many waypoints
spaced by at most `r > 0`. -/
lemma ball_chain_exists {Q : Type*} [NormedAddCommGroup Q]
    {σ : ℝ → Q} (hσ : ContinuousOn σ (Set.Icc 0 1)) {r : ℝ} (hr : 0 < r) :
    ∃ (L : ℕ) (x : Fin (L + 1) → Q),
      0 < L ∧
      x 0 = σ 0 ∧
      x (Fin.last L) = σ 1 ∧
      (∀ j : Fin (L + 1), ∃ t ∈ Set.Icc (0 : ℝ) 1, x j = σ t) ∧
      (∀ j : Fin L, ‖x j.succ - x j.castSucc‖ ≤ r) := by
  have hunif : UniformContinuousOn σ (Set.Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hσ
  rw [Metric.uniformContinuousOn_iff] at hunif
  rcases hunif r hr with ⟨ε, hε, hstep⟩
  obtain ⟨L, hL⟩ := exists_nat_gt (1 / ε)
  have hLpos : 0 < L := by
    by_contra h0
    have hL0 : L = 0 := Nat.eq_zero_of_not_pos h0
    subst hL0
    have : (0 : ℝ) < 1 / ε := div_pos zero_lt_one hε
    linarith
  have hLreal : (0 : ℝ) < L := Nat.cast_pos.mpr hLpos
  let t : Fin (L + 1) → ℝ := fun j => (j.val : ℝ) / (L : ℝ)
  have ht_mem : ∀ j : Fin (L + 1), t j ∈ Set.Icc (0 : ℝ) 1 := by
    intro j
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) hLreal.le
    · rw [div_le_one hLreal]
      exact_mod_cast Nat.le_of_lt_succ j.isLt
  refine ⟨L, fun j => σ (t j), hLpos, ?_, ?_, ?_, ?_⟩
  · simp [t]
  · simp [t, Fin.last, div_self hLreal.ne']
  · intro j
    exact ⟨t j, ht_mem j, rfl⟩
  · intro j
    have hdist : dist (t j.succ) (t j.castSucc) < ε := by
      rw [Real.dist_eq]
      have hdiff : t j.succ - t j.castSucc = 1 / (L : ℝ) := by
        simp only [t, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
        ring
      rw [hdiff, abs_of_pos (div_pos zero_lt_one hLreal)]
      rw [div_lt_iff₀ hLreal]
      have h1 : 1 < ε * (L : ℝ) := by
        have := (div_lt_iff₀ hε).mp hL
        linarith
      linarith
    have hlt := hstep (t j.succ) (ht_mem j.succ) (t j.castSucc) (ht_mem j.castSucc) hdist
    rw [dist_eq_norm] at hlt
    exact hlt.le

/-- Kleinbort ball-advancement lemma for Multi-Modal RRT:
if mode `m` already has a vertex in `B(x₁, r)` with `‖x₂ - x₁‖ ≤ r`, `3r ≤ η`, `4r ≤ δ`,
and `B(x₂, δ) ⊆ P.free m`, then any sample `qRand ∈ B(x₂, r)` is connected by a
collision-free straight line and inserted into `nodes` in mode `m`. -/
lemma rrtStep_advances_ball {Q M : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [DecidableEq Q] [DecidableEq M]
    {P : MRMGProblem Q M} {η δ r : ℝ}
    (hη : 3 * r ≤ η) (hδ : 4 * r ≤ δ)
    {s : RRTState Q M} {m : M} {x₁ x₂ v qRand : Q}
    (hvMem : (v, m) ∈ s.nodes)
    (hvBall : v ∈ Metric.ball x₁ r)
    (hdist : ‖x₂ - x₁‖ ≤ r)
    (hfree : Metric.ball x₂ δ ⊆ P.free m)
    (hqRand : qRand ∈ Metric.ball x₂ r) :
    (qRand, m) ∈ (rrtStep P η s m qRand).nodes := by
  have hV : (modeNodes s m).Nonempty := ⟨v, mem_modeNodes_iff.mpr hvMem⟩
  set vNear := nearestNeighbor (modeNodes s m) hV qRand
  have hvBall' : ‖v - x₁‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hvBall
  have hqRand' : ‖qRand - x₂‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hqRand
  have hv_qRand : ‖v - qRand‖ < 3 * r := by
    have hEq : v - qRand = (v - x₁) + (x₁ - x₂) + (x₂ - qRand) := by abel
    rw [hEq]
    calc
      ‖(v - x₁) + (x₁ - x₂) + (x₂ - qRand)‖
          ≤ ‖(v - x₁) + (x₁ - x₂)‖ + ‖x₂ - qRand‖ := norm_add_le _ _
      _ ≤ ‖v - x₁‖ + ‖x₁ - x₂‖ + ‖x₂ - qRand‖ := by
        gcongr; exact norm_add_le _ _
      _ = ‖v - x₁‖ + ‖x₂ - x₁‖ + ‖qRand - x₂‖ := by
        rw [norm_sub_rev x₁ x₂, norm_sub_rev x₂ qRand]
      _ < r + r + r := by linarith
      _ = 3 * r := by ring
  have hnear_qRand : ‖vNear - qRand‖ < 3 * r :=
    lt_of_le_of_lt (nearestNeighbor_le (modeNodes s m) hV qRand (mem_modeNodes_iff.mpr hvMem))
      hv_qRand
  have hqRand_near : ‖qRand - vNear‖ ≤ η := by
    rw [norm_sub_rev]
    linarith
  have hsteer : steer η vNear qRand = qRand := steer_eq_self_of_norm_le hqRand_near
  have hvNear_ball : vNear ∈ Metric.ball x₂ δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hEq : vNear - x₂ = (vNear - qRand) + (qRand - x₂) := by abel
    rw [hEq]
    calc
      ‖(vNear - qRand) + (qRand - x₂)‖ ≤ ‖vNear - qRand‖ + ‖qRand - x₂‖ := norm_add_le _ _
      _ < 3 * r + r := by linarith
      _ = 4 * r := by ring
      _ ≤ δ := hδ
  have hqRand_ball : qRand ∈ Metric.ball x₂ δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg _) hqRand'
    linarith
  have hseg : SegmentFree (P.free m) vNear (steer η vNear qRand) := by
    rw [hsteer]
    exact segmentFree_of_ball hvNear_ball hqRand_ball hfree
  unfold rrtStep
  simp only [hV, ↓reduceDIte]
  have hseg' : SegmentFree (P.free m) (nearestNeighbor (modeNodes s m) hV qRand)
      (steer η (nearestNeighbor (modeNodes s m) hV qRand) qRand) := hseg
  simp only [hseg', ↓reduceDIte]
  rw [hsteer]
  exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)

/-- Mode-transition advancement lemma for Multi-Modal RRT:
if mode `m` has a vertex in `B(xEnd, r)` with `2r ≤ η`, `3r ≤ δ`, `B(xEnd, δ) ⊆ P.free m`,
and a sampled transition configuration `qTrans ∈ B(xEnd, r)` triggers `m' ∈ P.nextModes m qTrans`,
then `(qTrans, m')` is inserted into `nodes` and `m'` is inserted into `reached`. -/
lemma rrtStep_advances_transition {Q M : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [DecidableEq Q] [DecidableEq M]
    {P : MRMGProblem Q M} {η δ r : ℝ}
    (hη : 2 * r ≤ η) (hδ : 3 * r ≤ δ)
    {s : RRTState Q M} {m m' : M} {xEnd v qTrans : Q}
    (hvMem : (v, m) ∈ s.nodes)
    (hvBall : v ∈ Metric.ball xEnd r)
    (hfree : Metric.ball xEnd δ ⊆ P.free m)
    (hqTrans : qTrans ∈ Metric.ball xEnd r)
    (hnext : m' ∈ P.nextModes m qTrans) :
    (qTrans, m') ∈ (rrtStep P η s m qTrans).nodes ∧
    m' ∈ (rrtStep P η s m qTrans).reached := by
  have hV : (modeNodes s m).Nonempty := ⟨v, mem_modeNodes_iff.mpr hvMem⟩
  set vNear := nearestNeighbor (modeNodes s m) hV qTrans
  have hvBall' : ‖v - xEnd‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hvBall
  have hqTrans' : ‖qTrans - xEnd‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hqTrans
  have hv_qTrans : ‖v - qTrans‖ < 2 * r := by
    have hEq : v - qTrans = (v - xEnd) + (xEnd - qTrans) := by abel
    rw [hEq]
    calc
      ‖(v - xEnd) + (xEnd - qTrans)‖ ≤ ‖v - xEnd‖ + ‖xEnd - qTrans‖ := norm_add_le _ _
      _ = ‖v - xEnd‖ + ‖qTrans - xEnd‖ := by rw [norm_sub_rev xEnd qTrans]
      _ < r + r := by linarith
      _ = 2 * r := by ring
  have hnear_qTrans : ‖vNear - qTrans‖ < 2 * r :=
    lt_of_le_of_lt (nearestNeighbor_le (modeNodes s m) hV qTrans (mem_modeNodes_iff.mpr hvMem))
      hv_qTrans
  have hqTrans_near : ‖qTrans - vNear‖ ≤ η := by
    rw [norm_sub_rev]
    linarith
  have hsteer : steer η vNear qTrans = qTrans := steer_eq_self_of_norm_le hqTrans_near
  have hvNear_ball : vNear ∈ Metric.ball xEnd δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hEq : vNear - xEnd = (vNear - qTrans) + (qTrans - xEnd) := by abel
    rw [hEq]
    calc
      ‖(vNear - qTrans) + (qTrans - xEnd)‖ ≤ ‖vNear - qTrans‖ + ‖qTrans - xEnd‖ :=
        norm_add_le _ _
      _ < 2 * r + r := by linarith
      _ = 3 * r := by ring
      _ ≤ δ := hδ
  have hqTrans_ball : qTrans ∈ Metric.ball xEnd δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg _) hqTrans'
    linarith
  have hseg : SegmentFree (P.free m) vNear (steer η vNear qTrans) := by
    rw [hsteer]
    exact segmentFree_of_ball hvNear_ball hqTrans_ball hfree
  unfold rrtStep
  simp only [hV, ↓reduceDIte]
  have hseg' : SegmentFree (P.free m) (nearestNeighbor (modeNodes s m) hV qTrans)
      (steer η (nearestNeighbor (modeNodes s m) hV qTrans) qTrans) := hseg
  simp only [hseg', ↓reduceDIte]
  rw [hsteer]
  constructor
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m', hnext, rfl⟩)
  · exact Finset.mem_union_right _ hnext

end

end Papers.arxiv_2503_03509
