/-
Copyright (c) 2026 Valentin N. Hartmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2503_03509.Completeness
public import Papers.arxiv_2503_03509.Optimality
public import Papers.arxiv_2503_03509.Roadmap
public import Papers.arxiv_2503_03509.RoadmapTheorems
public import Papers.arxiv_2503_03509.Heuristic
public import Papers.arxiv_2503_03509.Shortcutting

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Non-Vacuity Witnesses for Headline MRMG Theorems

This module provides unconditional, non-degenerate joint-hypothesis witnesses on a 2-robot
composite configuration space `CompositeRobotSpace (fun _ : Fin 2 => ℝ)` with two modes (`0`
non-terminal, `1` terminal), bounded collision-free workspace `(-2, 2)²`, a zero-measure
transition hyperplane `{q | q 0 = 1}`, uniform probability measure `μQ` on `[-2, 2]²`, transition
measure `ν` supported on the transition hyperplane, and the Eq. (2) regularized makespan cost
`paperCostSeminorm` with `w = 1 / 10`.
-/

open scoped BigOperators ENNReal
open MeasureTheory Filter

namespace Papers.arxiv_2503_03509

private abbrev WitnessQ := CompositeRobotSpace (fun _ : Fin 2 => ℝ)

private def witnessPt (t : ℝ) : WitnessQ := fun i => if i = 0 then t else 0

private noncomputable def witnessUnitMeasure : Measure ℝ :=
  (4 : ℝ≥0∞)⁻¹ • (volume : Measure ℝ).restrict (Set.Icc (-2 : ℝ) 2)

private instance : IsProbabilityMeasure witnessUnitMeasure := by
  refine ⟨?_⟩
  unfold witnessUnitMeasure
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc]
  have h4 : (2 : ℝ) - (-2 : ℝ) = 4 := by norm_num
  rw [h4, ENNReal.ofReal_ofNat]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private noncomputable def witnessMuQ : Measure WitnessQ :=
  Measure.pi (fun _ : Fin 2 => witnessUnitMeasure)

private instance : IsProbabilityMeasure witnessMuQ := by
  unfold witnessMuQ
  infer_instance

private noncomputable def witnessNu : Fin 2 → Measure WitnessQ :=
  fun _ => Measure.dirac (witnessPt 1)

private instance (m : Fin 2) : IsProbabilityMeasure (witnessNu m) := by
  unfold witnessNu
  infer_instance

open Classical in
private noncomputable def witnessProblem : MRMGProblem WitnessQ (Fin 2) where
  free m := if m = 0 then { q | ∀ i : Fin 2, -2 < q i ∧ q i < 2 } else Set.univ
  qStart := witnessPt 0
  mStart := 0
  hStartFree := by
    simp only [↓reduceIte, Set.mem_ofPred_eq, witnessPt]
    intro i
    split_ifs <;> norm_num
  terminalModes := {1}
  nextModes m q := if m = 0 ∧ q 0 = 1 then {1} else ∅
  maxBranching := 1
  hBranching m q := by
    split_ifs <;> simp

private noncomputable def witnessParams : RRTParams where
  η := 1
  hη := zero_lt_one
  p := 1 / 2
  hp_pos := by norm_num
  hp_lt_one := by norm_num
  ε := 1 / 4
  hε_nonneg := by norm_num
  hε_lt_one := by norm_num
  pTrans := 1 / 4
  hpTrans_pos := by norm_num
  hpTrans_lt_one := by norm_num

private noncomputable def witnessCost : CostSeminorm WitnessQ :=
  paperCostSeminorm (fun _ : Fin 2 => ℝ) (1 / 10) (by norm_num) (by norm_num)

private lemma witnessMuQ_ball_pos {q : WitnessQ}
    (hq : ∀ i : Fin 2, -1 ≤ q i ∧ q i ≤ 1) {r : ℝ} (hr : 0 < r) :
    0 < witnessMuQ (Metric.ball q r) := by
  let s : ℝ := min (r / 2) (1 / 2)
  have hs : 0 < s := lt_min (half_pos hr) (by norm_num)
  have hsub : Set.univ.pi (fun i : Fin 2 => Set.Ioo (q i - s) (q i + s)) ⊆ Metric.ball q r := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hr]
    intro i
    have hi := hx i (Set.mem_univ i)
    rw [Set.mem_Ioo] at hi
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt]
    have hs_lt : s < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
    constructor <;> linarith
  have h1d : ∀ i : Fin 2, 0 < witnessUnitMeasure (Set.Ioo (q i - s) (q i + s)) := by
    intro i
    unfold witnessUnitMeasure
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ioo]
    have hIoo_sub : Set.Ioo (q i - s) (q i + s) ⊆ Set.Icc (-2 : ℝ) 2 := by
      intro y hy
      have hqi := hq i
      have hs_le : s ≤ 1 / 2 := min_le_right _ _
      constructor <;> linarith [hy.1, hy.2]
    rw [Set.inter_eq_left.mpr hIoo_sub, Real.volume_Ioo]
    exact ENNReal.mul_pos (by norm_num) (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hpos_box : 0 < witnessMuQ (Set.univ.pi (fun i : Fin 2 => Set.Ioo (q i - s) (q i + s))) := by
    unfold witnessMuQ
    rw [Measure.pi_pi, Fin.prod_univ_two]
    exact ENNReal.mul_pos (h1d 0).ne' (h1d 1).ne'
  exact lt_of_lt_of_le hpos_box (measure_mono hsub)

private noncomputable def witnessRobustPlan : RobustPlan witnessProblem where
  K := 1
  δ := 1 / 2
  hδ := by norm_num
  U := fun k => if k.val = 0 then {0} else {1}
  hStartMode := by simp [witnessProblem]
  hTerminal := by
    intro m hm
    have hne : (Fin.last 1).val ≠ 0 := by decide
    simp only [hne, ↓reduceIte, Set.mem_singleton_iff] at hm
    subst hm
    exact Set.mem_singleton _
  σ := fun _ t => witnessPt t
  hCont := by
    intro _
    rw [continuousOn_pi]
    intro i
    by_cases hi : i = 0
    · simp only [witnessPt, hi, ↓reduceIte]
      exact continuousOn_id
    · simp only [witnessPt, hi, ↓reduceIte]
      exact continuousOn_const
  hStartPos := by
    intro _
    rfl
  hChainPos := by
    intro k hk
    omega
  hClear := by
    intro k m hm t ht q hq
    have hk0 : k.val = 0 := by omega
    simp only [Fin.val_castSucc, hk0, ↓reduceIte, Set.mem_singleton_iff] at hm
    subst hm
    simp only [witnessProblem, ↓reduceIte, Set.mem_ofPred_eq]
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff (by norm_num)] at hq
    intro i
    have hi := hq i
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt] at hi
    by_cases hi0 : i = 0
    · simp only [witnessPt, hi0, ↓reduceIte] at hi
      constructor <;> linarith [ht.1, ht.2, hi.1, hi.2]
    · simp only [witnessPt, hi0, ↓reduceIte] at hi
      constructor <;> linarith [hi.1, hi.2]

private lemma witnessSamplingAssumptions :
    SamplingAssumptions witnessProblem witnessRobustPlan witnessMuQ witnessNu where
  hFreeBallPos := by
    intro k t ht r hr
    apply witnessMuQ_ball_pos _ hr
    intro i
    by_cases hi : i = 0
    · simp only [witnessRobustPlan, witnessPt, hi, ↓reduceIte]
      exact ⟨by linarith [ht.1], ht.2⟩
    · simp only [witnessRobustPlan, witnessPt, hi, ↓reduceIte]
      norm_num
  hTransPos := by
    intro r hr
    refine ⟨1, zero_lt_one, ?_⟩
    intro k m hm
    have hk0 : k.val = 0 := by
      have hlt := k.isLt
      dsimp only [witnessRobustPlan] at hlt
      omega
    have hm' : m ∈ (if k.val = 0 then ({0} : Set (Fin 2)) else {1}) := hm
    simp only [hk0, ↓reduceIte, Set.mem_singleton_iff] at hm'
    subst hm'
    refine ⟨{witnessPt 1}, measurableSet_singleton _, ?_, ?_, ?_⟩
    · intro q hq
      rw [Set.mem_singleton_iff] at hq
      subst hq
      exact Metric.mem_ball_self hr
    · intro q hq
      rw [Set.mem_singleton_iff] at hq
      subst hq
      refine ⟨1, ?_, ?_⟩
      · simp [witnessProblem, witnessPt]
      · change (1 : Fin 2) ∈ (if k.val + 1 = 0 then ({0} : Set (Fin 2)) else {1})
        simp
    · simp [witnessNu]

private noncomputable def witnessPolygonalPlan : RobustPolygonalPlan witnessProblem where
  K := 1
  δ := 1 / 2
  hδ := by norm_num
  U := fun k => if k.val = 0 then {0} else {1}
  hStartMode := by simp [witnessProblem]
  hTerminal := by
    intro m hm
    have hne : (Fin.last 1).val ≠ 0 := by decide
    simp only [hne, ↓reduceIte, Set.mem_singleton_iff] at hm
    subst hm
    exact Set.mem_singleton _
  nSeg := fun _ => 1
  hnSeg := fun _ => zero_lt_one
  wp := fun _ j => if j.val = 0 then witnessPt 0 else witnessPt 1
  hStartPos := by
    intro _
    simp [witnessProblem]
  hChainPos := by
    intro k hk
    omega
  hClear := by
    intro k m hm i t ht q hq
    have hk0 : k.val = 0 := by omega
    have hi0 : i.val = 0 := by omega
    simp only [Fin.val_castSucc, hk0, ↓reduceIte, Set.mem_singleton_iff] at hm
    subst hm
    have hpt : (1 - t) • witnessPt 0 + t • witnessPt 1 = witnessPt t := by
      ext r
      by_cases hr : r = 0 <;> simp [witnessPt, hr]
    simp only [Fin.val_castSucc, Fin.val_succ, hi0, ↓reduceIte, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, hpt] at hq
    simp only [witnessProblem, ↓reduceIte, Set.mem_ofPred_eq]
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff (by norm_num)] at hq
    intro r
    have hr := hq r
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt] at hr
    by_cases hr0 : r = 0
    · simp only [witnessPt, hr0, ↓reduceIte] at hr
      constructor <;> linarith [ht.1, ht.2, hr.1, hr.2]
    · simp only [witnessPt, hr0, ↓reduceIte] at hr
      constructor <;> linarith [hr.1, hr.2]

private lemma witnessPolygonalSampling :
    PolygonalSamplingAssumptions witnessProblem witnessPolygonalPlan witnessMuQ witnessNu where
  hFreeBallPos := by
    intro k i t ht r hr
    have hi0 : i.val = 0 := by
      have hlt := i.isLt
      dsimp only [witnessPolygonalPlan] at hlt
      omega
    have hpt : (1 - t) • witnessPolygonalPlan.wp k i.castSucc +
        t • witnessPolygonalPlan.wp k i.succ = witnessPt t := by
      have h0 : witnessPolygonalPlan.wp k i.castSucc = witnessPt 0 := by
        change (if i.val = 0 then witnessPt 0 else witnessPt 1) = witnessPt 0
        simp [hi0]
      have h1 : witnessPolygonalPlan.wp k i.succ = witnessPt 1 := by
        change (if i.val + 1 = 0 then witnessPt 0 else witnessPt 1) = witnessPt 1
        simp
      rw [h0, h1]
      ext j
      by_cases hj : j = 0 <;> simp [witnessPt, hj]
    rw [hpt]
    apply witnessMuQ_ball_pos _ hr
    intro j
    by_cases hj : j = 0
    · simp only [witnessPt, hj, ↓reduceIte]
      exact ⟨by linarith [ht.1], ht.2⟩
    · simp only [witnessPt, hj, ↓reduceIte]
      norm_num
  hTransPos := by
    intro r hr
    refine ⟨1, zero_lt_one, ?_⟩
    intro k m hm
    have hk0 : k.val = 0 := by
      have hlt := k.isLt
      dsimp only [witnessPolygonalPlan] at hlt
      omega
    have hm' : m ∈ (if k.val = 0 then ({0} : Set (Fin 2)) else {1}) := hm
    simp only [hk0, ↓reduceIte, Set.mem_singleton_iff] at hm'
    subst hm'
    refine ⟨{witnessPt 1}, measurableSet_singleton _, ?_, ?_, ?_⟩
    · intro q hq
      rw [Set.mem_singleton_iff] at hq
      subst hq
      dsimp only [witnessPolygonalPlan]
      simp only [Fin.val_last, one_ne_zero, ↓reduceIte]
      exact Metric.mem_ball_self hr
    · intro q hq
      rw [Set.mem_singleton_iff] at hq
      subst hq
      refine ⟨1, ?_, ?_⟩
      · simp [witnessProblem, witnessPt]
      · change (1 : Fin 2) ∈ (if k.val + 1 = 0 then ({0} : Set (Fin 2)) else {1})
        simp
    · simp [witnessNu]

public section

open Classical in
/-- Non-vacuity witness for `rrt_probabilistic_completeness` and
`rrt_probabilistic_completeness_composite_robots`: there exists a non-degenerate 2-robot, 2-mode
problem (with non-terminal start mode, bounded obstacle-free workspace, and zero-measure transition
manifold) satisfying all hypotheses simultaneously, with solving probability converging to `1`. -/
theorem witness_rrt_completeness :
    ∃ (P : MRMGProblem (CompositeRobotSpace (fun _ : Fin 2 => ℝ)) (Fin 2))
      (params : RRTParams)
      (μQ : Measure (CompositeRobotSpace (fun _ : Fin 2 => ℝ)))
      (_ : IsProbabilityMeasure μQ)
      (ν : Fin 2 → Measure (CompositeRobotSpace (fun _ : Fin 2 => ℝ)))
      (_ : ∀ m, IsProbabilityMeasure (ν m))
      (plan : RobustPlan P),
      P.mStart ∉ P.terminalModes ∧
      P.free P.mStart ≠ Set.univ ∧
      plan.K = 1 ∧
      SamplingAssumptions P plan μQ ν ∧
      Tendsto (fun n => (stepOp P params μQ ν)^[n] (solvedIndicator P) (initState P))
        atTop (nhds 1) := by
  refine ⟨witnessProblem, witnessParams, witnessMuQ, inferInstance, witnessNu,
    fun _ => inferInstance, witnessRobustPlan, ?_, ?_, rfl, witnessSamplingAssumptions, ?_⟩
  · simp [witnessProblem]
  · intro huniv
    have hmem : witnessPt 3 ∈ witnessProblem.free witnessProblem.mStart := by
      rw [huniv]; trivial
    simp only [witnessProblem, ↓reduceIte, Set.mem_ofPred_eq] at hmem
    have h0 := (hmem 0).2
    simp only [witnessPt, ↓reduceIte] at h0
    norm_num at h0
  · exact rrt_probabilistic_completeness_composite_robots witnessProblem witnessParams
      witnessMuQ witnessNu witnessRobustPlan witnessSamplingAssumptions

open Classical in
/-- Non-vacuity witness for `rrtStar_asymptotic_optimality` and
`rrtStar_asymptotic_optimality_infimum` on the same non-degenerate 2-robot, 2-mode instance under
the Eq. (2) regularized makespan cost `paperCostSeminorm` (`w = 1 / 10`). -/
theorem witness_rrtStar_optimality :
    ∃ (P : MRMGProblem (CompositeRobotSpace (fun _ : Fin 2 => ℝ)) (Fin 2))
      (cost : CostSeminorm (CompositeRobotSpace (fun _ : Fin 2 => ℝ)))
      (params : RRTParams) (rRewire : ℝ)
      (μQ : Measure (CompositeRobotSpace (fun _ : Fin 2 => ℝ)))
      (_ : IsProbabilityMeasure μQ)
      (ν : Fin 2 → Measure (CompositeRobotSpace (fun _ : Fin 2 => ℝ)))
      (_ : ∀ m, IsProbabilityMeasure (ν m))
      (plan : RobustPolygonalPlan P),
      0 < rRewire ∧
      P.mStart ∉ P.terminalModes ∧
      plan.K = 1 ∧
      PolygonalSamplingAssumptions P plan μQ ν ∧
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n => (stepOpStar P cost params rRewire μQ ν)^[n]
            (solvedWithinInd P (plan.totalCost cost + ε)) (initStarState P))
          atTop (nhds 1) := by
  refine ⟨witnessProblem, witnessCost, witnessParams, 1 / 2, witnessMuQ, inferInstance, witnessNu,
    fun _ => inferInstance, witnessPolygonalPlan, by norm_num, ?_, rfl, witnessPolygonalSampling,
    fun ε hε => ?_⟩
  · simp [witnessProblem]
  · exact rrtStar_asymptotic_optimality witnessProblem witnessCost witnessParams (1 / 2)
      (by norm_num) witnessMuQ witnessNu witnessPolygonalPlan witnessPolygonalSampling hε

open Classical in
/-- Non-vacuity witness for `prm_probabilistic_completeness` and `prm_asymptotic_optimality`
on the same non-degenerate 2-robot, 2-mode instance (`rConn = 1 / 2`). -/
theorem witness_prm_completeness_and_optimality :
    ∃ (P : MRMGProblem (CompositeRobotSpace (fun _ : Fin 2 => ℝ)) (Fin 2))
      (cost : CostSeminorm (CompositeRobotSpace (fun _ : Fin 2 => ℝ)))
      (params : RRTParams) (rConn : ℝ)
      (μQ : Measure (CompositeRobotSpace (fun _ : Fin 2 => ℝ)))
      (_ : IsProbabilityMeasure μQ)
      (ν : Fin 2 → Measure (CompositeRobotSpace (fun _ : Fin 2 => ℝ)))
      (_ : ∀ m, IsProbabilityMeasure (ν m))
      (planC : RobustPlan P) (planO : RobustPolygonalPlan P),
      0 < rConn ∧
      P.mStart ∉ P.terminalModes ∧
      SamplingAssumptions P planC μQ ν ∧
      PolygonalSamplingAssumptions P planO μQ ν ∧
      Tendsto (fun n => (stepOpPRM P params μQ ν)^[n] (roadmapSolvedInd P rConn) (initState P))
        atTop (nhds 1) ∧
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n => (stepOpPRM P params μQ ν)^[n]
            (roadmapSolvedWithinInd P cost rConn (planO.totalCost cost + ε)) (initState P))
          atTop (nhds 1) := by
  refine ⟨witnessProblem, witnessCost, witnessParams, 1 / 2, witnessMuQ, inferInstance, witnessNu,
    fun _ => inferInstance, witnessRobustPlan, witnessPolygonalPlan, by norm_num, ?_,
    witnessSamplingAssumptions, witnessPolygonalSampling, ?_, fun ε hε => ?_⟩
  · simp [witnessProblem]
  · exact prm_probabilistic_completeness witnessProblem witnessParams (1 / 2) (by norm_num)
      witnessMuQ witnessNu witnessRobustPlan witnessSamplingAssumptions
  · exact prm_asymptotic_optimality witnessProblem witnessCost witnessParams (1 / 2) (by norm_num)
      witnessMuQ witnessNu witnessPolygonalPlan witnessPolygonalSampling hε

open Classical in
/-- Non-vacuity witness for Eq. (4) `revHeuristic_admissible` and `fwdHeuristic_admissible`
on a concrete 2-mode roadmap with a genuine collision-free path from `(0, 0)` in mode `0` to
`(1, 0)` in terminal mode `1`. -/
theorem witness_heuristics :
    ∃ (P : MRMGProblem (CompositeRobotSpace (fun _ : Fin 2 => ℝ)) (Fin 2))
      (cost : CostSeminorm (CompositeRobotSpace (fun _ : Fin 2 => ℝ)))
      (rConn : ℝ) (V : Finset (CompositeRobotSpace (fun _ : Fin 2 => ℝ) × Fin 2))
      (qT : CompositeRobotSpace (fun _ : Fin 2 => ℝ)) (mT : Fin 2) (C : ℝ),
      mT ∈ P.terminalModes ∧
      P.mStart ≠ mT ∧
      RoadmapPathCost P cost rConn V P.qStart P.mStart qT mT C ∧
      revHeuristic P cost V P.qStart P.mStart ≤ ENNReal.ofReal C ∧
      fwdHeuristic P cost V qT mT ≤ ENNReal.ofReal C := by
  let V : Finset (WitnessQ × Fin 2) := {(witnessPt 0, 0), (witnessPt 1, 0), (witnessPt 1, 1)}
  have hmem0 : (witnessPt 0, (0 : Fin 2)) ∈ V := by simp [V]
  have hmem1 : (witnessPt 1, (0 : Fin 2)) ∈ V := by simp [V]
  have hmem2 : (witnessPt 1, (1 : Fin 2)) ∈ V := by simp [V]
  have hlen : ‖witnessPt 1 - witnessPt 0‖ ≤ (1 : ℝ) := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; by_cases hi : i = 0 <;> simp [witnessPt, hi]
  have hseg : SegmentFree (witnessProblem.free 0) (witnessPt 0) (witnessPt 1) := by
    intro t ht0 ht1
    simp only [witnessProblem, ↓reduceIte, Set.mem_ofPred_eq]
    intro i
    by_cases hi : i = 0
    · simp only [Pi.add_apply, Pi.smul_apply, witnessPt, hi, ↓reduceIte, smul_eq_mul, mul_zero,
        mul_one, zero_add]
      constructor <;> linarith
    · simp only [Pi.add_apply, Pi.smul_apply, witnessPt, hi, ↓reduceIte, smul_eq_mul, mul_zero,
        add_zero]
      norm_num
  have hmove : RoadmapPathCost witnessProblem witnessCost 1 V
      witnessProblem.qStart witnessProblem.mStart (witnessPt 1) 0
      (0 + witnessCost.dist (witnessPt 0) (witnessPt 1)) :=
    RoadmapPathCost.move (RoadmapPathCost.refl hmem0) hmem1 hlen hseg
  have hpath : RoadmapPathCost witnessProblem witnessCost 1 V
      witnessProblem.qStart witnessProblem.mStart (witnessPt 1) 1
      (0 + witnessCost.dist (witnessPt 0) (witnessPt 1)) :=
    RoadmapPathCost.transition hmove hmem2 (by simp [witnessProblem, witnessPt])
  exact ⟨witnessProblem, witnessCost, 1, V, witnessPt 1, 1,
    0 + witnessCost.dist (witnessPt 0) (witnessPt 1), by simp [witnessProblem],
    by simp [witnessProblem], hpath,
    revHeuristic_admissible hpath (by simp [witnessProblem]),
    fwdHeuristic_admissible hpath⟩

end

end Papers.arxiv_2503_03509
