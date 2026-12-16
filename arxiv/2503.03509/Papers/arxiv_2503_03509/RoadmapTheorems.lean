/-
Copyright (c) 2026 Valentin N. Hartmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2503_03509.Roadmap
public import Papers.arxiv_2503_03509.Completeness
public import Papers.arxiv_2503_03509.Optimality

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Probabilistic Completeness and Asymptotic Optimality of Multi-Modal PRM / AIT* / EIT*

This module proves probabilistic completeness and asymptotic optimality in probability for the
multi-modal roadmap construction shared by PRM*, AIT*, and EIT* in Section 3 (*Proof sketches*) of
*Sampling-Based Multi-Modal Multi-Robot Multi-Goal Path Planning*
(Hartmann, Heinle, Huang, Coros; `arXiv:2503.03509v3`).

## Main Results

- `prm_probabilistic_completeness`: for any fixed connection radius `rConn > 0`, `RobustPlan`,
  and `SamplingAssumptions`, the probability that the multi-modal roadmap contains a valid
  collision-free path from `(P.qStart, P.mStart)` to a terminal mode converges to `1`.
- `prm_asymptotic_optimality` and `prm_asymptotic_optimality_infimum`: for any fixed connection
  radius `rConn > 0`, `CostSeminorm`, `RobustPolygonalPlan`, `PolygonalSamplingAssumptions`, and
  `ε > 0`, the probability that the sampled roadmap contains a valid path of cost at most
  `plan.totalCost cost + ε` (resp. `cOpt + ε`) converges to `1`.
-/

open scoped BigOperators ENNReal
open MeasureTheory Filter

namespace Papers.arxiv_2503_03509

public section

section PRMTheorems

variable {Q M : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [MeasurableSpace Q] [OpensMeasurableSpace Q] [DecidableEq Q] [DecidableEq M]

private lemma exists_pos_real_le_finset_prm {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞)
    (hpos : ∀ i ∈ s, 0 < f i) :
    ∃ c : ℝ, 0 < c ∧ ∀ i ∈ s, ENNReal.ofReal c ≤ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨c₁, hc₁, hle₁⟩ := ih (fun i hi => hpos i (Finset.mem_insert_of_mem hi))
    have hfa : 0 < f a := hpos a (Finset.mem_insert_self a s)
    obtain ⟨c₂, hc₂, hle₂⟩ : ∃ c₂ : ℝ, 0 < c₂ ∧ ENNReal.ofReal c₂ ≤ f a := by
      by_cases htop : f a = ⊤
      · exact ⟨1, zero_lt_one, by simp [htop]⟩
      · refine ⟨(f a).toReal, ENNReal.toReal_pos hfa.ne' htop, ?_⟩
        rw [ENNReal.ofReal_toReal htop]
    refine ⟨min c₁ c₂, lt_min hc₁ hc₂, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact le_trans (ENNReal.ofReal_le_ofReal (min_le_right _ _)) hle₂
    · exact le_trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)) (hle₁ i his)

/-- **Probabilistic Completeness of Multi-Modal PRM (and AIT*/EIT* Roadmap)**:
For any fixed connection radius `rConn > 0`, `RobustPlan`, and `SamplingAssumptions`, the
probability that the multi-modal roadmap contains a valid collision-free path from
`(P.qStart, P.mStart)` to a terminal mode converges to `1` as `n → ∞`. -/
theorem prm_probabilistic_completeness (P : MRMGProblem Q M) (params : RRTParams)
    (rConn : ℝ) (hrConn : 0 < rConn)
    (μQ : Measure Q) [IsProbabilityMeasure μQ]
    (ν : M → Measure Q) [∀ m, IsProbabilityMeasure (ν m)]
    (plan : RobustPlan P) (hsamp : SamplingAssumptions P plan μQ ν) :
    Tendsto (fun n => (stepOpPRM P params μQ ν)^[n] (roadmapSolvedInd P rConn) (initState P))
      atTop (nhds 1) := by
  let r : ℝ := min (plan.δ / 3) (rConn / 3)
  have hr : 0 < r := lt_min (by linarith [plan.hδ]) (by linarith)
  have h3r_conn : 3 * r ≤ rConn := by have : r ≤ rConn / 3 := min_le_right _ _; linarith
  have h3r_δ : 3 * r ≤ plan.δ := by have : r ≤ plan.δ / 3 := min_le_left _ _; linarith
  have hchains : ∀ k : Fin plan.K,
      ∃ (L : ℕ) (x : Fin (L + 1) → Q),
        0 < L ∧ x 0 = plan.σ k 0 ∧ x (Fin.last L) = plan.σ k 1 ∧
        (∀ j : Fin (L + 1), ∃ t ∈ Set.Icc (0 : ℝ) 1, x j = plan.σ k t) ∧
        (∀ j : Fin L, ‖x j.succ - x j.castSucc‖ ≤ r) :=
    fun k => ball_chain_exists (plan.hCont k) hr
  let Lk : Fin plan.K → ℕ := fun k => (hchains k).choose
  let xk : ∀ k : Fin plan.K, Fin (Lk k + 1) → Q := fun k => (hchains k).choose_spec.choose
  have hxk_spec : ∀ k : Fin plan.K,
      0 < Lk k ∧ xk k 0 = plan.σ k 0 ∧ xk k (Fin.last (Lk k)) = plan.σ k 1 ∧
      (∀ j : Fin (Lk k + 1), ∃ t ∈ Set.Icc (0 : ℝ) 1, xk k j = plan.σ k t) ∧
      (∀ j : Fin (Lk k), ‖xk k j.succ - xk k j.castSucc‖ ≤ r) :=
    fun k => (hchains k).choose_spec.choose_spec
  let Lmax : ℕ := max 1 (Finset.univ.sup Lk)
  have hLmax_ge : ∀ k : Fin plan.K, Lk k ≤ Lmax := fun k =>
    le_trans (Finset.le_sup (f := Lk) (Finset.mem_univ k)) (le_max_right _ _)
  let x : Fin plan.K → Fin (Lmax + 1) → Q := fun k j =>
    xk k ⟨min j.val (Lk k), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  have hx0 : ∀ k : Fin plan.K, x k 0 = plan.σ k 0 := by
    intro k
    have hidx : (⟨min (0 : ℕ) (Lk k), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ :
        Fin (Lk k + 1)) = 0 := by ext; simp
    simpa [x, hidx] using (hxk_spec k).2.1
  have hxLast : ∀ k : Fin plan.K, x k (Fin.last Lmax) = plan.σ k 1 := by
    intro k
    have hidx : (⟨min Lmax (Lk k), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ :
        Fin (Lk k + 1)) = Fin.last (Lk k) := by
      ext; simp [Fin.last, Nat.min_eq_right (hLmax_ge k)]
    simpa [x, Fin.last, hidx] using (hxk_spec k).2.2.1
  have hxOnPath : ∀ (k : Fin plan.K) (j : Fin (Lmax + 1)),
      ∃ t ∈ Set.Icc (0 : ℝ) 1, x k j = plan.σ k t := fun k j => (hxk_spec k).2.2.2.1 _
  have hxStep : ∀ (k : Fin plan.K) (j : Fin Lmax), ‖x k j.succ - x k j.castSucc‖ ≤ r := by
    intro k j
    by_cases hj : j.val < Lk k
    · let j' : Fin (Lk k) := ⟨j.val, hj⟩
      have h1 : (⟨min j.succ.val (Lk k), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ :
          Fin (Lk k + 1)) = j'.succ := by
        apply Fin.ext; simpa [j'] using Nat.min_eq_left (Nat.succ_le_of_lt hj)
      have h2 : (⟨min j.castSucc.val (Lk k), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ :
          Fin (Lk k + 1)) = j'.castSucc := by
        apply Fin.ext; simpa [j'] using Nat.min_eq_left hj.le
      dsimp only [x]; rw [h1, h2]; exact (hxk_spec k).2.2.2.2 j'
    · have hge : Lk k ≤ j.val := Nat.le_of_not_lt hj
      have h1 : min j.succ.val (Lk k) = Lk k := Nat.min_eq_right (le_trans hge (Nat.le_succ _))
      have h2 : min j.castSucc.val (Lk k) = Lk k := Nat.min_eq_right hge
      have heq : x k j.succ = x k j.castSucc := by
        dsimp only [x]; congr 1; apply Fin.ext; dsimp only; rw [h1, h2]
      rw [heq, sub_self, norm_zero]; exact hr.le
  have hBallPos : ∀ p ∈ (Finset.univ : Finset (Fin plan.K × Fin (Lmax + 1))),
      0 < μQ (Metric.ball (x p.1 p.2) r) := by
    intro p _; rcases hxOnPath p.1 p.2 with ⟨t, ht, hxt⟩
    rw [hxt]; exact hsamp.hFreeBallPos p.1 t ht r hr
  have hμMinEx := exists_pos_real_le_finset_prm Finset.univ
    (fun p : Fin plan.K × Fin (Lmax + 1) => μQ (Metric.ball (x p.1 p.2) r)) hBallPos
  let μMin : ℝ := hμMinEx.choose
  have hμMin_pos : 0 < μMin := hμMinEx.choose_spec.1
  have hμMin_le : ∀ (k : Fin plan.K) (j : Fin (Lmax + 1)),
      ENNReal.ofReal μMin ≤ μQ (Metric.ball (x k j) r) :=
    fun k j => hμMinEx.choose_spec.2 (k, j) (Finset.mem_univ _)
  have hτEx := hsamp.hTransPos r hr
  let τ : ℝ := hτEx.choose
  have hτ_pos : 0 < τ := hτEx.choose_spec.1
  have hτ_spec := hτEx.choose_spec.2
  let pGood : ℝ := min ((1 - params.pTrans) * μMin) (params.pTrans * τ)
  have hpGood_pos : 0 < pGood :=
    lt_min (mul_pos (sub_pos.mpr params.hpTrans_lt_one) hμMin_pos)
           (mul_pos params.hpTrans_pos hτ_pos)
  let S : ℕ := Lmax + 1
  have hS_pos : 0 < S := Nat.succ_pos Lmax
  have hdiv_lt : ∀ {n : ℕ}, n < plan.K * S → n / S < plan.K := fun h =>
    Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  let targetSet : Set (RRTState Q M) := { s | roadmapSolved P rConn s }
  let reach : Fin (plan.K * S + 1) → Set (RRTState Q M) := fun idx =>
    { s | if h : idx.val < plan.K * S then
            let k : Fin plan.K := ⟨idx.val / S, hdiv_lt h⟩
            let j : Fin (Lmax + 1) := ⟨idx.val % S, Nat.mod_lt _ hS_pos⟩
            ∃ m ∈ plan.U k.castSucc, m ∈ s.reached ∧
              ∃ v : Q, RoadmapPath P rConn s.nodes v m ∧ v ∈ Metric.ball (x k j) r
          else
            roadmapSolved P rConn s }
  let mc : PRMMilestoneChain P params μQ ν targetSet :=
    { L := plan.K * S
      reach := reach
      pGood := pGood
      hpGood := hpGood_pos
      hInit := by
        dsimp only [reach, Set.mem_ofPred_eq]
        by_cases h0 : (0 : ℕ) < plan.K * S
        · simp only [Fin.val_zero, h0, ↓reduceDIte]
          have hKpos : 0 < plan.K := by
            by_contra hK0; have : plan.K = 0 := Nat.eq_zero_of_not_pos hK0; simp [this] at h0
          let k0 : Fin plan.K := ⟨0, hKpos⟩
          have hk0_div : (⟨0 / S, hdiv_lt h0⟩ : Fin plan.K) = k0 := by ext; simp [k0]
          have hj0_mod : (⟨0 % S, Nat.mod_lt _ hS_pos⟩ : Fin (Lmax + 1)) = 0 := by ext; simp
          rw [hk0_div, hj0_mod, hx0 k0, plan.hStartPos hKpos]
          exact ⟨P.mStart, plan.hStartMode, Finset.mem_singleton_self _, P.qStart,
            RoadmapPath.start (Finset.mem_singleton_self _), Metric.mem_ball_self hr⟩
        · simp only [Fin.val_zero, h0, ↓reduceDIte]
          have hK0 : plan.K = 0 := by
            by_contra hne; exact h0 (Nat.mul_pos (Nat.pos_of_ne_zero hne) hS_pos)
          refine ⟨P.qStart, P.mStart, ?_, RoadmapPath.start (Finset.mem_singleton_self _)⟩
          apply plan.hTerminal P.mStart
          have h0last : (0 : Fin (plan.K + 1)) = Fin.last plan.K := by ext; simp [Fin.last, hK0]
          rw [← h0last]; exact plan.hStartMode
      hMono := by
        intro idx s m q _ hreach
        dsimp only [reach, Set.mem_ofPred_eq] at hreach ⊢
        by_cases hlt : idx.val < plan.K * S
        · simp only [hlt, ↓reduceDIte] at hreach ⊢
          rcases hreach with ⟨m', hmU, hmR, v, hvP, hvB⟩
          exact ⟨m', hmU, reached_subset_prmStep P s m q hmR,
            v, hvP.mono (nodes_subset_prmStep P s m q), hvB⟩
        · simp only [hlt, ↓reduceDIte] at hreach ⊢
          rcases hreach with ⟨q', m', hT, hP⟩
          exact ⟨q', m', hT, hP.mono (nodes_subset_prmStep P s m q)⟩
      hTargetMono := by
        intro s m q hsol
        rcases hsol with ⟨q', m', hT, hP⟩
        exact ⟨q', m', hT, hP.mono (nodes_subset_prmStep P s m q)⟩
      hEnd := by
        intro s _ hreach
        dsimp only [reach, Set.mem_ofPred_eq] at hreach
        simp only [Fin.val_last, lt_irrefl, ↓reduceDIte] at hreach
        exact hreach
      hStep := by
        intro idx s _ hreach
        have hlt : idx.val < plan.K * S := idx.isLt
        dsimp only [reach, Set.mem_ofPred_eq] at hreach
        simp only [Fin.val_castSucc, hlt, ↓reduceDIte] at hreach
        let k : Fin plan.K := ⟨idx.val / S, hdiv_lt hlt⟩
        let j : Fin (Lmax + 1) := ⟨idx.val % S, Nat.mod_lt _ hS_pos⟩
        rcases hreach with ⟨m, hmU, hmR, v, hvP, hvB⟩
        by_cases hrem : idx.val % S < Lmax
        · let jFin : Fin Lmax := ⟨idx.val % S, hrem⟩
          have hj_cast : j = jFin.castSucc := rfl
          have hrem_lt_S : idx.val % S + 1 < S := Nat.succ_lt_succ hrem
          have hlt_succ : idx.val + 1 < plan.K * S := by
            have hdiv : idx.val / S + 1 ≤ plan.K := k.isLt
            have hmod := Nat.div_add_mod idx.val S
            have hmul_le : S * (idx.val / S + 1) ≤ S * plan.K := Nat.mul_le_mul_left S hdiv
            have hexp : S * (idx.val / S + 1) = S * (idx.val / S) + S := by ring
            have hcomm : S * plan.K = plan.K * S := mul_comm S plan.K
            omega
          have hdiv_succ : (idx.val + 1) / S = idx.val / S := by
            have h1 : idx.val + 1 = S * (idx.val / S) + (idx.val % S + 1) := by
              have := Nat.div_add_mod idx.val S; omega
            rw [h1, Nat.mul_add_div hS_pos, Nat.div_eq_of_lt hrem_lt_S, add_zero]
          have hmod_succ : (idx.val + 1) % S = idx.val % S + 1 := by
            have h1 : idx.val + 1 = S * (idx.val / S) + (idx.val % S + 1) := by
              have := Nat.div_add_mod idx.val S; omega
            rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt_S]
          refine ⟨m, hmR, Metric.ball (x k jFin.succ) r, Metric.isOpen_ball.measurableSet, ?_, ?_⟩
          · intro qRand hqRand
            dsimp only [reach, Set.mem_ofPred_eq]
            simp only [Fin.val_succ, hlt_succ, ↓reduceDIte]
            have hk_eq : (⟨(idx.val + 1) / S, hdiv_lt hlt_succ⟩ : Fin plan.K) = k := by
              ext; exact hdiv_succ
            have hj_eq : (⟨(idx.val + 1) % S, Nat.mod_lt _ hS_pos⟩ : Fin (Lmax + 1)) =
                jFin.succ := by ext; exact hmod_succ
            rw [hk_eq, hj_eq]
            rcases hxOnPath k jFin.succ with ⟨t, ht, hxt⟩
            have hfree : Metric.ball (x k jFin.succ) plan.δ ⊆ P.free m := by
              rw [hxt]; exact plan.hClear k m hmU t ht
            have hvB' : ‖v - x k jFin.castSucc‖ < r := by
              rw [← hj_cast]; simpa [Metric.mem_ball, dist_eq_norm] using hvB
            have hqR' : ‖qRand - x k jFin.succ‖ < r := by
              simpa [Metric.mem_ball, dist_eq_norm] using hqRand
            have hstep := hxStep k jFin
            have hv_ballδ : v ∈ Metric.ball (x k jFin.succ) plan.δ := by
              rw [Metric.mem_ball, dist_eq_norm]
              have hEq : v - x k jFin.succ =
                  (v - x k jFin.castSucc) + (x k jFin.castSucc - x k jFin.succ) := by abel
              rw [hEq]
              calc
                ‖(v - x k jFin.castSucc) + (x k jFin.castSucc - x k jFin.succ)‖
                    ≤ ‖v - x k jFin.castSucc‖ + ‖x k jFin.castSucc - x k jFin.succ‖ :=
                  norm_add_le _ _
                _ = ‖v - x k jFin.castSucc‖ + ‖x k jFin.succ - x k jFin.castSucc‖ := by
                  rw [norm_sub_rev (x k jFin.castSucc) (x k jFin.succ)]
                _ < r + r := by linarith
                _ ≤ plan.δ := by linarith
            have hq_ballδ : qRand ∈ Metric.ball (x k jFin.succ) plan.δ := by
              rw [Metric.mem_ball, dist_eq_norm]; linarith
            have hq_free : qRand ∈ P.free m := hfree hq_ballδ
            have hlen : ‖qRand - v‖ ≤ rConn := by
              have hEq : qRand - v =
                  (qRand - x k jFin.succ) + (x k jFin.succ - x k jFin.castSucc) +
                  (x k jFin.castSucc - v) := by abel
              rw [hEq]
              calc
                ‖(qRand - x k jFin.succ) + (x k jFin.succ - x k jFin.castSucc) +
                    (x k jFin.castSucc - v)‖
                    ≤ ‖(qRand - x k jFin.succ) + (x k jFin.succ - x k jFin.castSucc)‖ +
                      ‖x k jFin.castSucc - v‖ := norm_add_le _ _
                _ ≤ ‖qRand - x k jFin.succ‖ + ‖x k jFin.succ - x k jFin.castSucc‖ +
                      ‖x k jFin.castSucc - v‖ := by gcongr; exact norm_add_le _ _
                _ = ‖qRand - x k jFin.succ‖ + ‖x k jFin.succ - x k jFin.castSucc‖ +
                      ‖v - x k jFin.castSucc‖ := by rw [norm_sub_rev (x k jFin.castSucc) v]
                _ ≤ 3 * r := by linarith
                _ ≤ rConn := h3r_conn
            have hseg : SegmentFree (P.free m) v qRand :=
              segmentFree_of_ball hv_ballδ hq_ballδ hfree
            have hPath' : RoadmapPath P rConn (prmStep P s m qRand).nodes qRand m :=
              RoadmapPath.move (hvP.mono (nodes_subset_prmStep P s m qRand))
                (prmStep_mem_nodes_of_free hq_free) hlen hseg
            exact ⟨m, hmU, reached_subset_prmStep P s m qRand hmR, qRand, hPath', hqRand⟩
          · left
            calc
              ENNReal.ofReal pGood ≤ ENNReal.ofReal ((1 - params.pTrans) * μMin) :=
                ENNReal.ofReal_le_ofReal (min_le_left _ _)
              _ = ENNReal.ofReal (1 - params.pTrans) * ENNReal.ofReal μMin :=
                ENNReal.ofReal_mul (sub_nonneg.mpr params.hpTrans_lt_one.le)
              _ ≤ ENNReal.ofReal (1 - params.pTrans) * μQ (Metric.ball (x k jFin.succ) r) := by
                gcongr; exact hμMin_le k jFin.succ
        · have hrem_eq : idx.val % S = Lmax := by have := Nat.mod_lt idx.val hS_pos; omega
          have hj_last : j = Fin.last Lmax := by ext; exact hrem_eq
          have hvBallEnd : v ∈ Metric.ball (plan.σ k 1) r := by
            rw [← hxLast k, ← hj_last]; exact hvB
          have hfreeEnd : Metric.ball (plan.σ k 1) plan.δ ⊆ P.free m :=
            plan.hClear k m hmU 1 (Set.right_mem_Icc.mpr zero_le_one)
          rcases hτ_spec k m hmU with ⟨E, hEmeas, hEball, hEnext, hEprob⟩
          refine ⟨m, hmR, E, hEmeas, ?_, ?_⟩
          · intro qTrans hqE
            rcases hEnext qTrans hqE with ⟨m', hm'Next, hm'U⟩
            have hqBall : qTrans ∈ Metric.ball (plan.σ k 1) r := hEball hqE
            have hvB' : ‖v - plan.σ k 1‖ < r := by
              simpa [Metric.mem_ball, dist_eq_norm] using hvBallEnd
            have hqB' : ‖qTrans - plan.σ k 1‖ < r := by
              simpa [Metric.mem_ball, dist_eq_norm] using hqBall
            have hv_ballδ : v ∈ Metric.ball (plan.σ k 1) plan.δ := by
              rw [Metric.mem_ball, dist_eq_norm]; linarith
            have hq_ballδ : qTrans ∈ Metric.ball (plan.σ k 1) plan.δ := by
              rw [Metric.mem_ball, dist_eq_norm]; linarith
            have hq_free : qTrans ∈ P.free m := hfreeEnd hq_ballδ
            have hlen : ‖qTrans - v‖ ≤ rConn := by
              have hEq : qTrans - v = (qTrans - plan.σ k 1) + (plan.σ k 1 - v) := by abel
              rw [hEq]
              calc
                ‖(qTrans - plan.σ k 1) + (plan.σ k 1 - v)‖
                    ≤ ‖qTrans - plan.σ k 1‖ + ‖plan.σ k 1 - v‖ := norm_add_le _ _
                _ = ‖qTrans - plan.σ k 1‖ + ‖v - plan.σ k 1‖ := by
                  rw [norm_sub_rev (plan.σ k 1) v]
                _ ≤ 3 * r := by linarith
                _ ≤ rConn := h3r_conn
            have hseg : SegmentFree (P.free m) v qTrans :=
              segmentFree_of_ball hv_ballδ hq_ballδ hfreeEnd
            have htr := prmStep_mem_transition_of_free (s := s) hq_free hm'Next
            have hPath_m : RoadmapPath P rConn (prmStep P s m qTrans).nodes qTrans m :=
              RoadmapPath.move (hvP.mono (nodes_subset_prmStep P s m qTrans))
                (prmStep_mem_nodes_of_free hq_free) hlen hseg
            have hPath_m' : RoadmapPath P rConn (prmStep P s m qTrans).nodes qTrans m' :=
              RoadmapPath.transition hPath_m htr.1 hm'Next
            dsimp only [reach, Set.mem_ofPred_eq]
            simp only [Fin.val_succ]
            by_cases hlt_succ : idx.val + 1 < plan.K * S
            · simp only [hlt_succ, ↓reduceDIte]
              have h1 : idx.val + 1 = S * (idx.val / S + 1) := by
                have := Nat.div_add_mod idx.val S; have hS_def : S = Lmax + 1 := rfl; nlinarith
              have hdiv_succ : (idx.val + 1) / S = idx.val / S + 1 := by
                rw [h1, Nat.mul_div_cancel_left _ hS_pos]
              have hmod_succ : (idx.val + 1) % S = 0 := by rw [h1, Nat.mul_mod_right]
              have hk1_lt : k.val + 1 < plan.K := by
                have : (idx.val + 1) / S < plan.K := hdiv_lt hlt_succ; rwa [hdiv_succ] at this
              let kNext : Fin plan.K := ⟨k.val + 1, hk1_lt⟩
              have hk_eq : (⟨(idx.val + 1) / S, hdiv_lt hlt_succ⟩ : Fin plan.K) = kNext := by
                ext; exact hdiv_succ
              have hj_eq : (⟨(idx.val + 1) % S, Nat.mod_lt _ hS_pos⟩ : Fin (Lmax + 1)) = 0 := by
                ext; exact hmod_succ
              rw [hk_eq, hj_eq, hx0 kNext, plan.hChainPos k.val hk1_lt]
              have hkNext_cast : kNext.castSucc = k.succ := by ext; simp [kNext, k]
              rw [hkNext_cast]
              exact ⟨m', hm'U, htr.2, qTrans, hPath_m', hqBall⟩
            · simp only [hlt_succ, ↓reduceDIte]
              have h1 : idx.val + 1 = S * (idx.val / S + 1) := by
                have := Nat.div_add_mod idx.val S; have hS_def : S = Lmax + 1 := rfl; nlinarith
              have hk_last : k.val + 1 = plan.K := by
                have hle : idx.val / S + 1 ≤ plan.K := k.isLt
                have hge : plan.K * S ≤ S * (idx.val / S + 1) := by omega
                have hge' : plan.K ≤ idx.val / S + 1 := by nlinarith [mul_comm plan.K S]
                exact le_antisymm hle hge'
              have hk_succ_last : k.succ = Fin.last plan.K := by ext; simp [Fin.last, hk_last]
              rw [hk_succ_last] at hm'U
              exact ⟨qTrans, m', plan.hTerminal m' hm'U, hPath_m'⟩
          · right
            calc
              ENNReal.ofReal pGood ≤ ENNReal.ofReal (params.pTrans * τ) :=
                ENNReal.ofReal_le_ofReal (min_le_right _ _)
              _ = ENNReal.ofReal params.pTrans * ENNReal.ofReal τ :=
                ENNReal.ofReal_mul params.hpTrans_pos.le
              _ ≤ ENNReal.ofReal params.pTrans * ν m E := by gcongr }
  exact tendsto_one_of_prmMilestoneChain P params μQ ν mc

private noncomputable def prmOptMilestoneChainOfSubdiv
    (P : MRMGProblem Q M) (cost : CostSeminorm Q)
    (params : RRTParams) (rConn : ℝ)
    (μQ : Measure Q) (ν : M → Measure Q)
    (plan : RobustPolygonalPlan P) (hsamp : PolygonalSamplingAssumptions P plan μQ ν)
    {ε ℓ ρ : ℝ} (hε : 0 < ε) (hℓ : 0 < ℓ) (hρ : 0 < ρ)
    (hconn_ρ : ℓ + 2 * ρ ≤ rConn) (hδ_ρ : ℓ + 2 * ρ ≤ plan.δ)
    (Lmax : ℕ) (x : Fin plan.K → Fin (Lmax + 1) → Q)
    (hx0 : ∀ k, x k 0 = plan.wp k 0)
    (hxLast : ∀ k, x k (Fin.last Lmax) = plan.wp k (Fin.last (plan.nSeg k)))
    (hxOnPath : ∀ k j, ∃ (i : Fin (plan.nSeg k)) (t : ℝ),
      t ∈ Set.Icc (0 : ℝ) 1 ∧ x k j = (1 - t) • plan.wp k i.castSucc + t • plan.wp k i.succ)
    (hxStep : ∀ k (j : Fin Lmax), ‖x k j.succ - x k j.castSucc‖ ≤ ℓ)
    (hxStageCost : ∀ k, ∑ j : Fin Lmax, cost.dist (x k j.castSucc) (x k j.succ) =
      ∑ i : Fin (plan.nSeg k), cost.dist (plan.wp k i.castSucc) (plan.wp k i.succ))
    (herr_total : 2 * cost.lip * ρ * ((plan.K * (Lmax + 1) : ℕ) : ℝ) ≤ ε) :
    PRMMilestoneChain P params μQ ν
      { s | roadmapSolvedWithin P cost rConn (plan.totalCost cost + ε) s } := by
  let S : ℕ := Lmax + 1
  have hS_pos : 0 < S := Nat.succ_pos Lmax
  let totalSteps : ℕ := plan.K * S
  let stageCost : Fin plan.K → ℝ := fun k =>
    ∑ j : Fin Lmax, cost.dist (x k j.castSucc) (x k j.succ)
  let inStageCost : Fin plan.K → Fin (Lmax + 1) → ℝ := fun k j =>
    ∑ r ∈ Finset.range j.val,
      if _hr : r < Lmax then cost.dist (x k ⟨r, by omega⟩) (x k ⟨r + 1, by omega⟩) else 0
  have hinStage_zero : ∀ k : Fin plan.K, inStageCost k 0 = 0 := by intro k; simp [inStageCost]
  have hinStage_succ : ∀ (k : Fin plan.K) (j : Fin Lmax),
      inStageCost k j.succ = inStageCost k j.castSucc + cost.dist (x k j.castSucc) (x k j.succ) :=
    by
    intro k j; dsimp only [inStageCost]
    simp only [Fin.val_succ, Fin.val_castSucc, Finset.sum_range_succ, j.isLt, ↓reduceDIte]; rfl
  have hinStage_last : ∀ k : Fin plan.K, inStageCost k (Fin.last Lmax) = stageCost k := by
    intro k; dsimp only [inStageCost, stageCost, Fin.last]
    rw [← Fin.sum_univ_eq_sum_range]; apply Finset.sum_congr rfl
    intro j _; simp only [j.isLt, ↓reduceDIte]; rfl
  let prevStagesCost : ℕ → ℝ := fun kVal =>
    ∑ k ∈ Finset.range kVal, if hk : k < plan.K then stageCost ⟨k, hk⟩ else 0
  have hprev_zero : prevStagesCost 0 = 0 := by simp [prevStagesCost]
  have hprev_succ : ∀ (k : Fin plan.K),
      prevStagesCost (k.val + 1) = prevStagesCost k.val + stageCost k := by
    intro k
    dsimp only [prevStagesCost]
    rw [Finset.sum_range_succ]
    simp only [k.isLt, ↓reduceDIte]
  have hprev_K : prevStagesCost plan.K = plan.totalCost cost := by
    dsimp only [prevStagesCost, RobustPolygonalPlan.totalCost]
    rw [← Fin.sum_univ_eq_sum_range]; apply Finset.sum_congr rfl
    intro k _; simp only [k.isLt, ↓reduceDIte]; exact hxStageCost k
  have hBallPos : ∀ p ∈ (Finset.univ : Finset (Fin plan.K × Fin (Lmax + 1))),
      0 < μQ (Metric.ball (x p.1 p.2) ρ) := by
    intro p _; rcases hxOnPath p.1 p.2 with ⟨i, t, ht, hxt⟩
    rw [hxt]; exact hsamp.hFreeBallPos p.1 i t ht ρ hρ
  have hμMinEx := exists_pos_real_le_finset_prm Finset.univ
    (fun p : Fin plan.K × Fin (Lmax + 1) => μQ (Metric.ball (x p.1 p.2) ρ)) hBallPos
  let μMin : ℝ := hμMinEx.choose
  have hμMin_pos : 0 < μMin := hμMinEx.choose_spec.1
  have hμMin_le : ∀ (k : Fin plan.K) (j : Fin (Lmax + 1)),
      ENNReal.ofReal μMin ≤ μQ (Metric.ball (x k j) ρ) :=
    fun k j => hμMinEx.choose_spec.2 (k, j) (Finset.mem_univ _)
  have hτEx := hsamp.hTransPos ρ hρ
  let τ : ℝ := hτEx.choose
  have hτ_pos : 0 < τ := hτEx.choose_spec.1
  have hτ_spec := hτEx.choose_spec.2
  let pGood : ℝ := min ((1 - params.pTrans) * μMin) (params.pTrans * τ)
  have hpGood_pos : 0 < pGood :=
    lt_min (mul_pos (sub_pos.mpr params.hpTrans_lt_one) hμMin_pos)
           (mul_pos params.hpTrans_pos hτ_pos)
  have hdiv_lt : ∀ {n : ℕ}, n < totalSteps → n / S < plan.K := fun h =>
    Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  let reach : Fin (totalSteps + 1) → Set (RRTState Q M) := fun idx =>
    { s | if h : idx.val < totalSteps then
            let k : Fin plan.K := ⟨idx.val / S, hdiv_lt h⟩
            let j : Fin (Lmax + 1) := ⟨idx.val % S, Nat.mod_lt _ hS_pos⟩
            let budget_idx : ℝ :=
              prevStagesCost k.val + inStageCost k j + (idx.val : ℝ) * (2 * cost.lip * ρ)
            ∃ m ∈ plan.U k.castSucc, m ∈ s.reached ∧
              ∃ v : Q, ∃ C : ℝ,
                RoadmapPathCost P cost rConn s.nodes P.qStart P.mStart v m C ∧
                v ∈ Metric.ball (x k j) ρ ∧ C ≤ budget_idx
          else
            roadmapSolvedWithin P cost rConn (plan.totalCost cost + ε) s }
  refine
    { L := totalSteps
      reach := reach
      pGood := pGood
      hpGood := hpGood_pos
      hInit := ?_
      hMono := ?_
      hTargetMono := ?_
      hEnd := ?_
      hStep := ?_ }
  · dsimp only [reach, Set.mem_ofPred_eq]
    by_cases h0 : (0 : ℕ) < totalSteps
    · simp only [Fin.val_zero, h0, ↓reduceDIte]
      have hKpos : 0 < plan.K := by
        by_contra hK0
        have : plan.K = 0 := Nat.eq_zero_of_not_pos hK0
        simp [totalSteps, this] at h0
      let k0 : Fin plan.K := ⟨0, hKpos⟩
      have hk0_div : (⟨0 / S, hdiv_lt h0⟩ : Fin plan.K) = k0 := by ext; simp [k0]
      have hj0_mod : (⟨0 % S, Nat.mod_lt _ hS_pos⟩ : Fin (Lmax + 1)) = 0 := by ext; simp
      rw [hk0_div, hj0_mod, hx0 k0, plan.hStartPos hKpos, hinStage_zero]
      refine ⟨P.mStart, plan.hStartMode, Finset.mem_singleton_self _, P.qStart, 0,
        RoadmapPathCost.refl (Finset.mem_singleton_self _), Metric.mem_ball_self hρ, ?_⟩
      simp [hprev_zero]
    · simp only [Fin.val_zero, h0, ↓reduceDIte]
      have hK0 : plan.K = 0 := by
        by_contra hne; exact h0 (Nat.mul_pos (Nat.pos_of_ne_zero hne) hS_pos)
      refine ⟨P.qStart, P.mStart, 0, ?_, ?_, RoadmapPathCost.refl (Finset.mem_singleton_self _)⟩
      · apply plan.hTerminal P.mStart
        have h0last : (0 : Fin (plan.K + 1)) = Fin.last plan.K := by ext; simp [Fin.last, hK0]
        rw [← h0last]; exact plan.hStartMode
      · have htc : plan.totalCost cost = 0 := by
          unfold RobustPolygonalPlan.totalCost
          have : IsEmpty (Fin plan.K) := by rw [hK0]; exact Fin.isEmpty
          simp
        linarith
  · intro idx s m q _ hreach
    dsimp only [reach, Set.mem_ofPred_eq] at hreach ⊢
    by_cases hlt : idx.val < totalSteps
    · simp only [hlt, ↓reduceDIte] at hreach ⊢
      rcases hreach with ⟨m', hmU, hmR, v, C, hP, hvB, hC⟩
      exact ⟨m', hmU, reached_subset_prmStep P s m q hmR,
        v, C, hP.mono (nodes_subset_prmStep P s m q), hvB, hC⟩
    · simp only [hlt, ↓reduceDIte] at hreach ⊢
      rcases hreach with ⟨q', m', C, hT, hC, hP⟩
      exact ⟨q', m', C, hT, hC, hP.mono (nodes_subset_prmStep P s m q)⟩
  · intro s m q hsol
    rcases hsol with ⟨q', m', C, hT, hC, hP⟩
    exact ⟨q', m', C, hT, hC, hP.mono (nodes_subset_prmStep P s m q)⟩
  · intro s _ hreach
    dsimp only [reach, Set.mem_ofPred_eq] at hreach
    simp only [Fin.val_last, lt_irrefl, ↓reduceDIte] at hreach
    exact hreach
  · intro idx s _ hreach
    have hlt : idx.val < totalSteps := idx.isLt
    dsimp only [reach, Set.mem_ofPred_eq] at hreach
    simp only [Fin.val_castSucc, hlt, ↓reduceDIte] at hreach
    let k : Fin plan.K := ⟨idx.val / S, hdiv_lt hlt⟩
    let j : Fin (Lmax + 1) := ⟨idx.val % S, Nat.mod_lt _ hS_pos⟩
    rcases hreach with ⟨m, hmU, hmR, v, C, hvP, hvB, hvC⟩
    by_cases hrem : idx.val % S < Lmax
    · let jFin : Fin Lmax := ⟨idx.val % S, hrem⟩
      have hj_cast : j = jFin.castSucc := rfl
      have hrem_lt_S : idx.val % S + 1 < S := Nat.succ_lt_succ hrem
      have hlt_succ : idx.val + 1 < totalSteps := by
        have hdiv : idx.val / S + 1 ≤ plan.K := k.isLt
        have hmod := Nat.div_add_mod idx.val S
        have hmul_le : S * (idx.val / S + 1) ≤ S * plan.K := Nat.mul_le_mul_left S hdiv
        have hexp : S * (idx.val / S + 1) = S * (idx.val / S) + S := by ring
        have hcomm : S * plan.K = totalSteps := mul_comm S plan.K
        omega
      have hdiv_succ : (idx.val + 1) / S = idx.val / S := by
        have h1 : idx.val + 1 = S * (idx.val / S) + (idx.val % S + 1) := by
          have := Nat.div_add_mod idx.val S; omega
        rw [h1, Nat.mul_add_div hS_pos, Nat.div_eq_of_lt hrem_lt_S, add_zero]
      have hmod_succ : (idx.val + 1) % S = idx.val % S + 1 := by
        have h1 : idx.val + 1 = S * (idx.val / S) + (idx.val % S + 1) := by
          have := Nat.div_add_mod idx.val S; omega
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt_S]
      refine ⟨m, hmR, Metric.ball (x k jFin.succ) ρ, Metric.isOpen_ball.measurableSet, ?_, ?_⟩
      · intro qRand hqRand
        dsimp only [reach, Set.mem_ofPred_eq]
        simp only [Fin.val_succ, hlt_succ, ↓reduceDIte]
        have hk_eq : (⟨(idx.val + 1) / S, hdiv_lt hlt_succ⟩ : Fin plan.K) = k := by
          ext; exact hdiv_succ
        have hj_eq : (⟨(idx.val + 1) % S, Nat.mod_lt _ hS_pos⟩ : Fin (Lmax + 1)) =
            jFin.succ := by ext; exact hmod_succ
        rw [hk_eq, hj_eq]
        rcases hxOnPath k jFin.succ with ⟨iSeg, t, ht, hxt⟩
        have hfree : Metric.ball (x k jFin.succ) plan.δ ⊆ P.free m := by
          rw [hxt]; exact plan.hClear k m hmU iSeg t ht
        have hvB' : ‖v - x k jFin.castSucc‖ < ρ := by
          rw [← hj_cast]; simpa [Metric.mem_ball, dist_eq_norm] using hvB
        have hqR' : ‖qRand - x k jFin.succ‖ < ρ := by
          simpa [Metric.mem_ball, dist_eq_norm] using hqRand
        have hstep := hxStep k jFin
        have hv_ballδ : v ∈ Metric.ball (x k jFin.succ) plan.δ := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hEq : v - x k jFin.succ =
              (v - x k jFin.castSucc) + (x k jFin.castSucc - x k jFin.succ) := by abel
          rw [hEq]
          calc
            ‖(v - x k jFin.castSucc) + (x k jFin.castSucc - x k jFin.succ)‖
                ≤ ‖v - x k jFin.castSucc‖ + ‖x k jFin.castSucc - x k jFin.succ‖ := norm_add_le _ _
            _ = ‖v - x k jFin.castSucc‖ + ‖x k jFin.succ - x k jFin.castSucc‖ := by
              rw [norm_sub_rev (x k jFin.castSucc) (x k jFin.succ)]
            _ < ρ + ℓ := by linarith
            _ ≤ plan.δ := by linarith
        have hq_ballδ : qRand ∈ Metric.ball (x k jFin.succ) plan.δ := by
          rw [Metric.mem_ball, dist_eq_norm]; linarith
        have hq_free : qRand ∈ P.free m := hfree hq_ballδ
        have hlen : ‖qRand - v‖ ≤ rConn := by
          have hEq : qRand - v =
              (qRand - x k jFin.succ) + (x k jFin.succ - x k jFin.castSucc) +
              (x k jFin.castSucc - v) := by abel
          rw [hEq]
          calc
            ‖(qRand - x k jFin.succ) + (x k jFin.succ - x k jFin.castSucc) +
                (x k jFin.castSucc - v)‖
                ≤ ‖(qRand - x k jFin.succ) + (x k jFin.succ - x k jFin.castSucc)‖ +
                  ‖x k jFin.castSucc - v‖ := norm_add_le _ _
            _ ≤ ‖qRand - x k jFin.succ‖ + ‖x k jFin.succ - x k jFin.castSucc‖ +
                  ‖x k jFin.castSucc - v‖ := by gcongr; exact norm_add_le _ _
            _ = ‖qRand - x k jFin.succ‖ + ‖x k jFin.succ - x k jFin.castSucc‖ +
                  ‖v - x k jFin.castSucc‖ := by rw [norm_sub_rev (x k jFin.castSucc) v]
            _ ≤ ℓ + 2 * ρ := by linarith
            _ ≤ rConn := hconn_ρ
        have hseg : SegmentFree (P.free m) v qRand := segmentFree_of_ball hv_ballδ hq_ballδ hfree
        have hcost_vq : cost.dist v qRand ≤
            cost.dist (x k jFin.castSucc) (x k jFin.succ) + 2 * cost.lip * ρ := by
          have h1 : cost.dist v (x k jFin.castSucc) ≤ cost.lip * ρ := by
            have := cost.dist_le_lip v (x k jFin.castSucc); rw [norm_sub_rev] at this
            have hmul := mul_le_mul_of_nonneg_left hvB'.le cost.hlip_pos.le; linarith
          have h2 : cost.dist (x k jFin.succ) qRand ≤ cost.lip * ρ := by
            have := cost.dist_le_lip (x k jFin.succ) qRand
            have hmul := mul_le_mul_of_nonneg_left hqR'.le cost.hlip_pos.le; linarith
          have htri1 := cost.dist_triangle v (x k jFin.succ) qRand
          have htri2 := cost.dist_triangle v (x k jFin.castSucc) (x k jFin.succ)
          linarith
        refine ⟨m, hmU, reached_subset_prmStep P s m qRand hmR, qRand, C + cost.dist v qRand,
          RoadmapPathCost.move (hvP.mono (nodes_subset_prmStep P s m qRand))
            (prmStep_mem_nodes_of_free hq_free) hlen hseg, hqRand, ?_⟩
        rw [hdiv_succ]
        have hbud :
            prevStagesCost (idx.val / S) + inStageCost k j + (idx.val : ℝ) * (2 * cost.lip * ρ) +
              cost.dist (x k jFin.castSucc) (x k jFin.succ) + 2 * cost.lip * ρ =
            prevStagesCost (idx.val / S) + inStageCost k jFin.succ +
              ((idx.val + 1 : ℕ) : ℝ) * (2 * cost.lip * ρ) := by
          rw [hinStage_succ k jFin, ← hj_cast]; push_cast; ring
        linarith
      · left
        calc
          ENNReal.ofReal pGood ≤ ENNReal.ofReal ((1 - params.pTrans) * μMin) :=
            ENNReal.ofReal_le_ofReal (min_le_left _ _)
          _ = ENNReal.ofReal (1 - params.pTrans) * ENNReal.ofReal μMin :=
            ENNReal.ofReal_mul (sub_nonneg.mpr params.hpTrans_lt_one.le)
          _ ≤ ENNReal.ofReal (1 - params.pTrans) * μQ (Metric.ball (x k jFin.succ) ρ) := by
            gcongr; exact hμMin_le k jFin.succ
    · have hrem_eq : idx.val % S = Lmax := by have := Nat.mod_lt idx.val hS_pos; omega
      have hj_last : j = Fin.last Lmax := by ext; exact hrem_eq
      have hvBallEnd : v ∈ Metric.ball (plan.wp k (Fin.last (plan.nSeg k))) ρ := by
        rw [← hxLast k, ← hj_last]; exact hvB
      have hfreeEnd : Metric.ball (plan.wp k (Fin.last (plan.nSeg k))) plan.δ ⊆ P.free m := by
        let iLast : Fin (plan.nSeg k) := ⟨plan.nSeg k - 1, Nat.sub_lt (plan.hnSeg k) zero_lt_one⟩
        have h := plan.hClear k m hmU iLast 1 (Set.right_mem_Icc.mpr zero_le_one)
        have hpt : (1 - (1 : ℝ)) • plan.wp k iLast.castSucc + (1 : ℝ) • plan.wp k iLast.succ =
            plan.wp k (Fin.last (plan.nSeg k)) := by
          simp only [sub_self, zero_smul, one_smul, zero_add]
          congr 1; ext; simp only [Fin.val_succ, iLast, Fin.val_last]; have := plan.hnSeg k; omega
        rwa [hpt] at h
      rcases hτ_spec k m hmU with ⟨E, hEmeas, hEball, hEnext, hEprob⟩
      refine ⟨m, hmR, E, hEmeas, ?_, ?_⟩
      · intro qTrans hqE
        rcases hEnext qTrans hqE with ⟨m', hm'Next, hm'U⟩
        have hqBall : qTrans ∈ Metric.ball (plan.wp k (Fin.last (plan.nSeg k))) ρ := hEball hqE
        have hvB' : ‖v - plan.wp k (Fin.last (plan.nSeg k))‖ < ρ := by
          simpa [Metric.mem_ball, dist_eq_norm] using hvBallEnd
        have hqB' : ‖qTrans - plan.wp k (Fin.last (plan.nSeg k))‖ < ρ := by
          simpa [Metric.mem_ball, dist_eq_norm] using hqBall
        have hv_ballδ : v ∈ Metric.ball (plan.wp k (Fin.last (plan.nSeg k))) plan.δ := by
          rw [Metric.mem_ball, dist_eq_norm]; linarith
        have hq_ballδ : qTrans ∈ Metric.ball (plan.wp k (Fin.last (plan.nSeg k))) plan.δ := by
          rw [Metric.mem_ball, dist_eq_norm]; linarith
        have hq_free : qTrans ∈ P.free m := hfreeEnd hq_ballδ
        have hlen : ‖qTrans - v‖ ≤ rConn := by
          have hEq : qTrans - v =
              (qTrans - plan.wp k (Fin.last (plan.nSeg k))) +
              (plan.wp k (Fin.last (plan.nSeg k)) - v) := by abel
          rw [hEq]
          calc
            ‖(qTrans - plan.wp k (Fin.last (plan.nSeg k))) +
                (plan.wp k (Fin.last (plan.nSeg k)) - v)‖
                ≤ ‖qTrans - plan.wp k (Fin.last (plan.nSeg k))‖ +
                  ‖plan.wp k (Fin.last (plan.nSeg k)) - v‖ := norm_add_le _ _
            _ = ‖qTrans - plan.wp k (Fin.last (plan.nSeg k))‖ +
                  ‖v - plan.wp k (Fin.last (plan.nSeg k))‖ := by
              rw [norm_sub_rev (plan.wp k (Fin.last (plan.nSeg k))) v]
            _ ≤ ℓ + 2 * ρ := by linarith
            _ ≤ rConn := hconn_ρ
        have hseg : SegmentFree (P.free m) v qTrans :=
          segmentFree_of_ball hv_ballδ hq_ballδ hfreeEnd
        have hcost_vq : cost.dist v qTrans ≤ 2 * cost.lip * ρ := by
          have h1 : cost.dist v (plan.wp k (Fin.last (plan.nSeg k))) ≤ cost.lip * ρ := by
            have := cost.dist_le_lip v (plan.wp k (Fin.last (plan.nSeg k)))
            rw [norm_sub_rev] at this
            have hmul := mul_le_mul_of_nonneg_left hvB'.le cost.hlip_pos.le; linarith
          have h2 : cost.dist (plan.wp k (Fin.last (plan.nSeg k))) qTrans ≤ cost.lip * ρ := by
            have := cost.dist_le_lip (plan.wp k (Fin.last (plan.nSeg k))) qTrans
            have hmul := mul_le_mul_of_nonneg_left hqB'.le cost.hlip_pos.le; linarith
          have htri := cost.dist_triangle v (plan.wp k (Fin.last (plan.nSeg k))) qTrans
          linarith
        have htr := prmStep_mem_transition_of_free (s := s) hq_free hm'Next
        have hPath_m : RoadmapPathCost P cost rConn (prmStep P s m qTrans).nodes
            P.qStart P.mStart qTrans m (C + cost.dist v qTrans) :=
          RoadmapPathCost.move (hvP.mono (nodes_subset_prmStep P s m qTrans))
            (prmStep_mem_nodes_of_free hq_free) hlen hseg
        have hPath_m' : RoadmapPathCost P cost rConn (prmStep P s m qTrans).nodes
            P.qStart P.mStart qTrans m' (C + cost.dist v qTrans) :=
          RoadmapPathCost.transition hPath_m htr.1 hm'Next
        have hcost_end :
            prevStagesCost k.val + inStageCost k j + (idx.val : ℝ) * (2 * cost.lip * ρ) +
              2 * cost.lip * ρ =
            prevStagesCost (k.val + 1) + ((idx.val + 1 : ℕ) : ℝ) * (2 * cost.lip * ρ) := by
          rw [hj_last, hinStage_last k, hprev_succ k]; push_cast; ring
        dsimp only [reach, Set.mem_ofPred_eq]
        simp only [Fin.val_succ]
        by_cases hlt_succ : idx.val + 1 < totalSteps
        · simp only [hlt_succ, ↓reduceDIte]
          have h1 : idx.val + 1 = S * (idx.val / S + 1) := by
            have hdm := Nat.div_add_mod idx.val S; have hS_def : S = Lmax + 1 := rfl
            rw [Nat.mul_succ]; omega
          have hdiv_succ : (idx.val + 1) / S = idx.val / S + 1 := by
            rw [h1, Nat.mul_div_cancel_left _ hS_pos]
          have hmod_succ : (idx.val + 1) % S = 0 := by rw [h1, Nat.mul_mod_right]
          have hk1_lt : k.val + 1 < plan.K := by
            have : (idx.val + 1) / S < plan.K := hdiv_lt hlt_succ; rwa [hdiv_succ] at this
          let kNext : Fin plan.K := ⟨k.val + 1, hk1_lt⟩
          have hk_eq : (⟨(idx.val + 1) / S, hdiv_lt hlt_succ⟩ : Fin plan.K) = kNext := by
            ext; exact hdiv_succ
          have hj_eq : (⟨(idx.val + 1) % S, Nat.mod_lt _ hS_pos⟩ : Fin (Lmax + 1)) = 0 := by
            ext; exact hmod_succ
          rw [hk_eq, hj_eq, hx0 kNext, hinStage_zero kNext, plan.hChainPos k.val hk1_lt]
          have hkNext_cast : kNext.castSucc = k.succ := by ext; simp [kNext, k]
          rw [hkNext_cast]
          refine ⟨m', hm'U, htr.2, qTrans, C + cost.dist v qTrans, hPath_m', hqBall, ?_⟩
          rw [hdiv_succ, add_zero]; linarith
        · simp only [hlt_succ, ↓reduceDIte]
          have h1 : idx.val + 1 = S * (idx.val / S + 1) := by
            have hdm := Nat.div_add_mod idx.val S; have hS_def : S = Lmax + 1 := rfl
            rw [Nat.mul_succ]; omega
          have hk_last : k.val + 1 = plan.K := by
            have hle : idx.val / S + 1 ≤ plan.K := k.isLt
            have hge : S * plan.K ≤ S * (idx.val / S + 1) := by
              have hcomm : totalSteps = S * plan.K := mul_comm plan.K S; omega
            have hge' : plan.K ≤ idx.val / S + 1 := Nat.le_of_mul_le_mul_left hge hS_pos
            exact le_antisymm hle hge'
          have hidx_eq : idx.val + 1 = totalSteps := by omega
          have hk_succ_last : k.succ = Fin.last plan.K := by ext; simp [Fin.last, hk_last]
          rw [hk_succ_last] at hm'U
          refine ⟨qTrans, m', C + cost.dist v qTrans, plan.hTerminal m' hm'U, ?_, hPath_m'⟩
          have hfinal : prevStagesCost (k.val + 1) +
              ((idx.val + 1 : ℕ) : ℝ) * (2 * cost.lip * ρ) ≤ plan.totalCost cost + ε := by
            rw [hk_last, hprev_K, hidx_eq]
            have hcomm : ((totalSteps : ℕ) : ℝ) * (2 * cost.lip * ρ) =
                2 * cost.lip * ρ * ((plan.K * (Lmax + 1) : ℕ) : ℝ) := by
              dsimp only [totalSteps, S]; ring
            linarith [herr_total, hcomm]
          linarith
      · right
        calc
          ENNReal.ofReal pGood ≤ ENNReal.ofReal (params.pTrans * τ) :=
            ENNReal.ofReal_le_ofReal (min_le_right _ _)
          _ = ENNReal.ofReal params.pTrans * ENNReal.ofReal τ :=
            ENNReal.ofReal_mul params.hpTrans_pos.le
          _ ≤ ENNReal.ofReal params.pTrans * ν m E := by gcongr

/-- **Asymptotic Optimality of Multi-Modal PRM (and AIT*/EIT* Roadmap)**:
For any fixed connection radius `rConn > 0`, `CostSeminorm`, `RobustPolygonalPlan`,
`PolygonalSamplingAssumptions`, and `ε > 0`, the probability that the sampled multi-modal roadmap
contains a valid collision-free path of cost at most `plan.totalCost cost + ε` converges to `1` as
`n → ∞`. -/
theorem prm_asymptotic_optimality
    (P : MRMGProblem Q M) (cost : CostSeminorm Q)
    (params : RRTParams) (rConn : ℝ) (hrConn : 0 < rConn)
    (μQ : Measure Q) [IsProbabilityMeasure μQ]
    (ν : M → Measure Q) [∀ m, IsProbabilityMeasure (ν m)]
    (plan : RobustPolygonalPlan P) (hsamp : PolygonalSamplingAssumptions P plan μQ ν)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (stepOpPRM P params μQ ν)^[n]
        (roadmapSolvedWithinInd P cost rConn (plan.totalCost cost + ε)) (initState P))
      atTop (nhds 1) := by
  let ℓ : ℝ := min (plan.δ / 3) (rConn / 3)
  have hℓ : 0 < ℓ := lt_min (by linarith [plan.hδ]) (by linarith)
  obtain ⟨Lmax, x, hx0, hxLast, hxOnPath, hxStep, hxStageCost⟩ :=
    uniform_subdivision plan cost hℓ
  let totalSteps : ℕ := plan.K * (Lmax + 1)
  let ρ : ℝ := min ℓ (ε / (2 * cost.lip * ((totalSteps + 1 : ℕ) : ℝ)))
  have hρ : 0 < ρ := by
    apply lt_min hℓ
    apply div_pos hε
    have hpos : (0 : ℝ) < ((totalSteps + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have := cost.hlip_pos; positivity
  have hρ_le_ℓ : ρ ≤ ℓ := min_le_left _ _
  have hconn_ρ : ℓ + 2 * ρ ≤ rConn := by have : ℓ ≤ rConn / 3 := min_le_right _ _; linarith
  have hδ_ρ : ℓ + 2 * ρ ≤ plan.δ := by have : ℓ ≤ plan.δ / 3 := min_le_left _ _; linarith
  have herr_total : 2 * cost.lip * ρ * ((plan.K * (Lmax + 1) : ℕ) : ℝ) ≤ ε := by
    have hρ_eps : ρ ≤ ε / (2 * cost.lip * ((totalSteps + 1 : ℕ) : ℝ)) := min_le_right _ _
    have hden_pos : 0 < 2 * cost.lip * ((totalSteps + 1 : ℕ) : ℝ) := by
      have : (0 : ℝ) < ((totalSteps + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
      have := cost.hlip_pos; positivity
    have h1 : 2 * cost.lip * ρ * ((totalSteps + 1 : ℕ) : ℝ) ≤ ε := by
      have := (le_div_iff₀ hden_pos).mp hρ_eps; linarith
    have h2 : ((plan.K * (Lmax + 1) : ℕ) : ℝ) ≤ ((totalSteps + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_succ totalSteps
    have h3 : 0 ≤ 2 * cost.lip * ρ := by have := cost.hlip_pos; positivity
    exact le_trans (mul_le_mul_of_nonneg_left h2 h3) h1
  exact tendsto_one_of_prmMilestoneChain P params μQ ν
    (prmOptMilestoneChainOfSubdiv P cost params rConn μQ ν plan hsamp hε hℓ hρ
      hconn_ρ hδ_ρ Lmax x hx0 hxLast hxOnPath hxStep hxStageCost herr_total)

/-- **Asymptotic Optimality Infimum Corollary for Multi-Modal PRM**:
If `cOpt` can be approximated arbitrarily closely by `δ`-robustly feasible polygonal plans, then
for every `ε > 0`, the probability that the sampled roadmap contains a valid path of cost
`≤ cOpt + ε` converges to `1`. -/
theorem prm_asymptotic_optimality_infimum
    (P : MRMGProblem Q M) (cost : CostSeminorm Q)
    (params : RRTParams) (rConn : ℝ) (hrConn : 0 < rConn)
    (μQ : Measure Q) [IsProbabilityMeasure μQ]
    (ν : M → Measure Q) [∀ m, IsProbabilityMeasure (ν m)]
    (cOpt : ℝ)
    (hApprox : ∀ ε : ℝ, 0 < ε →
      ∃ (plan : RobustPolygonalPlan P),
        PolygonalSamplingAssumptions P plan μQ ν ∧ plan.totalCost cost ≤ cOpt + ε)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (stepOpPRM P params μQ ν)^[n]
        (roadmapSolvedWithinInd P cost rConn (cOpt + ε)) (initState P))
      atTop (nhds 1) := by
  obtain ⟨plan, hsamp, hcost⟩ := hApprox (ε / 2) (half_pos hε)
  have htend := prm_asymptotic_optimality P cost params rConn hrConn μQ ν
    plan hsamp (half_pos hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le htend tendsto_const_nhds ?_ ?_
  · intro n
    have hle : ∀ s, roadmapSolvedWithinInd P cost rConn (plan.totalCost cost + ε / 2) s ≤
        roadmapSolvedWithinInd P cost rConn (cOpt + ε) s := by
      intro s
      unfold roadmapSolvedWithinInd stateInd
      by_cases h : roadmapSolvedWithin P cost rConn (plan.totalCost cost + ε / 2) s
      · rcases h with ⟨q, m, C, hterm, hC, hP⟩
        have h' : roadmapSolvedWithin P cost rConn (cOpt + ε) s := ⟨q, m, C, hterm, by linarith, hP⟩
        simp [h', show roadmapSolvedWithin P cost rConn (plan.totalCost cost + ε / 2) s from
          ⟨q, m, C, hterm, hC, hP⟩]
      · simp [h]
    have hmono : ∀ (t : ℕ) (s : RRTState Q M), ValidPRMState P s →
        (stepOpPRM P params μQ ν)^[t]
          (roadmapSolvedWithinInd P cost rConn (plan.totalCost cost + ε / 2)) s ≤
        (stepOpPRM P params μQ ν)^[t]
          (roadmapSolvedWithinInd P cost rConn (cOpt + ε)) s := by
      intro t
      induction t with
      | zero => intro s _; exact hle s
      | succ t iht =>
        intro s hs
        simp only [Function.iterate_succ_apply']
        exact stepOpPRM_mono_valid P params μQ ν hs (fun s' hs' => iht s' hs')
    exact hmono n (initState P) (validPRMState_init P)
  · intro n
    apply stepOpPRM_iter_le_one P params μQ ν _ n (initState P) (validPRMState_init P)
    intro s; unfold roadmapSolvedWithinInd stateInd; split_ifs <;> simp

end PRMTheorems

end

end Papers.arxiv_2503_03509
