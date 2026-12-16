/-
Copyright (c) 2026 Valentin N. Hartmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2503_03509.Geometry
public import Papers.arxiv_2503_03509.Probability
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Probabilistic Completeness of Multi-Modal RRT

This module combines the geometric ball-chaining lemmas (`Geometry`) and the Markov
block-probability bounds (`Probability`) to prove probabilistic completeness of Multi-Modal RRT
from Section 3 (*Proof sketches*) of *Sampling-Based Multi-Modal Multi-Robot Multi-Goal Path
Planning* (Hartmann, Heinle, Huang, Coros; `arXiv:2503.03509v3`).

## Main Results

- `rrt_probabilistic_completeness`:
  `Tendsto (fun n => (stepOp P params μQ ν)^[n] (solvedIndicator P) (initState P)) atTop (nhds 1)`.
- `rrt_probabilistic_completeness_markov`:
  For any probability space `(Ω, μ)` carrying a Markov realization `S : ℕ → Ω → RRTState Q M`,
  `Tendsto (fun n => μ {ω | solved P (S n ω)}) atTop (nhds 1)`.
- `rrt_probabilistic_completeness_discrete_modes`:
  Specialization to fixed discrete mode sequences `modes : Fin (K + 1) → M`.
- `compositeRobotSpace_dist_eq_max` and `rrt_probabilistic_completeness_composite_robots`:
  Explicit instantiation on `∀ r : Fin N, Qr r` with `‖q₁ - q₂‖ = max_r ‖q₁ r - q₂ r‖`.
-/

open scoped BigOperators ENNReal NNReal
open MeasureTheory Filter

namespace Papers.arxiv_2503_03509

public section

/-- A `δ`-robustly feasible multi-modal plan with `K` mode transitions.

Supports both discrete modes (take `U k = {m_k}`) and continuous mode families (take `U k` to be a
neighborhood of continuous object/grasp parameterizations around the nominal mode preserving
`δ`-clearance along `σ k`). -/
structure RobustPlan {Q M : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (P : MRMGProblem Q M) where
  /-- Number of mode transitions along the nominal plan. -/
  K : ℕ
  /-- Clearance radius `δ > 0`. -/
  δ : ℝ
  /-- Positivity of the clearance radius. -/
  hδ : 0 < δ
  /-- Mode family `U k ⊆ M` at each stage `k : Fin (K + 1)`. -/
  U : Fin (K + 1) → Set M
  /-- The start mode belongs to `U 0`. -/
  hStartMode : P.mStart ∈ U 0
  /-- Every mode in the final family `U (Fin.last K)` is terminal. -/
  hTerminal : ∀ m ∈ U (Fin.last K), m ∈ P.terminalModes
  /-- Continuous path segment `σ k : [0, 1] → Q` inside stage `k`. -/
  σ : Fin K → ℝ → Q
  /-- Continuity of each stage's path on `[0, 1]`. -/
  hCont : ∀ k : Fin K, ContinuousOn (σ k) (Set.Icc 0 1)
  /-- Stage `0` begins at `P.qStart` when `0 < K`. -/
  hStartPos : ∀ hK : 0 < K, σ ⟨0, hK⟩ 0 = P.qStart
  /-- Adjacent stages share endpoints (`σ (k + 1) 0 = σ k 1`). -/
  hChainPos : ∀ (k : ℕ) (hk : k + 1 < K), σ ⟨k + 1, hk⟩ 0 = σ ⟨k, by omega⟩ 1
  /-- Every point on `σ k` has an obstacle-free `δ`-ball in every mode `m ∈ U k`. -/
  hClear : ∀ (k : Fin K) (m : M), m ∈ U k.castSucc →
    ∀ t ∈ Set.Icc (0 : ℝ) 1, Metric.ball (σ k t) δ ⊆ P.free m

/-- Minimal positivity assumptions on the free-space sampler `μQ` and per-mode transition sampler
`ν m` relative to a `RobustPlan`. -/
structure SamplingAssumptions {Q M : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [MeasurableSpace Q]
    (P : MRMGProblem Q M) (plan : RobustPlan P)
    (μQ : Measure Q) (ν : M → Measure Q) : Prop where
  /-- Every open ball centered on the nominal path has positive `μQ`-measure. -/
  hFreeBallPos : ∀ (k : Fin plan.K) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
    ∀ r : ℝ, 0 < r → 0 < μQ (Metric.ball (plan.σ k t) r)
  /-- For every radius `r > 0`, `ν m` assigns uniformly positive mass `τ > 0` to valid transition
  configurations in `B(σ k 1, r)` entering `U (k + 1)`. -/
  hTransPos : ∀ r : ℝ, 0 < r → ∃ τ : ℝ, 0 < τ ∧
    ∀ (k : Fin plan.K) (m : M), m ∈ plan.U k.castSucc →
      ∃ E : Set Q, MeasurableSet E ∧
        E ⊆ Metric.ball (plan.σ k 1) r ∧
        (∀ q ∈ E, ∃ m' ∈ P.nextModes m q, m' ∈ plan.U k.succ) ∧
        ENNReal.ofReal τ ≤ ν m E

private lemma exists_pos_real_le_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞)
    (hpos : ∀ i ∈ s, 0 < f i) :
    ∃ c : ℝ, 0 < c ∧ ∀ i ∈ s, ENNReal.ofReal c ≤ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨1, zero_lt_one, by simp⟩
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

/-- Constructing a concrete `MilestoneChain` from any `RobustPlan` and `SamplingAssumptions`
by discretizing each stage's continuous path into a uniform number `Lmax` of balls of radius
`r = min (δ / 4) (η / 3)` plus a transition step. -/
noncomputable def milestoneChainOfRobustPlan {Q M : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [MeasurableSpace Q] [OpensMeasurableSpace Q]
    [DecidableEq Q] [DecidableEq M]
    (P : MRMGProblem Q M) (params : RRTParams)
    (μQ : Measure Q) (ν : M → Measure Q)
    (plan : RobustPlan P) (hsamp : SamplingAssumptions P plan μQ ν) :
    MilestoneChain P params μQ ν := by
  let r : ℝ := min (plan.δ / 4) (params.η / 3)
  have hr : 0 < r := lt_min (by linarith [plan.hδ]) (by linarith [params.hη])
  have hη : 3 * r ≤ params.η := by
    have : r ≤ params.η / 3 := min_le_right _ _
    linarith
  have hδ : 4 * r ≤ plan.δ := by
    have : r ≤ plan.δ / 4 := min_le_left _ _
    linarith
  have hchains : ∀ k : Fin plan.K,
      ∃ (L : ℕ) (x : Fin (L + 1) → Q),
        0 < L ∧
        x 0 = plan.σ k 0 ∧
        x (Fin.last L) = plan.σ k 1 ∧
        (∀ j : Fin (L + 1), ∃ t ∈ Set.Icc (0 : ℝ) 1, x j = plan.σ k t) ∧
        (∀ j : Fin L, ‖x j.succ - x j.castSucc‖ ≤ r) :=
    fun k => ball_chain_exists (plan.hCont k) hr
  let Lk : Fin plan.K → ℕ := fun k => (hchains k).choose
  let xk : ∀ k : Fin plan.K, Fin (Lk k + 1) → Q := fun k => (hchains k).choose_spec.choose
  have hxk_spec : ∀ k : Fin plan.K,
      0 < Lk k ∧
      xk k 0 = plan.σ k 0 ∧
      xk k (Fin.last (Lk k)) = plan.σ k 1 ∧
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
      ∃ t ∈ Set.Icc (0 : ℝ) 1, x k j = plan.σ k t :=
    fun k j => (hxk_spec k).2.2.2.1 _
  have hxStep : ∀ (k : Fin plan.K) (j : Fin Lmax), ‖x k j.succ - x k j.castSucc‖ ≤ r := by
    intro k j
    by_cases hj : j.val < Lk k
    · let j' : Fin (Lk k) := ⟨j.val, hj⟩
      have h1 : (⟨min j.succ.val (Lk k), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ :
          Fin (Lk k + 1)) = j'.succ := by
        apply Fin.ext
        simpa [j'] using Nat.min_eq_left (Nat.succ_le_of_lt hj)
      have h2 : (⟨min j.castSucc.val (Lk k), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ :
          Fin (Lk k + 1)) = j'.castSucc := by
        apply Fin.ext
        simpa [j'] using Nat.min_eq_left hj.le
      dsimp only [x]
      rw [h1, h2]
      exact (hxk_spec k).2.2.2.2 j'
    · have hge : Lk k ≤ j.val := Nat.le_of_not_lt hj
      have h1 : min j.succ.val (Lk k) = Lk k :=
        Nat.min_eq_right (le_trans hge (Nat.le_succ j.val))
      have h2 : min j.castSucc.val (Lk k) = Lk k := Nat.min_eq_right hge
      have heq : x k j.succ = x k j.castSucc := by
        dsimp only [x]
        congr 1
        apply Fin.ext
        dsimp only
        rw [h1, h2]
      rw [heq, sub_self, norm_zero]
      exact hr.le
  have hBallPos : ∀ p ∈ (Finset.univ : Finset (Fin plan.K × Fin (Lmax + 1))),
      0 < μQ (Metric.ball (x p.1 p.2) r) := by
    intro p _
    rcases hxOnPath p.1 p.2 with ⟨t, ht, hxt⟩
    rw [hxt]
    exact hsamp.hFreeBallPos p.1 t ht r hr
  have hμMinEx := exists_pos_real_le_finset Finset.univ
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
  let reach : Fin (plan.K * S + 1) → Set (RRTState Q M) := fun idx =>
    { s | if h : idx.val < plan.K * S then
            let k : Fin plan.K := ⟨idx.val / S, hdiv_lt h⟩
            let j : Fin (Lmax + 1) := ⟨idx.val % S, Nat.mod_lt _ hS_pos⟩
            ∃ m ∈ plan.U k.castSucc, m ∈ s.reached ∧
              ∃ v : Q, (v, m) ∈ s.nodes ∧ v ∈ Metric.ball (x k j) r
          else
            solved P s }
  refine
    { L := plan.K * S
      reach := reach
      pGood := pGood
      hpGood := hpGood_pos
      hInit := ?_
      hMono := ?_
      hEnd := ?_
      hStep := ?_ }
  · dsimp only [reach, Set.mem_ofPred_eq]
    by_cases h0 : (0 : ℕ) < plan.K * S
    · simp only [Fin.val_zero, h0, ↓reduceDIte]
      have hKpos : 0 < plan.K := by
        by_contra hK0
        have : plan.K = 0 := Nat.eq_zero_of_not_pos hK0
        simp [this] at h0
      let k0 : Fin plan.K := ⟨0, hKpos⟩
      have hk0_div : (⟨0 / S, hdiv_lt h0⟩ : Fin plan.K) = k0 := by
        ext; simp [k0]
      have hj0_mod : (⟨0 % S, Nat.mod_lt _ hS_pos⟩ : Fin (Lmax + 1)) = 0 := by
        ext; simp
      rw [hk0_div, hj0_mod, hx0 k0, plan.hStartPos hKpos]
      refine ⟨P.mStart, plan.hStartMode, Finset.mem_singleton_self _, P.qStart,
        Finset.mem_singleton_self _, Metric.mem_ball_self hr⟩
    · simp only [Fin.val_zero, h0, ↓reduceDIte]
      have hK0 : plan.K = 0 := by
        by_contra hne
        have : 0 < plan.K := Nat.pos_of_ne_zero hne
        exact h0 (Nat.mul_pos this hS_pos)
      refine ⟨P.mStart, Finset.mem_singleton_self _, ?_⟩
      apply plan.hTerminal P.mStart
      have h0last : (0 : Fin (plan.K + 1)) = Fin.last plan.K := by
        ext; simp [Fin.last, hK0]
      rw [← h0last]
      exact plan.hStartMode
  · intro idx s m q _ hreach
    dsimp only [reach, Set.mem_ofPred_eq] at hreach ⊢
    by_cases hlt : idx.val < plan.K * S
    · simp only [hlt, ↓reduceDIte] at hreach ⊢
      rcases hreach with ⟨m', hmU, hmR, v, hvN, hvB⟩
      exact ⟨m', hmU, reached_subset_rrtStep P params.η s m q hmR,
        v, nodes_subset_rrtStep P params.η s m q hvN, hvB⟩
    · simp only [hlt, ↓reduceDIte] at hreach ⊢
      exact solved_mono_rrtStep P params.η m q hreach
  · intro s _ hreach
    dsimp only [reach, Set.mem_ofPred_eq] at hreach
    simp only [Fin.val_last, lt_irrefl, ↓reduceDIte] at hreach
    exact hreach
  · intro idx s _ hreach
    have hlt : idx.val < plan.K * S := idx.isLt
    dsimp only [reach, Set.mem_ofPred_eq] at hreach
    simp only [Fin.val_castSucc, hlt, ↓reduceDIte] at hreach
    let k : Fin plan.K := ⟨idx.val / S, hdiv_lt hlt⟩
    let j : Fin (Lmax + 1) := ⟨idx.val % S, Nat.mod_lt _ hS_pos⟩
    rcases hreach with ⟨m, hmU, hmR, v, hvN, hvB⟩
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
        have hj_eq : (⟨(idx.val + 1) % S, Nat.mod_lt _ hS_pos⟩ : Fin (Lmax + 1)) = jFin.succ := by
          ext; exact hmod_succ
        rw [hk_eq, hj_eq]
        rcases hxOnPath k jFin.succ with ⟨t, ht, hxt⟩
        have hfree : Metric.ball (x k jFin.succ) plan.δ ⊆ P.free m := by
          rw [hxt]; exact plan.hClear k m hmU t ht
        have hqMem : (qRand, m) ∈ (rrtStep P params.η s m qRand).nodes :=
          rrtStep_advances_ball hη hδ hvN (by rwa [← hj_cast]) (hxStep k jFin) hfree hqRand
        exact ⟨m, hmU, reached_subset_rrtStep P params.η s m qRand hmR, qRand, hqMem, hqRand⟩
      · left
        calc
          ENNReal.ofReal pGood
              ≤ ENNReal.ofReal ((1 - params.pTrans) * μMin) :=
            ENNReal.ofReal_le_ofReal (min_le_left _ _)
          _ = ENNReal.ofReal (1 - params.pTrans) * ENNReal.ofReal μMin :=
            ENNReal.ofReal_mul (sub_nonneg.mpr params.hpTrans_lt_one.le)
          _ ≤ ENNReal.ofReal (1 - params.pTrans) * μQ (Metric.ball (x k jFin.succ) r) := by
            gcongr
            exact hμMin_le k jFin.succ
    · have hrem_eq : idx.val % S = Lmax := by
        have := Nat.mod_lt idx.val hS_pos; omega
      have hj_last : j = Fin.last Lmax := by
        ext; exact hrem_eq
      have hvBallEnd : v ∈ Metric.ball (plan.σ k 1) r := by
        rw [← hxLast k, ← hj_last]; exact hvB
      have hfreeEnd : Metric.ball (plan.σ k 1) plan.δ ⊆ P.free m :=
        plan.hClear k m hmU 1 (Set.right_mem_Icc.mpr zero_le_one)
      rcases hτ_spec k m hmU with ⟨E, hEmeas, hEball, hEnext, hEprob⟩
      refine ⟨m, hmR, E, hEmeas, ?_, ?_⟩
      · intro qTrans hqE
        rcases hEnext qTrans hqE with ⟨m', hm'Next, hm'U⟩
        have hqBall : qTrans ∈ Metric.ball (plan.σ k 1) r := hEball hqE
        have h2r : 2 * r ≤ params.η := by linarith
        have h3r : 3 * r ≤ plan.δ := by linarith
        have htrans := rrtStep_advances_transition h2r h3r
          hvN hvBallEnd hfreeEnd hqBall hm'Next
        dsimp only [reach, Set.mem_ofPred_eq]
        simp only [Fin.val_succ]
        by_cases hlt_succ : idx.val + 1 < plan.K * S
        · simp only [hlt_succ, ↓reduceDIte]
          have h1 : idx.val + 1 = S * (idx.val / S + 1) := by
            have := Nat.div_add_mod idx.val S
            have hS_def : S = Lmax + 1 := rfl
            nlinarith
          have hdiv_succ : (idx.val + 1) / S = idx.val / S + 1 := by
            rw [h1, Nat.mul_div_cancel_left _ hS_pos]
          have hmod_succ : (idx.val + 1) % S = 0 := by
            rw [h1, Nat.mul_mod_right]
          have hk1_lt : k.val + 1 < plan.K := by
            have : (idx.val + 1) / S < plan.K := hdiv_lt hlt_succ
            rw [hdiv_succ] at this
            exact this
          let kNext : Fin plan.K := ⟨k.val + 1, hk1_lt⟩
          have hk_eq : (⟨(idx.val + 1) / S, hdiv_lt hlt_succ⟩ : Fin plan.K) = kNext := by
            ext; exact hdiv_succ
          have hj_eq : (⟨(idx.val + 1) % S, Nat.mod_lt _ hS_pos⟩ : Fin (Lmax + 1)) = 0 := by
            ext; exact hmod_succ
          rw [hk_eq, hj_eq, hx0 kNext]
          have hchain : plan.σ kNext 0 = plan.σ k 1 := plan.hChainPos k.val hk1_lt
          rw [hchain]
          have hkNext_cast : kNext.castSucc = k.succ := by
            ext; simp [kNext, k]
          rw [hkNext_cast]
          exact ⟨m', hm'U, htrans.2, qTrans, htrans.1, hqBall⟩
        · simp only [hlt_succ, ↓reduceDIte]
          have h1 : idx.val + 1 = S * (idx.val / S + 1) := by
            have := Nat.div_add_mod idx.val S
            have hS_def : S = Lmax + 1 := rfl
            nlinarith
          have hk_last : k.val + 1 = plan.K := by
            have hle : idx.val / S + 1 ≤ plan.K := k.isLt
            have hge : plan.K * S ≤ S * (idx.val / S + 1) := by omega
            have hge' : plan.K ≤ idx.val / S + 1 := by
              nlinarith [mul_comm plan.K S]
            exact le_antisymm hle hge'
          have hk_succ_last : k.succ = Fin.last plan.K := by
            ext; simp [Fin.last, hk_last]
          rw [hk_succ_last] at hm'U
          exact ⟨m', htrans.2, plan.hTerminal m' hm'U⟩
      · right
        calc
          ENNReal.ofReal pGood
              ≤ ENNReal.ofReal (params.pTrans * τ) :=
            ENNReal.ofReal_le_ofReal (min_le_right _ _)
          _ = ENNReal.ofReal params.pTrans * ENNReal.ofReal τ :=
            ENNReal.ofReal_mul params.hpTrans_pos.le
          _ ≤ ENNReal.ofReal params.pTrans * ν m E := by gcongr

/-- **Main Theorem (Probabilistic Completeness of Multi-Modal RRT)**:
Under minimal assumptions (`RobustPlan`, `SamplingAssumptions`, `RRTParams` with
`0 < p < 1`, `0 ≤ ε < 1`, `0 < pTrans < 1`, `η > 0`, and bounded oracle branching),
the probability that Multi-Modal RRT finds a valid collision-free multi-modal path
within `n` iterations converges to `1` as `n → ∞`. -/
theorem rrt_probabilistic_completeness {Q M : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [MeasurableSpace Q] [OpensMeasurableSpace Q]
    [DecidableEq Q] [DecidableEq M]
    (P : MRMGProblem Q M) (params : RRTParams)
    (μQ : Measure Q) [IsProbabilityMeasure μQ]
    (ν : M → Measure Q) [∀ m, IsProbabilityMeasure (ν m)]
    (plan : RobustPlan P) (hsamp : SamplingAssumptions P plan μQ ν) :
    Tendsto (fun n => (stepOp P params μQ ν)^[n] (solvedIndicator P) (initState P))
      atTop (nhds 1) :=
  tendsto_one_of_milestoneChain P params μQ ν
    (milestoneChainOfRobustPlan P params μQ ν plan hsamp)

/-- **Probabilistic Completeness on Any Probability Space**:
For any probability space `(Ω, μ)` carrying a Markov realization `S : ℕ → Ω → RRTState Q M`
of Multi-Modal RRT, `μ {ω | solved P (S n ω)} → 1` as `n → ∞`. -/
theorem rrt_probabilistic_completeness_markov {Q M : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [MeasurableSpace Q] [OpensMeasurableSpace Q]
    [DecidableEq Q] [DecidableEq M]
    (P : MRMGProblem Q M) (params : RRTParams)
    (μQ : Measure Q) [IsProbabilityMeasure μQ]
    (ν : M → Measure Q) [∀ m, IsProbabilityMeasure (ν m)]
    (plan : RobustPlan P) (hsamp : SamplingAssumptions P plan μQ ν)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : ℕ → Ω → RRTState Q M)
    (hS0 : ∀ ω, S 0 ω = initState P)
    (hMarkov : ∀ (t : ℕ) (f : RRTState Q M → ℝ≥0∞),
      ∫⁻ ω, stepOp P params μQ ν f (S t ω) ∂μ ≤ ∫⁻ ω, f (S (t + 1) ω) ∂μ) :
    Tendsto (fun n => μ {ω | solved P (S n ω)}) atTop (nhds 1) :=
  tendsto_one_of_markov_realization P params μQ ν
    (milestoneChainOfRobustPlan P params μQ ν plan hsamp) μ S hS0 hMarkov

/-- **Discrete-Mode Corollary**:
When the solution passes through a fixed finite sequence of discrete modes
`modes : Fin (K + 1) → M` (so `U k = {modes k}`), only pointwise positive transition
measure `0 < ν (modes k) E` per stage is needed. -/
theorem rrt_probabilistic_completeness_discrete_modes {Q M : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [MeasurableSpace Q] [OpensMeasurableSpace Q]
    [DecidableEq Q] [DecidableEq M]
    (P : MRMGProblem Q M) (params : RRTParams)
    (μQ : Measure Q) [IsProbabilityMeasure μQ]
    (ν : M → Measure Q) [∀ m, IsProbabilityMeasure (ν m)]
    (K : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (modes : Fin (K + 1) → M)
    (hStartMode : modes 0 = P.mStart)
    (hTerminal : modes (Fin.last K) ∈ P.terminalModes)
    (σ : Fin K → ℝ → Q)
    (hCont : ∀ k : Fin K, ContinuousOn (σ k) (Set.Icc 0 1))
    (hStartPos : ∀ hK : 0 < K, σ ⟨0, hK⟩ 0 = P.qStart)
    (hChainPos : ∀ (k : ℕ) (hk : k + 1 < K), σ ⟨k + 1, hk⟩ 0 = σ ⟨k, by omega⟩ 1)
    (hClear : ∀ (k : Fin K), ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Metric.ball (σ k t) δ ⊆ P.free (modes k.castSucc))
    (hFreeBallPos : ∀ (k : Fin K) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      ∀ r : ℝ, 0 < r → 0 < μQ (Metric.ball (σ k t) r))
    (hTransPos : ∀ (k : Fin K) (r : ℝ), 0 < r →
      ∃ E : Set Q, MeasurableSet E ∧
        E ⊆ Metric.ball (σ k 1) r ∧
        (∀ q ∈ E, modes k.succ ∈ P.nextModes (modes k.castSucc) q) ∧
        0 < ν (modes k.castSucc) E) :
    Tendsto (fun n => (stepOp P params μQ ν)^[n] (solvedIndicator P) (initState P))
      atTop (nhds 1) := by
  let plan : RobustPlan P :=
    { K := K
      δ := δ
      hδ := hδ
      U := fun k => {modes k}
      hStartMode := hStartMode.symm
      hTerminal := by
        intro m hm
        simp only [Set.mem_singleton_iff] at hm
        subst hm
        exact hTerminal
      σ := σ
      hCont := hCont
      hStartPos := hStartPos
      hChainPos := hChainPos
      hClear := by
        intro k m hm t ht
        simp only [Set.mem_singleton_iff] at hm
        subst hm
        exact hClear k t ht }
  have hsamp : SamplingAssumptions P plan μQ ν :=
    { hFreeBallPos := hFreeBallPos
      hTransPos := by
        intro r hr
        let Ek : Fin K → Set Q := fun k => (hTransPos k r hr).choose
        have hEk : ∀ k : Fin K,
            MeasurableSet (Ek k) ∧
            Ek k ⊆ Metric.ball (σ k 1) r ∧
            (∀ q ∈ Ek k, modes k.succ ∈ P.nextModes (modes k.castSucc) q) ∧
            0 < ν (modes k.castSucc) (Ek k) :=
          fun k => (hTransPos k r hr).choose_spec
        obtain ⟨τ, hτ_pos, hτ_le⟩ := exists_pos_real_le_finset (Finset.univ : Finset (Fin K))
          (fun k => ν (modes k.castSucc) (Ek k)) (fun k _ => (hEk k).2.2.2)
        refine ⟨τ, hτ_pos, ?_⟩
        intro k m hm
        simp only [plan, Set.mem_singleton_iff] at hm
        subst hm
        refine ⟨Ek k, (hEk k).1, (hEk k).2.1, ?_, hτ_le k (Finset.mem_univ k)⟩
        intro q hq
        exact ⟨modes k.succ, (hEk k).2.2.1 q hq, Set.mem_singleton _⟩ }
  exact rrt_probabilistic_completeness P params μQ ν plan hsamp

/-- The paper's multi-robot composite configuration space `Q_R = Q_{r_1} × ... × Q_{r_N}`,
where each robot `r` has its own normed configuration space `Qr r` and the composite metric is
the maximum of per-robot distances (Eq. (1) and Section 3 of `arXiv:2503.03509v3`). -/
abbrev CompositeRobotSpace {N : ℕ} (Qr : Fin N → Type*) :=
  ∀ r : Fin N, Qr r

/-- Verification that the canonical norm on `CompositeRobotSpace Qr` equals the maximum of
per-robot distances `max_r ‖q₁ r - q₂ r‖`. -/
lemma compositeRobotSpace_dist_eq_max {N : ℕ} (hN : 0 < N) {Qr : Fin N → Type*}
    [∀ r, NormedAddCommGroup (Qr r)]
    (q₁ q₂ : CompositeRobotSpace Qr) :
    ‖q₁ - q₂‖ = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN))
      (fun r => ‖q₁ r - q₂ r‖) := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)
  apply le_antisymm
  · have hnonneg : 0 ≤ Finset.univ.sup' hne (fun r => ‖q₁ r - q₂ r‖) := by
      rcases hne with ⟨r0, hr0⟩
      exact le_trans (norm_nonneg _) (Finset.le_sup' (f := fun r => ‖q₁ r - q₂ r‖) hr0)
    rw [pi_norm_le_iff_of_nonneg hnonneg]
    intro r
    exact Finset.le_sup' (f := fun r => ‖q₁ r - q₂ r‖) (Finset.mem_univ r)
  · apply Finset.sup'_le
    intro r _
    exact norm_le_pi_norm (q₁ - q₂) r

open Classical in
/-- **Composite Multi-Robot Instantiation**:
Direct instantiation of `rrt_probabilistic_completeness` on the paper's composite space
`CompositeRobotSpace Qr` equipped with the max-of-per-robot-distances metric. -/
theorem rrt_probabilistic_completeness_composite_robots {N : ℕ} {Qr : Fin N → Type*}
    [∀ r, NormedAddCommGroup (Qr r)] [∀ r, NormedSpace ℝ (Qr r)]
    [MeasurableSpace (CompositeRobotSpace Qr)] [OpensMeasurableSpace (CompositeRobotSpace Qr)]
    {M : Type*} [DecidableEq M]
    (P : MRMGProblem (CompositeRobotSpace Qr) M) (params : RRTParams)
    (μQ : Measure (CompositeRobotSpace Qr)) [IsProbabilityMeasure μQ]
    (ν : M → Measure (CompositeRobotSpace Qr)) [∀ m, IsProbabilityMeasure (ν m)]
    (plan : RobustPlan P) (hsamp : SamplingAssumptions P plan μQ ν) :
    Tendsto (fun n => (stepOp P params μQ ν)^[n] (solvedIndicator P) (initState P))
      atTop (nhds 1) :=
  rrt_probabilistic_completeness P params μQ ν plan hsamp

end

end Papers.arxiv_2503_03509
