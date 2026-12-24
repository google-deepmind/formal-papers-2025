/-
Copyright (c) 2026 Valentin N. Hartmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2503_03509.StarProbability
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Asymptotic Optimality of Multi-Modal RRT*

This module proves asymptotic optimality in probability for Multi-Modal RRT* from Section 3
(*Proof sketches*) of *Sampling-Based Multi-Modal Multi-Robot Multi-Goal Path Planning*
(Hartmann, Heinle, Huang, Coros; `arXiv:2503.03509v3`): for any `ε > 0`, any `δ`-robustly feasible
multi-modal polygonal plan of cost `C`, and any fixed positive rewiring radius `rRewire > 0`, the
probability that Multi-Modal RRT* finds a valid collision-free multi-modal path of cost at most
`C + ε` within `n` iterations converges to `1` as `n → ∞`.
-/

open scoped BigOperators ENNReal
open MeasureTheory Filter

namespace Papers.arxiv_2503_03509

public section

section OptimalityTheorem

variable {Q M : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [MeasurableSpace Q] [OpensMeasurableSpace Q] [DecidableEq Q] [DecidableEq M]

/-- A `δ`-robustly feasible piecewise-linear multi-modal plan with `K` mode transitions. -/
structure RobustPolygonalPlan (P : MRMGProblem Q M) where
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
  /-- Number of linear segments in stage `k`. -/
  nSeg : Fin K → ℕ
  /-- Each stage has at least one linear segment. -/
  hnSeg : ∀ k : Fin K, 0 < nSeg k
  /-- Waypoints of stage `k`'s piecewise-linear path. -/
  wp : ∀ k : Fin K, Fin (nSeg k + 1) → Q
  /-- Stage `0` begins at `P.qStart` when `0 < K`. -/
  hStartPos : ∀ hK : 0 < K, wp ⟨0, hK⟩ 0 = P.qStart
  /-- Adjacent stages share endpoints. -/
  hChainPos : ∀ (k : ℕ) (hk : k + 1 < K),
    wp ⟨k + 1, hk⟩ 0 = wp ⟨k, by omega⟩ (Fin.last (nSeg ⟨k, by omega⟩))
  /-- Every point on every linear segment has a collision-free `δ`-ball in every `m ∈ U k`. -/
  hClear : ∀ (k : Fin K) (m : M), m ∈ U k.castSucc →
    ∀ (i : Fin (nSeg k)) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      Metric.ball ((1 - t) • wp k i.castSucc + t • wp k i.succ) δ ⊆ P.free m

/-- Total cost of a `RobustPolygonalPlan` under `cost`. -/
@[expose] def RobustPolygonalPlan.totalCost {P : MRMGProblem Q M} (plan : RobustPolygonalPlan P)
    (cost : CostSeminorm Q) : ℝ :=
  ∑ k : Fin plan.K, ∑ i : Fin (plan.nSeg k), cost.dist (plan.wp k i.castSucc) (plan.wp k i.succ)

/-- Minimal sampling positivity assumptions relative to a `RobustPolygonalPlan`. -/
structure PolygonalSamplingAssumptions (P : MRMGProblem Q M)
    (plan : RobustPolygonalPlan P) (μQ : Measure Q) (ν : M → Measure Q) : Prop where
  /-- Every open ball centered along every nominal segment has positive `μQ`-measure. -/
  hFreeBallPos : ∀ (k : Fin plan.K) (i : Fin (plan.nSeg k)) (t : ℝ),
    t ∈ Set.Icc (0 : ℝ) 1 → ∀ r : ℝ, 0 < r →
      0 < μQ (Metric.ball ((1 - t) • plan.wp k i.castSucc + t • plan.wp k i.succ) r)
  /-- For every radius `r > 0`, `ν m` assigns uniformly positive mass `τ > 0` to valid transition
  configurations in `B(wp k last, r)` entering `U (k + 1)`. -/
  hTransPos : ∀ r : ℝ, 0 < r → ∃ τ : ℝ, 0 < τ ∧
    ∀ (k : Fin plan.K) (m : M), m ∈ plan.U k.castSucc →
      ∃ E : Set Q, MeasurableSet E ∧
        E ⊆ Metric.ball (plan.wp k (Fin.last (plan.nSeg k))) r ∧
        (∀ q ∈ E, ∃ m' ∈ P.nextModes m q, m' ∈ plan.U k.succ) ∧
        ENNReal.ofReal τ ≤ ν m E

private lemma exists_pos_real_le_finset_opt {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞)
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

omit [MeasurableSpace Q] [OpensMeasurableSpace Q] [DecidableEq Q] [DecidableEq M] in
private lemma subdivide_stage {P : MRMGProblem Q M} (plan : RobustPolygonalPlan P)
    (cost : CostSeminorm Q) (k : Fin plan.K) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ (L : ℕ) (x : Fin (L + 1) → Q),
      0 < L ∧
      x 0 = plan.wp k 0 ∧
      x (Fin.last L) = plan.wp k (Fin.last (plan.nSeg k)) ∧
      (∀ j : Fin (L + 1), ∃ (i : Fin (plan.nSeg k)) (t : ℝ),
        t ∈ Set.Icc (0 : ℝ) 1 ∧
        x j = (1 - t) • plan.wp k i.castSucc + t • plan.wp k i.succ) ∧
      (∀ j : Fin L, ‖x j.succ - x j.castSucc‖ ≤ ℓ) ∧
      (∑ j : Fin L, cost.dist (x j.castSucc) (x j.succ) =
        ∑ i : Fin (plan.nSeg k), cost.dist (plan.wp k i.castSucc) (plan.wp k i.succ)) := by
  let maxSeg : ℝ := Finset.univ.sup'
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (plan.hnSeg k)))
    (fun i : Fin (plan.nSeg k) => ‖plan.wp k i.succ - plan.wp k i.castSucc‖)
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (maxSeg / ℓ)
  have hm_pos : 0 < m := by
    by_contra hm0
    have hmEq : m = 0 := Nat.eq_zero_of_not_pos hm0
    subst hmEq
    have hmax_nn : 0 ≤ maxSeg := by
      let i0 : Fin (plan.nSeg k) := ⟨0, plan.hnSeg k⟩
      exact le_trans (norm_nonneg _) (Finset.le_sup'
        (f := fun i : Fin (plan.nSeg k) => ‖plan.wp k i.succ - plan.wp k i.castSucc‖)
        (Finset.mem_univ i0))
    have : 0 ≤ maxSeg / ℓ := div_nonneg hmax_nn hℓ.le
    linarith
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  let L : ℕ := plan.nSeg k * m
  have hL_pos : 0 < L := Nat.mul_pos (plan.hnSeg k) hm_pos
  have hdiv_lt : ∀ {n : ℕ}, n < L → n / m < plan.nSeg k := fun h =>
    Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  let x : Fin (L + 1) → Q := fun j =>
    if hj : j.val < L then
      let i : Fin (plan.nSeg k) := ⟨j.val / m, hdiv_lt hj⟩
      let t : ℝ := ((j.val % m : ℕ) : ℝ) / (m : ℝ)
      (1 - t) • plan.wp k i.castSucc + t • plan.wp k i.succ
    else
      plan.wp k (Fin.last (plan.nSeg k))
  have hlerp : ∀ (a b : Q) (t : ℝ), (1 - t) • a + t • b = a + t • (b - a) := by
    intro a b t; rw [sub_smul, one_smul, smul_sub]; abel
  have hx_eval : ∀ (i : Fin (plan.nSeg k)) (r : ℕ) (hr : r ≤ m),
      x ⟨i.val * m + r, by
        have h1 : i.val * m + r ≤ i.val * m + m := Nat.add_le_add_left hr _
        have h2 : (i.val + 1) * m ≤ plan.nSeg k * m := Nat.mul_le_mul_right m i.isLt
        have h3 : i.val * m + m = (i.val + 1) * m := by ring
        omega⟩ =
      plan.wp k i.castSucc + ((r : ℝ) / (m : ℝ)) • (plan.wp k i.succ - plan.wp k i.castSucc) := by
    intro i r hr
    by_cases hrm : r < m
    · have hlt : i.val * m + r < L := by
        have h1 : (i.val + 1) * m ≤ plan.nSeg k * m := Nat.mul_le_mul_right m i.isLt
        have h2 : i.val * m + m = (i.val + 1) * m := by ring
        omega
      dsimp only [x]
      simp only [hlt, ↓reduceDIte]
      have hdiv : (i.val * m + r) / m = i.val := by
        rw [mul_comm, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt hrm, add_zero]
      have hmod : (i.val * m + r) % m = r := by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrm]
      have hi_eq : (⟨(i.val * m + r) / m, hdiv_lt hlt⟩ : Fin (plan.nSeg k)) = i := by
        ext; exact hdiv
      rw [hi_eq, hmod, hlerp]
    · have hreq : r = m := by omega
      subst r
      rw [div_self hm_real.ne', one_smul, add_sub_cancel]
      by_cases hi1 : i.val + 1 < plan.nSeg k
      · have hlt : i.val * m + m < L := by
          have h1 : i.val * m + m = (i.val + 1) * m := by ring
          rw [h1]; exact Nat.mul_lt_mul_of_pos_right hi1 hm_pos
        dsimp only [x]
        simp only [hlt, ↓reduceDIte]
        have h1 : i.val * m + m = m * (i.val + 1) := by ring
        have hdiv : (i.val * m + m) / m = i.val + 1 := by
          rw [h1, Nat.mul_div_cancel_left _ hm_pos]
        have hmod : (i.val * m + m) % m = 0 := by
          rw [h1, Nat.mul_mod_right]
        have hi_eq :
            (⟨(i.val * m + m) / m, hdiv_lt hlt⟩ : Fin (plan.nSeg k)) = ⟨i.val + 1, hi1⟩ := by
          ext; exact hdiv
        rw [hi_eq, hmod]
        simp only [Nat.cast_zero, zero_div, sub_zero, one_smul, zero_smul, add_zero]
        congr 1
      · have hi_last : i.val + 1 = plan.nSeg k := by omega
        have heqL : i.val * m + m = L := by
          dsimp only [L]
          calc
            i.val * m + m = (i.val + 1) * m := by ring
            _ = plan.nSeg k * m := congrArg (· * m) hi_last
        dsimp only [x]
        simp only [heqL, lt_irrefl, ↓reduceDIte]
        congr 1; ext; simp [Fin.last, hi_last]
  refine ⟨L, x, hL_pos, ?_, ?_, ?_, ?_, ?_⟩
  · have h0 := hx_eval ⟨0, plan.hnSeg k⟩ 0 (Nat.zero_le m)
    simpa using h0
  · simp [x, Fin.last]
  · intro j
    by_cases hj : j.val < L
    · dsimp only [x]
      simp only [hj, ↓reduceDIte]
      refine ⟨⟨j.val / m, hdiv_lt hj⟩, ((j.val % m : ℕ) : ℝ) / (m : ℝ), ?_, rfl⟩
      constructor
      · positivity
      · rw [div_le_one hm_real]
        exact_mod_cast (Nat.mod_lt j.val hm_pos).le
    · dsimp only [x]
      simp only [hj, ↓reduceDIte]
      let iLast : Fin (plan.nSeg k) := ⟨plan.nSeg k - 1, Nat.sub_lt (plan.hnSeg k) zero_lt_one⟩
      refine ⟨iLast, 1, Set.right_mem_Icc.mpr zero_le_one, ?_⟩
      simp only [sub_self, zero_smul, one_smul, zero_add]
      congr 1; ext; simp only [Fin.val_succ, iLast, Fin.val_last]; have := plan.hnSeg k; omega
  · intro j
    let i : Fin (plan.nSeg k) := ⟨j.val / m, hdiv_lt j.isLt⟩
    let r : ℕ := j.val % m
    have hr_lt : r < m := Nat.mod_lt j.val hm_pos
    have hj_eq : j.val = i.val * m + r := by
      have := Nat.div_add_mod j.val m; dsimp [i, r]; linarith
    have hj_cast : j.castSucc = ⟨i.val * m + r, by omega⟩ := by ext; exact hj_eq
    have hj_succ : j.succ = ⟨i.val * m + (r + 1), by omega⟩ := by
      ext; simp [hj_eq, Nat.add_assoc]
    rw [hj_cast, hj_succ, hx_eval i r hr_lt.le, hx_eval i (r + 1) hr_lt]
    have hdiff :
        (plan.wp k i.castSucc +
          (((r + 1 : ℕ) : ℝ) / (m : ℝ)) • (plan.wp k i.succ - plan.wp k i.castSucc)) -
        (plan.wp k i.castSucc +
          ((r : ℝ) / (m : ℝ)) • (plan.wp k i.succ - plan.wp k i.castSucc)) =
        (1 / (m : ℝ)) • (plan.wp k i.succ - plan.wp k i.castSucc) := by
      have hsub : (((r + 1 : ℕ) : ℝ) / (m : ℝ)) - ((r : ℝ) / (m : ℝ)) = 1 / (m : ℝ) := by
        push_cast; ring
      rw [← hsub, sub_smul]; abel
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hle_max : ‖plan.wp k i.succ - plan.wp k i.castSucc‖ ≤ maxSeg :=
      Finset.le_sup'
        (f := fun i' : Fin (plan.nSeg k) => ‖plan.wp k i'.succ - plan.wp k i'.castSucc‖)
        (Finset.mem_univ i)
    have hmax_lt : maxSeg < (m : ℝ) * ℓ := (div_lt_iff₀ hℓ).mp hm_gt
    calc
      (1 / (m : ℝ)) * ‖plan.wp k i.succ - plan.wp k i.castSucc‖
          ≤ (1 / (m : ℝ)) * maxSeg := mul_le_mul_of_nonneg_left hle_max (by positivity)
      _ ≤ (1 / (m : ℝ)) * ((m : ℝ) * ℓ) := mul_le_mul_of_nonneg_left hmax_lt.le (by positivity)
      _ = ℓ := by field_simp [hm_real.ne']
  · have hsum_split :
        ∑ j : Fin L, cost.dist (x j.castSucc) (x j.succ) =
        ∑ i : Fin (plan.nSeg k), ∑ r ∈ Finset.range m,
          cost.dist
            (plan.wp k i.castSucc +
              ((r : ℝ) / (m : ℝ)) • (plan.wp k i.succ - plan.wp k i.castSucc))
            (plan.wp k i.castSucc +
              (((r + 1 : ℕ) : ℝ) / (m : ℝ)) • (plan.wp k i.succ - plan.wp k i.castSucc)) := by
      have h1 :
          ∑ j : Fin L, cost.dist (x j.castSucc) (x j.succ) =
          ∑ p : Fin (plan.nSeg k) × Fin m,
            cost.dist (x ⟨p.1.val * m + p.2.val, by
              have hA : (p.1.val + 1) * m ≤ plan.nSeg k * m := Nat.mul_le_mul_right m p.1.isLt
              have hB : p.1.val * m + m = (p.1.val + 1) * m := by ring
              omega⟩)
            (x ⟨p.1.val * m + (p.2.val + 1), by
              have hA : (p.1.val + 1) * m ≤ plan.nSeg k * m := Nat.mul_le_mul_right m p.1.isLt
              have hB : p.1.val * m + m = (p.1.val + 1) * m := by ring
              omega⟩) := by
        let e : Fin (plan.nSeg k) × Fin m ≃ Fin L :=
          { toFun := fun p => ⟨p.1.val * m + p.2.val, by
              have hA : (p.1.val + 1) * m ≤ plan.nSeg k * m := Nat.mul_le_mul_right m p.1.isLt
              have hB : p.1.val * m + m = (p.1.val + 1) * m := by ring
              have hC : p.2.val < m := p.2.isLt
              dsimp only [L]; omega⟩
            invFun := fun j => (⟨j.val / m, hdiv_lt j.isLt⟩, ⟨j.val % m, Nat.mod_lt _ hm_pos⟩)
            left_inv := fun p => by
              ext
              · simp only
                rw [mul_comm, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt p.2.isLt, add_zero]
              · simp only
                rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
            right_inv := fun j => by
              ext; simp only
              have := Nat.div_add_mod j.val m; linarith }
        symm
        apply Fintype.sum_equiv e
        intro p
        congr 2
      rw [h1, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro r _
      rw [hx_eval i r.val r.isLt.le, hx_eval i (r.val + 1) r.isLt]
    rw [hsum_split]
    apply Finset.sum_congr rfl
    intro i _
    exact cost.subdiv_sum (plan.wp k i.castSucc) (plan.wp k i.succ) hm_pos

omit [MeasurableSpace Q] [OpensMeasurableSpace Q] [DecidableEq Q] [DecidableEq M] in
/-- Pad every stage's subdivided polygonal chain to a single uniform length `Lmax ≥ 1` while
preserving exact stage costs under `cost`. -/
lemma uniform_subdivision {P : MRMGProblem Q M} (plan : RobustPolygonalPlan P)
    (cost : CostSeminorm Q) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ (Lmax : ℕ) (x : Fin plan.K → Fin (Lmax + 1) → Q),
      (∀ k, x k 0 = plan.wp k 0) ∧
      (∀ k, x k (Fin.last Lmax) = plan.wp k (Fin.last (plan.nSeg k))) ∧
      (∀ k j, ∃ (i : Fin (plan.nSeg k)) (t : ℝ),
        t ∈ Set.Icc (0 : ℝ) 1 ∧
        x k j = (1 - t) • plan.wp k i.castSucc + t • plan.wp k i.succ) ∧
      (∀ k (j : Fin Lmax), ‖x k j.succ - x k j.castSucc‖ ≤ ℓ) ∧
      (∀ k, ∑ j : Fin Lmax, cost.dist (x k j.castSucc) (x k j.succ) =
        ∑ i : Fin (plan.nSeg k), cost.dist (plan.wp k i.castSucc) (plan.wp k i.succ)) := by
  have hsub := fun k => subdivide_stage plan cost k hℓ
  let Lk : Fin plan.K → ℕ := fun k => (hsub k).choose
  let xk : ∀ k : Fin plan.K, Fin (Lk k + 1) → Q := fun k => (hsub k).choose_spec.choose
  have hxk : ∀ k : Fin plan.K,
      0 < Lk k ∧
      xk k 0 = plan.wp k 0 ∧
      xk k (Fin.last (Lk k)) = plan.wp k (Fin.last (plan.nSeg k)) ∧
      (∀ j : Fin (Lk k + 1), ∃ (i : Fin (plan.nSeg k)) (t : ℝ),
        t ∈ Set.Icc (0 : ℝ) 1 ∧
        xk k j = (1 - t) • plan.wp k i.castSucc + t • plan.wp k i.succ) ∧
      (∀ j : Fin (Lk k), ‖xk k j.succ - xk k j.castSucc‖ ≤ ℓ) ∧
      (∑ j : Fin (Lk k), cost.dist (xk k j.castSucc) (xk k j.succ) =
        ∑ i : Fin (plan.nSeg k), cost.dist (plan.wp k i.castSucc) (plan.wp k i.succ)) :=
    fun k => (hsub k).choose_spec.choose_spec
  let Lmax : ℕ := max 1 (Finset.univ.sup Lk)
  have hLmax_ge : ∀ k : Fin plan.K, Lk k ≤ Lmax := fun k =>
    le_trans (Finset.le_sup (f := Lk) (Finset.mem_univ k)) (le_max_right _ _)
  let x : Fin plan.K → Fin (Lmax + 1) → Q := fun k j =>
    xk k ⟨min j.val (Lk k), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  refine ⟨Lmax, x, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    have hidx : (⟨min (0 : ℕ) (Lk k), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ :
        Fin (Lk k + 1)) = 0 := by ext; simp
    simpa [x, hidx] using (hxk k).2.1
  · intro k
    have hidx : (⟨min Lmax (Lk k), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ :
        Fin (Lk k + 1)) = Fin.last (Lk k) := by
      ext; simp [Fin.last, Nat.min_eq_right (hLmax_ge k)]
    simpa [x, Fin.last, hidx] using (hxk k).2.2.1
  · intro k j
    exact (hxk k).2.2.2.1 _
  · intro k j
    by_cases hj : j.val < Lk k
    · let j' : Fin (Lk k) := ⟨j.val, hj⟩
      have h1 : (⟨min j.succ.val (Lk k), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ :
          Fin (Lk k + 1)) = j'.succ := by
        apply Fin.ext; simpa [j'] using Nat.min_eq_left (Nat.succ_le_of_lt hj)
      have h2 : (⟨min j.castSucc.val (Lk k), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ :
          Fin (Lk k + 1)) = j'.castSucc := by
        apply Fin.ext; simpa [j'] using Nat.min_eq_left hj.le
      dsimp only [x]; rw [h1, h2]; exact (hxk k).2.2.2.2.1 j'
    · have hge : Lk k ≤ j.val := Nat.le_of_not_lt hj
      have h1 : min j.succ.val (Lk k) = Lk k := Nat.min_eq_right (le_trans hge (Nat.le_succ _))
      have h2 : min j.castSucc.val (Lk k) = Lk k := Nat.min_eq_right hge
      have heq : x k j.succ = x k j.castSucc := by
        dsimp only [x]; congr 1; apply Fin.ext; dsimp only; rw [h1, h2]
      rw [heq, sub_self, norm_zero]; exact hℓ.le
  · intro k
    rw [← (hxk k).2.2.2.2.2]
    have hsplit :
        ∑ j : Fin Lmax, cost.dist (x k j.castSucc) (x k j.succ) =
        ∑ j ∈ (Finset.univ : Finset (Fin Lmax)).filter (fun j => j.val < Lk k),
          cost.dist (x k j.castSucc) (x k j.succ) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j _ hjNot
      rw [Finset.mem_filter] at hjNot
      have hge : Lk k ≤ j.val := Nat.le_of_not_lt (fun h => hjNot ⟨Finset.mem_univ j, h⟩)
      have h1 : min j.succ.val (Lk k) = Lk k := Nat.min_eq_right (le_trans hge (Nat.le_succ _))
      have h2 : min j.castSucc.val (Lk k) = Lk k := Nat.min_eq_right hge
      have heq : x k j.succ = x k j.castSucc := by
        dsimp only [x]; congr 1; apply Fin.ext; dsimp only; rw [h1, h2]
      rw [heq, cost.dist_self]
    rw [hsplit]
    symm
    apply Finset.sum_nbij
      (fun j : Fin (Lk k) => (⟨j.val, lt_of_lt_of_le j.isLt (hLmax_ge k)⟩ : Fin Lmax))
    · intro j _; simp
    · intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
    · intro j hj
      rw [Finset.mem_coe, Finset.mem_filter] at hj
      exact ⟨⟨j.val, hj.2⟩, Finset.mem_univ _, by ext; rfl⟩
    · intro j _
      dsimp only [x]
      congr 2
      · apply Fin.ext
        simp
      · apply Fin.ext
        simp

private noncomputable def starMilestoneChainOfSubdiv
    (P : MRMGProblem Q M) (cost : CostSeminorm Q)
    (params : RRTParams) (rRewire : ℝ)
    (μQ : Measure Q) (ν : M → Measure Q)
    (plan : RobustPolygonalPlan P) (hsamp : PolygonalSamplingAssumptions P plan μQ ν)
    {ε ℓ ρ : ℝ} (hε : 0 < ε) (hℓ : 0 < ℓ) (hρ : 0 < ρ)
    (hη_ρ : ℓ + 2 * ρ ≤ params.η) (hrew_ρ : ℓ + 2 * ρ ≤ rRewire) (hδ_ρ : ℓ + 3 * ρ ≤ plan.δ)
    (Lmax : ℕ) (x : Fin plan.K → Fin (Lmax + 1) → Q)
    (hx0 : ∀ k, x k 0 = plan.wp k 0)
    (hxLast : ∀ k, x k (Fin.last Lmax) = plan.wp k (Fin.last (plan.nSeg k)))
    (hxOnPath : ∀ k j, ∃ (i : Fin (plan.nSeg k)) (t : ℝ),
      t ∈ Set.Icc (0 : ℝ) 1 ∧ x k j = (1 - t) • plan.wp k i.castSucc + t • plan.wp k i.succ)
    (hxStep : ∀ k (j : Fin Lmax), ‖x k j.succ - x k j.castSucc‖ ≤ ℓ)
    (hxStageCost : ∀ k, ∑ j : Fin Lmax, cost.dist (x k j.castSucc) (x k j.succ) =
      ∑ i : Fin (plan.nSeg k), cost.dist (plan.wp k i.castSucc) (plan.wp k i.succ))
    (herr_total : 2 * cost.lip * ρ * ((plan.K * (Lmax + 1) : ℕ) : ℝ) ≤ ε) :
    StarMilestoneChain P cost params rRewire (plan.totalCost cost + ε) μQ ν := by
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
    intro k j
    dsimp only [inStageCost]
    simp only [Fin.val_succ, Fin.val_castSucc, Finset.sum_range_succ, j.isLt, ↓reduceDIte]
    rfl
  have hinStage_last : ∀ k : Fin plan.K, inStageCost k (Fin.last Lmax) = stageCost k := by
    intro k
    dsimp only [inStageCost, stageCost, Fin.last]
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    simp only [j.isLt, ↓reduceDIte]
    rfl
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
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k _
    simp only [k.isLt, ↓reduceDIte]
    exact hxStageCost k
  have hBallPos : ∀ p ∈ (Finset.univ : Finset (Fin plan.K × Fin (Lmax + 1))),
      0 < μQ (Metric.ball (x p.1 p.2) ρ) := by
    intro p _
    rcases hxOnPath p.1 p.2 with ⟨i, t, ht, hxt⟩
    rw [hxt]
    exact hsamp.hFreeBallPos p.1 i t ht ρ hρ
  have hμMinEx := exists_pos_real_le_finset_opt Finset.univ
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
  let reach : Fin (totalSteps + 1) → Set (RRTStarState Q M) := fun idx =>
    { s | if h : idx.val < totalSteps then
            let k : Fin plan.K := ⟨idx.val / S, hdiv_lt h⟩
            let j : Fin (Lmax + 1) := ⟨idx.val % S, Nat.mod_lt _ hS_pos⟩
            let budget_idx : ℝ :=
              prevStagesCost k.val + inStageCost k j + (idx.val : ℝ) * (2 * cost.lip * ρ)
            ∃ m ∈ plan.U k.castSucc, m ∈ s.base.reached ∧
              ∃ v : Q, (v, m) ∈ s.base.nodes ∧ v ∈ Metric.ball (x k j) ρ ∧
                s.costMap (v, m) ≤ budget_idx
          else
            solvedWithin P (plan.totalCost cost + ε) s }
  refine
    { L := totalSteps
      reach := reach
      pGood := pGood
      hpGood := hpGood_pos
      hInit := ?_
      hMono := ?_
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
      refine ⟨P.mStart, plan.hStartMode, Finset.mem_singleton_self _, P.qStart,
        Finset.mem_singleton_self _, Metric.mem_ball_self hρ, ?_⟩
      simp [initStarState, hprev_zero]
    · simp only [Fin.val_zero, h0, ↓reduceDIte]
      have hK0 : plan.K = 0 := by
        by_contra hne
        exact h0 (Nat.mul_pos (Nat.pos_of_ne_zero hne) hS_pos)
      refine ⟨(P.qStart, P.mStart), Finset.mem_singleton_self _, ?_, ?_⟩
      · apply plan.hTerminal P.mStart
        have h0last : (0 : Fin (plan.K + 1)) = Fin.last plan.K := by
          ext; simp [Fin.last, hK0]
        rw [← h0last]; exact plan.hStartMode
      · have htc : plan.totalCost cost = 0 := by
          unfold RobustPolygonalPlan.totalCost
          have : IsEmpty (Fin plan.K) := by rw [hK0]; exact Fin.isEmpty
          simp
        simp [initStarState, htc, hε.le]
  · intro idx s m q _ hreach
    dsimp only [reach, Set.mem_ofPred_eq] at hreach ⊢
    by_cases hlt : idx.val < totalSteps
    · simp only [hlt, ↓reduceDIte] at hreach ⊢
      rcases hreach with ⟨m', hmU, hmR, v, hvN, hvB, hvC⟩
      refine ⟨m', hmU, ?_, v, ?_, hvB, ?_⟩
      · rw [rrtStarStep_base]; exact reached_subset_rrtStep P params.η s.base m q hmR
      · rw [rrtStarStep_base]; exact nodes_subset_rrtStep P params.η s.base m q hvN
      · exact le_trans (rrtStarStep_cost_le P cost params.η rRewire s m q hvN) hvC
    · simp only [hlt, ↓reduceDIte] at hreach ⊢
      exact solvedWithin_mono_rrtStarStep P cost params.η rRewire _ m q hreach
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
    rcases hreach with ⟨m, hmU, hmR, v, hvN, hvB, hvC⟩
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
        have hj_eq :
            (⟨(idx.val + 1) % S, Nat.mod_lt _ hS_pos⟩ : Fin (Lmax + 1)) = jFin.succ := by
          ext; exact hmod_succ
        rw [hk_eq, hj_eq]
        rcases hxOnPath k jFin.succ with ⟨iSeg, t, ht, hxt⟩
        have hfree : Metric.ball (x k jFin.succ) plan.δ ⊆ P.free m := by
          rw [hxt]; exact plan.hClear k m hmU iSeg t ht
        have hadv := rrtStarStep_advances_ball (cost := cost) hρ hη_ρ hrew_ρ hδ_ρ
          hvN (by rwa [← hj_cast]) hvC (hxStep k jFin) hfree hqRand
        refine ⟨m, hmU, ?_, qRand, hadv.1, hqRand, ?_⟩
        · rw [rrtStarStep_base]; exact reached_subset_rrtStep P params.η s.base m qRand hmR
        · rw [hdiv_succ]
          have hbud :
              prevStagesCost (idx.val / S) + inStageCost k j +
                (idx.val : ℝ) * (2 * cost.lip * ρ) +
                cost.dist (x k jFin.castSucc) (x k jFin.succ) + 2 * cost.lip * ρ =
              prevStagesCost (idx.val / S) + inStageCost k jFin.succ +
                ((idx.val + 1 : ℕ) : ℝ) * (2 * cost.lip * ρ) := by
            rw [hinStage_succ k jFin, ← hj_cast]
            push_cast; ring
          exact le_trans hadv.2 (le_of_eq hbud)
      · left
        calc
          ENNReal.ofReal pGood ≤ ENNReal.ofReal ((1 - params.pTrans) * μMin) :=
            ENNReal.ofReal_le_ofReal (min_le_left _ _)
          _ = ENNReal.ofReal (1 - params.pTrans) * ENNReal.ofReal μMin :=
            ENNReal.ofReal_mul (sub_nonneg.mpr params.hpTrans_lt_one.le)
          _ ≤ ENNReal.ofReal (1 - params.pTrans) * μQ (Metric.ball (x k jFin.succ) ρ) := by
            gcongr; exact hμMin_le k jFin.succ
    · have hrem_eq : idx.val % S = Lmax := by
        have := Nat.mod_lt idx.val hS_pos; omega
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
        have h2ρ : 2 * ρ ≤ params.η := by linarith [hη_ρ, hℓ]
        have h2ρ_rew : 2 * ρ ≤ rRewire := by linarith [hrew_ρ, hℓ]
        have h3ρ : 3 * ρ ≤ plan.δ := by linarith [hδ_ρ, hℓ]
        have htrans := rrtStarStep_advances_transition (cost := cost) hρ h2ρ h2ρ_rew h3ρ
          hvN hvBallEnd hvC hfreeEnd hqBall hm'Next
        have hcost_end :
            prevStagesCost k.val + inStageCost k j + (idx.val : ℝ) * (2 * cost.lip * ρ) +
              2 * cost.lip * ρ =
            prevStagesCost (k.val + 1) + ((idx.val + 1 : ℕ) : ℝ) * (2 * cost.lip * ρ) := by
          rw [hj_last, hinStage_last k, hprev_succ k]
          push_cast; ring
        dsimp only [reach, Set.mem_ofPred_eq]
        simp only [Fin.val_succ]
        by_cases hlt_succ : idx.val + 1 < totalSteps
        · simp only [hlt_succ, ↓reduceDIte]
          have h1 : idx.val + 1 = S * (idx.val / S + 1) := by
            have hdm := Nat.div_add_mod idx.val S
            have hS_def : S = Lmax + 1 := rfl
            rw [Nat.mul_succ]; omega
          have hdiv_succ : (idx.val + 1) / S = idx.val / S + 1 := by
            rw [h1, Nat.mul_div_cancel_left _ hS_pos]
          have hmod_succ : (idx.val + 1) % S = 0 := by
            rw [h1, Nat.mul_mod_right]
          have hk1_lt : k.val + 1 < plan.K := by
            have : (idx.val + 1) / S < plan.K := hdiv_lt hlt_succ
            rwa [hdiv_succ] at this
          let kNext : Fin plan.K := ⟨k.val + 1, hk1_lt⟩
          have hk_eq : (⟨(idx.val + 1) / S, hdiv_lt hlt_succ⟩ : Fin plan.K) = kNext := by
            ext; exact hdiv_succ
          have hj_eq : (⟨(idx.val + 1) % S, Nat.mod_lt _ hS_pos⟩ : Fin (Lmax + 1)) = 0 := by
            ext; exact hmod_succ
          rw [hk_eq, hj_eq, hx0 kNext, hinStage_zero kNext]
          have hchain : plan.wp kNext 0 = plan.wp k (Fin.last (plan.nSeg k)) :=
            plan.hChainPos k.val hk1_lt
          rw [hchain]
          have hkNext_cast : kNext.castSucc = k.succ := by ext; simp [kNext, k]
          rw [hkNext_cast]
          refine ⟨m', hm'U, htrans.2.1, qTrans, htrans.1, hqBall, ?_⟩
          rw [hdiv_succ, add_zero]
          exact le_trans htrans.2.2 (le_of_eq hcost_end)
        · simp only [hlt_succ, ↓reduceDIte]
          have h1 : idx.val + 1 = S * (idx.val / S + 1) := by
            have hdm := Nat.div_add_mod idx.val S
            have hS_def : S = Lmax + 1 := rfl
            rw [Nat.mul_succ]; omega
          have hk_last : k.val + 1 = plan.K := by
            have hle : idx.val / S + 1 ≤ plan.K := k.isLt
            have hge : S * plan.K ≤ S * (idx.val / S + 1) := by
              have hcomm : totalSteps = S * plan.K := mul_comm plan.K S
              omega
            have hge' : plan.K ≤ idx.val / S + 1 := Nat.le_of_mul_le_mul_left hge hS_pos
            exact le_antisymm hle hge'
          have hidx_eq : idx.val + 1 = totalSteps := by omega
          have hk_succ_last : k.succ = Fin.last plan.K := by ext; simp [Fin.last, hk_last]
          rw [hk_succ_last] at hm'U
          refine ⟨(qTrans, m'), htrans.1, plan.hTerminal m' hm'U, ?_⟩
          have hfinal : prevStagesCost (k.val + 1) +
              ((idx.val + 1 : ℕ) : ℝ) * (2 * cost.lip * ρ) ≤ plan.totalCost cost + ε := by
            rw [hk_last, hprev_K, hidx_eq]
            have hcomm : ((totalSteps : ℕ) : ℝ) * (2 * cost.lip * ρ) =
                2 * cost.lip * ρ * ((plan.K * (Lmax + 1) : ℕ) : ℝ) := by
              dsimp only [totalSteps, S]; ring
            linarith [herr_total, hcomm]
          exact le_trans htrans.2.2 (le_trans (le_of_eq hcost_end) hfinal)
      · right
        calc
          ENNReal.ofReal pGood ≤ ENNReal.ofReal (params.pTrans * τ) :=
            ENNReal.ofReal_le_ofReal (min_le_right _ _)
          _ = ENNReal.ofReal params.pTrans * ENNReal.ofReal τ :=
            ENNReal.ofReal_mul params.hpTrans_pos.le
          _ ≤ ENNReal.ofReal params.pTrans * ν m E := by gcongr

/-- **Main Asymptotic Optimality Theorem for Multi-Modal RRT***:
For any `ε > 0`, any `δ`-robustly feasible multi-modal polygonal plan `plan`,
and any positive rewiring radius `rRewire > 0`, the probability that Multi-Modal
RRT* finds a valid collision-free multi-modal path of cost at most
`plan.totalCost cost + ε` within `n` iterations converges to `1` as `n → ∞`. -/
theorem rrtStar_asymptotic_optimality
    (P : MRMGProblem Q M) (cost : CostSeminorm Q)
    (params : RRTParams) (rRewire : ℝ) (hrRewire : 0 < rRewire)
    (μQ : Measure Q) [IsProbabilityMeasure μQ]
    (ν : M → Measure Q) [∀ m, IsProbabilityMeasure (ν m)]
    (plan : RobustPolygonalPlan P) (hsamp : PolygonalSamplingAssumptions P plan μQ ν)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (stepOpStar P cost params rRewire μQ ν)^[n]
        (solvedWithinInd P (plan.totalCost cost + ε)) (initStarState P))
      atTop (nhds 1) := by
  let ℓ : ℝ := min (plan.δ / 4) (min (params.η / 4) (rRewire / 4))
  have hℓ : 0 < ℓ := lt_min (by linarith [plan.hδ])
    (lt_min (by linarith [params.hη]) (by linarith))
  obtain ⟨Lmax, x, hx0, hxLast, hxOnPath, hxStep, hxStageCost⟩ := uniform_subdivision plan cost hℓ
  let totalSteps : ℕ := plan.K * (Lmax + 1)
  let ρ : ℝ := min ℓ (ε / (2 * cost.lip * ((totalSteps + 1 : ℕ) : ℝ)))
  have hρ : 0 < ρ := by
    apply lt_min hℓ
    apply div_pos hε
    have hpos : (0 : ℝ) < ((totalSteps + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have := cost.hlip_pos
    positivity
  have hρ_le_ℓ : ρ ≤ ℓ := min_le_left _ _
  have hη_ρ : ℓ + 2 * ρ ≤ params.η := by
    have : ℓ ≤ params.η / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  have hrew_ρ : ℓ + 2 * ρ ≤ rRewire := by
    have : ℓ ≤ rRewire / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith
  have hδ_ρ : ℓ + 3 * ρ ≤ plan.δ := by
    have : ℓ ≤ plan.δ / 4 := min_le_left _ _
    linarith
  have herr_total : 2 * cost.lip * ρ * ((plan.K * (Lmax + 1) : ℕ) : ℝ) ≤ ε := by
    have hρ_eps : ρ ≤ ε / (2 * cost.lip * ((totalSteps + 1 : ℕ) : ℝ)) := min_le_right _ _
    have hden_pos : 0 < 2 * cost.lip * ((totalSteps + 1 : ℕ) : ℝ) := by
      have : (0 : ℝ) < ((totalSteps + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
      have := cost.hlip_pos; positivity
    have h1 : 2 * cost.lip * ρ * ((totalSteps + 1 : ℕ) : ℝ) ≤ ε := by
      have := (le_div_iff₀ hden_pos).mp hρ_eps
      linarith
    have h2 : ((plan.K * (Lmax + 1) : ℕ) : ℝ) ≤ ((totalSteps + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_succ totalSteps
    have h3 : 0 ≤ 2 * cost.lip * ρ := by have := cost.hlip_pos; positivity
    exact le_trans (mul_le_mul_of_nonneg_left h2 h3) h1
  exact tendsto_one_of_starMilestoneChain P cost params rRewire (plan.totalCost cost + ε) μQ ν
    (starMilestoneChainOfSubdiv P cost params rRewire μQ ν plan hsamp hε hℓ hρ
      hη_ρ hrew_ρ hδ_ρ Lmax x hx0 hxLast hxOnPath hxStep hxStageCost herr_total)

/-- **Asymptotic Optimality Corollary (Convergence to Optimal Cost `cOpt`)**:
If `cOpt` can be approximated arbitrarily closely by `δ`-robustly feasible multi-modal polygonal
plans, then for every `ε > 0`, the probability that Multi-Modal RRT* finds a valid solution of
cost `≤ cOpt + ε` converges to `1`. -/
theorem rrtStar_asymptotic_optimality_infimum
    (P : MRMGProblem Q M) (cost : CostSeminorm Q)
    (params : RRTParams) (rRewire : ℝ) (hrRewire : 0 < rRewire)
    (μQ : Measure Q) [IsProbabilityMeasure μQ]
    (ν : M → Measure Q) [∀ m, IsProbabilityMeasure (ν m)]
    (cOpt : ℝ)
    (hApprox : ∀ ε : ℝ, 0 < ε →
      ∃ (plan : RobustPolygonalPlan P),
        PolygonalSamplingAssumptions P plan μQ ν ∧ plan.totalCost cost ≤ cOpt + ε)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (stepOpStar P cost params rRewire μQ ν)^[n]
        (solvedWithinInd P (cOpt + ε)) (initStarState P))
      atTop (nhds 1) := by
  obtain ⟨plan, hsamp, hcost⟩ := hApprox (ε / 2) (half_pos hε)
  have htend := rrtStar_asymptotic_optimality P cost params rRewire hrRewire μQ ν
    plan hsamp (half_pos hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le htend tendsto_const_nhds ?_ ?_
  · intro n
    have hle : ∀ s, solvedWithinInd P (plan.totalCost cost + ε / 2) s ≤
        solvedWithinInd P (cOpt + ε) s := by
      intro s
      unfold solvedWithinInd starInd
      by_cases h : solvedWithin P (plan.totalCost cost + ε / 2) s
      · rcases h with ⟨x, hx, hterm, hC⟩
        have h' : solvedWithin P (cOpt + ε) s := ⟨x, hx, hterm, by linarith⟩
        simp [h', show solvedWithin P (plan.totalCost cost + ε / 2) s from ⟨x, hx, hterm, hC⟩]
      · simp [h]
    have hmono : ∀ (t : ℕ) (s : RRTStarState Q M), ValidStarState P cost s →
        (stepOpStar P cost params rRewire μQ ν)^[t]
          (solvedWithinInd P (plan.totalCost cost + ε / 2)) s ≤
        (stepOpStar P cost params rRewire μQ ν)^[t]
          (solvedWithinInd P (cOpt + ε)) s := by
      intro t
      induction t with
      | zero => intro s _; exact hle s
      | succ t iht =>
        intro s hs
        simp only [Function.iterate_succ_apply']
        exact stepOpStar_mono_valid P cost params rRewire μQ ν hs (fun s' hs' => iht s' hs')
    exact hmono n (initStarState P) (validStarState_init P cost)
  · intro n
    apply stepOpStar_iter_le_one P cost params rRewire μQ ν _ n (initStarState P)
      (validStarState_init P cost)
    intro s; unfold solvedWithinInd starInd; split_ifs <;> simp

end OptimalityTheorem

end

end Papers.arxiv_2503_03509
