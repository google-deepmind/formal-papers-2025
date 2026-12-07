module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Vade Shah, Yohan John, Ethan Freifeld,
Lily Y. Chen, and Jason R. Marden, "Cooling Under Convexity: An Inventory Control Perspective
on Industrial Refrigeration", arXiv:2510.03448 (v1), https://arxiv.org/abs/2510.03448.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2510_03448.Deterministic

import Mathlib.Tactic

/-!
# Stochastic Policies: Myopic, Load Shifting Heuristic, and Receding Horizon Heuristic

Closed-form trajectory and expected-cost derivations for the myopic policy (Section III and
Appendix A, Eq. (11)), the load-shifting heuristic (Section V-C, Algorithm 2, Eq. (9), and
Appendix B, Eq. (12)), its full-horizon `LoadShift(μ, Δ, 0)` variant, and the receding horizon
heuristic (Section VI, Algorithm 3) from `arXiv:2510.03448v1`.

## Main declarations

- **Appendix A (Myopic policy)**:
  - `Papers.arxiv_2510_03448.myopicPolicy_state_and_order`,
    `Papers.arxiv_2510_03448.myopicPolicy_feasible`,
    `Papers.arxiv_2510_03448.myopicPolicy_expectedCost_eq` (Eq. (11)).
- **Target-tracking framework (Appendix B)**:
  - `Papers.arxiv_2510_03448.targetLevels`, `Papers.arxiv_2510_03448.targetTrackingPolicy`,
    `Papers.arxiv_2510_03448.targetTrackingPolicy_state_and_order`,
    `Papers.arxiv_2510_03448.targetTrackingPolicy_feasible`,
    `Papers.arxiv_2510_03448.targetTrackingPolicy_expectedCost_eq` (Eq. (12)).
- **Algorithm 2 (`LSH`) and full-horizon variant**:
  - `Papers.arxiv_2510_03448.lshBatch`, `Papers.arxiv_2510_03448.lshTargets`,
    `Papers.arxiv_2510_03448.lshPolicy`, `Papers.arxiv_2510_03448.lshPolicy_feasible`,
    `Papers.arxiv_2510_03448.lshPolicy_expectedCost_eq`.
  - `Papers.arxiv_2510_03448.lshFullTargets`, `Papers.arxiv_2510_03448.lshFullPolicy`,
    `Papers.arxiv_2510_03448.lshFullPolicy_feasible`,
    `Papers.arxiv_2510_03448.lshFullPolicy_expectedCost_eq`.
- **Algorithm 3 (Receding Horizon Heuristic, `RHH`)**:
  - `Papers.arxiv_2510_03448.rhhOrder`, `Papers.arxiv_2510_03448.measurable_rhhOrder`,
    `Papers.arxiv_2510_03448.rhhPolicy`, `Papers.arxiv_2510_03448.myopicPolicy_act_le_rhhOrder`,
    `Papers.arxiv_2510_03448.rhhPolicy_feasible`.

## Source correspondence

- `acc_draft.tex`:
  - Section III & Appendix A (Eq. (11)):
    `myopicPolicy_feasible`, `myopicPolicy_expectedCost_eq`.
  - Section V-C, Algorithm 2, Eq. (9), & Appendix B (Eq. (12)): `lshBatch`, `lshTargets`,
    `lshPolicy`, `lshPolicy_feasible`, `lshPolicy_expectedCost_eq`.
  - Section VI, Algorithm 3: `rhhOrder`, `rhhPolicy`, `rhhPolicy_feasible`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for the distinction
between Algorithm 2 (`lshPolicy`) and `LoadShift(μ, Δ, 0)` (`lshFullPolicy`).
-/

public section

noncomputable section

namespace Papers.arxiv_2510_03448

open Finset MeasureTheory ProbabilityTheory Set

/-! ### 1. Myopic Policy Feasibility and Closed-Form Expected Cost -/

/-- Under any support-box demand realization `w`, the myopic policy from `x₀ = 0` produces states
`x_{k+1} = μ_k + Δ - w_k` and orders `u_0 = μ_0 + Δ`, `u_{k+1} = μ_{k+1} + w_k - μ_k`. -/
theorem myopicPolicy_state_and_order {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (D : DemandModel N Ω P) {w : Fin N → ℝ} (hw : w ∈ D.supportBox) :
    ∀ k : Fin N,
      (myopicPolicy D.mean D.delta).state 0 w k.succ = D.mean k + D.delta - w k ∧
      ((h0 : k.val = 0) →
        (myopicPolicy D.mean D.delta).order 0 w k = D.mean k + D.delta) ∧
      (∀ (hk : 0 < k.val),
        (myopicPolicy D.mean D.delta).order 0 w k =
          D.mean k + w ⟨k.val - 1, by omega⟩ - D.mean ⟨k.val - 1, by omega⟩) := by
  intro ⟨k, hk⟩
  induction k with
  | zero =>
    have h0 : (⟨0, hk⟩ : Fin N).castSucc = 0 := rfl
    have hord : (myopicPolicy D.mean D.delta).order 0 w ⟨0, hk⟩ = D.mean ⟨0, hk⟩ + D.delta := by
      rw [Policy.order_apply, h0, Policy.state_zero, myopicPolicy_act, sub_zero]
      exact max_eq_right (by linarith [D.mean_pos ⟨0, hk⟩, D.delta_nonneg])
    have hst : (myopicPolicy D.mean D.delta).state 0 w (⟨0, hk⟩ : Fin N).succ =
        D.mean ⟨0, hk⟩ + D.delta - w ⟨0, hk⟩ := by
      rw [Policy.state_succ, ← Policy.order_apply, hord, h0, Policy.state_zero, zero_add]
    exact ⟨hst, fun _ ↦ hord, fun hlt ↦ absurd hlt (lt_irrefl 0)⟩
  | succ m ih =>
    have hm : m < N := Nat.lt_of_succ_lt hk
    have hprev := (ih hm).1
    have hcast : (⟨m + 1, hk⟩ : Fin N).castSucc = (⟨m, hm⟩ : Fin N).succ := rfl
    have hw_m := (D.mem_supportBox_iff w).mp hw ⟨m, hm⟩
    have hpos_arg : 0 < D.mean ⟨m + 1, hk⟩ + w ⟨m, hm⟩ - D.mean ⟨m, hm⟩ := by
      linarith [D.mean_sub_delta_pos ⟨m + 1, hk⟩, hw_m.1]
    have hord : (myopicPolicy D.mean D.delta).order 0 w ⟨m + 1, hk⟩ =
        D.mean ⟨m + 1, hk⟩ + w ⟨m, hm⟩ - D.mean ⟨m, hm⟩ := by
      rw [Policy.order_apply, hcast, hprev, myopicPolicy_act]
      have hrew : D.mean ⟨m + 1, hk⟩ + D.delta - (D.mean ⟨m, hm⟩ + D.delta - w ⟨m, hm⟩) =
          D.mean ⟨m + 1, hk⟩ + w ⟨m, hm⟩ - D.mean ⟨m, hm⟩ := by ring
      rw [hrew]
      exact max_eq_right hpos_arg.le
    have hst : (myopicPolicy D.mean D.delta).state 0 w (⟨m + 1, hk⟩ : Fin N).succ =
        D.mean ⟨m + 1, hk⟩ + D.delta - w ⟨m + 1, hk⟩ := by
      rw [Policy.state_succ, ← Policy.order_apply, hord, hcast, hprev]
      ring
    refine ⟨hst, fun h0 ↦ absurd h0 (Nat.succ_ne_zero m), fun _ ↦ ?_⟩
    simpa using hord

/-- The myopic policy is feasible from `x₀ = 0` under a bounded positive demand model. -/
theorem myopicPolicy_feasible {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (D : DemandModel N Ω P) :
    (myopicPolicy D.mean D.delta).IsFeasible D 0 := by
  rw [Policy.isFeasible_iff]
  intro w hw ⟨m, hm⟩
  cases m with
  | zero =>
    change 0 ≤ (myopicPolicy D.mean D.delta).state 0 w 0
    rw [Policy.state_zero]
  | succ k =>
    have hk : k < N := Nat.lt_of_succ_lt_succ hm
    have hst := (myopicPolicy_state_and_order D hw ⟨k, hk⟩).1
    change 0 ≤ (myopicPolicy D.mean D.delta).state 0 w (⟨k, hk⟩ : Fin N).succ
    rw [hst]
    have hwk := ((D.mem_supportBox_iff w).mp hw ⟨k, hk⟩).2
    linarith

/-- Closed-form expected cost of the myopic policy from `x₀ = 0`:
`J_{π^{my}}(0) = G(μ₀ + Δ) + ∑_{k = 1}^{N - 1} 𝔼[G(μ_k + w_{k-1} - μ_{k-1})]`. -/
theorem myopicPolicy_expectedCost_eq {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hN : 0 < N) (G : ℝ → ℝ) (D : DemandModel N Ω P) :
    (myopicPolicy D.mean D.delta).expectedCost G D 0 =
      G (D.mean ⟨0, hN⟩ + D.delta) +
        ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ 0 < k.val),
          ∫ ω, G (D.mean k + D.demand ⟨k.val - 1, by omega⟩ ω -
            D.mean ⟨k.val - 1, by omega⟩) ∂P := by
  rw [Policy.expectedCost_def]
  have hsplit : (Finset.univ : Finset (Fin N)) =
      insert ⟨0, hN⟩ (Finset.univ.filter (fun k : Fin N ↦ 0 < k.val)) := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
    by_cases hk : k.val = 0
    · exact Or.inl (Fin.ext hk)
    · exact Or.inr (Nat.pos_of_ne_zero hk)
  have hnotmem : (⟨0, hN⟩ : Fin N) ∉ Finset.univ.filter (fun k : Fin N ↦ 0 < k.val) := by
    simp
  conv_lhs => rw [hsplit]
  rw [Finset.sum_insert hnotmem]
  congr 1
  · have h0 : ∀ ω : Ω,
        G ((myopicPolicy D.mean D.delta).order 0 (fun j ↦ D.demand j ω) ⟨0, hN⟩) =
          G (D.mean ⟨0, hN⟩ + D.delta) := fun ω ↦ by
      rw [(myopicPolicy_state_and_order D (D.samplePath_mem_supportBox ω) ⟨0, hN⟩).2.1 rfl]
    simp_rw [h0]
    rw [integral_const, probReal_univ, one_smul]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_pos : 0 < k.val := (Finset.mem_filter.mp hk).2
    refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
    dsimp only
    rw [(myopicPolicy_state_and_order D (D.samplePath_mem_supportBox ω) k).2.2 hk_pos]

/-! ### 2. Generic Target-Tracking Heuristic Framework -/

/-- Cumulative target sequence `x'_k = ∑_{j ≤ k} u_j - ∑_{j < k} μ_j` generated by a nominal
order profile `u : Fin N → ℝ` and mean demand vector `μ : Fin N → ℝ`. -/
def targetLevels {N : ℕ} (μ u : Fin N → ℝ) (k : Fin N) : ℝ :=
  (∑ j ∈ Finset.Iic k, u j) - ∑ j ∈ Finset.Iio k, μ j

/-- Definitional unfolding of `targetLevels`. -/
theorem targetLevels_def {N : ℕ} (μ u : Fin N → ℝ) (k : Fin N) :
    targetLevels μ u k = (∑ j ∈ Finset.Iic k, u j) - ∑ j ∈ Finset.Iio k, μ j := by
  rw [targetLevels]

/-- At `k = 0`, `targetLevels μ u 0 = u 0`. -/
theorem targetLevels_zero {N : ℕ} (hN : 0 < N) (μ u : Fin N → ℝ) :
    targetLevels μ u ⟨0, hN⟩ = u ⟨0, hN⟩ := by
  rw [targetLevels_def]
  have h1 : Finset.Iic (⟨0, hN⟩ : Fin N) = {⟨0, hN⟩} := by
    ext j; simp [Fin.le_iff_val_le_val, Fin.ext_iff]
  have h2 : Finset.Iio (⟨0, hN⟩ : Fin N) = ∅ := by
    ext j; simp [Fin.lt_def]
  rw [h1, h2, Finset.sum_singleton, Finset.sum_empty, sub_zero]

/-- Recurrence relation `x'_k = x'_{k-1} + u_k - μ_{k-1}` for `targetLevels`. -/
theorem targetLevels_succ {N : ℕ} (μ u : Fin N → ℝ) {m : ℕ} (hm : m + 1 < N) :
    targetLevels μ u ⟨m + 1, hm⟩ =
      targetLevels μ u ⟨m, Nat.lt_of_succ_lt hm⟩ + u ⟨m + 1, hm⟩ -
        μ ⟨m, Nat.lt_of_succ_lt hm⟩ := by
  rw [targetLevels_def, targetLevels_def]
  have hm' : m < N := Nat.lt_of_succ_lt hm
  have hIic : Finset.Iic (⟨m + 1, hm⟩ : Fin N) =
      insert ⟨m + 1, hm⟩ (Finset.Iic ⟨m, hm'⟩) := by
    ext j
    simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_iff_val_le_val, Fin.ext_iff]
    omega
  have hnotIic : (⟨m + 1, hm⟩ : Fin N) ∉ Finset.Iic (⟨m, hm'⟩ : Fin N) := by
    simp [Fin.le_iff_val_le_val]
  have hIio : Finset.Iio (⟨m + 1, hm⟩ : Fin N) =
      insert ⟨m, hm'⟩ (Finset.Iio ⟨m, hm'⟩) := by
    ext j
    simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff]
    omega
  have hnotIio : (⟨m, hm'⟩ : Fin N) ∉ Finset.Iio (⟨m, hm'⟩ : Fin N) := by simp
  rw [hIic, Finset.sum_insert hnotIic, hIio, Finset.sum_insert hnotIio]
  ring

/-- Target-tracking feedback policy `π_k(x) = max(0, x'_k - x)` induced by a target sequence
`x' : Fin N → ℝ`. -/
def targetTrackingPolicy {N : ℕ} (x' : Fin N → ℝ) : Policy N where
  act k x := max 0 (x' k - x)
  measurable_act _ := measurable_const.max (measurable_const.sub measurable_id)
  nonneg_of_nonneg _ _ _ := le_max_left 0 _

@[simp, grind =]
theorem targetTrackingPolicy_act {N : ℕ} (x' : Fin N → ℝ) (k : Fin N) (x : ℝ) :
    (targetTrackingPolicy x').act k x = max 0 (x' k - x) := by
  rw [targetTrackingPolicy]

/-- For any nominal profile `u : Fin N → ℝ` with `u_k > Δ` for all `k`, the target-tracking
policy produces closed-loop states `x_{k+1} = x'_k - w_k` and orders `u_0` at `k = 0` and
`u_k + w_{k-1} - μ_{k-1}` at `k ≥ 1`. -/
theorem targetTrackingPolicy_state_and_order {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (D : DemandModel N Ω P) {u : Fin N → ℝ}
    (hu_gt : ∀ k : Fin N, D.delta < u k) {w : Fin N → ℝ} (hw : w ∈ D.supportBox) :
    ∀ k : Fin N,
      (targetTrackingPolicy (targetLevels D.mean u)).state 0 w k.succ =
        targetLevels D.mean u k - w k ∧
      ((h0 : k.val = 0) →
        (targetTrackingPolicy (targetLevels D.mean u)).order 0 w k = u k) ∧
      (∀ (hk : 0 < k.val),
        (targetTrackingPolicy (targetLevels D.mean u)).order 0 w k =
          u k + w ⟨k.val - 1, by omega⟩ - D.mean ⟨k.val - 1, by omega⟩) := by
  intro ⟨k, hk⟩
  induction k with
  | zero =>
    have h0 : (⟨0, hk⟩ : Fin N).castSucc = 0 := rfl
    have hord : (targetTrackingPolicy (targetLevels D.mean u)).order 0 w ⟨0, hk⟩ =
        u ⟨0, hk⟩ := by
      rw [Policy.order_apply, h0, Policy.state_zero, targetTrackingPolicy_act, sub_zero,
        targetLevels_zero hk]
      exact max_eq_right (le_trans D.delta_nonneg (hu_gt ⟨0, hk⟩).le)
    have hst : (targetTrackingPolicy (targetLevels D.mean u)).state 0 w (⟨0, hk⟩ : Fin N).succ =
        targetLevels D.mean u ⟨0, hk⟩ - w ⟨0, hk⟩ := by
      rw [Policy.state_succ, ← Policy.order_apply, hord, h0, Policy.state_zero, zero_add,
        targetLevels_zero hk]
    exact ⟨hst, fun _ ↦ hord, fun hlt ↦ absurd hlt (lt_irrefl 0)⟩
  | succ m ih =>
    have hm : m < N := Nat.lt_of_succ_lt hk
    have hprev := (ih hm).1
    have hcast : (⟨m + 1, hk⟩ : Fin N).castSucc = (⟨m, hm⟩ : Fin N).succ := rfl
    have hw_m := ((D.mem_supportBox_iff w).mp hw ⟨m, hm⟩).1
    have hpos_arg : 0 < u ⟨m + 1, hk⟩ + w ⟨m, hm⟩ - D.mean ⟨m, hm⟩ := by
      linarith [hu_gt ⟨m + 1, hk⟩]
    have hord : (targetTrackingPolicy (targetLevels D.mean u)).order 0 w ⟨m + 1, hk⟩ =
        u ⟨m + 1, hk⟩ + w ⟨m, hm⟩ - D.mean ⟨m, hm⟩ := by
      rw [Policy.order_apply, hcast, hprev, targetTrackingPolicy_act, targetLevels_succ D.mean u hk]
      have hrew : targetLevels D.mean u ⟨m, hm⟩ + u ⟨m + 1, hk⟩ - D.mean ⟨m, hm⟩ -
          (targetLevels D.mean u ⟨m, hm⟩ - w ⟨m, hm⟩) =
          u ⟨m + 1, hk⟩ + w ⟨m, hm⟩ - D.mean ⟨m, hm⟩ := by ring
      rw [hrew]
      exact max_eq_right hpos_arg.le
    have hst : (targetTrackingPolicy (targetLevels D.mean u)).state 0 w (⟨m + 1, hk⟩ : Fin N).succ =
        targetLevels D.mean u ⟨m + 1, hk⟩ - w ⟨m + 1, hk⟩ := by
      rw [Policy.state_succ, ← Policy.order_apply, hord, hcast, hprev,
        targetLevels_succ D.mean u hk]
      ring
    refine ⟨hst, fun h0 ↦ absurd h0 (Nat.succ_ne_zero m), fun _ ↦ ?_⟩
    simpa using hord

/-- Feasibility of `targetTrackingPolicy (targetLevels D.mean u)` whenever `u_k > Δ` and
`Δ + ∑_{j ≤ k} μ_j ≤ ∑_{j ≤ k} u_j` for all `k`. -/
theorem targetTrackingPolicy_feasible {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (D : DemandModel N Ω P) {u : Fin N → ℝ}
    (hu_gt : ∀ k : Fin N, D.delta < u k)
    (hu_pref : ∀ k : Fin N, D.delta + ∑ j ∈ Finset.Iic k, D.mean j ≤ ∑ j ∈ Finset.Iic k, u j) :
    (targetTrackingPolicy (targetLevels D.mean u)).IsFeasible D 0 := by
  rw [Policy.isFeasible_iff]
  intro w hw ⟨m, hm⟩
  cases m with
  | zero =>
    change 0 ≤ (targetTrackingPolicy (targetLevels D.mean u)).state 0 w 0
    rw [Policy.state_zero]
  | succ k =>
    have hk : k < N := Nat.lt_of_succ_lt_succ hm
    have hst := (targetTrackingPolicy_state_and_order D hu_gt hw ⟨k, hk⟩).1
    change 0 ≤ (targetTrackingPolicy (targetLevels D.mean u)).state 0 w (⟨k, hk⟩ : Fin N).succ
    rw [hst, targetLevels_def]
    have hIic : Finset.Iic (⟨k, hk⟩ : Fin N) =
        insert ⟨k, hk⟩ (Finset.Iio (⟨k, hk⟩ : Fin N)) := by
      ext j
      simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Iio, Fin.le_iff_val_le_val,
        Fin.lt_def, Fin.ext_iff]
      omega
    have hnot : (⟨k, hk⟩ : Fin N) ∉ Finset.Iio (⟨k, hk⟩ : Fin N) := by simp
    have hpref := hu_pref ⟨k, hk⟩
    have hsum_mean : ∑ j ∈ Finset.Iic (⟨k, hk⟩ : Fin N), D.mean j =
        D.mean ⟨k, hk⟩ + ∑ j ∈ Finset.Iio (⟨k, hk⟩ : Fin N), D.mean j := by
      rw [hIic, Finset.sum_insert hnot]
    rw [hsum_mean] at hpref
    have hwk := ((D.mem_supportBox_iff w).mp hw ⟨k, hk⟩).2
    linarith

/-- Closed-form expected cost of `targetTrackingPolicy` for any nominal profile `u` with
`u_k > Δ`: `J_π(0) = G(u₀) + ∑_{k = 1}^{N - 1} 𝔼[G(u_k + w_{k-1} - μ_{k-1})]`. -/
theorem targetTrackingPolicy_expectedCost_eq {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hN : 0 < N) (G : ℝ → ℝ) (D : DemandModel N Ω P)
    {u : Fin N → ℝ} (hu_gt : ∀ k : Fin N, D.delta < u k) :
    (targetTrackingPolicy (targetLevels D.mean u)).expectedCost G D 0 =
      G (u ⟨0, hN⟩) +
        ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ 0 < k.val),
          ∫ ω, G (u k + D.demand ⟨k.val - 1, by omega⟩ ω -
            D.mean ⟨k.val - 1, by omega⟩) ∂P := by
  rw [Policy.expectedCost_def]
  have hsplit : (Finset.univ : Finset (Fin N)) =
      insert ⟨0, hN⟩ (Finset.univ.filter (fun k : Fin N ↦ 0 < k.val)) := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
    by_cases hk : k.val = 0
    · exact Or.inl (Fin.ext hk)
    · exact Or.inr (Nat.pos_of_ne_zero hk)
  have hnotmem : (⟨0, hN⟩ : Fin N) ∉ Finset.univ.filter (fun k : Fin N ↦ 0 < k.val) := by
    simp
  conv_lhs => rw [hsplit]
  rw [Finset.sum_insert hnotmem]
  congr 1
  · have h0 : ∀ ω : Ω,
        G ((targetTrackingPolicy (targetLevels D.mean u)).order 0
            (fun j ↦ D.demand j ω) ⟨0, hN⟩) = G (u ⟨0, hN⟩) := fun ω ↦ by
      rw [(targetTrackingPolicy_state_and_order D hu_gt
        (D.samplePath_mem_supportBox ω) ⟨0, hN⟩).2.1 rfl]
    simp_rw [h0]
    rw [integral_const, probReal_univ, one_smul]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_pos : 0 < k.val := (Finset.mem_filter.mp hk).2
    refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
    dsimp only
    rw [(targetTrackingPolicy_state_and_order D hu_gt
      (D.samplePath_mem_supportBox ω) k).2.2 hk_pos]

/-! ### 3. Load Shifting Heuristic and Full-Horizon Variant -/

/-- Nominal batch profile of the load-shifting heuristic: sets `u₀ = μ₀ + Δ` and runs
`loadShift μ_{1:N-1} 0 0` on the tail `k = 1, ..., N - 1`. -/
def lshBatch {N : ℕ} (μ : Fin N → ℝ) (Δ : ℝ) : Fin N → ℝ :=
  fun k ↦
    if hk : k.val = 0 then
      μ k + Δ
    else
      loadShift (fun j : Fin (N - 1) ↦ μ ⟨j.val + 1, by omega⟩) 0 0 ⟨k.val - 1, by omega⟩

/-- Definitional unfolding of `lshBatch`. -/
theorem lshBatch_def {N : ℕ} (μ : Fin N → ℝ) (Δ : ℝ) (k : Fin N) :
    lshBatch μ Δ k =
      if hk : k.val = 0 then
        μ k + Δ
      else
        loadShift (fun j : Fin (N - 1) ↦ μ ⟨j.val + 1, by omega⟩) 0 0 ⟨k.val - 1, by omega⟩ := by
  rw [lshBatch]

/-- Target inventory levels `x'_k` returned by the load-shifting heuristic. -/
def lshTargets {N : ℕ} (μ : Fin N → ℝ) (Δ : ℝ) : Fin N → ℝ :=
  targetLevels μ (lshBatch μ Δ)

/-- The Load Shifting Heuristic policy `π^h` defined by `π_k^h(x) = max(0, x'_k - x)`. -/
def lshPolicy {N : ℕ} (μ : Fin N → ℝ) (Δ : ℝ) : Policy N :=
  targetTrackingPolicy (lshTargets μ Δ)

/-- Definitional unfolding of `lshPolicy`. -/
theorem lshPolicy_def {N : ℕ} (μ : Fin N → ℝ) (Δ : ℝ) :
    lshPolicy μ Δ = targetTrackingPolicy (targetLevels μ (lshBatch μ Δ)) := by
  rw [lshPolicy, lshTargets]

/-- Target inventory levels induced directly by `u = loadShift μ Δ 0`. -/
def lshFullTargets {N : ℕ} (μ : Fin N → ℝ) (Δ : ℝ) : Fin N → ℝ :=
  targetLevels μ (loadShift μ Δ 0)

/-- The full-horizon load-shifting heuristic policy `π^{h,full}` tracking `loadShift μ Δ 0`. -/
def lshFullPolicy {N : ℕ} (μ : Fin N → ℝ) (Δ : ℝ) : Policy N :=
  targetTrackingPolicy (lshFullTargets μ Δ)

/-- Definitional unfolding of `lshFullPolicy`. -/
theorem lshFullPolicy_def {N : ℕ} (μ : Fin N → ℝ) (Δ : ℝ) :
    lshFullPolicy μ Δ = targetTrackingPolicy (targetLevels μ (loadShift μ Δ 0)) := by
  rw [lshFullPolicy, lshFullTargets]

/-- Feasibility of the load-shifting heuristic policy `lshPolicy` under a bounded positive demand
model. -/
theorem lshPolicy_feasible {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (D : DemandModel N Ω P) :
    (lshPolicy D.mean D.delta).IsFeasible D 0 := by
  rw [lshPolicy_def]
  refine targetTrackingPolicy_feasible D (fun k ↦ ?_) (fun k ↦ ?_)
  · by_cases hk : k.val = 0
    · simp only [lshBatch_def, hk, ↓reduceDIte]
      linarith [D.mean_pos k]
    · simp only [lshBatch_def, hk, ↓reduceDIte]
      exact lt_loadShift_of_forall_lt
        (fun j ↦ by linarith [D.mean_sub_delta_pos ⟨j.val + 1, by omega⟩]) _
  · have h0N : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
    have hsplit : Finset.Iic k =
        insert ⟨0, h0N⟩ ((Finset.Iic k).filter (fun j : Fin N ↦ 0 < j.val)) := by
      ext j
      simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_filter, Fin.le_iff_val_le_val,
        Fin.ext_iff]
      omega
    have hnot : (⟨0, h0N⟩ : Fin N) ∉ (Finset.Iic k).filter (fun j : Fin N ↦ 0 < j.val) := by
      simp
    rw [hsplit, Finset.sum_insert hnot, Finset.sum_insert hnot]
    have h0val : lshBatch D.mean D.delta ⟨0, h0N⟩ = D.mean ⟨0, h0N⟩ + D.delta := by
      simp [lshBatch_def]
    rw [h0val]
    by_cases hk0 : k.val = 0
    · have hemp : (Finset.Iic k).filter (fun j : Fin N ↦ 0 < j.val) = ∅ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_Iic, Finset.notMem_empty, iff_false,
          Fin.le_iff_val_le_val]
        omega
      rw [hemp, Finset.sum_empty, Finset.sum_empty]
      linarith
    · set μtail : Fin (N - 1) → ℝ := fun j ↦ D.mean ⟨j.val + 1, by omega⟩
      have hfeas_tail := (isFeasibleOrder_iff μtail (loadShift μtail 0 0)).mp
        (loadShift_feasible (fun j ↦ (D.mean_pos ⟨j.val + 1, by omega⟩).le))
      have htail_le := hfeas_tail.2 ⟨k.val - 1, by omega⟩
      have hsum_lsh :
          ∑ j ∈ (Finset.Iic k).filter (fun j : Fin N ↦ 0 < j.val), lshBatch D.mean D.delta j =
            ∑ x ∈ Finset.Iic (⟨k.val - 1, by omega⟩ : Fin (N - 1)), loadShift μtail 0 0 x := by
        refine Finset.sum_bij (fun j hj ↦ (⟨j.val - 1, by
            have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin (N - 1))) ?_ ?_ ?_ ?_
        · intro j hj
          obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
          rw [Finset.mem_Iic, Fin.le_iff_val_le_val] at hj1 ⊢
          dsimp only; omega
        · intro a ha b hb hab
          have ha' : 0 < a.val := (Finset.mem_filter.mp ha).2
          have hb' : 0 < b.val := (Finset.mem_filter.mp hb).2
          have hv : a.val - 1 = b.val - 1 := congrArg Fin.val hab
          exact Fin.ext (by omega)
        · intro x hx
          rw [Finset.mem_Iic, Fin.le_iff_val_le_val] at hx
          dsimp only at hx
          refine ⟨⟨x.val + 1, by omega⟩, ?_, Fin.ext (by simp)⟩
          simp only [Finset.mem_filter, Finset.mem_Iic, Fin.le_iff_val_le_val]
          exact ⟨by omega, by omega⟩
        · intro j hj
          have hne : j.val ≠ 0 := (Finset.mem_filter.mp hj).2.ne'
          simp only [lshBatch_def, hne, ↓reduceDIte, μtail]
      have hsum_mean :
          ∑ j ∈ (Finset.Iic k).filter (fun j : Fin N ↦ 0 < j.val), D.mean j =
            ∑ x ∈ Finset.Iic (⟨k.val - 1, by omega⟩ : Fin (N - 1)), μtail x := by
        refine Finset.sum_bij (fun j hj ↦ (⟨j.val - 1, by
            have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin (N - 1))) ?_ ?_ ?_ ?_
        · intro j hj
          obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
          rw [Finset.mem_Iic, Fin.le_iff_val_le_val] at hj1 ⊢
          dsimp only; omega
        · intro a ha b hb hab
          have ha' : 0 < a.val := (Finset.mem_filter.mp ha).2
          have hb' : 0 < b.val := (Finset.mem_filter.mp hb).2
          have hv : a.val - 1 = b.val - 1 := congrArg Fin.val hab
          exact Fin.ext (by omega)
        · intro x hx
          rw [Finset.mem_Iic, Fin.le_iff_val_le_val] at hx
          dsimp only at hx
          refine ⟨⟨x.val + 1, by omega⟩, ?_, Fin.ext (by simp)⟩
          simp only [Finset.mem_filter, Finset.mem_Iic, Fin.le_iff_val_le_val]
          exact ⟨by omega, by omega⟩
        · intro j hj
          have hpos : 0 < j.val := (Finset.mem_filter.mp hj).2
          simp only [μtail]
          congr 1
          exact Fin.ext (by dsimp only; omega)
      rw [hsum_lsh, hsum_mean]
      linarith

/-- Closed-form expected cost for the load-shifting heuristic `lshPolicy`. -/
theorem lshPolicy_expectedCost_eq {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hN : 0 < N) (G : ℝ → ℝ) (D : DemandModel N Ω P) :
    (lshPolicy D.mean D.delta).expectedCost G D 0 =
      G (D.mean ⟨0, hN⟩ + D.delta) +
        ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ 0 < k.val),
          ∫ ω, G (lshBatch D.mean D.delta k + D.demand ⟨k.val - 1, by omega⟩ ω -
            D.mean ⟨k.val - 1, by omega⟩) ∂P := by
  have hu_gt : ∀ k : Fin N, D.delta < lshBatch D.mean D.delta k := by
    intro k
    by_cases hk : k.val = 0
    · simp only [lshBatch_def, hk, ↓reduceDIte]; linarith [D.mean_pos k]
    · simp only [lshBatch_def, hk, ↓reduceDIte]
      exact lt_loadShift_of_forall_lt
        (fun j ↦ by linarith [D.mean_sub_delta_pos ⟨j.val + 1, by omega⟩]) _
  have h := targetTrackingPolicy_expectedCost_eq hN G D hu_gt
  have h0 : lshBatch D.mean D.delta ⟨0, hN⟩ = D.mean ⟨0, hN⟩ + D.delta := by simp [lshBatch_def]
  rw [lshPolicy_def, h, h0]

/-- Feasibility of the full-horizon load-shifting heuristic `lshFullPolicy` under a bounded
positive demand model. -/
theorem lshFullPolicy_feasible {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (D : DemandModel N Ω P) :
    (lshFullPolicy D.mean D.delta).IsFeasible D 0 := by
  rw [lshFullPolicy_def]
  exact targetTrackingPolicy_feasible D
    (lt_loadShift_delta_of_forall_lt D.delta_nonneg
      (fun k ↦ by linarith [D.mean_sub_delta_pos k]))
    (loadShift_delta_prefix_ge D.mean D.delta)

/-- Closed-form expected cost for `lshFullPolicy` tracking `u = loadShift μ Δ 0`. -/
theorem lshFullPolicy_expectedCost_eq {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hN : 0 < N) (G : ℝ → ℝ) (D : DemandModel N Ω P) :
    (lshFullPolicy D.mean D.delta).expectedCost G D 0 =
      G (loadShift D.mean D.delta 0 ⟨0, hN⟩) +
        ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ 0 < k.val),
          ∫ ω, G (loadShift D.mean D.delta 0 k + D.demand ⟨k.val - 1, by omega⟩ ω -
            D.mean ⟨k.val - 1, by omega⟩) ∂P := by
  rw [lshFullPolicy_def]
  exact targetTrackingPolicy_expectedCost_eq hN G D
    (lt_loadShift_delta_of_forall_lt D.delta_nonneg
      (fun k ↦ by linarith [D.mean_sub_delta_pos k]))

/-! ### 4. Receding Horizon Heuristic -/

/-- First control action returned by the receding horizon heuristic `RHH(μ_{k:N-1}, Δ, x_k)`:
runs `loadShift μ_{k:N-1} Δ x_k` on the remaining horizon `{k, ..., N - 1}` and returns the first
entry clamped to `[0, ∞)`. -/
def rhhOrder {N : ℕ} (μ : Fin N → ℝ) (Δ : ℝ) (k : Fin N) (x : ℝ) : ℝ :=
  max 0 (loadShift (fun j : Fin (N - k.val) ↦ μ ⟨k.val + j.val, by omega⟩) Δ x
    ⟨0, Nat.sub_pos_of_lt k.isLt⟩)

/-- Definitional unfolding of `rhhOrder`. -/
theorem rhhOrder_def {N : ℕ} (μ : Fin N → ℝ) (Δ : ℝ) (k : Fin N) (x : ℝ) :
    rhhOrder μ Δ k x =
      max 0 (loadShift (fun j : Fin (N - k.val) ↦ μ ⟨k.val + j.val, by omega⟩) Δ x
        ⟨0, Nat.sub_pos_of_lt k.isLt⟩) := by
  rw [rhhOrder]

/-- Measurability of `x ↦ rhhOrder μ Δ k x` (continuous as a finite maximum of affine functions
in `x`, composed with `max 0`). -/
theorem measurable_rhhOrder {N : ℕ} (μ : Fin N → ℝ) (Δ : ℝ) (k : Fin N) :
    Measurable (rhhOrder μ Δ k) := by
  have hcont : Continuous (rhhOrder μ Δ k) := by
    set w' := shiftDemand (fun j : Fin (N - k.val) ↦ μ ⟨k.val + j.val, by omega⟩) Δ
    have hpos : 0 < N - k.val := Nat.sub_pos_of_lt k.isLt
    have hfun : rhhOrder μ Δ k = fun x ↦ max 0 (maxBlockAvg w' x 0 hpos) := by
      funext x
      rw [rhhOrder_def, loadShift_def, loadShiftFrom_zero_apply_zero w' x hpos]
    rw [hfun]
    have hne : (validEnds (N - k.val) 0).Nonempty := validEnds_nonempty hpos
    have hmax_cont : Continuous (fun x ↦ maxBlockAvg w' x 0 hpos) := by
      have heq : (fun x ↦ maxBlockAvg w' x 0 hpos) =
          fun x ↦ (validEnds (N - k.val) 0).sup' hne (fun m ↦ blockAvg w' x 0 m) := by
        funext x
        rw [maxBlockAvg_def, Finset.max'_eq_sup', Finset.sup'_image]
        rfl
      rw [heq]
      have hpoint : ∀ s : Finset ℕ, ∀ hs : s.Nonempty,
          Continuous (fun x ↦ s.sup' hs (fun m ↦ blockAvg w' x 0 m)) := by
        intro s hs
        induction s using Finset.cons_induction with
        | empty => exact absurd hs Finset.not_nonempty_empty
        | cons a s ha ih =>
          by_cases hse : s.Nonempty
          · have hsplit : (fun x ↦ (Finset.cons a s ha).sup' hs (fun m ↦ blockAvg w' x 0 m)) =
                fun x ↦ max (blockAvg w' x 0 a) (s.sup' hse (fun m ↦ blockAvg w' x 0 m)) := by
              funext x; exact Finset.sup'_cons hse _
            rw [hsplit]
            have ha_cont : Continuous (fun x ↦ blockAvg w' x 0 a) := by
              simp only [blockAvg_def]; fun_prop
            exact ha_cont.max (ih hse)
          · rw [Finset.not_nonempty_iff_eq_empty] at hse
            subst hse
            have hsing : (fun x ↦ (Finset.cons a ∅ ha).sup' hs (fun m ↦ blockAvg w' x 0 m)) =
                fun x ↦ blockAvg w' x 0 a := by
              funext x; simp
            rw [hsing]
            simp only [blockAvg_def]; fun_prop
      exact hpoint (validEnds (N - k.val) 0) hne
    exact continuous_const.max hmax_cont
  exact hcont.measurable

/-- Receding Horizon Heuristic (`RHH`) packaged as a state-feedback `Policy N`. -/
def rhhPolicy {N : ℕ} (μ : Fin N → ℝ) (Δ : ℝ) : Policy N where
  act := rhhOrder μ Δ
  measurable_act := measurable_rhhOrder μ Δ
  nonneg_of_nonneg k _ _ := by rw [rhhOrder_def]; exact le_max_left 0 _

/-- In every period `k` and state `x`, the receding horizon heuristic `rhhOrder` orders at least
as much as the myopic policy `myopicPolicy`. -/
theorem myopicPolicy_act_le_rhhOrder {N : ℕ} (μ : Fin N → ℝ) (Δ : ℝ) (k : Fin N) (x : ℝ) :
    (myopicPolicy μ Δ).act k x ≤ rhhOrder μ Δ k x := by
  rw [myopicPolicy_act, rhhOrder_def]
  refine max_le_max_left 0 ?_
  set μ' : Fin (N - k.val) → ℝ := fun j ↦ μ ⟨k.val + j.val, by omega⟩
  set w' := shiftDemand μ' Δ
  have hpos : 0 < N - k.val := Nat.sub_pos_of_lt k.isLt
  rw [loadShift_def, loadShiftFrom_zero_apply_zero w' x hpos, ← blockAvg_bestEnd_eq_max w' x hpos]
  have h1 : blockAvg w' x 0 1 = μ k + Δ - x := by
    rw [blockAvg_def, rangeSum_def]
    have hfilt :
        Finset.univ.filter (fun i : Fin (N - k.val) ↦ 0 ≤ i.val ∧ i.val < 1) = {⟨0, hpos⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hfilt, Finset.sum_singleton]
    have h0 : w' ⟨0, hpos⟩ = μ k + Δ := by
      simp only [w', shiftDemand_apply_zero hpos μ' Δ, μ']
      congr 1
    rw [h0]
    norm_num
  rw [← h1]
  exact blockAvg_le_bestEnd w' x hpos (by omega) (by omega)

/-- Feasibility of the receding horizon heuristic `rhhPolicy` from `x₀ = 0` under a bounded
positive demand model. -/
theorem rhhPolicy_feasible {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (D : DemandModel N Ω P) :
    (rhhPolicy D.mean D.delta).IsFeasible D 0 := by
  rw [Policy.isFeasible_iff]
  intro w hw ⟨m, hm⟩
  induction m with
  | zero =>
    change 0 ≤ (rhhPolicy D.mean D.delta).state 0 w 0
    rw [Policy.state_zero]
  | succ k _ =>
    have hk : k < N := Nat.lt_of_succ_lt_succ hm
    change 0 ≤ (rhhPolicy D.mean D.delta).state 0 w (⟨k, hk⟩ : Fin N).succ
    rw [Policy.state_succ]
    set x := (rhhPolicy D.mean D.delta).state 0 w (⟨k, hk⟩ : Fin N).castSucc
    have hord := myopicPolicy_act_le_rhhOrder D.mean D.delta ⟨k, hk⟩ x
    rw [myopicPolicy_act] at hord
    have hmy : D.mean ⟨k, hk⟩ + D.delta - x ≤ rhhOrder D.mean D.delta ⟨k, hk⟩ x :=
      le_trans (le_max_right 0 _) hord
    have hwk : w ⟨k, hk⟩ ≤ D.mean ⟨k, hk⟩ + D.delta :=
      ((D.mem_supportBox_iff w).mp hw ⟨k, hk⟩).2
    change 0 ≤ x + rhhOrder D.mean D.delta ⟨k, hk⟩ x - w ⟨k, hk⟩
    linarith

end Papers.arxiv_2510_03448
