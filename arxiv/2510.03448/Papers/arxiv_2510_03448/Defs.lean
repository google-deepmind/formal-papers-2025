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

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Tactic

/-!
# Inventory System Model for Convex-Cost Industrial Refrigeration

Core definitions for the discrete-time inventory control model with convex ordering costs, zero
holding costs, and nonnegative inventory constraints from Vade Shah, Yohan John, Ethan Freifeld,
Lily Y. Chen, and Jason R. Marden, *Cooling Under Convexity: An Inventory Control Perspective on
Industrial Refrigeration* (`arXiv:2510.03448v1`).

## Main declarations

- **Standing assumptions**:
  - `Papers.arxiv_2510_03448.IsConvexOrderCost`: Assumption 1 (`G : ℝ → ℝ` strictly convex and
    monotone on `[0, ∞)` with `G 0 = 0`, hence strictly increasing and mapping `[0, ∞)` into
    `[0, ∞)`).
  - `Papers.arxiv_2510_03448.DemandModel`: Assumption 2 on a probability space `(Ω, P)`: a family
    of random demands `w : Fin N → Ω → ℝ` with means `μ`, variances `σ² = variance (w k) P`,
    common half-width `Δ ≥ 0`, strictly positive lower support bounds `0 < μ k - Δ`, and
    realizations supported in `[μ k - Δ, μ k + Δ]`.
  - `Papers.arxiv_2510_03448.DemandModel.covMatrix`: the `N × N` covariance matrix `Σ`.
- **State dynamics, policies, and costs**:
  - `Papers.arxiv_2510_03448.buffer`: deterministic precooling buffer `x_{k+1} = x_k + u_k - w_k`,
    with `x_0 = 0` (`buffer_eq_add_sum_sub`).
  - `Papers.arxiv_2510_03448.IsFeasibleOrder`: nonnegative order profile `u : Fin N → ℝ`
    maintaining nonnegative precooling buffer `x_k ≥ 0` for all `k = 1, ..., N`.
  - `Papers.arxiv_2510_03448.totalOrderCost`: cumulative ordering cost `∑ k, G (u k)`.
  - `Papers.arxiv_2510_03448.Policy`: sequence of measurable state-feedback policies
    `π_k : ℝ → ℝ` with `π_k x ≥ 0` on `x ≥ 0`.
  - `Papers.arxiv_2510_03448.Policy.state`, `Papers.arxiv_2510_03448.Policy.order`: closed-loop
    state and order trajectories under a realized demand sequence `w`.
  - `Papers.arxiv_2510_03448.Policy.IsFeasible`: ensures `x_k ≥ 0` for all `k` under every
    admissible demand realization in `∏ k, [μ k - Δ, μ k + Δ]`.
  - `Papers.arxiv_2510_03448.Policy.expectedCost`: expected policy cost
    `J_π(x₀) = ∑ k, ∫ ω, G (π_k (x_k(ω))) ∂P` (Eq. (4)).
  - `Papers.arxiv_2510_03448.optimalExpectedCost`: infimum expected cost `J*(x₀)` over all
    admissible feasible state-feedback policies with integrable period costs.
  - `Papers.arxiv_2510_03448.myopicPolicy`: the myopic policy `π_k^{my}(x) = max 0 (μ_k + Δ - x)`
    (Eq. (5)).
- **Thermodynamic change of variables**:
  - `Papers.arxiv_2510_03448.workOfHeat`: `G = W ∘ H⁻¹` for strictly antitone heat absorption
    `H`.

## Source correspondence

- `acc_draft.tex`:
  - Section II, Eqs. (1)–(3): `buffer`,
    `IsFeasibleOrder`, `totalOrderCost`, `workOfHeat`.
  - Section III, Assumption 1, Assumption 2, Eq. (4), Eq. (5):
    `IsConvexOrderCost`, `DemandModel`, `Policy`, `Policy.expectedCost`, `optimalExpectedCost`,
    `myopicPolicy`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_03448

open Finset MeasureTheory ProbabilityTheory Set

/-! ### 1. Ordering Cost Assumption -/

/-- The ordering cost function `G : ℝ → ℝ` is strictly convex and monotone (increasing) on
`[0, ∞)`, with `G 0 = 0` (hence strictly increasing and mapping `[0, ∞)` into `[0, ∞)`). -/
structure IsConvexOrderCost (G : ℝ → ℝ) : Prop where
  /-- Strict convexity of `G` on `[0, ∞)`. -/
  strictConvexOn : StrictConvexOn ℝ (Ici (0 : ℝ)) G
  /-- Monotonicity of `G` on `[0, ∞)`. -/
  monotoneOn : MonotoneOn G (Ici (0 : ℝ))
  /-- Normalization `G 0 = 0`. -/
  map_zero : G 0 = 0

/-- Equivalence characterizing `IsConvexOrderCost G`. -/
@[simp, grind =]
theorem isConvexOrderCost_iff (G : ℝ → ℝ) :
    IsConvexOrderCost G ↔
      StrictConvexOn ℝ (Ici (0 : ℝ)) G ∧ MonotoneOn G (Ici (0 : ℝ)) ∧ G 0 = 0 :=
  ⟨fun h ↦ ⟨h.strictConvexOn, h.monotoneOn, h.map_zero⟩,
   fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

namespace IsConvexOrderCost

variable {G : ℝ → ℝ}

/-- A convex ordering cost is convex on `[0, ∞)`. -/
theorem convexOn (hG : IsConvexOrderCost G) : ConvexOn ℝ (Ici (0 : ℝ)) G :=
  hG.strictConvexOn.convexOn

/-- A convex ordering cost is strictly monotone on `[0, ∞)`. -/
theorem strictMonoOn (hG : IsConvexOrderCost G) : StrictMonoOn G (Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  have hm_mem : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ Ici (0 : ℝ) := by
    rw [Set.mem_Ici, smul_eq_mul, smul_eq_mul]
    linarith [Set.mem_Ici.mp hx, Set.mem_Ici.mp hy]
  have hxm : x ≤ (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y := by
    rw [smul_eq_mul, smul_eq_mul]
    linarith
  have hle : G x ≤ G ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) :=
    hG.monotoneOn hx hm_mem hxm
  have hlt : G ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) < (1 / 2 : ℝ) • G x + (1 / 2 : ℝ) • G y :=
    hG.strictConvexOn.2 hx hy hxy.ne (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hle hlt
  linarith

/-- A convex ordering cost is nonnegative on `[0, ∞)`. -/
theorem nonneg (hG : IsConvexOrderCost G) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ G x := by
  rw [← hG.map_zero]
  exact hG.monotoneOn (Set.self_mem_Ici) hx hx

/-- A convex ordering cost is continuous on `(0, ∞)`. -/
theorem continuousOn_Ioi (hG : IsConvexOrderCost G) : ContinuousOn G (Ioi (0 : ℝ)) :=
  (hG.convexOn.subset Ioi_subset_Ici_self (convex_Ioi 0)).continuousOn isOpen_Ioi

end IsConvexOrderCost

/-! ### 2. Deterministic Buffer Dynamics and Feasibility -/

/-- Deterministic precooling buffer (inventory level) `x_k` after `k` periods starting from
initial state `x₀`, evolving via `x_{k+1} = x_k + u_k - w_k`. -/
def buffer {N : ℕ} (x₀ : ℝ) (u w : Fin N → ℝ) : Fin (N + 1) → ℝ
  | ⟨0, _⟩ => x₀
  | ⟨k + 1, hk⟩ =>
      buffer x₀ u w ⟨k, Nat.lt_of_succ_lt hk⟩ + u ⟨k, Nat.lt_of_succ_lt_succ hk⟩ -
        w ⟨k, Nat.lt_of_succ_lt_succ hk⟩

@[simp, grind =]
theorem buffer_zero {N : ℕ} (x₀ : ℝ) (u w : Fin N → ℝ) : buffer x₀ u w 0 = x₀ := by
  change buffer x₀ u w ⟨0, Nat.zero_lt_succ N⟩ = x₀
  rw [buffer]

@[simp, grind =]
theorem buffer_succ {N : ℕ} (x₀ : ℝ) (u w : Fin N → ℝ) (k : Fin N) :
    buffer x₀ u w k.succ = buffer x₀ u w k.castSucc + u k - w k := by
  rcases k with ⟨k, hk⟩
  change buffer x₀ u w ⟨k + 1, Nat.succ_lt_succ hk⟩ =
    buffer x₀ u w ⟨k, Nat.lt_succ_of_lt hk⟩ + u ⟨k, hk⟩ - w ⟨k, hk⟩
  rw [buffer]

/-- Definitional characterization of `buffer`. -/
theorem buffer_def {N : ℕ} (x₀ : ℝ) (u w : Fin N → ℝ) :
    buffer x₀ u w 0 = x₀ ∧
      ∀ k : Fin N, buffer x₀ u w k.succ = buffer x₀ u w k.castSucc + u k - w k :=
  ⟨buffer_zero x₀ u w, buffer_succ x₀ u w⟩

/-- Closed-form expression for the precooling buffer `x_m` as `x₀ + ∑_{j < m} (u_j - w_j)`. -/
theorem buffer_eq_add_sum_sub {N : ℕ} (x₀ : ℝ) (u w : Fin N → ℝ) (m : Fin (N + 1)) :
    buffer x₀ u w m =
      x₀ + ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < m.val), (u j - w j) := by
  obtain ⟨m, hm⟩ := m
  induction m with
  | zero =>
    have h0 : (⟨0, hm⟩ : Fin (N + 1)) = 0 := rfl
    rw [h0, buffer_zero]
    simp
  | succ k ih =>
    have hk : k < N := Nat.lt_of_succ_lt_succ hm
    have hprev := ih (Nat.lt_of_succ_lt hm)
    have hstep : (⟨k + 1, hm⟩ : Fin (N + 1)) = (⟨k, hk⟩ : Fin N).succ := rfl
    rw [hstep, buffer_succ]
    change buffer x₀ u w ⟨k, Nat.lt_of_succ_lt hm⟩ + u ⟨k, hk⟩ - w ⟨k, hk⟩ = _
    rw [hprev]
    have hfilt :
        Finset.univ.filter (fun j : Fin N ↦ j.val < k + 1) =
          insert ⟨k, hk⟩ (Finset.univ.filter (fun j : Fin N ↦ j.val < k)) := by
      ext j
      simp [le_iff_lt_or_eq, Fin.ext_iff, or_comm]
    have hnotmem : (⟨k, hk⟩ : Fin N) ∉ Finset.univ.filter (fun j : Fin N ↦ j.val < k) := by
      simp
    change x₀ + (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k), (u j - w j)) +
        u ⟨k, hk⟩ - w ⟨k, hk⟩ =
      x₀ + ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k + 1), (u j - w j)
    rw [hfilt, Finset.sum_insert hnotmem]
    ring

/-- Closed-form expression for `buffer 0 u w k.succ` in terms of `Finset.Iic k`. -/
theorem buffer_zero_succ_eq_sum_Iic {N : ℕ} (u w : Fin N → ℝ) (k : Fin N) :
    buffer 0 u w k.succ = (∑ j ∈ Finset.Iic k, u j) - ∑ j ∈ Finset.Iic k, w j := by
  rw [buffer_eq_add_sum_sub, zero_add, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.val_succ,
    Nat.lt_succ_iff]
  rfl

/-- Feasibility predicate for a deterministic order profile `u` against demands `w` starting from
initial state `x₀ = 0`: nonnegative orders `u_k ≥ 0` and nonnegative cumulative buffer `x_k ≥ 0`
for all `k = 1, ..., N`. -/
def IsFeasibleOrder {N : ℕ} (w u : Fin N → ℝ) : Prop :=
  (∀ k : Fin N, 0 ≤ u k) ∧ ∀ k : Fin N, 0 ≤ buffer 0 u w k.succ

/-- Equivalence characterizing `IsFeasibleOrder` via cumulative demand prefix sums. -/
theorem isFeasibleOrder_iff {N : ℕ} (w u : Fin N → ℝ) :
    IsFeasibleOrder w u ↔
      (∀ k : Fin N, 0 ≤ u k) ∧ ∀ k : Fin N, ∑ j ∈ Finset.Iic k, w j ≤ ∑ j ∈ Finset.Iic k, u j := by
  rw [IsFeasibleOrder]
  refine and_congr_right fun _ ↦ forall_congr' fun k ↦ ?_
  rw [buffer_zero_succ_eq_sum_Iic, sub_nonneg]

/-- Cumulative ordering cost `∑_{k = 0}^{N - 1} G(u_k)` of an order profile `u`. -/
def totalOrderCost {N : ℕ} (G : ℝ → ℝ) (u : Fin N → ℝ) : ℝ :=
  ∑ k : Fin N, G (u k)

/-- Definitional unfolding of `totalOrderCost`. -/
theorem totalOrderCost_def {N : ℕ} (G : ℝ → ℝ) (u : Fin N → ℝ) :
    totalOrderCost G u = ∑ k : Fin N, G (u k) := by
  rw [totalOrderCost]

@[simp, grind =]
theorem totalOrderCost_apply {N : ℕ} (G : ℝ → ℝ) (u : Fin N → ℝ) :
    totalOrderCost G u = ∑ k : Fin N, G (u k) := by
  rw [totalOrderCost]

/-! ### 3. Thermodynamic Change of Variables -/

/-- Work-heat cost function `G(u) = W (H⁻¹(u))` induced by a specific heat absorption inverse
map `Hinv` and specific compressor work map `W`. -/
def workOfHeat (W : ℝ → ℝ) (Hinv : ℝ → ℝ) (u : ℝ) : ℝ :=
  W (Hinv u)

/-- Definitional unfolding of `workOfHeat`. -/
theorem workOfHeat_def (W Hinv : ℝ → ℝ) (u : ℝ) : workOfHeat W Hinv u = W (Hinv u) := by
  rw [workOfHeat]

@[simp, grind =]
theorem workOfHeat_apply (W Hinv : ℝ → ℝ) (u : ℝ) : workOfHeat W Hinv u = W (Hinv u) := by
  rw [workOfHeat]

/-- When `H` and `Hinv` satisfy `Hinv (H p) = p` on `S`, the cumulative compressor work
`∑ k, W (P k)` equals `∑ k, workOfHeat W Hinv (H (P k))`. -/
theorem workOfHeat_comp_eq {N : ℕ} {W H Hinv : ℝ → ℝ} {S : Set ℝ}
    (hinv : ∀ p ∈ S, Hinv (H p) = p) {P : Fin N → ℝ} (hP : ∀ k, P k ∈ S) :
    (∑ k : Fin N, workOfHeat W Hinv (H (P k))) = ∑ k : Fin N, W (P k) := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [workOfHeat_apply, hinv (P k) (hP k)]

/-- Under the change of variables `u_k = H(P_k)` with `H⁻¹(H(p)) = p` on `S` and `P_k ∈ S`,
feasibility of `u` together with `totalOrderCost (W ∘ H⁻¹) u = ∑ W(P_k)` is equivalent to
nonnegativity `0 ≤ H(P_k)` and cumulative heat-absorption sufficiency
`∑_{j ≤ k} w_j ≤ ∑_{j ≤ k} H(P_j)`. -/
theorem isFeasibleOrder_workOfHeat_iff {N : ℕ} {W H Hinv : ℝ → ℝ} {S : Set ℝ}
    (hinv : ∀ p ∈ S, Hinv (H p) = p) {P : Fin N → ℝ} (hP : ∀ k, P k ∈ S) (w : Fin N → ℝ) :
    (IsFeasibleOrder w (fun k ↦ H (P k)) ∧
        totalOrderCost (workOfHeat W Hinv) (fun k ↦ H (P k)) = ∑ k : Fin N, W (P k)) ↔
      ((∀ k : Fin N, 0 ≤ H (P k)) ∧
        ∀ k : Fin N, ∑ j ∈ Finset.Iic k, w j ≤ ∑ j ∈ Finset.Iic k, H (P j)) := by
  rw [totalOrderCost_apply, workOfHeat_comp_eq hinv hP, eq_self_iff_true, and_true,
    isFeasibleOrder_iff]

/-! ### 4. Stochastic Demand Model -/

/-- Bounded-support `N`-period stochastic demand model on a probability space `(Ω, P)`:
demands `w_k` are measurable random variables with means `μ_k`, common half-width `Δ ≥ 0`,
strictly positive lower support bounds `0 < μ_k - Δ`, and realizations supported in
`[μ_k - Δ, μ_k + Δ]`. -/
@[ext]
structure DemandModel (N : ℕ) (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] where
  /-- Random demand `w_k : Ω → ℝ` in period `k`. -/
  demand : Fin N → Ω → ℝ
  /-- Mean demand vector `μ_k = 𝔼[w_k]`. -/
  mean : Fin N → ℝ
  /-- Common half-width `Δ ≥ 0` of the demand support intervals `[μ_k - Δ, μ_k + Δ]`. -/
  delta : ℝ
  /-- Measurability of each period's random demand. -/
  measurable_demand : ∀ k : Fin N, Measurable (demand k)
  /-- Nonnegativity of the support half-width `Δ ≥ 0`. -/
  delta_nonneg : 0 ≤ delta
  /-- Strict positivity of the lower support endpoint `μ_k - Δ > 0`. -/
  mean_sub_delta_pos : ∀ k : Fin N, 0 < mean k - delta
  /-- Each demand has mean `μ_k`. -/
  integral_demand : ∀ k : Fin N, ∫ ω, demand k ω ∂P = mean k
  /-- Each demand takes values in `[μ_k - Δ, μ_k + Δ]`. -/
  demand_mem_Icc : ∀ k : Fin N, ∀ ω : Ω, demand k ω ∈ Icc (mean k - delta) (mean k + delta)

namespace DemandModel

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Variance `σ_k² = Var(w_k)` of demand in period `k`. -/
def var (D : DemandModel N Ω P) (k : Fin N) : ℝ :=
  variance (D.demand k) P

/-- Definitional unfolding of `DemandModel.var`. -/
theorem var_def (D : DemandModel N Ω P) (k : Fin N) :
    D.var k = variance (D.demand k) P := by
  have := D.demand
  rw [var]

/-- The `N × N` covariance matrix `Σ_{ij} = Cov(w_i, w_j)` of the demand vector. -/
def covMatrix (D : DemandModel N Ω P) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ covariance (D.demand i) (D.demand j) P

@[simp, grind =]
theorem covMatrix_apply (D : DemandModel N Ω P) (i j : Fin N) :
    D.covMatrix i j = covariance (D.demand i) (D.demand j) P := by
  have := D.demand
  rw [covMatrix, Matrix.of_apply]

/-- The diagonal entries of the covariance matrix `Σ` equal the period variances `σ_k²`. -/
theorem covMatrix_diag (D : DemandModel N Ω P) (k : Fin N) :
    D.covMatrix k k = D.var k := by
  rw [covMatrix_apply, var_def, covariance_self (D.measurable_demand k).aemeasurable]

/-- Every mean demand `μ_k` is strictly positive. -/
theorem mean_pos (D : DemandModel N Ω P) (k : Fin N) : 0 < D.mean k := by
  linarith [D.mean_sub_delta_pos k, D.delta_nonneg]

/-- Every demand realization is strictly positive. -/
theorem demand_pos (D : DemandModel N Ω P) (k : Fin N) (ω : Ω) : 0 < D.demand k ω :=
  lt_of_lt_of_le (D.mean_sub_delta_pos k) (D.demand_mem_Icc k ω).1

/-- Every period's demand is bounded in norm by `μ_k + Δ`. -/
theorem norm_demand_le (D : DemandModel N Ω P) (k : Fin N) (ω : Ω) :
    ‖D.demand k ω‖ ≤ D.mean k + D.delta := by
  have hmem := D.demand_mem_Icc k ω
  have hpos : 0 ≤ D.demand k ω := (D.demand_pos k ω).le
  rw [Real.norm_of_nonneg hpos]
  exact hmem.2

/-- Each period's demand belongs to `L²(P)`. -/
theorem memLp_two_demand (D : DemandModel N Ω P) (k : Fin N) :
    MemLp (D.demand k) 2 P :=
  MemLp.of_bound (D.measurable_demand k).aestronglyMeasurable (D.mean k + D.delta)
    (ae_of_all P (D.norm_demand_le k))

/-- Each period's demand is integrable under `P`. -/
theorem integrable_demand (D : DemandModel N Ω P) (k : Fin N) :
    Integrable (D.demand k) P :=
  (D.memLp_two_demand k).integrable one_le_two

/-- Centered demand `w_k - μ_k` has zero expectation. -/
theorem integral_demand_sub_mean (D : DemandModel N Ω P) (k : Fin N) :
    ∫ ω, (D.demand k ω - D.mean k) ∂P = 0 := by
  rw [integral_sub (D.integrable_demand k) (integrable_const _), integral_const,
    probReal_univ, one_smul, D.integral_demand k, sub_self]

/-- The variance `D.var k` equals the expectation `∫ ω, (w_k(ω) - μ_k)² ∂P`. -/
theorem var_eq_integral_sq_sub_mean (D : DemandModel N Ω P) (k : Fin N) :
    D.var k = ∫ ω, (D.demand k ω - D.mean k) ^ 2 ∂P := by
  rw [var_def, variance_eq_integral (D.measurable_demand k).aemeasurable]
  simp only [D.integral_demand k]

/-- The squared deviation `(w_k - μ_k)²` is integrable under `P`. -/
theorem integrable_sq_demand_sub_mean (D : DemandModel N Ω P) (k : Fin N) :
    Integrable (fun ω ↦ (D.demand k ω - D.mean k) ^ 2) P := by
  refine Integrable.of_bound
    (((D.measurable_demand k).sub measurable_const).pow_const 2).aestronglyMeasurable
    (D.delta ^ 2) (ae_of_all P fun ω ↦ ?_)
  have hmem := D.demand_mem_Icc k ω
  have habs : |D.demand k ω - D.mean k| ≤ D.delta :=
    abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) habs 2

/-- The set of all demand trajectories lying in the support box `∏ k, [μ_k - Δ, μ_k + Δ]`. -/
def supportBox (D : DemandModel N Ω P) : Set (Fin N → ℝ) :=
  {w | ∀ k : Fin N, w k ∈ Icc (D.mean k - D.delta) (D.mean k + D.delta)}

/-- Membership characterization for `DemandModel.supportBox`. -/
theorem mem_supportBox_iff (D : DemandModel N Ω P) (w : Fin N → ℝ) :
    w ∈ D.supportBox ↔ ∀ k : Fin N, w k ∈ Icc (D.mean k - D.delta) (D.mean k + D.delta) := by
  have := D.mean
  rw [supportBox]; rfl

/-- Every sample path `fun k ↦ D.demand k ω` lies in the support box. -/
theorem samplePath_mem_supportBox (D : DemandModel N Ω P) (ω : Ω) :
    (fun k ↦ D.demand k ω) ∈ D.supportBox :=
  (D.mem_supportBox_iff _).mpr fun k ↦ D.demand_mem_Icc k ω

/-- The mean trajectory lies in the support box. -/
theorem mean_mem_supportBox (D : DemandModel N Ω P) : D.mean ∈ D.supportBox :=
  (D.mem_supportBox_iff _).mpr fun k ↦ ⟨by linarith [D.delta_nonneg], by linarith [D.delta_nonneg]⟩

/-- The worst-case upper endpoint trajectory `μ_k + Δ` lies in the support box. -/
theorem upper_mem_supportBox (D : DemandModel N Ω P) :
    (fun k ↦ D.mean k + D.delta) ∈ D.supportBox :=
  (D.mem_supportBox_iff _).mpr fun k ↦ ⟨by linarith [D.delta_nonneg], le_rfl⟩

end DemandModel

/-! ### 5. State-Feedback Policies, Closed-Loop Dynamics, and Optimal Expected Cost -/

/-- A state-feedback policy `π = (π_0, ..., π_{N-1})` consists of measurable maps
`π_k : ℝ → ℝ` mapping nonnegative inventory states `x_k ≥ 0` to nonnegative order amounts
`u_k = π_k(x_k) ≥ 0`. -/
@[ext]
structure Policy (N : ℕ) where
  /-- Order rule `π_k(x)` in period `k`. -/
  act : Fin N → ℝ → ℝ
  /-- Measurability of each period's control law. -/
  measurable_act : ∀ k : Fin N, Measurable (act k)
  /-- Nonnegative orders on nonnegative states. -/
  nonneg_of_nonneg : ∀ (k : Fin N) {x : ℝ}, 0 ≤ x → 0 ≤ act k x

namespace Policy

variable {N : ℕ}

/-- Closed-loop inventory state `x_k` under policy `π`, initial state `x₀`, and realized demand
trajectory `w : Fin N → ℝ`. -/
def state (π : Policy N) (x₀ : ℝ) (w : Fin N → ℝ) : Fin (N + 1) → ℝ
  | ⟨0, _⟩ => x₀
  | ⟨k + 1, hk⟩ =>
      let prev := π.state x₀ w ⟨k, Nat.lt_of_succ_lt hk⟩
      let idx : Fin N := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      prev + π.act idx prev - w idx

@[simp, grind =]
theorem state_zero (π : Policy N) (x₀ : ℝ) (w : Fin N → ℝ) :
    π.state x₀ w 0 = x₀ := by
  change π.state x₀ w ⟨0, Nat.zero_lt_succ N⟩ = x₀
  rw [state]

@[simp, grind =]
theorem state_succ (π : Policy N) (x₀ : ℝ) (w : Fin N → ℝ) (k : Fin N) :
    π.state x₀ w k.succ =
      π.state x₀ w k.castSucc + π.act k (π.state x₀ w k.castSucc) - w k := by
  rcases k with ⟨k, hk⟩
  change π.state x₀ w ⟨k + 1, Nat.succ_lt_succ hk⟩ =
    π.state x₀ w ⟨k, Nat.lt_succ_of_lt hk⟩ +
      π.act ⟨k, hk⟩ (π.state x₀ w ⟨k, Nat.lt_succ_of_lt hk⟩) - w ⟨k, hk⟩
  rw [state]

/-- Closed-loop order amount `u_k = π_k(x_k)` in period `k` along realized demand `w`. -/
def order (π : Policy N) (x₀ : ℝ) (w : Fin N → ℝ) (k : Fin N) : ℝ :=
  π.act k (π.state x₀ w k.castSucc)

/-- Definitional unfolding of `Policy.order`. -/
theorem order_def (π : Policy N) (x₀ : ℝ) (w : Fin N → ℝ) (k : Fin N) :
    π.order x₀ w k = π.act k (π.state x₀ w k.castSucc) := by
  rw [order]

@[simp, grind =]
theorem order_apply (π : Policy N) (x₀ : ℝ) (w : Fin N → ℝ) (k : Fin N) :
    π.order x₀ w k = π.act k (π.state x₀ w k.castSucc) := by
  rw [order]

/-- The closed-loop state trajectory equals the deterministic buffer generated by the
closed-loop orders `π.order x₀ w`. -/
theorem state_eq_buffer (π : Policy N) (x₀ : ℝ) (w : Fin N → ℝ) :
    π.state x₀ w = buffer x₀ (π.order x₀ w) w := by
  funext ⟨m, hm⟩
  induction m with
  | zero =>
    change π.state x₀ w 0 = buffer x₀ (π.order x₀ w) w 0
    rw [state_zero, buffer_zero]
  | succ k ih =>
    have hk : k < N := Nat.lt_of_succ_lt_succ hm
    have hprev := ih (Nat.lt_of_succ_lt hm)
    change π.state x₀ w (⟨k, hk⟩ : Fin N).succ = buffer x₀ (π.order x₀ w) w (⟨k, hk⟩ : Fin N).succ
    rw [state_succ, buffer_succ, order_apply]
    change π.state x₀ w ⟨k, Nat.lt_of_succ_lt hm⟩ +
        π.act ⟨k, hk⟩ (π.state x₀ w ⟨k, Nat.lt_of_succ_lt hm⟩) - w ⟨k, hk⟩ =
      buffer x₀ (π.order x₀ w) w ⟨k, Nat.lt_of_succ_lt hm⟩ +
        π.act ⟨k, hk⟩ (π.state x₀ w ⟨k, Nat.lt_of_succ_lt hm⟩) - w ⟨k, hk⟩
    rw [hprev]

/-- Measurability of the closed-loop state `ω ↦ π.state x₀ (fun j ↦ D.demand j ω) m`. -/
theorem measurable_state {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (π : Policy N) (D : DemandModel N Ω P) (x₀ : ℝ)
    (m : Fin (N + 1)) :
    Measurable (fun ω ↦ π.state x₀ (fun j ↦ D.demand j ω) m) := by
  obtain ⟨m, hm⟩ := m
  induction m with
  | zero =>
    have h0 : (fun ω ↦ π.state x₀ (fun j ↦ D.demand j ω) ⟨0, hm⟩) = fun _ ↦ x₀ := by
      funext ω; exact π.state_zero x₀ _
    rw [h0]
    exact measurable_const
  | succ k ih =>
    have hk : k < N := Nat.lt_of_succ_lt_succ hm
    have hprev := ih (Nat.lt_of_succ_lt hm)
    have hstep : (fun ω ↦ π.state x₀ (fun j ↦ D.demand j ω) ⟨k + 1, hm⟩) =
        fun ω ↦ π.state x₀ (fun j ↦ D.demand j ω) ⟨k, Nat.lt_of_succ_lt hm⟩ +
          π.act ⟨k, hk⟩ (π.state x₀ (fun j ↦ D.demand j ω) ⟨k, Nat.lt_of_succ_lt hm⟩) -
          D.demand ⟨k, hk⟩ ω := by
      funext ω; exact π.state_succ x₀ _ ⟨k, hk⟩
    rw [hstep]
    exact (hprev.add ((π.measurable_act ⟨k, hk⟩).comp hprev)).sub (D.measurable_demand ⟨k, hk⟩)

/-- Measurability of the closed-loop order `ω ↦ π.order x₀ (fun j ↦ D.demand j ω) k`. -/
theorem measurable_order {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (π : Policy N) (D : DemandModel N Ω P) (x₀ : ℝ) (k : Fin N) :
    Measurable (fun ω ↦ π.order x₀ (fun j ↦ D.demand j ω) k) := by
  have heq : (fun ω ↦ π.order x₀ (fun j ↦ D.demand j ω) k) =
      fun ω ↦ π.act k (π.state x₀ (fun j ↦ D.demand j ω) k.castSucc) := by
    funext ω; rw [order_apply]
  rw [heq]
  exact (π.measurable_act k).comp (π.measurable_state D x₀ k.castSucc)

/-- Realized cumulative ordering cost of policy `π` from initial state `x₀` along demand `w`. -/
def pathCost (π : Policy N) (G : ℝ → ℝ) (x₀ : ℝ) (w : Fin N → ℝ) : ℝ :=
  ∑ k : Fin N, G (π.order x₀ w k)

/-- Definitional unfolding of `Policy.pathCost`. -/
theorem pathCost_def (π : Policy N) (G : ℝ → ℝ) (x₀ : ℝ) (w : Fin N → ℝ) :
    π.pathCost G x₀ w = ∑ k : Fin N, G (π.order x₀ w k) := by
  rw [pathCost]

/-- Expected cost `J_π(x₀ | P) = ∑_{k=0}^{N-1} 𝔼[G(π_k(x_k))]` of policy `π` from initial
state `x₀` under ordering cost `G` and demand model `D`. -/
def expectedCost {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (π : Policy N) (G : ℝ → ℝ) (D : DemandModel N Ω P) (x₀ : ℝ) : ℝ :=
  ∑ k : Fin N, ∫ ω, G (π.order x₀ (fun j ↦ D.demand j ω) k) ∂P

/-- Definitional unfolding of `Policy.expectedCost`. -/
theorem expectedCost_def {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (π : Policy N) (G : ℝ → ℝ) (D : DemandModel N Ω P) (x₀ : ℝ) :
    π.expectedCost G D x₀ = ∑ k : Fin N, ∫ ω, G (π.order x₀ (fun j ↦ D.demand j ω) k) ∂P := by
  have := D.demand
  rw [expectedCost]

/-- A policy `π` is feasible from initial state `x₀ ≥ 0` under demand model `D` if it maintains
a nonnegative inventory level `x_k ≥ 0` for every period `k` and every demand realization in the
support box `∏ j, [μ_j - Δ, μ_j + Δ]`. -/
def IsFeasible {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (π : Policy N) (D : DemandModel N Ω P) (x₀ : ℝ) : Prop :=
  ∀ w ∈ D.supportBox, ∀ m : Fin (N + 1), 0 ≤ π.state x₀ w m

/-- Characterization of `Policy.IsFeasible`. -/
theorem isFeasible_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (π : Policy N) (D : DemandModel N Ω P) (x₀ : ℝ) :
    π.IsFeasible D x₀ ↔ ∀ w ∈ D.supportBox, ∀ m : Fin (N + 1), 0 ≤ π.state x₀ w m := by
  have := D.mean
  rw [IsFeasible]

/-- A feasible policy produces nonnegative orders along every support-box demand realization. -/
theorem IsFeasible.order_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {π : Policy N} {D : DemandModel N Ω P} {x₀ : ℝ}
    (hfeas : π.IsFeasible D x₀) {w : Fin N → ℝ} (hw : w ∈ D.supportBox) (k : Fin N) :
    0 ≤ π.order x₀ w k :=
  π.nonneg_of_nonneg k (hfeas w hw k.castSucc)

/-- When `G` is nonnegative on `[0, ∞)` and `π` is feasible from `x₀`, the expected cost
`π.expectedCost G D x₀` is nonnegative. -/
theorem expectedCost_nonneg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {π : Policy N} {G : ℝ → ℝ} (hG : IsConvexOrderCost G)
    {D : DemandModel N Ω P} {x₀ : ℝ} (hfeas : π.IsFeasible D x₀) :
    0 ≤ π.expectedCost G D x₀ := by
  rw [expectedCost_def]
  refine Finset.sum_nonneg fun k _ ↦ integral_nonneg fun ω ↦ ?_
  exact hG.nonneg (hfeas.order_nonneg (D.samplePath_mem_supportBox ω) k)

/-- Any feasible policy starting from `x₀ = 0` must order at least `μ_0 + Δ` in period `0`,
since `w_0 = μ_0 + Δ` lies in the support box. -/
theorem IsFeasible.order_zero_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {π : Policy N} {D : DemandModel N Ω P}
    (hN : 0 < N) (hfeas : π.IsFeasible D 0) (w : Fin N → ℝ) :
    D.mean ⟨0, hN⟩ + D.delta ≤ π.order 0 w ⟨0, hN⟩ := by
  have hupp := hfeas (fun k ↦ D.mean k + D.delta) D.upper_mem_supportBox
    (⟨0, hN⟩ : Fin N).succ
  rw [state_succ] at hupp
  have h0 : (⟨0, hN⟩ : Fin N).castSucc = 0 := rfl
  rw [h0, state_zero, zero_add] at hupp
  rw [order_apply, h0, state_zero]
  linarith

/-- For any feasible policy starting from `x₀ = 0` and any realized demand `w` in the support box,
the sum of orders across periods `0, ..., N - 1` is at least `∑_k w_k`. -/
theorem IsFeasible.sum_order_ge_sum_demand {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {π : Policy N} {D : DemandModel N Ω P}
    (hfeas : π.IsFeasible D 0) {w : Fin N → ℝ} (hw : w ∈ D.supportBox) :
    (∑ k : Fin N, w k) ≤ ∑ k : Fin N, π.order 0 w k := by
  have hfin := hfeas w hw ⟨N, Nat.lt_succ_self N⟩
  rw [state_eq_buffer, buffer_eq_add_sum_sub, zero_add] at hfin
  have hfilt : Finset.univ.filter (fun j : Fin N ↦ j.val < N) = Finset.univ := by
    ext j; simp
  rw [hfilt, Finset.sum_sub_distrib] at hfin
  linarith

/-- A policy `π*` is optimal (from initial state `x₀`) for `(G, D)` if it is feasible, has
integrable period costs, and achieves expected cost no greater than any other feasible policy
with integrable period costs. -/
def IsOptimal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (πstar : Policy N) (G : ℝ → ℝ) (D : DemandModel N Ω P) (x₀ : ℝ) : Prop :=
  πstar.IsFeasible D x₀ ∧
    (∀ k : Fin N, Integrable (fun ω ↦ G (πstar.order x₀ (fun j ↦ D.demand j ω) k)) P) ∧
    ∀ π : Policy N, π.IsFeasible D x₀ →
      (∀ k : Fin N, Integrable (fun ω ↦ G (π.order x₀ (fun j ↦ D.demand j ω) k)) P) →
      πstar.expectedCost G D x₀ ≤ π.expectedCost G D x₀

/-- Characterization of `Policy.IsOptimal`. -/
theorem isOptimal_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (πstar : Policy N) (G : ℝ → ℝ) (D : DemandModel N Ω P) (x₀ : ℝ) :
    πstar.IsOptimal G D x₀ ↔
      πstar.IsFeasible D x₀ ∧
        (∀ k : Fin N, Integrable (fun ω ↦ G (πstar.order x₀ (fun j ↦ D.demand j ω) k)) P) ∧
        ∀ π : Policy N, π.IsFeasible D x₀ →
          (∀ k : Fin N, Integrable (fun ω ↦ G (π.order x₀ (fun j ↦ D.demand j ω) k)) P) →
          πstar.expectedCost G D x₀ ≤ π.expectedCost G D x₀ := by
  have := D.demand
  rw [IsOptimal]

/-- An optimal policy is feasible. -/
theorem IsOptimal.feasible {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {πstar : Policy N} {G : ℝ → ℝ} {D : DemandModel N Ω P} {x₀ : ℝ}
    (h : πstar.IsOptimal G D x₀) : πstar.IsFeasible D x₀ :=
  ((isOptimal_iff πstar G D x₀).mp h).1

/-- An optimal policy has integrable period costs. -/
theorem IsOptimal.integrable_cost {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {πstar : Policy N} {G : ℝ → ℝ} {D : DemandModel N Ω P} {x₀ : ℝ}
    (h : πstar.IsOptimal G D x₀) (k : Fin N) :
    Integrable (fun ω ↦ G (πstar.order x₀ (fun j ↦ D.demand j ω) k)) P :=
  ((isOptimal_iff πstar G D x₀).mp h).2.1 k

/-- An optimal policy achieves expected cost at most that of any admissible feasible policy. -/
theorem IsOptimal.expectedCost_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {πstar : Policy N} {G : ℝ → ℝ} {D : DemandModel N Ω P} {x₀ : ℝ}
    (h : πstar.IsOptimal G D x₀) {π : Policy N} (hfeas : π.IsFeasible D x₀)
    (hint : ∀ k : Fin N, Integrable (fun ω ↦ G (π.order x₀ (fun j ↦ D.demand j ω) k)) P) :
    πstar.expectedCost G D x₀ ≤ π.expectedCost G D x₀ :=
  ((isOptimal_iff πstar G D x₀).mp h).2.2 π hfeas hint

end Policy

/-- The infimum expected cost `J*(x₀)` over all feasible state-feedback policies `π : Policy N`
with integrable period costs under ordering cost `G` and demand model `D`. -/
def optimalExpectedCost {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (G : ℝ → ℝ) (D : DemandModel N Ω P) (x₀ : ℝ) : ℝ :=
  sInf ((fun π : Policy N ↦ π.expectedCost G D x₀) ''
    {π : Policy N | π.IsFeasible D x₀ ∧
      ∀ k : Fin N, Integrable (fun ω ↦ G (π.order x₀ (fun j ↦ D.demand j ω) k)) P})

/-- Definitional unfolding of `optimalExpectedCost`. -/
theorem optimalExpectedCost_def {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (G : ℝ → ℝ) (D : DemandModel N Ω P) (x₀ : ℝ) :
    optimalExpectedCost G D x₀ =
      sInf ((fun π : Policy N ↦ π.expectedCost G D x₀) ''
        {π : Policy N | π.IsFeasible D x₀ ∧
          ∀ k : Fin N, Integrable (fun ω ↦ G (π.order x₀ (fun j ↦ D.demand j ω) k)) P}) := by
  have := D.demand
  rw [optimalExpectedCost]

/-- Every admissible policy's expected cost is bounded below by `0` when `G` satisfies
`IsConvexOrderCost`, so the admissible cost set is bounded below. -/
theorem bddBelow_admissibleExpectedCost {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : ℝ → ℝ} (hG : IsConvexOrderCost G) (D : DemandModel N Ω P)
    (x₀ : ℝ) :
    BddBelow ((fun π : Policy N ↦ π.expectedCost G D x₀) ''
      {π : Policy N | π.IsFeasible D x₀ ∧
        ∀ k : Fin N, Integrable (fun ω ↦ G (π.order x₀ (fun j ↦ D.demand j ω) k)) P}) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨π, ⟨hfeas, _⟩, rfl⟩
  exact Policy.expectedCost_nonneg hG hfeas

/-- The optimal expected cost is at most the expected cost of any admissible feasible policy. -/
theorem optimalExpectedCost_le {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : ℝ → ℝ} (hG : IsConvexOrderCost G) (D : DemandModel N Ω P)
    {x₀ : ℝ} {π : Policy N} (hfeas : π.IsFeasible D x₀)
    (hint : ∀ k : Fin N, Integrable (fun ω ↦ G (π.order x₀ (fun j ↦ D.demand j ω) k)) P) :
    optimalExpectedCost G D x₀ ≤ π.expectedCost G D x₀ := by
  rw [optimalExpectedCost_def]
  exact csInf_le (bddBelow_admissibleExpectedCost hG D x₀) ⟨π, ⟨hfeas, hint⟩, rfl⟩

/-- If `c` is a lower bound on `π.expectedCost G D x₀` for every admissible feasible policy `π`
and the admissible policy set is nonempty, then `c ≤ optimalExpectedCost G D x₀`. -/
theorem le_optimalExpectedCost {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (G : ℝ → ℝ) (D : DemandModel N Ω P) {x₀ c : ℝ}
    (hne : ∃ π : Policy N, π.IsFeasible D x₀ ∧
      ∀ k : Fin N, Integrable (fun ω ↦ G (π.order x₀ (fun j ↦ D.demand j ω) k)) P)
    (hle : ∀ π : Policy N, π.IsFeasible D x₀ →
      (∀ k : Fin N, Integrable (fun ω ↦ G (π.order x₀ (fun j ↦ D.demand j ω) k)) P) →
      c ≤ π.expectedCost G D x₀) :
    c ≤ optimalExpectedCost G D x₀ := by
  rw [optimalExpectedCost_def]
  obtain ⟨π₀, hfeas₀, hint₀⟩ := hne
  refine le_csInf ⟨π₀.expectedCost G D x₀, π₀, ⟨hfeas₀, hint₀⟩, rfl⟩ ?_
  rintro _ ⟨π, ⟨hfeas, hint⟩, rfl⟩
  exact hle π hfeas hint

/-- Whenever an optimal policy `π*` exists (`π*.IsOptimal G D x₀`), its expected cost equals
`optimalExpectedCost G D x₀`. -/
theorem Policy.IsOptimal.expectedCost_eq {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {πstar : Policy N} {G : ℝ → ℝ}
    (hG : IsConvexOrderCost G) {D : DemandModel N Ω P} {x₀ : ℝ}
    (hopt : πstar.IsOptimal G D x₀) :
    πstar.expectedCost G D x₀ = optimalExpectedCost G D x₀ := by
  refine le_antisymm ?_ (optimalExpectedCost_le hG D hopt.feasible hopt.integrable_cost)
  exact le_optimalExpectedCost G D ⟨πstar, hopt.feasible, hopt.integrable_cost⟩
    fun π hfeas hint ↦ hopt.expectedCost_le hfeas hint

/-! ### 6. Myopic Policy -/

/-- The myopic policy `π_k^{my}(x) = max(0, μ_k + Δ - x)`, which orders the minimum amount
needed to guarantee a nonnegative inventory level after the current period's worst-case demand
`μ_k + Δ`. -/
def myopicPolicy {N : ℕ} (μ : Fin N → ℝ) (Δ : ℝ) : Policy N where
  act k x := max 0 (μ k + Δ - x)
  measurable_act _ :=
    measurable_const.max ((measurable_const.add measurable_const).sub measurable_id)
  nonneg_of_nonneg _ _ _ := le_max_left 0 _

@[simp, grind =]
theorem myopicPolicy_act {N : ℕ} (μ : Fin N → ℝ) (Δ : ℝ) (k : Fin N) (x : ℝ) :
    (myopicPolicy μ Δ).act k x = max 0 (μ k + Δ - x) := by
  rw [myopicPolicy]

end Papers.arxiv_2510_03448
