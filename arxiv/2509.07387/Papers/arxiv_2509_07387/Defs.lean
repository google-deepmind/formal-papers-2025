module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Liu, Tianchun Li, Mengshi Lu, Pengyi
   Shi, "Dynamic Redeployment of Nurses Across Hospitals: A Sample Robust Optimization
   Approach", arXiv:2509.07387, https://arxiv.org/abs/2509.07387v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions, Costs, and Policy Feasibility (`arXiv:2509.07387`, Section 3)

Core data structures, schedules, secondment windows, cost functions, and non-anticipative policy
feasibility for Section 3 of Wei Liu, Tianchun Li, Mengshi Lu, and
Pengyi Shi, *Dynamic Redeployment of Nurses Across Hospitals: A Sample Robust Optimization
Approach* (`arXiv:2509.07387`,
`Nurse_transshipment_problem_2.tex`):

1. **Network specification and secondments (`NetworkSpec`)**: hospital capacities `K^i`, minimum
   stays `ω^{ij}`, remaining-horizon truncated secondment `effectiveStay` (`μ^{ij}(t)`), and
   maximum stay `maxMinStay`.
2. **Demand support, active-secondment windows, and schedule feasibility**: nonnegative demand
   matrices `DemandMatrix` / `IsNonnegDemand`, transfer schedules `TransferSchedule`, active
   windows `activeWindow` / `pastActiveWindow`, active outbound/inbound staffing flows `activeOut` /
   `activeIn`, planned feasibility `IsPlannedFeasible` (including equivalence with the past-window
   bound Eq. (9)), and deployment feasibility `IsDeployFeasible`.
3. **Imbalance, costs, and multi-stage policies**: demand-staffing imbalance
`staffingImbalance`, planned/emergency/cancellation/shortage costs,
   non-anticipativity (`DemandPrefixEq`, `IsNonanticipative`, `IsPolicyFeasible`), stochastic
   objective `stochasticObj`, and zero-transfer baseline feasibility.

## Main declarations

- `Papers.arxiv_2509_07387.NetworkSpec`, `Papers.arxiv_2509_07387.effectiveStay`,
  `Papers.arxiv_2509_07387.maxMinStay`, `Papers.arxiv_2509_07387.DemandMatrix`,
  `Papers.arxiv_2509_07387.IsNonnegDemand`, `Papers.arxiv_2509_07387.TransferSchedule`.
- `Papers.arxiv_2509_07387.activeWindow`, `Papers.arxiv_2509_07387.pastActiveWindow`,
  `Papers.arxiv_2509_07387.activeOut`, `Papers.arxiv_2509_07387.activeIn`,
  `Papers.arxiv_2509_07387.IsPlannedFeasible`, `Papers.arxiv_2509_07387.IsDeployFeasible`,
  `Papers.arxiv_2509_07387.isPlannedFeasible_iff_past_cap`.
- `Papers.arxiv_2509_07387.staffingImbalance`, `Papers.arxiv_2509_07387.plannedUnitCost`,
  `Papers.arxiv_2509_07387.emergencyUnitCost`, `Papers.arxiv_2509_07387.cancelAdjUnitCost`,
  `Papers.arxiv_2509_07387.dailyPlannedCost`, `Papers.arxiv_2509_07387.plannedCost`,
  `Papers.arxiv_2509_07387.dailyDeployCost`, `Papers.arxiv_2509_07387.deployCost`,
  `Papers.arxiv_2509_07387.totalCost`.
- `Papers.arxiv_2509_07387.DemandPrefixEq`, `Papers.arxiv_2509_07387.IsNonanticipative`,
  `Papers.arxiv_2509_07387.IsPolicyFeasible`, `Papers.arxiv_2509_07387.stochasticObj`,
  `Papers.arxiv_2509_07387.zeroPlanned_isPlannedFeasible`,
  `Papers.arxiv_2509_07387.zeroPolicy_isPolicyFeasible`.

## Source correspondence

- `Nurse_transshipment_problem_2.tex`, Section 3:
  - Support $\Xi$ (L485–486): `DemandMatrix`, `IsNonnegDemand`.
  - Effective stay $\mu^{ij}(t) = \omega^{ij} \wedge (T - t + 1)$ (L655): `effectiveStay`.
  - Planned cost $c_t^p$, deployment cost $c_t^d$, imbalance $\delta_t^i$ (L663–718):
    `plannedCost`, `dailyDeployCost`, `deployCost`, `staffingImbalance`.
  - Outer on-call capacity constraint Eq. (9) (L763):
    `isPlannedFeasible_iff_past_cap`.
  - Multi-stage stochastic optimization Eq. (16) (L946–956): `IsNonanticipative`,
    `IsPolicyFeasible`, `stochasticObj`.

## Formalization Notes

- For `minStay i j = 0`, the active window `((t + 1) - 0 + 1)..(t + 1)` is empty (`t + 2 > t + 1`),
  so day-`t` transfers are absent from `activeOut` whereas Eq. (9) explicitly
  keeps `∑ j, a_t^{ij}` on the left-hand side; in the paper's intended regime `1 ≤ minStay i j`,
  both coincide identically (`isPlannedFeasible_iff_past_cap`).

Zero `sorry`s, standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2509_07387

/-! ### 1. Network Specification and Effective Secondment Duration -/

/-- Core network and cost specification for the multi-hospital dynamic nurse redeployment problem
over `L` hospitals and horizon `T` (with 0-based indices `Fin L` and `Fin T`). -/
@[ext]
structure NetworkSpec (L T : ℕ) where
  /-- Initial nurse capacity `K^i` at hospital `i`. -/
  capacity : Fin L → ℝ
  /-- Minimum required secondment duration `ω^{ij}` from hospital `i` to hospital `j`. -/
  minStay : Fin L → Fin L → ℕ
  /-- Daily payment premium `p` for working at a non-home hospital. -/
  dailyPremium : ℝ
  /-- One-time travel bonus `τ^{ij}` from hospital `i` to hospital `j`. -/
  travelBonus : Fin L → Fin L → ℝ
  /-- Emergency wage multiplier `θ_t` on day `t`. -/
  emergencyMult : Fin T → ℝ
  /-- Cancellation fee fraction `η` on a canceled planned transfer (`η - 1` adjustment). -/
  cancelFee : ℝ
  /-- Unit nurse shortage penalty `s_t^i` at hospital `i` on day `t`. -/
  shortageCost : Fin T → Fin L → ℝ

section EffectiveStay

variable {L T : ℕ}

/-- Remaining-horizon truncated secondment duration `μ^{ij}(t) = ω^{ij} ∧ (T - t)` on 0-based
day `t : Fin T` (corresponding to `ω^{ij} ∧ (T - (t + 1) + 1)` in 1-based indexing). -/
@[expose] def effectiveStay (spec : NetworkSpec L T) (i j : Fin L) (t : Fin T) : ℕ :=
  min (spec.minStay i j) (T - t.1)

/-- Definitional unfolding lemma for `effectiveStay`. -/
lemma effectiveStay_def (spec : NetworkSpec L T) (i j : Fin L) (t : Fin T) :
    effectiveStay spec i j t = min (spec.minStay i j) (T - t.1) := rfl

/-- On every day `t`, `effectiveStay spec i j t ≤ T - t.1`. -/
lemma effectiveStay_le_rem (spec : NetworkSpec L T) (i j : Fin L) (t : Fin T) :
    effectiveStay spec i j t ≤ T - t.1 :=
  min_le_right (spec.minStay i j) (T - t.1)

/-- On every day `t`, `effectiveStay spec i j t ≤ spec.minStay i j`. -/
lemma effectiveStay_le_minStay (spec : NetworkSpec L T) (i j : Fin L) (t : Fin T) :
    effectiveStay spec i j t ≤ spec.minStay i j :=
  min_le_left (spec.minStay i j) (T - t.1)

/-- Whenever `1 ≤ spec.minStay i j`, `effectiveStay` is at least `1`. -/
lemma one_le_effectiveStay (spec : NetworkSpec L T) {i j : Fin L}
    (hω : 1 ≤ spec.minStay i j) (t : Fin T) :
    1 ≤ effectiveStay spec i j t := by
  rw [effectiveStay_def spec]
  exact le_min hω (Nat.sub_pos_of_lt t.isLt)

/-- Maximum nominal secondment stay `ω = max_{i,j} ω^{ij}` (`0` if `L = 0`). -/
@[expose] def maxMinStay (spec : NetworkSpec L T) : ℕ :=
  Finset.univ.sup fun p : Fin L × Fin L ↦ spec.minStay p.1 p.2

/-- Definitional unfolding lemma for `maxMinStay`. -/
lemma maxMinStay_def (spec : NetworkSpec L T) :
    maxMinStay spec = Finset.univ.sup fun p : Fin L × Fin L ↦ spec.minStay p.1 p.2 := rfl

/-- Every pairwise minimum stay is bounded above by `maxMinStay spec`. -/
lemma minStay_le_maxMinStay (spec : NetworkSpec L T) (i j : Fin L) :
    spec.minStay i j ≤ maxMinStay spec :=
  Finset.le_sup (f := fun p : Fin L × Fin L ↦ spec.minStay p.1 p.2) (Finset.mem_univ (i, j))

end EffectiveStay

/-! ### 2. Demand Support, Active Secondment Windows, and Feasibility -/

/-- Matrix of daily nurse demands `ξ_t^i` across `T` days and `L` hospitals. -/
abbrev DemandMatrix (L T : ℕ) : Type := Fin T → Fin L → ℝ

/-- Demand support set `Ξ = {ξ ∈ ℝ^{T × L} | ∀ t i, 0 ≤ ξ t i}`. -/
@[expose] def IsNonnegDemand {L T : ℕ} (ξ : DemandMatrix L T) : Prop :=
  ∀ t i, 0 ≤ ξ t i

/-- Definitional unfolding lemma for `IsNonnegDemand`. -/
lemma isNonnegDemand_def {L T : ℕ} (ξ : DemandMatrix L T) :
    IsNonnegDemand ξ = ∀ t i, 0 ≤ ξ t i := rfl

@[grind =]
lemma isNonnegDemand_iff {L T : ℕ} {ξ : DemandMatrix L T} :
    IsNonnegDemand ξ ↔ ∀ t i, 0 ≤ ξ t i := Iff.rfl

/-- Nurse transfer schedule indexed by day `t : Fin T`, origin `i : Fin L`, and destination
`j : Fin L`. -/
abbrev TransferSchedule (L T : ℕ) : Type := Fin T → Fin L → Fin L → ℝ

section ActiveWindow

variable {T : ℕ}

/-- Active secondment departure days `k ≤ t` whose nurses remain on secondment through day `t`,
namely `((t + 1) - ω^{ij} + 1) ∨ 1 ≤ k + 1 ≤ t + 1`, i.e., `k ≤ t` and `t < k + ω^{ij}`. -/
@[expose] def activeWindow (ω : ℕ) (t : Fin T) : Finset (Fin T) :=
  Finset.univ.filter fun k : Fin T ↦ k ≤ t ∧ t.1 < k.1 + ω

/-- Definitional unfolding lemma for `activeWindow`. -/
lemma activeWindow_def (ω : ℕ) (t : Fin T) :
    activeWindow ω t = Finset.univ.filter fun k : Fin T ↦ k ≤ t ∧ t.1 < k.1 + ω := rfl

@[simp, grind =]
lemma mem_activeWindow_iff (ω : ℕ) (t k : Fin T) :
    k ∈ activeWindow ω t ↔ k ≤ t ∧ t.1 < k.1 + ω := by
  simp [activeWindow]

/-- Any day `k ∈ activeWindow ω t` satisfies `k ≤ t`. -/
lemma activeWindow_le {ω : ℕ} {t k : Fin T} (hk : k ∈ activeWindow ω t) : k ≤ t :=
  (mem_activeWindow_iff ω t k).mp hk |>.1

/-- Current day `t` belongs to `activeWindow ω t` whenever `1 ≤ ω`. -/
lemma self_mem_activeWindow {ω : ℕ} (hω : 1 ≤ ω) (t : Fin T) :
    t ∈ activeWindow ω t :=
  (mem_activeWindow_iff ω t t).mpr ⟨le_rfl, by omega⟩

/-- Past active secondment departure days strictly before `t` (`k < t` and `t < k + ω`). -/
@[expose] def pastActiveWindow (ω : ℕ) (t : Fin T) : Finset (Fin T) :=
  Finset.univ.filter fun k : Fin T ↦ k < t ∧ t.1 < k.1 + ω

/-- Definitional unfolding lemma for `pastActiveWindow`. -/
lemma pastActiveWindow_def (ω : ℕ) (t : Fin T) :
    pastActiveWindow ω t = Finset.univ.filter fun k : Fin T ↦ k < t ∧ t.1 < k.1 + ω := rfl

@[simp, grind =]
lemma mem_pastActiveWindow_iff (ω : ℕ) (t k : Fin T) :
    k ∈ pastActiveWindow ω t ↔ k < t ∧ t.1 < k.1 + ω := by
  simp [pastActiveWindow]

/-- Whenever `1 ≤ ω`, `activeWindow ω t` splits disjointly into `insert t (pastActiveWindow ω t)`.
-/
lemma activeWindow_eq_insert_past {ω : ℕ} (hω : 1 ≤ ω) (t : Fin T) :
    activeWindow ω t = insert t (pastActiveWindow ω t) := by
  ext k
  simp only [mem_activeWindow_iff, Finset.mem_insert, mem_pastActiveWindow_iff]
  constructor
  · rintro ⟨hkt, hlt⟩
    rcases eq_or_lt_of_le hkt with rfl | hklt
    · exact Or.inl rfl
    · exact Or.inr ⟨hklt, hlt⟩
  · rintro (rfl | ⟨hklt, hlt⟩)
    · exact ⟨le_rfl, by omega⟩
    · exact ⟨hklt.le, hlt⟩

/-- Current day `t` does not belong to `pastActiveWindow ω t`. -/
lemma not_mem_pastActiveWindow_self (ω : ℕ) (t : Fin T) :
    t ∉ pastActiveWindow ω t := by
  simp

end ActiveWindow

section SchedulesAndImbalance

variable {L T : ℕ}

/-- Total active outbound transfers from hospital `i` on day `t` under schedule `s`. -/
@[expose] def activeOut (spec : NetworkSpec L T) (s : TransferSchedule L T) (t : Fin T)
    (i : Fin L) : ℝ :=
  ∑ j : Fin L, ∑ k ∈ activeWindow (spec.minStay i j) t, s k i j

/-- Definitional unfolding lemma for `activeOut`. -/
lemma activeOut_def (spec : NetworkSpec L T) (s : TransferSchedule L T) (t : Fin T) (i : Fin L) :
    activeOut spec s t i = ∑ j : Fin L, ∑ k ∈ activeWindow (spec.minStay i j) t, s k i j := rfl

/-- Total active inbound transfers to hospital `i` on day `t` under schedule `s`. -/
@[expose] def activeIn (spec : NetworkSpec L T) (s : TransferSchedule L T) (t : Fin T)
    (i : Fin L) : ℝ :=
  ∑ j : Fin L, ∑ k ∈ activeWindow (spec.minStay j i) t, s k j i

/-- Definitional unfolding lemma for `activeIn`. -/
lemma activeIn_def (spec : NetworkSpec L T) (s : TransferSchedule L T) (t : Fin T) (i : Fin L) :
    activeIn spec s t i = ∑ j : Fin L, ∑ k ∈ activeWindow (spec.minStay j i) t, s k j i := rfl

/-- Nonnegative schedules produce nonnegative `activeOut`. -/
lemma activeOut_nonneg {spec : NetworkSpec L T} {s : TransferSchedule L T}
    (hs : ∀ k i j, 0 ≤ s k i j) (t : Fin T) (i : Fin L) :
    0 ≤ activeOut spec s t i :=
  Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ hs k i j

/-- Nonnegative schedules produce nonnegative `activeIn`. -/
lemma activeIn_nonneg {spec : NetworkSpec L T} {s : TransferSchedule L T}
    (hs : ∀ k i j, 0 ≤ s k i j) (t : Fin T) (i : Fin L) :
    0 ≤ activeIn spec s t i :=
  Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ hs k j i

/-- Decomposition of `activeOut` into past active transfers and day-`t` transfers when
`1 ≤ spec.minStay i j`. -/
lemma activeOut_eq_today_add_past (spec : NetworkSpec L T) {i : Fin L}
    (hω : ∀ j, 1 ≤ spec.minStay i j) (s : TransferSchedule L T) (t : Fin T) :
    activeOut spec s t i =
      (∑ j : Fin L, s t i j) +
        ∑ j : Fin L, ∑ k ∈ pastActiveWindow (spec.minStay i j) t, s k i j := by
  rw [activeOut_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [activeWindow_eq_insert_past (hω j) t,
    Finset.sum_insert (not_mem_pastActiveWindow_self (spec.minStay i j) t)]

/-- On-call planned schedule feasibility: nonnegative entries, zero self-transfers `a t i i = 0`,
and active planned outbound capacity `activeOut spec a t i ≤ spec.capacity i` for all `t, i`. -/
@[expose] def IsPlannedFeasible (spec : NetworkSpec L T) (a : TransferSchedule L T) : Prop :=
  (∀ t i j, 0 ≤ a t i j) ∧ (∀ t i, a t i i = 0) ∧
    ∀ t i, activeOut spec a t i ≤ spec.capacity i

/-- Definitional unfolding lemma for `IsPlannedFeasible`. -/
lemma isPlannedFeasible_def (spec : NetworkSpec L T) (a : TransferSchedule L T) :
    IsPlannedFeasible spec a =
      ((∀ t i j, 0 ≤ a t i j) ∧ (∀ t i, a t i i = 0) ∧
        ∀ t i, activeOut spec a t i ≤ spec.capacity i) := rfl

@[grind =]
lemma isPlannedFeasible_iff {spec : NetworkSpec L T} {a : TransferSchedule L T} :
    IsPlannedFeasible spec a ↔
      (∀ t i j, 0 ≤ a t i j) ∧ (∀ t i, a t i i = 0) ∧
        ∀ t i, activeOut spec a t i ≤ spec.capacity i := Iff.rfl

/-- Equivalence between `IsPlannedFeasible` and the outer DP past-window capacity formulation
when all minimum stays satisfy `1 ≤ spec.minStay i j`. -/
theorem isPlannedFeasible_iff_past_cap (spec : NetworkSpec L T)
    (hω : ∀ i j, 1 ≤ spec.minStay i j) (a : TransferSchedule L T) :
    IsPlannedFeasible spec a ↔
      (∀ t i j, 0 ≤ a t i j) ∧ (∀ t i, a t i i = 0) ∧
        ∀ t i, ∑ j : Fin L, a t i j ≤ spec.capacity i -
          ∑ j : Fin L, ∑ k ∈ pastActiveWindow (spec.minStay i j) t, a k i j := by
  simp only [isPlannedFeasible_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun t i ↦ ?_
  rw [activeOut_eq_today_add_past spec (hω i) a t, le_sub_iff_add_le]

/-- Realized deployment schedule feasibility: nonnegative entries, zero self-transfers
`b t i i = 0`, and active deployed outbound capacity `activeOut spec b t i ≤ spec.capacity i`. -/
@[expose] def IsDeployFeasible (spec : NetworkSpec L T) (b : TransferSchedule L T) : Prop :=
  (∀ t i j, 0 ≤ b t i j) ∧ (∀ t i, b t i i = 0) ∧
    ∀ t i, activeOut spec b t i ≤ spec.capacity i

/-- Definitional unfolding lemma for `IsDeployFeasible`. -/
lemma isDeployFeasible_def (spec : NetworkSpec L T) (b : TransferSchedule L T) :
    IsDeployFeasible spec b =
      ((∀ t i j, 0 ≤ b t i j) ∧ (∀ t i, b t i i = 0) ∧
        ∀ t i, activeOut spec b t i ≤ spec.capacity i) := rfl

@[grind =]
lemma isDeployFeasible_iff {spec : NetworkSpec L T} {b : TransferSchedule L T} :
    IsDeployFeasible spec b ↔
      (∀ t i j, 0 ≤ b t i j) ∧ (∀ t i, b t i i = 0) ∧
        ∀ t i, activeOut spec b t i ≤ spec.capacity i := Iff.rfl

/-- Demand-staffing imbalance `δ_t^i` at location `i` on
day `t` given realized demand `ξ` and deployment schedule `b`. -/
@[expose] def staffingImbalance (spec : NetworkSpec L T) (b : TransferSchedule L T)
    (ξ : DemandMatrix L T) (t : Fin T) (i : Fin L) : ℝ :=
  ξ t i - (spec.capacity i - activeOut spec b t i + activeIn spec b t i)

/-- Definitional unfolding lemma for `staffingImbalance`. -/
lemma staffingImbalance_def (spec : NetworkSpec L T) (b : TransferSchedule L T)
    (ξ : DemandMatrix L T) (t : Fin T) (i : Fin L) :
    staffingImbalance spec b ξ t i =
      ξ t i - (spec.capacity i - activeOut spec b t i + activeIn spec b t i) := rfl

end SchedulesAndImbalance

/-! ### 3. Cost Functions -/

section Costs

variable {L T : ℕ}

/-- Unit planned cost `p μ^{ij}(t) + τ^{ij}` on day `t` from hospital `i` to `j`. -/
@[expose] def plannedUnitCost (spec : NetworkSpec L T) (t : Fin T) (i j : Fin L) : ℝ :=
  spec.dailyPremium * (effectiveStay spec i j t : ℝ) + spec.travelBonus i j

/-- Definitional unfolding lemma for `plannedUnitCost`. -/
lemma plannedUnitCost_def (spec : NetworkSpec L T) (t : Fin T) (i j : Fin L) :
    plannedUnitCost spec t i j =
      spec.dailyPremium * (effectiveStay spec i j t : ℝ) + spec.travelBonus i j := rfl

/-- Unit emergency adjustment cost `θ_t p μ^{ij}(t) + τ^{ij}` on day `t` from `i` to `j`. -/
@[expose] def emergencyUnitCost (spec : NetworkSpec L T) (t : Fin T) (i j : Fin L) : ℝ :=
  spec.emergencyMult t * spec.dailyPremium * (effectiveStay spec i j t : ℝ) +
    spec.travelBonus i j

/-- Definitional unfolding lemma for `emergencyUnitCost`. -/
lemma emergencyUnitCost_def (spec : NetworkSpec L T) (t : Fin T) (i j : Fin L) :
    emergencyUnitCost spec t i j =
      spec.emergencyMult t * spec.dailyPremium * (effectiveStay spec i j t : ℝ) +
        spec.travelBonus i j := rfl

/-- Unit cancellation adjustment `(η - 1)(p μ^{ij}(t) + τ^{ij})`. Note that when `η ∈ [0, 1]`
represents the cancellation fee fraction, adding `(η - 1)(p μ + τ)(a - b)` to `(p μ + τ) a` yields
`(p μ + τ) b + η (p μ + τ)(a - b)`. -/
@[expose] def cancelAdjUnitCost (spec : NetworkSpec L T) (t : Fin T) (i j : Fin L) : ℝ :=
  (spec.cancelFee - 1) * plannedUnitCost spec t i j

/-- Definitional unfolding lemma for `cancelAdjUnitCost`. -/
lemma cancelAdjUnitCost_def (spec : NetworkSpec L T) (t : Fin T) (i j : Fin L) :
    cancelAdjUnitCost spec t i j = (spec.cancelFee - 1) * plannedUnitCost spec t i j := rfl

/-- Closed-form identity for the sum of emergency and cancellation unit cost adjustments:
`(θ_t + η - 1) p μ^{ij}(t) + η τ^{ij}`. -/
lemma emergencyUnitCost_add_cancelAdjUnitCost (spec : NetworkSpec L T) (t : Fin T) (i j : Fin L) :
    emergencyUnitCost spec t i j + cancelAdjUnitCost spec t i j =
      (spec.emergencyMult t + spec.cancelFee - 1) * spec.dailyPremium *
          (effectiveStay spec i j t : ℝ) +
        spec.cancelFee * spec.travelBonus i j := by
  rw [emergencyUnitCost_def spec, cancelAdjUnitCost_def spec, plannedUnitCost_def spec]
  ring

/-- Daily planned on-call cost `c_t^p(a_t)`. -/
@[expose] def dailyPlannedCost (spec : NetworkSpec L T) (a : TransferSchedule L T) (t : Fin T) :
    ℝ :=
  ∑ i : Fin L, ∑ j : Fin L, plannedUnitCost spec t i j * a t i j

/-- Definitional unfolding lemma for `dailyPlannedCost`. -/
lemma dailyPlannedCost_def (spec : NetworkSpec L T) (a : TransferSchedule L T) (t : Fin T) :
    dailyPlannedCost spec a t =
      ∑ i : Fin L, ∑ j : Fin L, plannedUnitCost spec t i j * a t i j := rfl

/-- Total planned on-call cost `∑_{t=1}^T c_t^p(a_t)` across the horizon. -/
@[expose] def plannedCost (spec : NetworkSpec L T) (a : TransferSchedule L T) : ℝ :=
  ∑ t : Fin T, dailyPlannedCost spec a t

/-- Definitional unfolding lemma for `plannedCost`. -/
lemma plannedCost_def (spec : NetworkSpec L T) (a : TransferSchedule L T) :
    plannedCost spec a = ∑ t : Fin T, dailyPlannedCost spec a t := rfl

/-- Daily deployment adjustment and shortage cost `c_t^d(a_t, b_t, ξ_t)`. -/
@[expose] def dailyDeployCost (spec : NetworkSpec L T) (a b : TransferSchedule L T)
    (ξ : DemandMatrix L T) (t : Fin T) : ℝ :=
  ∑ i : Fin L, ∑ j : Fin L,
    (emergencyUnitCost spec t i j * max (b t i j - a t i j) 0 +
      cancelAdjUnitCost spec t i j * max (a t i j - b t i j) 0) +
    ∑ i : Fin L, spec.shortageCost t i * max (staffingImbalance spec b ξ t i) 0

/-- Definitional unfolding lemma for `dailyDeployCost`. -/
lemma dailyDeployCost_def (spec : NetworkSpec L T) (a b : TransferSchedule L T)
    (ξ : DemandMatrix L T) (t : Fin T) :
    dailyDeployCost spec a b ξ t =
      ∑ i : Fin L, ∑ j : Fin L,
        (emergencyUnitCost spec t i j * max (b t i j - a t i j) 0 +
          cancelAdjUnitCost spec t i j * max (a t i j - b t i j) 0) +
        ∑ i : Fin L, spec.shortageCost t i * max (staffingImbalance spec b ξ t i) 0 := rfl

/-- Total second-stage deployment cost `∑_{t=1}^T c_t^d(a_t, b_t, ξ_t)` on sample path `ξ`. -/
@[expose] def deployCost (spec : NetworkSpec L T) (a b : TransferSchedule L T)
    (ξ : DemandMatrix L T) : ℝ :=
  ∑ t : Fin T, dailyDeployCost spec a b ξ t

/-- Definitional unfolding lemma for `deployCost`. -/
lemma deployCost_def (spec : NetworkSpec L T) (a b : TransferSchedule L T)
    (ξ : DemandMatrix L T) :
    deployCost spec a b ξ = ∑ t : Fin T, dailyDeployCost spec a b ξ t := rfl

/-- Total realized cost `plannedCost + deployCost` on sample path `ξ`. -/
@[expose] def totalCost (spec : NetworkSpec L T) (a b : TransferSchedule L T)
    (ξ : DemandMatrix L T) : ℝ :=
  plannedCost spec a + deployCost spec a b ξ

/-- Definitional unfolding lemma for `totalCost`. -/
lemma totalCost_def (spec : NetworkSpec L T) (a b : TransferSchedule L T)
    (ξ : DemandMatrix L T) :
    totalCost spec a b ξ = plannedCost spec a + deployCost spec a b ξ := rfl

/-- When `b ≤ a`, planned cost plus cancellation adjustment simplifies to
`(p μ + τ) b + η (p μ + τ)(a - b)`. -/
lemma planned_add_cancel_of_le (spec : NetworkSpec L T) {a b : ℝ} {t : Fin T} {i j : Fin L}
    (hba : b ≤ a) :
    plannedUnitCost spec t i j * a +
      (emergencyUnitCost spec t i j * max (b - a) 0 +
        cancelAdjUnitCost spec t i j * max (a - b) 0) =
      plannedUnitCost spec t i j * b +
        spec.cancelFee * plannedUnitCost spec t i j * (a - b) := by
  rw [max_eq_right (sub_nonpos.mpr hba), max_eq_left (sub_nonneg.mpr hba),
    cancelAdjUnitCost_def spec]
  ring

end Costs

/-! ### 4. Multi-Stage Non-Anticipative Policies and Stochastic Objective -/

section Policies

variable {L T : ℕ}

/-- Two demand trajectories agree on the prefix up to day `t` (`ξ_0, …, ξ_t`). -/
@[expose] def DemandPrefixEq (t : Fin T) (ξ₁ ξ₂ : DemandMatrix L T) : Prop :=
  ∀ s : Fin T, s ≤ t → ξ₁ s = ξ₂ s

/-- Definitional unfolding lemma for `DemandPrefixEq`. -/
lemma demandPrefixEq_def (t : Fin T) (ξ₁ ξ₂ : DemandMatrix L T) :
    DemandPrefixEq t ξ₁ ξ₂ = ∀ s : Fin T, s ≤ t → ξ₁ s = ξ₂ s := rfl

@[grind =]
lemma demandPrefixEq_iff {t : Fin T} {ξ₁ ξ₂ : DemandMatrix L T} :
    DemandPrefixEq t ξ₁ ξ₂ ↔ ∀ s : Fin T, s ≤ t → ξ₁ s = ξ₂ s := Iff.rfl

/-- Non-anticipative deployment policy: on every day `t`, `π ξ t` depends on `ξ` only through the
realized prefix `ξ_0, …, ξ_t`. -/
@[expose] def IsNonanticipative (π : DemandMatrix L T → TransferSchedule L T) : Prop :=
  ∀ t : Fin T, ∀ ξ₁ ξ₂ : DemandMatrix L T, DemandPrefixEq t ξ₁ ξ₂ → π ξ₁ t = π ξ₂ t

/-- Definitional unfolding lemma for `IsNonanticipative`. -/
lemma isNonanticipative_def (π : DemandMatrix L T → TransferSchedule L T) :
    IsNonanticipative π =
      ∀ t : Fin T, ∀ ξ₁ ξ₂ : DemandMatrix L T, DemandPrefixEq t ξ₁ ξ₂ → π ξ₁ t = π ξ₂ t := rfl

@[grind =]
lemma isNonanticipative_iff {π : DemandMatrix L T → TransferSchedule L T} :
    IsNonanticipative π ↔
      ∀ t : Fin T, ∀ ξ₁ ξ₂ : DemandMatrix L T, DemandPrefixEq t ξ₁ ξ₂ → π ξ₁ t = π ξ₂ t :=
  Iff.rfl

/-- A non-anticipative deployment policy `π` is feasible across support `support` if it is
non-anticipative and `π ξ` satisfies `IsDeployFeasible spec (π ξ)` for every `ξ ∈ support`. -/
@[expose] def IsPolicyFeasible (spec : NetworkSpec L T) (support : Set (DemandMatrix L T))
    (π : DemandMatrix L T → TransferSchedule L T) : Prop :=
  IsNonanticipative π ∧ ∀ ξ ∈ support, IsDeployFeasible spec (π ξ)

/-- Definitional unfolding lemma for `IsPolicyFeasible`. -/
lemma isPolicyFeasible_def (spec : NetworkSpec L T) (support : Set (DemandMatrix L T))
    (π : DemandMatrix L T → TransferSchedule L T) :
    IsPolicyFeasible spec support π =
      (IsNonanticipative π ∧ ∀ ξ ∈ support, IsDeployFeasible spec (π ξ)) := rfl

@[grind =]
lemma isPolicyFeasible_iff {spec : NetworkSpec L T} {support : Set (DemandMatrix L T)}
    {π : DemandMatrix L T → TransferSchedule L T} :
    IsPolicyFeasible spec support π ↔
      IsNonanticipative π ∧ ∀ ξ ∈ support, IsDeployFeasible spec (π ξ) := Iff.rfl

/-- Finite-scenario stochastic optimization objective Eq. (16):
`plannedCost spec a + ∑ ω, w ω * deployCost spec a (π (ξ ω)) (ξ ω)`. -/
@[expose] def stochasticObj {Ω : Type*} [Fintype Ω] (spec : NetworkSpec L T) (w : Ω → ℝ)
    (ξ : Ω → DemandMatrix L T) (a : TransferSchedule L T)
    (π : DemandMatrix L T → TransferSchedule L T) : ℝ :=
  plannedCost spec a + ∑ ω : Ω, w ω * deployCost spec a (π (ξ ω)) (ξ ω)

/-- Definitional unfolding lemma for `stochasticObj`. -/
lemma stochasticObj_def {Ω : Type*} [Fintype Ω] (spec : NetworkSpec L T) (w : Ω → ℝ)
    (ξ : Ω → DemandMatrix L T) (a : TransferSchedule L T)
    (π : DemandMatrix L T → TransferSchedule L T) :
    stochasticObj spec w ξ a π =
      plannedCost spec a + ∑ ω : Ω, w ω * deployCost spec a (π (ξ ω)) (ξ ω) := rfl

/-- Zero transfer schedule `0` is always planned-feasible whenever `0 ≤ spec.capacity`. -/
lemma zeroPlanned_isPlannedFeasible (spec : NetworkSpec L T) (hK : ∀ i, 0 ≤ spec.capacity i) :
    IsPlannedFeasible spec 0 := by
  refine ⟨fun _ _ _ ↦ le_rfl, fun _ _ ↦ rfl, fun t i ↦ ?_⟩
  simp only [activeOut_def, Pi.zero_apply, Finset.sum_const_zero]
  exact hK i

/-- Zero transfer schedule `0` is always deploy-feasible whenever `0 ≤ spec.capacity`. -/
lemma zero_isDeployFeasible (spec : NetworkSpec L T) (hK : ∀ i, 0 ≤ spec.capacity i) :
    IsDeployFeasible spec 0 := by
  refine ⟨fun _ _ _ ↦ le_rfl, fun _ _ ↦ rfl, fun t i ↦ ?_⟩
  simp only [activeOut_def, Pi.zero_apply, Finset.sum_const_zero]
  exact hK i

/-- Constant zero deployment policy `fun _ ↦ 0` is always non-anticipative and deploy-feasible on
any support when `0 ≤ spec.capacity`. -/
lemma zeroPolicy_isPolicyFeasible (spec : NetworkSpec L T) (hK : ∀ i, 0 ≤ spec.capacity i)
    (support : Set (DemandMatrix L T)) :
    IsPolicyFeasible spec support (fun _ ↦ 0) :=
  ⟨fun _ _ _ _ ↦ rfl, fun _ _ ↦ zero_isDeployFeasible spec hK⟩

end Policies

end Papers.arxiv_2509_07387
