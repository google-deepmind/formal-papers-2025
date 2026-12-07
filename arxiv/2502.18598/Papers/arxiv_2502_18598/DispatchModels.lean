module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ning Qi, Bolun Xu, "Locational Energy
   Storage Bid Bounds for Facilitating Social Welfare Convergence", arXiv:2502.18598 (v3),
   https://arxiv.org/abs/2502.18598, DOI: https://doi.org/10.1109/TEMPR.2025.3579671. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Oracle Economic Dispatch, Single-Period Dispatch, and Hindsight Storage Marginal Costs

This module formalizes Section III-A and Section III-B of Ning Qi and Bolun Xu,
*Locational Energy Storage Bid Bounds for Facilitating Social Welfare Convergence*
(`arXiv:2502.18598v3`):

1. **Power network, conventional generator, transmission, and storage carrier (`PowerNetwork`)**:
   multi-bus DC power flow network (PTDF matrix $\pi_{l-n}$, line thermal limits $\overline{F}_l$),
   conventional generators (cost functions $C_i$, bus locations, output bounds
   $\underline{G}_i, \overline{G}_i$, ramp limits $RD_i, RU_i$, initial outputs $g_{i,-1}$,
   system spinning reserve ratio $\rho$), and energy storage units (bus locations, cycling
   degradation cost $M_s$, power rating $\overline{P}_s$, state-of-charge limits
   $\underline{E}_s, \overline{E}_s$, one-way efficiency $\eta_s$, initial state of charge
   $e_{s,-1}$).
2. **Oracle Economic Dispatch (`OEDSchedule`, `oedObjective`, `IsOEDFeasible`)**: multi-period
   deterministic dispatch problem (OED, eqs. (1a)–(1k)) minimizing total generation and
   storage degradation cost subject to system power balance (eq. (1b)), DC-OPF line flow
   limits (eq. (1c)), generator capacity and reserve headroom bounds
   (eq. (1d)), system spinning reserve adequacy (eq. (1e)), inter-temporal ramping
   (eq. (1f)), storage charge/discharge limits (eqs. (1g)–(1h)),
   charging/discharging complementarity (eq. (1i)), state-of-charge (SoC) bounds
   (eq. (1j)), and SoC transition dynamics (eq. (1k)).
3. **Dual variables and Locational Marginal Price (`OEDDuals`, `lmp`)**: system energy price
   $\lambda_t$, transmission line congestion duals $\underline{\omega}_{l,t},
   \overline{\omega}_{l,t}$, storage opportunity value dual $\theta_{s,t}$ (Remark 1), and
   $\mathrm{LMP}_{n,t} = \lambda_t - \sum_l \pi_{l-n}(\overline{\omega}_{l,t} -
   \underline{\omega}_{l,t})$.
4. **Single-Period Economic Dispatch (`SEDDispatch`, `sedObjective`, `IsSEDFeasible`)**:
   single-period market-clearing problem (SED, eqs. (2a)–(2c)) with SoC-induced power
   bounds (eqs. (2b)–(2c)), and primal feasibility inheritance from
   any OED-feasible schedule (`IsOEDFeasible.isSEDFeasible_at`).
5. **Optimal hindsight storage marginal costs (`hindsightDischargeCost`, `hindsightChargeCost`)**:
   discharge marginal cost $A_{s,t} = M_s + \theta_{s,t}/\eta_s$ (eq. (3a)), charge
   marginal cost $B_{s,t} = \theta_{s,t}\eta_s - M_s$ (eq. (3b)), partial derivative
   identities (`hasDerivAt_dischargeLagrangian`, `hasDerivAt_chargeLagrangian`), and exact partial
   Lagrangian decomposition (`oed_soCLagrangian_eq_sed_sum`, `sum_theta_soc_diff_eq`).
6. **Non-degenerate 2-node, 1-line, 2-generator, 1-storage, 2-period witness
   (`exists_nondegenerate_oed_sed_witness`)**: concrete feasible OED/SED witness with strictly
   convex quadratic generator costs, non-trivial PTDF, active arbitrage across periods, and
   non-zero LMP spread across buses.

## Main declarations

- `PowerNetwork`, `OEDSchedule`, `prevGen`, `prevSoC`, `oedObjective`, `nodalInjection`,
  `IsPowerBalancedAt`, `IsLineFlowFeasibleAt`, `IsGenWithinBoundsAt`, `IsReserveAdequateAt`,
  `IsGenRampFeasibleAt`, `IsStoragePowerFeasibleAt`, `IsComplementaryAt`, `IsSoCWithinBoundsAt`,
  `IsSoCBalancedAt`, `IsOEDFeasible`.
- `OEDDuals`, `lmp`, `lmp_eq_lam_of_uncongested`.
- `SEDDispatch`, `OEDSchedule.dispatchAt`, `sedObjective`, `singlePeriodNodalInjection`,
  `IsSEDFeasible`, `IsOEDFeasible.isSEDFeasible_at`.
- `hindsightDischargeCost`, `hindsightChargeCost`, `hasDerivAt_dischargeLagrangian`,
  `hasDerivAt_chargeLagrangian`, `oedSoCLagrangian`, `oed_soCLagrangian_eq_sed_sum`,
  `sum_theta_soc_diff_eq`.
- `exists_nondegenerate_oed_sed_witness`.

## Source correspondence

- `CCOP.tex` (`arXiv:2502.18598v3`, Section III-A):
  OED eqs. `(1a)`–`(1k)`, LMP definition, Remark 1.
- `CCOP.tex` (`arXiv:2502.18598v3`, Section III-B):
  SED eqs. `(2a)`–`(2c)`,
  eqs. `(3a)`–`(3b)`.
-/

public section

namespace Papers.arxiv_2502_18598

/-- Power network with conventional generators `G`, energy storage units `S`, buses `N`, and
transmission lines `L` for multi-period and single-period DC economic dispatch
(OED, SED). -/
@[ext]
structure PowerNetwork (G S N L : Type*) where
  /-- Production cost function $C_i : \mathbb{R} \to \mathbb{R}$ of generator $i$. -/
  cost : G → ℝ → ℝ
  /-- Bus location of conventional generator $i$. -/
  genNode : G → N
  /-- Minimum power output limit $\underline{G}_i$ of generator $i$ [MWh]. -/
  gMin : G → ℝ
  /-- Maximum power output limit $\overline{G}_i$ of generator $i$ [MWh]. -/
  gMax : G → ℝ
  /-- Ramp-down limit $RD_i$ of generator $i$ per time step [MWh]. -/
  rampDown : G → ℝ
  /-- Ramp-up limit $RU_i$ of generator $i$ per time step [MWh]. -/
  rampUp : G → ℝ
  /-- Initial generation output $g_{i,-1}$ prior to period $0$ [MWh]. -/
  gInit : G → ℝ
  /-- System spinning reserve capacity ratio $\rho$ relative to total netload. -/
  reserveRatio : ℝ
  /-- Power transfer distribution factor (PTDF) $\pi_{l-n}$ from bus $n$ to line $l$. -/
  ptdf : L → N → ℝ
  /-- Thermal power flow limit $\overline{F}_l$ of transmission line $l$ [MWh]. -/
  fMax : L → ℝ
  /-- Bus location of energy storage unit $s$. -/
  storageNode : S → N
  /-- Cycling degradation marginal cost $M_s$ of storage unit $s$ [\$/MWh]. -/
  degCost : S → ℝ
  /-- Maximum charge/discharge power capacity $\overline{P}_s$ of storage $s$ [MWh]. -/
  pMax : S → ℝ
  /-- Minimum state-of-charge (SoC) limit $\underline{E}_s$ of storage $s$ [MWh]. -/
  eMin : S → ℝ
  /-- Maximum state-of-charge (SoC) limit $\overline{E}_s$ of storage $s$ [MWh]. -/
  eMax : S → ℝ
  /-- One-way charge/discharge efficiency $\eta_s \in (0, 1]$ of storage $s$. -/
  η : S → ℝ
  /-- Initial state of charge $e_{s,-1}$ of storage $s$ prior to period $0$ [MWh]. -/
  eInit : S → ℝ

/-- Primal decision schedule for the $H$-period Oracle Economic Dispatch problem
(OED, eqs. (1a)–(1k)). -/
@[ext]
structure OEDSchedule (G S : Type*) (H : ℕ) where
  /-- Dispatched energy $g_{i,t}$ of conventional generator $i$ in period $t$ [MWh]. -/
  g : G → Fin H → ℝ
  /-- Spinning reserve energy $r_{i,t}$ of conventional generator $i$ in period $t$ [MWh]. -/
  r : G → Fin H → ℝ
  /-- Discharge energy $p_{s,t}$ of storage unit $s$ in period $t$ [MWh]. -/
  p : S → Fin H → ℝ
  /-- Charge energy $b_{s,t}$ of storage unit $s$ in period $t$ [MWh]. -/
  b : S → Fin H → ℝ
  /-- State of charge $e_{s,t}$ of storage unit $s$ at the end of period $t$ [MWh]. -/
  e : S → Fin H → ℝ

/-- Previous-period generator output $g_{i,t-1}$ (`net.gInit i` at `t = 0`, `g i k` at
`t = k + 1`). -/
def prevGen {G S N L : Type*} {H : ℕ} (net : PowerNetwork G S N L)
    (g : G → Fin H → ℝ) (i : G) (t : Fin H) : ℝ :=
  match t with
  | ⟨0, _⟩ => net.gInit i
  | ⟨k + 1, hk⟩ => g i ⟨k, Nat.lt_of_succ_lt hk⟩

/-- Unfolding identity for `prevGen`. -/
theorem prevGen_def {G S N L : Type*} {H : ℕ} (net : PowerNetwork G S N L)
    (g : G → Fin H → ℝ) (i : G) (t : Fin H) :
    prevGen net g i t =
      match t with
      | ⟨0, _⟩ => net.gInit i
      | ⟨k + 1, hk⟩ => g i ⟨k, Nat.lt_of_succ_lt hk⟩ :=
  by rfl

/-- At period `0`, `prevGen` equals the initial generator output `net.gInit i`. -/
@[simp]
theorem prevGen_zero {G S N L : Type*} {H : ℕ} (net : PowerNetwork G S N L)
    (g : G → Fin H → ℝ) (i : G) (h0 : 0 < H) :
    prevGen net g i ⟨0, h0⟩ = net.gInit i := by rfl

/-- At period `k + 1`, `prevGen` equals the period-`k` output `g i ⟨k, _⟩`. -/
@[simp]
theorem prevGen_succ {G S N L : Type*} {H : ℕ} (net : PowerNetwork G S N L)
    (g : G → Fin H → ℝ) (i : G) (k : ℕ) (hk : k + 1 < H) :
    prevGen net g i ⟨k + 1, hk⟩ = g i ⟨k, Nat.lt_of_succ_lt hk⟩ := by rfl

/-- Previous-period storage SoC $e_{s,t-1}$ (`net.eInit s` at `t = 0`, `e s k` at `t = k + 1`). -/
def prevSoC {G S N L : Type*} {H : ℕ} (net : PowerNetwork G S N L)
    (e : S → Fin H → ℝ) (s : S) (t : Fin H) : ℝ :=
  match t with
  | ⟨0, _⟩ => net.eInit s
  | ⟨k + 1, hk⟩ => e s ⟨k, Nat.lt_of_succ_lt hk⟩

/-- Unfolding identity for `prevSoC`. -/
theorem prevSoC_def {G S N L : Type*} {H : ℕ} (net : PowerNetwork G S N L)
    (e : S → Fin H → ℝ) (s : S) (t : Fin H) :
    prevSoC net e s t =
      match t with
      | ⟨0, _⟩ => net.eInit s
      | ⟨k + 1, hk⟩ => e s ⟨k, Nat.lt_of_succ_lt hk⟩ :=
  by rfl

/-- At period `0`, `prevSoC` equals the initial storage state of charge `net.eInit s`. -/
@[simp]
theorem prevSoC_zero {G S N L : Type*} {H : ℕ} (net : PowerNetwork G S N L)
    (e : S → Fin H → ℝ) (s : S) (h0 : 0 < H) :
    prevSoC net e s ⟨0, h0⟩ = net.eInit s := by rfl

/-- At period `k + 1`, `prevSoC` equals the period-`k` state of charge `e s ⟨k, _⟩`. -/
@[simp]
theorem prevSoC_succ {G S N L : Type*} {H : ℕ} (net : PowerNetwork G S N L)
    (e : S → Fin H → ℝ) (s : S) (k : ℕ) (hk : k + 1 < H) :
    prevSoC net e s ⟨k + 1, hk⟩ = e s ⟨k, Nat.lt_of_succ_lt hk⟩ := by rfl

/-- Total multi-period system operating cost (eq. (1a)). -/
def oedObjective {G S N L : Type*} [Fintype G] [Fintype S] {H : ℕ}
    (net : PowerNetwork G S N L) (sched : OEDSchedule G S H) : ℝ :=
  ∑ t : Fin H,
    ((∑ i : G, net.cost i (sched.g i t)) +
      ∑ s : S, net.degCost s * (sched.p s t + sched.b s t))

/-- Function-level unfolding of `oedObjective`. -/
theorem oedObjective_def {G S N L : Type*} [Fintype G] [Fintype S] {H : ℕ}
    (net : PowerNetwork G S N L) :
    oedObjective net = fun sched : OEDSchedule G S H ↦
      ∑ t : Fin H,
        ((∑ i : G, net.cost i (sched.g i t)) +
          ∑ s : S, net.degCost s * (sched.p s t + sched.b s t)) :=
  by rfl

/-- Evaluation of `oedObjective`. -/
@[simp, grind =]
theorem oedObjective_apply {G S N L : Type*} [Fintype G] [Fintype S] {H : ℕ}
    (net : PowerNetwork G S N L) (sched : OEDSchedule G S H) :
    oedObjective net sched =
      ∑ t : Fin H,
        ((∑ i : G, net.cost i (sched.g i t)) +
          ∑ s : S, net.degCost s * (sched.p s t + sched.b s t)) :=
  by rfl

/-- Net power injection at bus `n` in period `t` (eq. (1c)). -/
noncomputable def nodalInjection {G S N L : Type*} [Fintype G] [Fintype S] {H : ℕ}
    (net : PowerNetwork G S N L) (d : N → Fin H → ℝ)
    (g : G → Fin H → ℝ) (p b : S → Fin H → ℝ) (n : N) (t : Fin H) : ℝ :=
  (∑ i : G, ({j : G | net.genNode j = n}).indicator (fun j ↦ g j t) i) +
    (∑ s : S, ({u : S | net.storageNode u = n}).indicator (fun u ↦ p u t - b u t) s) - d n t

/-- Function-level unfolding of `nodalInjection`. -/
theorem nodalInjection_def {G S N L : Type*} [Fintype G] [Fintype S] {H : ℕ}
    (net : PowerNetwork G S N L) (d : N → Fin H → ℝ)
    (g : G → Fin H → ℝ) (p b : S → Fin H → ℝ) :
    nodalInjection net d g p b = fun n t ↦
      (∑ i : G, ({j : G | net.genNode j = n}).indicator (fun j ↦ g j t) i) +
        (∑ s : S, ({u : S | net.storageNode u = n}).indicator (fun u ↦ p u t - b u t) s) -
        d n t :=
  by rfl

/-- Pointwise evaluation of `nodalInjection`. -/
@[simp, grind =]
theorem nodalInjection_apply {G S N L : Type*} [Fintype G] [Fintype S] {H : ℕ}
    (net : PowerNetwork G S N L) (d : N → Fin H → ℝ)
    (g : G → Fin H → ℝ) (p b : S → Fin H → ℝ) (n : N) (t : Fin H) :
    nodalInjection net d g p b n t =
      (∑ i : G, ({j : G | net.genNode j = n}).indicator (fun j ↦ g j t) i) +
        (∑ s : S, ({u : S | net.storageNode u = n}).indicator (fun u ↦ p u t - b u t) s) -
        d n t :=
  by rfl

/-- Filtered-sum representation of `nodalInjection` over generators and storage units located at
bus `n`. -/
theorem nodalInjection_eq_filter_sum {G S N L : Type*} [Fintype G] [Fintype S] [DecidableEq N]
    {H : ℕ} (net : PowerNetwork G S N L) (d : N → Fin H → ℝ)
    (g : G → Fin H → ℝ) (p b : S → Fin H → ℝ) (n : N) (t : Fin H) :
    nodalInjection net d g p b n t =
      (∑ i ∈ Finset.univ.filter (fun i ↦ net.genNode i = n), g i t) +
        (∑ s ∈ Finset.univ.filter (fun s ↦ net.storageNode s = n), (p s t - b s t)) - d n t := by
  rw [nodalInjection_apply, Finset.sum_filter, Finset.sum_filter]
  congr 2
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : net.genNode i = n <;> simp [Set.indicator, h]
  · refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases h : net.storageNode s = n <;> simp [Set.indicator, h]

/-- System-wide power balance constraint (eq. (1b)) in period `t`. -/
def IsPowerBalancedAt {G S N : Type*} [Fintype G] [Fintype S] [Fintype N] {H : ℕ}
    (d : N → Fin H → ℝ) (g : G → Fin H → ℝ) (p b : S → Fin H → ℝ) (t : Fin H) : Prop :=
  (∑ i : G, g i t) + ∑ s : S, (p s t - b s t) = ∑ n : N, d n t

/-- Equivalence characterizing `IsPowerBalancedAt`. -/
@[simp, grind =]
theorem isPowerBalancedAt_iff {G S N : Type*} [Fintype G] [Fintype S] [Fintype N] {H : ℕ}
    (d : N → Fin H → ℝ) (g : G → Fin H → ℝ) (p b : S → Fin H → ℝ) (t : Fin H) :
    IsPowerBalancedAt d g p b t ↔
      (∑ i : G, g i t) + ∑ s : S, (p s t - b s t) = ∑ n : N, d n t :=
  Iff.rfl

/-- DC-OPF transmission line thermal limit constraint (eq. (1c)) on line `l`
in period `t`. -/
def IsLineFlowFeasibleAt {G S N L : Type*} [Fintype G] [Fintype S] [Fintype N] {H : ℕ}
    (net : PowerNetwork G S N L) (d : N → Fin H → ℝ)
    (g : G → Fin H → ℝ) (p b : S → Fin H → ℝ) (l : L) (t : Fin H) : Prop :=
  |∑ n : N, net.ptdf l n * nodalInjection net d g p b n t| ≤ net.fMax l

/-- Equivalence characterizing `IsLineFlowFeasibleAt`. -/
@[simp, grind =]
theorem isLineFlowFeasibleAt_iff {G S N L : Type*} [Fintype G] [Fintype S] [Fintype N] {H : ℕ}
    (net : PowerNetwork G S N L) (d : N → Fin H → ℝ)
    (g : G → Fin H → ℝ) (p b : S → Fin H → ℝ) (l : L) (t : Fin H) :
    IsLineFlowFeasibleAt net d g p b l t ↔
      |∑ n : N, net.ptdf l n * nodalInjection net d g p b n t| ≤ net.fMax l :=
  by rfl

/-- Conventional generator output and reserve headroom bounds (eq. (1d)) for
unit `i` in period `t`. -/
def IsGenWithinBoundsAt {G S N L : Type*} {H : ℕ} (net : PowerNetwork G S N L)
    (g r : G → Fin H → ℝ) (i : G) (t : Fin H) : Prop :=
  net.gMin i ≤ g i t ∧ g i t ≤ net.gMax i - r i t

/-- Equivalence characterizing `IsGenWithinBoundsAt`. -/
@[grind =]
theorem isGenWithinBoundsAt_iff {G S N L : Type*} {H : ℕ} (net : PowerNetwork G S N L)
    (g r : G → Fin H → ℝ) (i : G) (t : Fin H) :
    IsGenWithinBoundsAt net g r i t ↔ net.gMin i ≤ g i t ∧ g i t ≤ net.gMax i - r i t :=
  by rfl

/-- System spinning reserve adequacy constraint (eq. (1e)) in period `t`. -/
def IsReserveAdequateAt {G S N L : Type*} [Fintype G] [Fintype N] {H : ℕ}
    (net : PowerNetwork G S N L) (d : N → Fin H → ℝ) (r : G → Fin H → ℝ) (t : Fin H) : Prop :=
  net.reserveRatio * ∑ n : N, d n t ≤ ∑ i : G, r i t

/-- Equivalence characterizing `IsReserveAdequateAt`. -/
@[simp, grind =]
theorem isReserveAdequateAt_iff {G S N L : Type*} [Fintype G] [Fintype N] {H : ℕ}
    (net : PowerNetwork G S N L) (d : N → Fin H → ℝ) (r : G → Fin H → ℝ) (t : Fin H) :
    IsReserveAdequateAt net d r t ↔ net.reserveRatio * ∑ n : N, d n t ≤ ∑ i : G, r i t :=
  by rfl

/-- Conventional generator inter-temporal ramp-down and ramp-up limits (eq. (1f))
for unit `i` in period `t`. -/
def IsGenRampFeasibleAt {G S N L : Type*} {H : ℕ} (net : PowerNetwork G S N L)
    (g : G → Fin H → ℝ) (i : G) (t : Fin H) : Prop :=
  -net.rampDown i ≤ g i t - prevGen net g i t ∧ g i t - prevGen net g i t ≤ net.rampUp i

/-- Equivalence characterizing `IsGenRampFeasibleAt`. -/
@[grind =]
theorem isGenRampFeasibleAt_iff {G S N L : Type*} {H : ℕ} (net : PowerNetwork G S N L)
    (g : G → Fin H → ℝ) (i : G) (t : Fin H) :
    IsGenRampFeasibleAt net g i t ↔
      -net.rampDown i ≤ g i t - prevGen net g i t ∧ g i t - prevGen net g i t ≤ net.rampUp i :=
  by rfl

/-- Storage charge and discharge power rating limits (eqs. (1g)–(1h)) for unit `s` in period `t`. -/
def IsStoragePowerFeasibleAt {G S N L : Type*} {H : ℕ} (net : PowerNetwork G S N L)
    (p b : S → Fin H → ℝ) (s : S) (t : Fin H) : Prop :=
  0 ≤ b s t ∧ b s t ≤ net.pMax s ∧ 0 ≤ p s t ∧ p s t ≤ net.pMax s

/-- Equivalence characterizing `IsStoragePowerFeasibleAt`. -/
@[grind =]
theorem isStoragePowerFeasibleAt_iff {G S N L : Type*} {H : ℕ} (net : PowerNetwork G S N L)
    (p b : S → Fin H → ℝ) (s : S) (t : Fin H) :
    IsStoragePowerFeasibleAt net p b s t ↔
      0 ≤ b s t ∧ b s t ≤ net.pMax s ∧ 0 ≤ p s t ∧ p s t ≤ net.pMax s :=
  by rfl

/-- Storage charging and discharging complementarity constraint (eq. (1i)) preventing
simultaneous charge and discharge of unit `s` in period `t`. -/
def IsComplementaryAt {S : Type*} {H : ℕ}
    (p b : S → Fin H → ℝ) (s : S) (t : Fin H) : Prop :=
  b s t * p s t = 0

/-- Equivalence characterizing `IsComplementaryAt`. -/
@[simp, grind =]
theorem isComplementaryAt_iff {S : Type*} {H : ℕ}
    (p b : S → Fin H → ℝ) (s : S) (t : Fin H) :
    IsComplementaryAt p b s t ↔ b s t * p s t = 0 :=
  Iff.rfl

/-- Storage state-of-charge lower and upper energy limits (eq. (1j)) for
unit `s` in period `t`. -/
def IsSoCWithinBoundsAt {G S N L : Type*} {H : ℕ} (net : PowerNetwork G S N L)
    (e : S → Fin H → ℝ) (s : S) (t : Fin H) : Prop :=
  net.eMin s ≤ e s t ∧ e s t ≤ net.eMax s

/-- Equivalence characterizing `IsSoCWithinBoundsAt`. -/
@[grind =]
theorem isSoCWithinBoundsAt_iff {G S N L : Type*} {H : ℕ} (net : PowerNetwork G S N L)
    (e : S → Fin H → ℝ) (s : S) (t : Fin H) :
    IsSoCWithinBoundsAt net e s t ↔ net.eMin s ≤ e s t ∧ e s t ≤ net.eMax s :=
  by rfl

/-- Storage inter-temporal state-of-charge transition equation (eq. (1k)) for
unit `s` in period `t`. -/
def IsSoCBalancedAt {G S N L : Type*} {H : ℕ} (net : PowerNetwork G S N L)
    (p b e : S → Fin H → ℝ) (s : S) (t : Fin H) : Prop :=
  e s t - prevSoC net e s t = -p s t / net.η s + b s t * net.η s

/-- Equivalence characterizing `IsSoCBalancedAt`. -/
@[simp, grind =]
theorem isSoCBalancedAt_iff {G S N L : Type*} {H : ℕ} (net : PowerNetwork G S N L)
    (p b e : S → Fin H → ℝ) (s : S) (t : Fin H) :
    IsSoCBalancedAt net p b e s t ↔
      e s t - prevSoC net e s t = -p s t / net.η s + b s t * net.η s :=
  by rfl

/-- Full primal feasibility of an $H$-period schedule for the Oracle Economic Dispatch problem
(OED, constraints (1b)–(1k)). -/
structure IsOEDFeasible {G S N L : Type*} [Fintype G] [Fintype S] [Fintype N] [Fintype L]
    {H : ℕ} (net : PowerNetwork G S N L) (d : N → Fin H → ℝ)
    (sched : OEDSchedule G S H) : Prop where
  /-- Power balance eq. (1b) holds in every period. -/
  powerBalance : ∀ t : Fin H, IsPowerBalancedAt d sched.g sched.p sched.b t
  /-- Line thermal limits eq. (1c) hold on every line in every period. -/
  lineFlow : ∀ (l : L) (t : Fin H), IsLineFlowFeasibleAt net d sched.g sched.p sched.b l t
  /-- Generator capacity and reserve headroom bounds eq. (1d) hold. -/
  genBounds : ∀ (i : G) (t : Fin H), IsGenWithinBoundsAt net sched.g sched.r i t
  /-- System spinning reserve requirement eq. (1e) holds in every period. -/
  reserve : ∀ t : Fin H, IsReserveAdequateAt net d sched.r t
  /-- Generator ramping limits eq. (1f) hold in every period. -/
  genRamp : ∀ (i : G) (t : Fin H), IsGenRampFeasibleAt net sched.g i t
  /-- Storage charge and discharge power limits eqs. (1g)–(1h) hold. -/
  storagePower : ∀ (s : S) (t : Fin H), IsStoragePowerFeasibleAt net sched.p sched.b s t
  /-- Storage charge/discharge complementarity eq. (1i) holds in every period. -/
  complementarity : ∀ (s : S) (t : Fin H), IsComplementaryAt sched.p sched.b s t
  /-- Storage state-of-charge limits eq. (1j) hold in every period. -/
  socBounds : ∀ (s : S) (t : Fin H), IsSoCWithinBoundsAt net sched.e s t
  /-- Storage state-of-charge dynamics eq. (1k) hold in every period. -/
  socDynamics : ∀ (s : S) (t : Fin H), IsSoCBalancedAt net sched.p sched.b sched.e s t

/-- Dual variables for the multi-period Oracle Economic Dispatch problem (OED, eqs. (1a)–(1k)). -/
@[ext]
structure OEDDuals (S N L : Type*) (H : ℕ) where
  /-- Dual variable $\lambda_t$ of system power balance eq. (1b). -/
  lam : Fin H → ℝ
  /-- Lower line-flow dual variable $\underline{\omega}_{l,t}$ of eq. (1c). -/
  omegaUnder : L → Fin H → ℝ
  /-- Upper line-flow dual variable $\overline{\omega}_{l,t}$ of eq. (1c). -/
  omegaOver : L → Fin H → ℝ
  /-- Dual variable $\theta_{s,t}$ of SoC dynamics eq. (1k) (Remark 1). -/
  theta : S → Fin H → ℝ

/-- Locational Marginal Price $\mathrm{LMP}_{n,t} = \lambda_t - \sum_{l \in \mathcal{L}}
\pi_{l-n}(\overline{\omega}_{l,t} - \underline{\omega}_{l,t})$ at bus `n` in period `t`. -/
def lmp {G S N L : Type*} [Fintype L] {H : ℕ}
    (net : PowerNetwork G S N L) (duals : OEDDuals S N L H) (n : N) (t : Fin H) : ℝ :=
  duals.lam t - ∑ l : L, net.ptdf l n * (duals.omegaOver l t - duals.omegaUnder l t)

/-- Function-level unfolding of `lmp`. -/
theorem lmp_def {G S N L : Type*} [Fintype L] {H : ℕ}
    (net : PowerNetwork G S N L) (duals : OEDDuals S N L H) :
    lmp net duals = fun n t ↦
      duals.lam t - ∑ l : L, net.ptdf l n * (duals.omegaOver l t - duals.omegaUnder l t) :=
  by rfl

/-- Pointwise evaluation of `lmp`. -/
@[simp, grind =]
theorem lmp_apply {G S N L : Type*} [Fintype L] {H : ℕ}
    (net : PowerNetwork G S N L) (duals : OEDDuals S N L H) (n : N) (t : Fin H) :
    lmp net duals n t =
      duals.lam t - ∑ l : L, net.ptdf l n * (duals.omegaOver l t - duals.omegaUnder l t) :=
  by rfl

/-- When line congestion duals vanish on every line, the LMP at every bus equals the system energy
price $\lambda_t$. -/
theorem lmp_eq_lam_of_uncongested {G S N L : Type*} [Fintype L] {H : ℕ}
    (net : PowerNetwork G S N L) (duals : OEDDuals S N L H) (n : N) (t : Fin H)
    (hCong : ∀ l : L, duals.omegaOver l t = duals.omegaUnder l t) :
    lmp net duals n t = duals.lam t := by
  rw [lmp_apply]
  have hZero : ∑ l : L, net.ptdf l n * (duals.omegaOver l t - duals.omegaUnder l t) = 0 :=
    Finset.sum_eq_zero fun l _ ↦ by simp [hCong l]
  linarith

/-- Decision variables for the Single-Period Economic Dispatch problem (SED, eqs. (2a)–(2c)). -/
@[ext]
structure SEDDispatch (G S : Type*) where
  /-- Single-period dispatched energy $g_{i,t}$ of conventional generator $i$ [MWh]. -/
  g : G → ℝ
  /-- Single-period spinning reserve energy $r_{i,t}$ of conventional generator $i$ [MWh]. -/
  r : G → ℝ
  /-- Single-period discharge energy $p_{s,t}$ of storage unit $s$ [MWh]. -/
  p : S → ℝ
  /-- Single-period charge energy $b_{s,t}$ of storage unit $s$ [MWh]. -/
  b : S → ℝ

/-- Extract the single-period dispatch slice of an $H$-period OED schedule at period `t`. -/
def OEDSchedule.dispatchAt {G S : Type*} {H : ℕ} (sched : OEDSchedule G S H) (t : Fin H) :
    SEDDispatch G S where
  g i := sched.g i t
  r i := sched.r i t
  p s := sched.p s t
  b s := sched.b s t

/-- Unfolding identity for `OEDSchedule.dispatchAt`. -/
theorem OEDSchedule.dispatchAt_def {G S : Type*} {H : ℕ} (sched : OEDSchedule G S H)
    (t : Fin H) :
    sched.dispatchAt t = ⟨fun i ↦ sched.g i t, fun i ↦ sched.r i t,
      fun s ↦ sched.p s t, fun s ↦ sched.b s t⟩ :=
  (rfl)

/-- Generator output component of `OEDSchedule.dispatchAt`. -/
@[simp, grind =]
theorem OEDSchedule.dispatchAt_g {G S : Type*} {H : ℕ} (sched : OEDSchedule G S H)
    (t : Fin H) (i : G) : (sched.dispatchAt t).g i = sched.g i t := (rfl)

/-- Spinning reserve component of `OEDSchedule.dispatchAt`. -/
@[simp, grind =]
theorem OEDSchedule.dispatchAt_r {G S : Type*} {H : ℕ} (sched : OEDSchedule G S H)
    (t : Fin H) (i : G) : (sched.dispatchAt t).r i = sched.r i t := (rfl)

/-- Storage discharge component of `OEDSchedule.dispatchAt`. -/
@[simp, grind =]
theorem OEDSchedule.dispatchAt_p {G S : Type*} {H : ℕ} (sched : OEDSchedule G S H)
    (t : Fin H) (s : S) : (sched.dispatchAt t).p s = sched.p s t := (rfl)

/-- Storage charge component of `OEDSchedule.dispatchAt`. -/
@[simp, grind =]
theorem OEDSchedule.dispatchAt_b {G S : Type*} {H : ℕ} (sched : OEDSchedule G S H)
    (t : Fin H) (s : S) : (sched.dispatchAt t).b s = sched.b s t := (rfl)

/-- Single-period economic dispatch objective (eq. (2a)). -/
def sedObjective {G S N L : Type*} [Fintype G] [Fintype S]
    (net : PowerNetwork G S N L) (bidA bidB : S → ℝ) (disp : SEDDispatch G S) : ℝ :=
  (∑ i : G, net.cost i (disp.g i)) + ∑ s : S, (bidA s * disp.p s - bidB s * disp.b s)

/-- Function-level unfolding of `sedObjective`. -/
theorem sedObjective_def {G S N L : Type*} [Fintype G] [Fintype S]
    (net : PowerNetwork G S N L) (bidA bidB : S → ℝ) :
    sedObjective net bidA bidB = fun disp : SEDDispatch G S ↦
      (∑ i : G, net.cost i (disp.g i)) + ∑ s : S, (bidA s * disp.p s - bidB s * disp.b s) :=
  by rfl

/-- Evaluation of `sedObjective`. -/
@[simp, grind =]
theorem sedObjective_apply {G S N L : Type*} [Fintype G] [Fintype S]
    (net : PowerNetwork G S N L) (bidA bidB : S → ℝ) (disp : SEDDispatch G S) :
    sedObjective net bidA bidB disp =
      (∑ i : G, net.cost i (disp.g i)) + ∑ s : S, (bidA s * disp.p s - bidB s * disp.b s) :=
  by rfl

/-- Single-period net power injection at bus `n`. -/
noncomputable def singlePeriodNodalInjection {G S N L : Type*} [Fintype G] [Fintype S]
    (net : PowerNetwork G S N L) (d : N → ℝ)
    (g : G → ℝ) (p b : S → ℝ) (n : N) : ℝ :=
  (∑ i : G, ({j : G | net.genNode j = n}).indicator g i) +
    (∑ s : S, ({u : S | net.storageNode u = n}).indicator (fun u ↦ p u - b u) s) - d n

/-- Function-level unfolding of `singlePeriodNodalInjection`. -/
theorem singlePeriodNodalInjection_def {G S N L : Type*} [Fintype G] [Fintype S]
    (net : PowerNetwork G S N L) (d : N → ℝ) (g : G → ℝ) (p b : S → ℝ) :
    singlePeriodNodalInjection net d g p b = fun n ↦
      (∑ i : G, ({j : G | net.genNode j = n}).indicator g i) +
        (∑ s : S, ({u : S | net.storageNode u = n}).indicator (fun u ↦ p u - b u) s) - d n :=
  by rfl

/-- Pointwise evaluation of `singlePeriodNodalInjection`. -/
@[simp, grind =]
theorem singlePeriodNodalInjection_apply {G S N L : Type*} [Fintype G] [Fintype S]
    (net : PowerNetwork G S N L) (d : N → ℝ) (g : G → ℝ) (p b : S → ℝ) (n : N) :
    singlePeriodNodalInjection net d g p b n =
      (∑ i : G, ({j : G | net.genNode j = n}).indicator g i) +
        (∑ s : S, ({u : S | net.storageNode u = n}).indicator (fun u ↦ p u - b u) s) - d n :=
  by rfl

/-- Primal feasibility of a single-period dispatch (SED, eqs. (2a)–(2c)) given current
netload `d`, prior generator output `gPrev`, and prior storage SoC `ePrev`. -/
structure IsSEDFeasible {G S N L : Type*} [Fintype G] [Fintype S] [Fintype N] [Fintype L]
    (net : PowerNetwork G S N L) (d : N → ℝ)
    (gPrev : G → ℝ) (ePrev : S → ℝ) (disp : SEDDispatch G S) : Prop where
  /-- Single-period power balance eq. (1b). -/
  powerBalance : (∑ i : G, disp.g i) + ∑ s : S, (disp.p s - disp.b s) = ∑ n : N, d n
  /-- Single-period transmission line flow limits eq. (1c). -/
  lineFlow : ∀ l : L,
    |∑ n : N, net.ptdf l n * singlePeriodNodalInjection net d disp.g disp.p disp.b n| ≤
      net.fMax l
  /-- Single-period generator output and reserve headroom bounds eq. (1d). -/
  genBounds : ∀ i : G, net.gMin i ≤ disp.g i ∧ disp.g i ≤ net.gMax i - disp.r i
  /-- Single-period spinning reserve adequacy eq. (1e). -/
  reserve : net.reserveRatio * ∑ n : N, d n ≤ ∑ i : G, disp.r i
  /-- Single-period generator ramp limits eq. (1f) relative to `gPrev`. -/
  genRamp : ∀ i : G, -net.rampDown i ≤ disp.g i - gPrev i ∧ disp.g i - gPrev i ≤ net.rampUp i
  /-- SoC-constrained single-period storage charge power bound eq. (2b). -/
  storageChargeBound : ∀ s : S,
    0 ≤ disp.b s ∧ disp.b s ≤ min (net.pMax s) ((net.eMax s - ePrev s) / net.η s)
  /-- SoC-constrained single-period storage discharge power bound eq. (2c). -/
  storageDischargeBound : ∀ s : S,
    0 ≤ disp.p s ∧ disp.p s ≤ min (net.pMax s) ((ePrev s - net.eMin s) * net.η s)

/-- Helper showing that the previous-period SoC lies within `[eMin s, eMax s]`. -/
private lemma prevSoC_bounds {G S N L : Type*} {H : ℕ} (net : PowerNetwork G S N L)
    (e : S → Fin H → ℝ) (s : S) (t : Fin H)
    (hInit : net.eMin s ≤ net.eInit s ∧ net.eInit s ≤ net.eMax s)
    (hSoC : ∀ τ : Fin H, IsSoCWithinBoundsAt net e s τ) :
    net.eMin s ≤ prevSoC net e s t ∧ prevSoC net e s t ≤ net.eMax s := by
  rcases t with ⟨_ | k, hk⟩
  · exact hInit
  · exact hSoC ⟨k, Nat.lt_of_succ_lt hk⟩

/-- Any OED-feasible multi-period schedule restricts at every period `t` to a feasible solution
of the Single-Period Economic Dispatch problem (SED, eqs. (2b)–(2c)) whenever efficiencies
are positive and initial SoC lies within bounds. -/
theorem IsOEDFeasible.isSEDFeasible_at {G S N L : Type*} [Fintype G] [Fintype S]
    [Fintype N] [Fintype L] {H : ℕ}
    {net : PowerNetwork G S N L} {d : N → Fin H → ℝ} {sched : OEDSchedule G S H}
    (hFeas : IsOEDFeasible net d sched)
    (hη : ∀ s : S, 0 < net.η s)
    (hInit : ∀ s : S, net.eMin s ≤ net.eInit s ∧ net.eInit s ≤ net.eMax s)
    (t : Fin H) :
    IsSEDFeasible net (fun n ↦ d n t) (prevGen net sched.g · t) (prevSoC net sched.e · t)
      (sched.dispatchAt t) where
  powerBalance := hFeas.powerBalance t
  lineFlow l := hFeas.lineFlow l t
  genBounds i := hFeas.genBounds i t
  reserve := hFeas.reserve t
  genRamp i := hFeas.genRamp i t
  storageChargeBound s := by
    obtain ⟨hb0, hbMax, hp0, _⟩ := hFeas.storagePower s t
    refine ⟨hb0, le_min hbMax ?_⟩
    simp only [OEDSchedule.dispatchAt_b]
    rw [le_div_iff₀ (hη s)]
    obtain ⟨hPrevMin, hPrevMax⟩ := prevSoC_bounds net sched.e s t (hInit s) (hFeas.socBounds s)
    rcases mul_eq_zero.mp (hFeas.complementarity s t) with hbZero | hpZero
    · rw [hbZero, zero_mul]; linarith
    · have hDyn := (isSoCBalancedAt_iff net sched.p sched.b sched.e s t).mp (hFeas.socDynamics s t)
      have heMax := (hFeas.socBounds s t).2
      rw [hpZero, neg_zero, zero_div, zero_add] at hDyn
      linarith
  storageDischargeBound s := by
    obtain ⟨hb0, _, hp0, hpMax⟩ := hFeas.storagePower s t
    refine ⟨hp0, le_min hpMax ?_⟩
    simp only [OEDSchedule.dispatchAt_p]
    obtain ⟨hPrevMin, hPrevMax⟩ := prevSoC_bounds net sched.e s t (hInit s) (hFeas.socBounds s)
    rcases mul_eq_zero.mp (hFeas.complementarity s t) with hbZero | hpZero
    · have hDyn := (isSoCBalancedAt_iff net sched.p sched.b sched.e s t).mp (hFeas.socDynamics s t)
      have heMin := (hFeas.socBounds s t).1
      rw [hbZero, zero_mul, add_zero, neg_div] at hDyn
      have hDiv : sched.p s t / net.η s ≤ prevSoC net sched.e s t - net.eMin s := by linarith
      exact (div_le_iff₀ (hη s)).mp hDiv
    · rw [hpZero]; exact mul_nonneg (by linarith) (le_of_lt (hη s))

/-- Optimal hindsight storage discharge marginal cost $A_{s,t} = M_s + \theta_{s,t} / \eta_s$
(eq. (3a)). -/
noncomputable def hindsightDischargeCost (M η θ : ℝ) : ℝ :=
  M + θ / η

/-- Function-level unfolding of `hindsightDischargeCost`. -/
theorem hindsightDischargeCost_def (M η : ℝ) :
    hindsightDischargeCost M η = fun θ ↦ M + θ / η :=
  (rfl)

/-- Pointwise evaluation of `hindsightDischargeCost`. -/
@[simp, grind =]
theorem hindsightDischargeCost_apply (M η θ : ℝ) :
    hindsightDischargeCost M η θ = M + θ / η :=
  (rfl)

/-- Optimal hindsight storage charge marginal cost $B_{s,t} = \theta_{s,t} \eta_s - M_s$
(eq. (3b)). -/
def hindsightChargeCost (M η θ : ℝ) : ℝ :=
  θ * η - M

/-- Function-level unfolding of `hindsightChargeCost`. -/
theorem hindsightChargeCost_def (M η : ℝ) :
    hindsightChargeCost M η = fun θ ↦ θ * η - M :=
  (rfl)

/-- Pointwise evaluation of `hindsightChargeCost`. -/
@[simp, grind =]
theorem hindsightChargeCost_apply (M η θ : ℝ) :
    hindsightChargeCost M η θ = θ * η - M :=
  (rfl)

/-- Partial derivative of the SoC-relaxed discharge Lagrangian term
$p \mapsto M p + \theta p / \eta$ equals `hindsightDischargeCost M η θ`
(eq. (3a)). -/
theorem hasDerivAt_dischargeLagrangian (M η θ p : ℝ) :
    HasDerivAt (fun x ↦ M * x + θ * x / η) (hindsightDischargeCost M η θ) p := by
  have hFun : (fun x ↦ M * x + θ * x / η) = fun x ↦ (M + θ / η) * x := by ext x; ring
  rw [hFun, hindsightDischargeCost_apply]
  simpa using (hasDerivAt_id p).const_mul (M + θ / η)

/-- Negative partial derivative of the SoC-relaxed charge Lagrangian term
$b \mapsto -(M b - \theta b \eta)$ equals `hindsightChargeCost M η θ`
(eq. (3b)). -/
theorem hasDerivAt_chargeLagrangian (M η θ b : ℝ) :
    HasDerivAt (fun x ↦ -(M * x - θ * x * η)) (hindsightChargeCost M η θ) b := by
  have hFun : (fun x ↦ -(M * x - θ * x * η)) = fun x ↦ (θ * η - M) * x := by ext x; ring
  rw [hFun, hindsightChargeCost_apply]
  simpa using (hasDerivAt_id b).const_mul (θ * η - M)

/-- Partial Lagrangian relaxing the inter-temporal SoC dynamics eq. (1k) with multipliers
$\theta_{s,t}$ (Remark 1 and Section III-B). -/
noncomputable def oedSoCLagrangian {G S N L : Type*} [Fintype G] [Fintype S] {H : ℕ}
    (net : PowerNetwork G S N L) (sched : OEDSchedule G S H) (θ : S → Fin H → ℝ) : ℝ :=
  oedObjective net sched +
    ∑ t : Fin H, ∑ s : S,
      θ s t * (sched.e s t - prevSoC net sched.e s t + sched.p s t / net.η s -
        sched.b s t * net.η s)

/-- Function-level unfolding of `oedSoCLagrangian`. -/
theorem oedSoCLagrangian_def {G S N L : Type*} [Fintype G] [Fintype S] {H : ℕ}
    (net : PowerNetwork G S N L) (sched : OEDSchedule G S H) :
    oedSoCLagrangian net sched = fun θ : S → Fin H → ℝ ↦
      oedObjective net sched +
        ∑ t : Fin H, ∑ s : S,
          θ s t * (sched.e s t - prevSoC net sched.e s t + sched.p s t / net.η s -
            sched.b s t * net.η s) :=
  by rfl

/-- Evaluation of `oedSoCLagrangian`. -/
@[simp, grind =]
theorem oedSoCLagrangian_apply {G S N L : Type*} [Fintype G] [Fintype S] {H : ℕ}
    (net : PowerNetwork G S N L) (sched : OEDSchedule G S H) (θ : S → Fin H → ℝ) :
    oedSoCLagrangian net sched θ =
      oedObjective net sched +
        ∑ t : Fin H, ∑ s : S,
          θ s t * (sched.e s t - prevSoC net sched.e s t + sched.p s t / net.η s -
            sched.b s t * net.η s) :=
  by rfl

/-- On any schedule satisfying the SoC dynamics eq. (1k), the partial SoC Lagrangian equals
the OED objective. -/
theorem oedSoCLagrangian_eq_oedObjective_of_feasible {G S N L : Type*} [Fintype G] [Fintype S]
    {H : ℕ} (net : PowerNetwork G S N L) (sched : OEDSchedule G S H) (θ : S → Fin H → ℝ)
    (hDyn : ∀ (s : S) (t : Fin H), IsSoCBalancedAt net sched.p sched.b sched.e s t) :
    oedSoCLagrangian net sched θ = oedObjective net sched := by
  have hZero : ∀ t : Fin H, ∑ s : S,
      θ s t * (sched.e s t - prevSoC net sched.e s t + sched.p s t / net.η s -
        sched.b s t * net.η s) = 0 := by
    intro t
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hs := (isSoCBalancedAt_iff net sched.p sched.b sched.e s t).mp (hDyn s t)
    rw [neg_div] at hs
    have hDiff : sched.e s t - prevSoC net sched.e s t + sched.p s t / net.η s -
        sched.b s t * net.η s = 0 := by linarith
    rw [hDiff, mul_zero]
  simp [oedSoCLagrangian_apply, hZero]

/-- Exact partial Lagrangian relaxation identity (Remark 1 & eq. (3)): relaxing eq. (1k)
with multipliers $\theta_{s,t}$ decomposes `oedSoCLagrangian` into the sum of single-period SED
objectives (eq. (2a)) evaluated at `hindsightDischargeCost` and `hindsightChargeCost`
plus the SoC multiplier terms $\sum_{s,t} \theta_{s,t}(e_{s,t} - e_{s,t-1})$. -/
theorem oed_soCLagrangian_eq_sed_sum {G S N L : Type*} [Fintype G] [Fintype S] {H : ℕ}
    (net : PowerNetwork G S N L) (sched : OEDSchedule G S H) (θ : S → Fin H → ℝ) :
    oedSoCLagrangian net sched θ =
      (∑ t : Fin H,
        sedObjective net
          (fun s ↦ hindsightDischargeCost (net.degCost s) (net.η s) (θ s t))
          (fun s ↦ hindsightChargeCost (net.degCost s) (net.η s) (θ s t))
          (sched.dispatchAt t)) +
      ∑ t : Fin H, ∑ s : S, θ s t * (sched.e s t - prevSoC net sched.e s t) := by
  simp only [oedSoCLagrangian_apply, oedObjective_apply, sedObjective_apply,
    OEDSchedule.dispatchAt_g, OEDSchedule.dispatchAt_p, OEDSchedule.dispatchAt_b,
    hindsightDischargeCost_apply, hindsightChargeCost_apply]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hStorage :
      (∑ s : S, net.degCost s * (sched.p s t + sched.b s t)) +
        ∑ s : S, θ s t * (sched.e s t - prevSoC net sched.e s t +
          sched.p s t / net.η s - sched.b s t * net.η s) =
      (∑ s : S, ((net.degCost s + θ s t / net.η s) * sched.p s t -
        (θ s t * net.η s - net.degCost s) * sched.b s t)) +
      ∑ s : S, θ s t * (sched.e s t - prevSoC net sched.e s t) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  linarith

/-- Telescoping identity over a horizon $H = m + 1$ isolating the terminal SoC value
$\theta_{s,m} e_{s,m}$, initial SoC value $-\theta_{s,0} e_{s,-1}$, and interior SoC dual
differences $(\theta_{s,t} - \theta_{s,t+1}) e_{s,t}$ (Remark 1). -/
theorem sum_theta_soc_diff_eq {G S N L : Type*} {m : ℕ}
    (net : PowerNetwork G S N L) (e : S → Fin (m + 1) → ℝ) (θ : S → Fin (m + 1) → ℝ) (s : S) :
    (∑ t : Fin (m + 1), θ s t * (e s t - prevSoC net e s t)) =
      θ s (Fin.last m) * e s (Fin.last m) - θ s 0 * net.eInit s +
        ∑ k : Fin m, (θ s k.castSucc - θ s k.succ) * e s k.castSucc := by
  induction m with
  | zero =>
    rw [Fin.sum_univ_succ]
    have h0 : prevSoC net e s 0 = net.eInit s := rfl
    simp [Fin.last_zero, h0]
    ring
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hLast : prevSoC net e s (Fin.last (m + 1)) = e s (Fin.last m).castSucc := rfl
    have hRest :
        (∑ i : Fin (m + 1), θ s i.castSucc * (e s i.castSucc - prevSoC net e s i.castSucc)) =
        ∑ i : Fin (m + 1), (fun s' j ↦ θ s' j.castSucc) s i *
          ((fun s' j ↦ e s' j.castSucc) s i -
            prevSoC net (fun s' j ↦ e s' j.castSucc) s i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases i with ⟨_ | j, hj⟩ <;> rfl
    rw [hRest, ih (fun s' j ↦ e s' j.castSucc) (fun s' j ↦ θ s' j.castSucc),
      Fin.sum_univ_castSucc, hLast]
    have hZero : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
    have hLastSucc : (Fin.last m).succ = Fin.last (m + 1) := rfl
    have hCast : ∀ x : Fin m, x.succ.castSucc = x.castSucc.succ := fun _ ↦ rfl
    simp only [hZero, hLastSucc, hCast]
    ring

/-- Concrete 2-node, 1-line, 2-generator, 1-storage power network with strictly convex quadratic
generator costs and non-trivial DC-OPF PTDF (`1/2` and `-1/2`). -/
private noncomputable def witnessNetwork : PowerNetwork (Fin 2) (Fin 1) (Fin 2) (Fin 1) where
  cost i x := if i = 0 then x ^ 2 + 10 * x else 2 * x ^ 2 + 30 * x
  genNode i := i
  gMin _ := 0
  gMax _ := 10
  rampDown _ := 5
  rampUp _ := 5
  gInit i := if i = 0 then 4 else 1
  reserveRatio := 1 / 10
  ptdf _ n := if n = 0 then 1 / 2 else -(1 / 2)
  fMax _ := 3
  storageNode _ := 1
  degCost _ := 1
  pMax _ := 4
  eMin _ := 0
  eMax _ := 10
  η _ := 1 / 2
  eInit _ := 2

/-- Two-period netload profile for the witness network. -/
private def witnessDemand : Fin 2 → Fin 2 → ℝ
  | 0, 0 => 1
  | 0, 1 => 1
  | 1, 0 => 2
  | 1, 1 => 6

/-- Two-period OED schedule on `witnessNetwork` exhibiting active charging in period `0`
(`b = 2`) and active discharging in period `1` (`p = 1`). -/
private def witnessSchedule : OEDSchedule (Fin 2) (Fin 1) 2 where
  g i t := if i = 0 then 4 else if t = 0 then 1 else 2
  r _ _ := 1
  p _ t := if t = 0 then 0 else 1
  b _ t := if t = 0 then 2 else 0
  e _ t := if t = 0 then 3 else 1

/-- Two-period dual variables on `witnessNetwork` with congested peak line flow (`omegaOver = 20`
in period `1`) producing an LMP spread (`LMP_{0,1} = 18`, `LMP_{1,1} = 38`). -/
private def witnessDuals : OEDDuals (Fin 1) (Fin 2) (Fin 1) 2 where
  lam t := if t = 0 then 18 else 28
  omegaUnder _ _ := 0
  omegaOver _ t := if t = 0 then 0 else 20
  theta _ t := if t = 0 then 38 else 0

/-- OED feasibility proof for the concrete 2-node, 2-period arbitrage witness. -/
private lemma witnessSchedule_isOEDFeasible :
    IsOEDFeasible witnessNetwork witnessDemand witnessSchedule where
  powerBalance t := by
    fin_cases t <;>
      simp [isPowerBalancedAt_iff, witnessSchedule, witnessDemand, Fin.sum_univ_two] <;> norm_num
  lineFlow l t := by
    fin_cases l; fin_cases t <;>
      simp [isLineFlowFeasibleAt_iff, nodalInjection_apply, Set.indicator, witnessNetwork,
        witnessSchedule, witnessDemand, Fin.sum_univ_two] <;> norm_num
  genBounds i t := by
    fin_cases i <;> fin_cases t <;>
      simp [isGenWithinBoundsAt_iff, witnessNetwork, witnessSchedule] <;> norm_num
  reserve t := by
    fin_cases t <;>
      simp [isReserveAdequateAt_iff, witnessNetwork, witnessSchedule, witnessDemand,
        Fin.sum_univ_two] <;> norm_num
  genRamp i t := by
    fin_cases i <;> fin_cases t <;>
      simp [isGenRampFeasibleAt_iff, prevGen_def, witnessNetwork, witnessSchedule]; norm_num
  storagePower s t := by
    fin_cases s; fin_cases t <;>
      simp [isStoragePowerFeasibleAt_iff, witnessNetwork, witnessSchedule]; norm_num
  complementarity s t := by
    fin_cases s; fin_cases t <;> simp [isComplementaryAt_iff, witnessSchedule]
  socBounds s t := by
    fin_cases s; fin_cases t <;>
      simp [isSoCWithinBoundsAt_iff, witnessNetwork, witnessSchedule]; norm_num
  socDynamics s t := by
    fin_cases s; fin_cases t <;>
      simp [isSoCBalancedAt_iff, prevSoC_def, witnessNetwork, witnessSchedule] <;> norm_num

/-- Existence of a concrete, non-degenerate 2-node, 1-line, 2-generator, 1-storage, 2-period
witness satisfying OED and SED feasibility with strictly convex quadratic generator costs,
non-trivial PTDF, active arbitrage (`b > 0` in period 0, `p > 0` in period 1), and a positive
LMP spread (`lmp node1 ≠ lmp node0`). -/
theorem exists_nondegenerate_oed_sed_witness :
    ∃ (net : PowerNetwork (Fin 2) (Fin 1) (Fin 2) (Fin 1))
      (d : Fin 2 → Fin 2 → ℝ)
      (sched : OEDSchedule (Fin 2) (Fin 1) 2)
      (duals : OEDDuals (Fin 1) (Fin 2) (Fin 1) 2),
      (∀ i : Fin 2, ∀ x y : ℝ, x ≠ y → ∀ α β : ℝ, 0 < α → 0 < β → α + β = 1 →
        net.cost i (α * x + β * y) < α * net.cost i x + β * net.cost i y) ∧
      net.ptdf 0 0 ≠ net.ptdf 0 1 ∧
      IsOEDFeasible net d sched ∧
      (∀ t : Fin 2,
        IsSEDFeasible net (fun n ↦ d n t) (prevGen net sched.g · t) (prevSoC net sched.e · t)
          (sched.dispatchAt t)) ∧
      0 < sched.b 0 0 ∧
      0 < sched.p 0 1 ∧
      lmp net duals 1 1 ≠ lmp net duals 0 1 := by
  refine ⟨witnessNetwork, witnessDemand, witnessSchedule, witnessDuals, ?_, ?_,
    witnessSchedule_isOEDFeasible, ?_, ?_, ?_, ?_⟩
  · intro i x y hxy α β hα hβ hSum
    have hSq : 0 < α * β * (x - y) ^ 2 :=
      mul_pos (mul_pos hα hβ) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
    obtain rfl : β = 1 - α := by linarith
    fin_cases i <;> dsimp [witnessNetwork]
    · have hId : α * (x ^ 2 + 10 * x) + (1 - α) * (y ^ 2 + 10 * y) -
          ((α * x + (1 - α) * y) ^ 2 + 10 * (α * x + (1 - α) * y)) =
          α * (1 - α) * (x - y) ^ 2 := by ring
      linarith
    · have hId : α * (2 * x ^ 2 + 30 * x) + (1 - α) * (2 * y ^ 2 + 30 * y) -
          (2 * (α * x + (1 - α) * y) ^ 2 + 30 * (α * x + (1 - α) * y)) =
          2 * (α * (1 - α) * (x - y) ^ 2) := by ring
      linarith
  · norm_num [witnessNetwork]
  · intro t
    exact witnessSchedule_isOEDFeasible.isSEDFeasible_at
      (fun s ↦ by fin_cases s; norm_num [witnessNetwork])
      (fun s ↦ by fin_cases s; norm_num [witnessNetwork])
      t
  · norm_num [witnessSchedule]
  · norm_num [witnessSchedule]
  · norm_num [lmp_apply, witnessNetwork, witnessDuals, Fin.sum_univ_one]

end Papers.arxiv_2502_18598

end
