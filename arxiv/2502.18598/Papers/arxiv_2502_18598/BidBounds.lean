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

public import Papers.arxiv_2502_18598.ChanceConstrainedDispatch

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2502_18598.DispatchOptimality
import TauCeti.Probability.Density

/-!
# Locational Energy Storage Bid Bounds and Anticipated Risk-Aware LMP Identities

This module formalizes Section IV-A (Theorem 1 and Corollary 1) and the marginal-generator /
probabilistic domination steps of Appendix A (eqs. `(10)`, `(13)`–`(14)`) of Ning Qi and Bolun Xu,
*Locational Energy Storage Bid Bounds for Facilitating Social Welfare Convergence*
(`arXiv:2502.18598v3`):

1. **Locational storage bid bounds (`dischargeBidBound`, `chargeBidBound`, eqs. `(6a)`–`(6b)`)**:
   discharge offer ceiling $\overline{A}_{s,t} = M_s + \max(\hat{\theta}_{s,t})/\eta_s$ and charge
   bid ceiling $\overline{B}_{s,t} = \min(\hat{\theta}_{s,t})\eta_s - M_s$, with pointwise and
   probabilistic domination of OED hindsight marginal costs.
2. **Marginal generator LMP representation (`congestionCost`, `marginalGenOutput`,
   `marginalGenLmp`, `IsMarginalGenAt`, `IsKKTStationary.riskAwareLmp_eq_marginalGenLmp`,
   eqs. `(13a)`–`(13b)`)**: nodal LMP decomposed into marginal
   generator marginal cost at residual netload plus bus-to-bus congestion differential, derived
   directly from KKT stationarity (`IsKKTStationary`) and power balance (`IsPowerBalancedAt`).
3. **Repaired probabilistic LMP bound & Section III-D quantile bridge
   (`marginalGenOutput_le_of_quantile`, `prob_lmpOED_le_riskAwareLmp`,
   `prob_lmpOED_le_riskAwareLmp_of_quantile`, eq. `(14)`)**: measure-theoretic
   proof that convex marginal generator cost and $(1 - \epsilon)$-quantile netload coverage under
   $d_{n,t}(\omega) = \mu_{n,t} + \sigma_{n,t} Z_t(\omega)$ and
   $d^+_{n,t} = \mu_{n,t} + F^{-1}(1 - \epsilon)\sigma_{n,t}$ yield
   $\mathbb{P}(\mathrm{LMP}_{m,t}(\omega) \le \widehat{\mathrm{LMP}}_{m,t}) \ge 1 - \epsilon$.
4. **Opportunity-cost bounds and Theorem 1 (`prob_thetaOED_le_sup_thetaCED`,
   `prob_thetaOED_le_sup_thetaOED_le_sup_thetaCED`, `prob_inf_thetaOED_le_inf_thetaCED`,
   `theorem_1_discharge_bid_bound`, `theorem_1_discharge_bid_bound_of_quantile`,
   `theorem_1_charge_bid_bound_inf`, `theorem_1_charge_bid_bound_inf_of_quantile`,
   `theorem_1_charge_bid_bound_at`, `theorem_1_charge_bid_bound_at_of_quantile`,
   eqs. `(10a)`–`(10b)`)**: end-to-end derivation of opportunity-cost bounds `(10a)`–`(10b)`
   (including the two-step inequality $\max(\hat{\theta}_{s,t}) \ge \max(\theta_{s,t}) \ge
   \theta_{s,t}$) and locational bid-bound guarantees `(6a)`–`(6b)`.
5. **Corollary 1 (`corollary_1_dischargeBidBound_eq_sup_riskAwareLmp`,
   `corollary_1_chargeBidBound_eq_inf_riskAwareLmp`, Corollary 1, eq. `(7)`)**: equality of
   anticipated locational bid bounds with the maximum and minimum risk-aware LMPs across cleared
   periods on a `PowerNetwork`.
6. **Non-degenerate 3-bus, 3-period witness (`exists_nondegenerate_theorem_1_witness`)**: concrete
   multi-bus network with active peak line congestion under a continuous symmetric unimodal netload
   law at interior risk level $\epsilon = 1/5$ ($q = \frac{3}{5}\sqrt{3}$, exact coverage
   $4/5 < 1$), jointly inhabiting `IsOEDFeasible`, `IsCEDReformulatedFeasible`, `IsCEDFeasible`,
   Theorem 1, and Corollary 1 on one unified `(schedCED, dualsCED)` and `(schedOED, dualsOED)` pair.

## Main declarations

- `dischargeBidBound`, `chargeBidBound`, `prob_hindsightDischargeCost_le_dischargeBidBound`,
  `prob_hindsightChargeCost_le_chargeBidBound`.
- `congestionCost`, `marginalGenOutput`, `marginalGenOutput_eq_of_isPowerBalancedAt`,
  `marginalGenOutput_le_of_quantile`, `marginalGenLmp`, `IsMarginalGenAt`,
  `IsKKTStationary.riskAwareLmp_eq_marginalGenLmp`, `lmp_eq_marginalGenLmp`.
- `prob_lmpOED_le_riskAwareLmp`, `prob_lmpOED_le_riskAwareLmp_of_quantile`,
  `prob_thetaOED_le_sup_thetaCED`, `prob_thetaOED_le_sup_thetaOED_le_sup_thetaCED`,
  `prob_inf_thetaOED_le_inf_thetaCED`.
- `theorem_1_discharge_bid_bound`, `theorem_1_discharge_bid_bound_of_quantile`,
  `theorem_1_charge_bid_bound_inf`, `theorem_1_charge_bid_bound_inf_of_quantile`,
  `theorem_1_charge_bid_bound_at`, `theorem_1_charge_bid_bound_at_of_quantile`.
- `corollary_1_dischargeBidBound_eq_sup_riskAwareLmp`,
  `corollary_1_chargeBidBound_eq_inf_riskAwareLmp`,
  `corollary_1_dischargeBidBound_eq_riskAwareLmp_at`,
  `corollary_1_chargeBidBound_eq_riskAwareLmp_at`.
- `exists_nondegenerate_theorem_1_witness`.

## Source correspondence

- `CCOP.tex` (`arXiv:2502.18598v3`, Section IV-A):
  Theorem 1 (eqs. `(6a)`–`(6b)`), Corollary 1 (eq. `(7)`).
- `CCOP.tex` (`arXiv:2502.18598v3`, Appendix A):
  eqs. `(10a)`–`(10b)`, eqs. `(13a)`–`(13b)`, and eq. `(14)`.
-/

public section

namespace Papers.arxiv_2502_18598

open MeasureTheory Set

/-! ### Section IV-A: Locational Storage Bid Bounds and Pointwise / Probabilistic Domination -/

/-- Upper bid bound $\overline{A}_{s,t} = M_s + \theta_{\max} / \eta_s$ limiting storage discharge
offers (eq. (6b)). -/
noncomputable def dischargeBidBound (M η θMax : ℝ) : ℝ :=
  M + θMax / η

/-- Function-level unfolding of `dischargeBidBound`. -/
theorem dischargeBidBound_def (M η : ℝ) :
    dischargeBidBound M η = fun θMax ↦ M + θMax / η :=
  (rfl)

/-- Pointwise evaluation of `dischargeBidBound`. -/
@[simp, grind =]
theorem dischargeBidBound_apply (M η θMax : ℝ) :
    dischargeBidBound M η θMax = M + θMax / η :=
  (rfl)

/-- Upper bid bound $\overline{B}_{s,t} = \theta_{\min} \eta_s - M_s$ limiting storage charge bids
(eq. (6b)). -/
def chargeBidBound (M η θMin : ℝ) : ℝ :=
  θMin * η - M

/-- Function-level unfolding of `chargeBidBound`. -/
theorem chargeBidBound_def (M η : ℝ) :
    chargeBidBound M η = fun θMin ↦ θMin * η - M :=
  (rfl)

/-- Pointwise evaluation of `chargeBidBound`. -/
@[simp, grind =]
theorem chargeBidBound_apply (M η θMin : ℝ) :
    chargeBidBound M η θMin = θMin * η - M :=
  (rfl)

/-- Pointwise monotonicity of hindsight discharge marginal cost with respect to the opportunity
value dual when one-way efficiency is positive. -/
theorem hindsightDischargeCost_le_dischargeBidBound {M η θ θMax : ℝ} (hη : 0 < η)
    (hθ : θ ≤ θMax) :
    hindsightDischargeCost M η θ ≤ dischargeBidBound M η θMax := by
  rw [hindsightDischargeCost_apply, dischargeBidBound_apply]
  exact add_le_add_right (div_le_div_of_nonneg_right hθ hη.le) M

/-- Pointwise monotonicity of hindsight charge marginal cost with respect to the opportunity value
dual when one-way efficiency is positive. -/
theorem hindsightChargeCost_le_chargeBidBound {M η θ θMin : ℝ} (hη : 0 < η)
    (hθ : θ ≤ θMin) :
    hindsightChargeCost M η θ ≤ chargeBidBound M η θMin := by
  rw [hindsightChargeCost_apply, chargeBidBound_apply]
  exact sub_le_sub_right (mul_le_mul_of_nonneg_right hθ hη.le) M

/-- Probabilistic domination of hindsight discharge marginal cost by `dischargeBidBound`
(eq. (6a)): whenever $\mathbb{P}(\theta(\omega) \le \theta_{\max})
\ge 1 - \epsilon$ and $\eta > 0$,
$\mathbb{P}(A_{s,t}(\omega) \le \overline{A}_{s,t}) \ge 1 - \epsilon$. -/
theorem prob_hindsightDischargeCost_le_dischargeBidBound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {M η θMax ε : ℝ} {θ : Ω → ℝ} (hη : 0 < η)
    (hθ : 1 - ε ≤ P.real {ω | θ ω ≤ θMax}) :
    1 - ε ≤ P.real {ω | hindsightDischargeCost M η (θ ω) ≤ dischargeBidBound M η θMax} :=
  hθ.trans (measureReal_mono (fun _ hω ↦ hindsightDischargeCost_le_dischargeBidBound hη hω)
    (measure_ne_top P _))

/-- Probabilistic domination of hindsight charge marginal cost by `chargeBidBound`
(eq. (6a)): whenever $\mathbb{P}(\theta(\omega) \le \theta_{\min})
\ge 1 - \epsilon$ and $\eta > 0$,
$\mathbb{P}(B_{s,t}(\omega) \le \overline{B}_{s,t}) \ge 1 - \epsilon$. -/
theorem prob_hindsightChargeCost_le_chargeBidBound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {M η θMin ε : ℝ} {θ : Ω → ℝ} (hη : 0 < η)
    (hθ : 1 - ε ≤ P.real {ω | θ ω ≤ θMin}) :
    1 - ε ≤ P.real {ω | hindsightChargeCost M η (θ ω) ≤ chargeBidBound M η θMin} :=
  hθ.trans (measureReal_mono (fun _ hω ↦ hindsightChargeCost_le_chargeBidBound hη hω)
    (measure_ne_top P _))

/-! ### Appendix A: Marginal Generator LMP Representation and Probabilistic LMP Bound -/

/-- Nodal transmission congestion component
$\mathrm{LMP}^{\mathrm{c}}_{n,t} = -\sum_{l \in \mathcal{L}} \pi_{l-n}
(\overline{\omega}_{l,t} - \underline{\omega}_{l,t})$ (Appendix A, eqs. (13a)–(13b)). -/
def congestionCost {G S N L : Type*} [Fintype L] {H : ℕ}
    (net : PowerNetwork G S N L) (omegaUnder omegaOver : L → Fin H → ℝ)
    (n : N) (t : Fin H) : ℝ :=
  -∑ l : L, net.ptdf l n * (omegaOver l t - omegaUnder l t)

/-- Function-level unfolding of `congestionCost`. -/
theorem congestionCost_def {G S N L : Type*} [Fintype L] {H : ℕ}
    (net : PowerNetwork G S N L) (omegaUnder omegaOver : L → Fin H → ℝ) :
    congestionCost net omegaUnder omegaOver = fun n t ↦
      -∑ l : L, net.ptdf l n * (omegaOver l t - omegaUnder l t) :=
  by rfl

/-- Pointwise evaluation of `congestionCost`. -/
@[simp, grind =]
theorem congestionCost_apply {G S N L : Type*} [Fintype L] {H : ℕ}
    (net : PowerNetwork G S N L) (omegaUnder omegaOver : L → Fin H → ℝ)
    (n : N) (t : Fin H) :
    congestionCost net omegaUnder omegaOver n t =
      -∑ l : L, net.ptdf l n * (omegaOver l t - omegaUnder l t) :=
  by rfl

/-- Residual output $g_{i,t} = \sum_n d_{n,t} - \sum_s (p_{s,t} - b_{s,t}) - \sum_{j \ne i} g_{j,t}$
of marginal generator `i` implied by system power balance in period `t` (Appendix A,
eqs. (13a)–(13b)). -/
noncomputable def marginalGenOutput {G S N : Type*} [Fintype G] [Fintype S] [Fintype N]
    {H : ℕ} (d : N → Fin H → ℝ) (g : G → Fin H → ℝ) (p b : S → Fin H → ℝ)
    (i : G) (t : Fin H) : ℝ :=
  (∑ n : N, d n t) - (∑ s : S, (p s t - b s t)) -
    ∑ j : G, ({i}ᶜ : Set G).indicator (fun k ↦ g k t) j

/-- Function-level unfolding of `marginalGenOutput`. -/
theorem marginalGenOutput_def {G S N : Type*} [Fintype G] [Fintype S] [Fintype N]
    {H : ℕ} (d : N → Fin H → ℝ) (g : G → Fin H → ℝ) (p b : S → Fin H → ℝ) :
    marginalGenOutput d g p b = fun i t ↦
      (∑ n : N, d n t) - (∑ s : S, (p s t - b s t)) -
        ∑ j : G, ({i}ᶜ : Set G).indicator (fun k ↦ g k t) j :=
  by rfl

/-- Pointwise evaluation of `marginalGenOutput`. -/
@[simp, grind =]
theorem marginalGenOutput_apply {G S N : Type*} [Fintype G] [Fintype S] [Fintype N]
    {H : ℕ} (d : N → Fin H → ℝ) (g : G → Fin H → ℝ) (p b : S → Fin H → ℝ)
    (i : G) (t : Fin H) :
    marginalGenOutput d g p b i t =
      (∑ n : N, d n t) - (∑ s : S, (p s t - b s t)) -
        ∑ j : G, ({i}ᶜ : Set G).indicator (fun k ↦ g k t) j :=
  by rfl

/-- Under system power balance in period `t`, `marginalGenOutput` recovers `g i t`. -/
theorem marginalGenOutput_eq_of_isPowerBalancedAt {G S N : Type*} [Fintype G] [Fintype S]
    [Fintype N] {H : ℕ} {d : N → Fin H → ℝ} {g : G → Fin H → ℝ}
    {p b : S → Fin H → ℝ} {t : Fin H} (hBal : IsPowerBalancedAt d g p b t) (i : G) :
    marginalGenOutput d g p b i t = g i t := by
  classical
  have hSplit : ∑ j : G, g j t = g i t + ∑ j ∈ Finset.univ.erase i, g j t :=
    (Finset.add_sum_erase Finset.univ (fun j ↦ g j t) (Finset.mem_univ i)).symm
  have hInd : (∑ j : G, ({i}ᶜ : Set G).indicator (fun k ↦ g k t) j) =
      ∑ j ∈ Finset.univ.erase i, g j t := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hi : ({i}ᶜ : Set G).indicator (fun k ↦ g k t) i = 0 := by simp [Set.indicator]
    rw [hi, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjne : j ≠ i := Finset.ne_of_mem_erase hj
    simp [Set.indicator, hjne]
  have hBal' := (isPowerBalancedAt_iff d g p b t).mp hBal
  rw [marginalGenOutput_apply, hInd]
  linarith

/-- Locational marginal price at bus `m` expressed through marginal generator `i`'s marginal cost
and the congestion cost differential between buses `m` and `net.genNode i` (eqs. (13a)–(13b)). -/
noncomputable def marginalGenLmp {G S N L : Type*} [Fintype G] [Fintype S] [Fintype N]
    [Fintype L] {H : ℕ} (net : PowerNetwork G S N L)
    (duals : OEDDuals S N L H) (d : N → Fin H → ℝ) (g : G → Fin H → ℝ)
    (p b : S → Fin H → ℝ) (i : G) (m : N) (t : Fin H) : ℝ :=
  deriv (net.cost i) (marginalGenOutput d g p b i t) +
    congestionCost net duals.omegaUnder duals.omegaOver m t -
    congestionCost net duals.omegaUnder duals.omegaOver (net.genNode i) t

/-- Pointwise evaluation of `marginalGenLmp`. -/
@[simp, grind =]
theorem marginalGenLmp_apply {G S N L : Type*} [Fintype G] [Fintype S] [Fintype N]
    [Fintype L] {H : ℕ} (net : PowerNetwork G S N L)
    (duals : OEDDuals S N L H) (d : N → Fin H → ℝ) (g : G → Fin H → ℝ)
    (p b : S → Fin H → ℝ) (i : G) (m : N) (t : Fin H) :
    marginalGenLmp net duals d g p b i m t =
      deriv (net.cost i) (marginalGenOutput d g p b i t) +
        congestionCost net duals.omegaUnder duals.omegaOver m t -
        congestionCost net duals.omegaUnder duals.omegaOver (net.genNode i) t :=
  by rfl

/-- Non-binding capacity and ramp multiplier condition identifying conventional generator `i` as a
marginal unit in period `t` ($\underline{\nu}_{i,t} = \overline{\nu}_{i,t} =
\underline{\kappa}_{i,t} = \overline{\kappa}_{i,t} = \underline{\kappa}_{i,t+1} =
\overline{\kappa}_{i,t+1} = 0$, Appendix A, `CCOP.tex:919` with forward ramp coupling). -/
def IsMarginalGenAt {G S N L : Type*} {H : ℕ}
    (duals : CEDDuals G S N L H) (i : G) (t : Fin H) : Prop :=
  duals.nuUnder i t = 0 ∧ duals.nuOver i t = 0 ∧
    duals.kappaUnder i t = 0 ∧ duals.kappaOver i t = 0 ∧
    nextKappaUnder duals i t = 0 ∧ nextKappaOver duals i t = 0

/-- Equivalence characterizing `IsMarginalGenAt`. -/
@[grind =]
theorem isMarginalGenAt_iff {G S N L : Type*} {H : ℕ}
    (duals : CEDDuals G S N L H) (i : G) (t : Fin H) :
    IsMarginalGenAt duals i t ↔
      duals.nuUnder i t = 0 ∧ duals.nuOver i t = 0 ∧
        duals.kappaUnder i t = 0 ∧ duals.kappaOver i t = 0 ∧
        nextKappaUnder duals i t = 0 ∧ nextKappaOver duals i t = 0 :=
  by rfl

/-- **Marginal generator LMP identity from KKT stationarity (eqs. (13a)–(13b))**: when KKT
stationarity and system power balance hold in period `t` and unit `i`
is a marginal generator (`IsMarginalGenAt duals i t`), the nodal LMP at any bus `m` equals
`marginalGenLmp`. -/
theorem IsKKTStationary.riskAwareLmp_eq_marginalGenLmp {G S N L : Type*} [Fintype G]
    [Fintype S] [Fintype N] [Fintype L] {H : ℕ}
    {net : PowerNetwork G S N L} {sched : OEDSchedule G S H} {duals : CEDDuals G S N L H}
    {d : N → Fin H → ℝ} {i : G} {t : Fin H}
    (hKKT : IsKKTStationary net sched duals)
    (hBal : IsPowerBalancedAt d sched.g sched.p sched.b t)
    (hMarg : IsMarginalGenAt duals i t) (m : N) :
    riskAwareLmp net duals m t =
      marginalGenLmp net duals.toOEDDuals d sched.g sched.p sched.b i m t := by
  obtain ⟨hNuU, hNuO, hKapU, hKapO, hNextU, hNextO⟩ := (isMarginalGenAt_iff duals i t).mp hMarg
  have hStat := hKKT.genStationarity i t
  rw [hNuU, hNuO, hKapU, hKapO, hNextU, hNextO] at hStat
  rw [riskAwareLmp_apply, marginalGenLmp_apply,
    marginalGenOutput_eq_of_isPowerBalancedAt hBal i]
  simp only [congestionCost_apply, CEDDuals.toOEDDuals_omegaUnder, CEDDuals.toOEDDuals_omegaOver]
  linarith

/-- Nodal `OEDDuals` form of the marginal generator LMP identity (eq. (13b)). -/
theorem lmp_eq_marginalGenLmp {G S N L : Type*} [Fintype G] [Fintype S] [Fintype N]
    [Fintype L] {H : ℕ} (net : PowerNetwork G S N L)
    (duals : OEDDuals S N L H) (d : N → Fin H → ℝ) (g : G → Fin H → ℝ)
    (p b : S → Fin H → ℝ) (i : G) (m : N) (t : Fin H)
    (hBal : IsPowerBalancedAt d g p b t)
    (hStat : deriv (net.cost i) (g i t) +
      ∑ l : L, net.ptdf l (net.genNode i) * (duals.omegaOver l t - duals.omegaUnder l t) -
      duals.lam t = 0) :
    lmp net duals m t = marginalGenLmp net duals d g p b i m t := by
  have hStat' : deriv (net.cost i) (g i t) +
      ∑ l : L, net.ptdf l (net.genNode i) * (duals.omegaOver l t - duals.omegaUnder l t) =
      duals.lam t := by linarith
  rw [lmp_apply, marginalGenLmp_apply, marginalGenOutput_eq_of_isPowerBalancedAt hBal i,
    congestionCost_apply, congestionCost_apply]
  linarith

/-- **Repaired probabilistic LMP upper bound (eq. (14))**: when marginal
generator `i` has a differentiable convex production cost function $C_i$, both realized OED and
quantile-reformulated CED satisfy KKT stationarity, power balance, and marginality of unit `i` at
period `t`, and with probability at least $1 - \epsilon$ the realized marginal generator residual
output and congestion differential do not exceed their CED counterparts, we have
$\mathbb{P}(\mathrm{LMP}_{m,t}(\omega) \le \widehat{\mathrm{LMP}}_{m,t}) \ge 1 - \epsilon$. -/
theorem prob_lmpOED_le_riskAwareLmp {Ω G S N L : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    [Fintype G] [Fintype S] [Fintype N] [Fintype L] {H : ℕ}
    (net : PowerNetwork G S N L)
    (schedOED : Ω → OEDSchedule G S H) (dualsOED : Ω → CEDDuals G S N L H)
    (dOED : Ω → N → Fin H → ℝ)
    (schedCED : OEDSchedule G S H) (dualsCED : CEDDuals G S N L H)
    (dCED : N → Fin H → ℝ)
    (i : G) (m : N) (t : Fin H) {ε : ℝ}
    (hConv : ConvexOn ℝ univ (net.cost i))
    (hDiff : Differentiable ℝ (net.cost i))
    (hBalOED : ∀ ω, IsPowerBalancedAt (dOED ω) (schedOED ω).g (schedOED ω).p (schedOED ω).b t)
    (hBalCED : IsPowerBalancedAt dCED schedCED.g schedCED.p schedCED.b t)
    (hKktOED : ∀ ω, IsKKTStationary net (schedOED ω) (dualsOED ω))
    (hKktCED : IsKKTStationary net schedCED dualsCED)
    (hMargOED : ∀ ω, IsMarginalGenAt (dualsOED ω) i t)
    (hMargCED : IsMarginalGenAt dualsCED i t)
    (hCov : 1 - ε ≤ P.real {ω |
      marginalGenOutput (dOED ω) (schedOED ω).g (schedOED ω).p (schedOED ω).b i t ≤
        marginalGenOutput dCED schedCED.g schedCED.p schedCED.b i t ∧
      congestionCost net (dualsOED ω).omegaUnder (dualsOED ω).omegaOver m t -
          congestionCost net (dualsOED ω).omegaUnder (dualsOED ω).omegaOver (net.genNode i) t ≤
        congestionCost net dualsCED.omegaUnder dualsCED.omegaOver m t -
          congestionCost net dualsCED.omegaUnder dualsCED.omegaOver (net.genNode i) t}) :
    1 - ε ≤ P.real {ω |
      lmp net (dualsOED ω).toOEDDuals m t ≤ riskAwareLmp net dualsCED m t} := by
  refine hCov.trans (measureReal_mono (fun ω ⟨hOut, hCong⟩ ↦ ?_) (measure_ne_top P _))
  dsimp only [mem_ofPred_eq]
  rw [lmp_toOEDDuals,
    (hKktOED ω).riskAwareLmp_eq_marginalGenLmp (hBalOED ω) (hMargOED ω) m,
    hKktCED.riskAwareLmp_eq_marginalGenLmp hBalCED hMargCED m,
    marginalGenLmp_apply, marginalGenLmp_apply]
  simp only [CEDDuals.toOEDDuals_omegaUnder, CEDDuals.toOEDDuals_omegaOver]
  have hCost : deriv (net.cost i)
        (marginalGenOutput (dOED ω) (schedOED ω).g (schedOED ω).p (schedOED ω).b i t) ≤
      deriv (net.cost i)
        (marginalGenOutput dCED schedCED.g schedCED.p schedCED.b i t) :=
    ConvexOn.monotoneOn_deriv hConv (fun x _ ↦ hDiff x) (mem_univ _) (mem_univ _) hOut
  linarith

/-! ### Section IV-A & Appendix A: Opportunity-Cost Bounds and Theorem 1 -/

/-- **Opportunity-cost upper bound for cleared discharge (eq. (10b))**:
under KKT stationarity, dual nonnegativity, cleared OED discharge at period `t`, slack CED
discharge multipliers across `T_dis` (`t ∈ T_dis`), marginal generator convexity, and
$(1 - \epsilon)$-quantile dominance,
$\mathbb{P}(\theta_{s,t}(\omega) \le \max_{\tau \in T_{\mathrm{dis}}} \hat{\theta}_{s,\tau})
\ge 1 - \epsilon$. -/
theorem prob_thetaOED_le_sup_thetaCED {Ω G S N L : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    [Fintype G] [Fintype S] [Fintype N] [Fintype L] {H : ℕ}
    (net : PowerNetwork G S N L)
    (schedOED : Ω → OEDSchedule G S H) (dualsOED : Ω → CEDDuals G S N L H)
    (dOED : Ω → N → Fin H → ℝ)
    (schedCED : OEDSchedule G S H) (dualsCED : CEDDuals G S N L H)
    (dCED : N → Fin H → ℝ)
    (i : G) (s : S) (t : Fin H) (T_dis : Finset (Fin H)) (hT : T_dis.Nonempty)
    (ht : t ∈ T_dis) {ε : ℝ}
    (hη : 0 < net.η s)
    (hConv : ConvexOn ℝ univ (net.cost i))
    (hDiff : Differentiable ℝ (net.cost i))
    (hBalOED : ∀ ω, IsPowerBalancedAt (dOED ω) (schedOED ω).g (schedOED ω).p (schedOED ω).b t)
    (hBalCED : IsPowerBalancedAt dCED schedCED.g schedCED.p schedCED.b t)
    (hKktOED : ∀ ω, IsKKTStationary net (schedOED ω) (dualsOED ω))
    (hKktCED : IsKKTStationary net schedCED dualsCED)
    (hNonnegOED : ∀ ω, (dualsOED ω).IsDualNonneg)
    (hMargOED : ∀ ω, IsMarginalGenAt (dualsOED ω) i t)
    (hMargCED : IsMarginalGenAt dualsCED i t)
    (hClearedOED : ∀ ω, (dualsOED ω).betaUnder s t = 0)
    (hSlackCED : ∀ τ ∈ T_dis, dualsCED.betaUnder s τ = 0 ∧ dualsCED.betaOver s τ = 0)
    (hCov : 1 - ε ≤ P.real {ω |
      marginalGenOutput (dOED ω) (schedOED ω).g (schedOED ω).p (schedOED ω).b i t ≤
        marginalGenOutput dCED schedCED.g schedCED.p schedCED.b i t ∧
      congestionCost net (dualsOED ω).omegaUnder (dualsOED ω).omegaOver (net.storageNode s) t -
          congestionCost net (dualsOED ω).omegaUnder (dualsOED ω).omegaOver (net.genNode i) t ≤
        congestionCost net dualsCED.omegaUnder dualsCED.omegaOver (net.storageNode s) t -
          congestionCost net dualsCED.omegaUnder dualsCED.omegaOver (net.genNode i) t}) :
    1 - ε ≤ P.real {ω |
      (dualsOED ω).theta s t ≤ T_dis.sup' hT (fun τ ↦ dualsCED.theta s τ)} := by
  have hProbLmp := prob_lmpOED_le_riskAwareLmp P net schedOED dualsOED dOED
    schedCED dualsCED dCED i (net.storageNode s) t hConv hDiff hBalOED hBalCED
    hKktOED hKktCED hMargOED hMargCED hCov
  have hSupEq := hKktCED.sup'_theta_discharge_eq s hη T_dis hT hSlackCED
  refine hProbLmp.trans (measureReal_mono (fun ω hLmp ↦ ?_) (measure_ne_top P _))
  dsimp only [mem_ofPred_eq] at hLmp ⊢
  rw [lmp_toOEDDuals] at hLmp
  have hOED := (hKktOED ω).discharge_theta_le (hNonnegOED ω) s t hη (hClearedOED ω)
  have hLeSup : riskAwareLmp net dualsCED (net.storageNode s) t ≤
      T_dis.sup' hT (fun τ ↦ riskAwareLmp net dualsCED (net.storageNode s) τ) :=
    Finset.le_sup' (f := fun τ ↦ riskAwareLmp net dualsCED (net.storageNode s) τ) ht
  rw [hSupEq]
  exact hOED.trans (mul_le_mul_of_nonneg_right (by linarith) hη.le)

/-- **Theorem 1 — Locational discharge bid bound (eqs. (6a)–(6b))**: for a storage
unit `s` cleared to discharge in period `t ∈ T_dis`, the hindsight discharge marginal cost
$A_{s,t}(\omega) = M_s + \theta_{s,t}(\omega)/\eta_s$ is bounded above by
$\overline{A}_{s,t} = M_s + (\max_{\tau \in T_{\mathrm{dis}}} \hat{\theta}_{s,\tau})/\eta_s$ with
probability at least $1 - \epsilon$. -/
theorem theorem_1_discharge_bid_bound {Ω G S N L : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    [Fintype G] [Fintype S] [Fintype N] [Fintype L] {H : ℕ}
    (net : PowerNetwork G S N L)
    (schedOED : Ω → OEDSchedule G S H) (dualsOED : Ω → CEDDuals G S N L H)
    (dOED : Ω → N → Fin H → ℝ)
    (schedCED : OEDSchedule G S H) (dualsCED : CEDDuals G S N L H)
    (dCED : N → Fin H → ℝ)
    (i : G) (s : S) (t : Fin H) (T_dis : Finset (Fin H)) (hT : T_dis.Nonempty)
    (ht : t ∈ T_dis) {ε : ℝ}
    (hη : 0 < net.η s)
    (hConv : ConvexOn ℝ univ (net.cost i))
    (hDiff : Differentiable ℝ (net.cost i))
    (hBalOED : ∀ ω, IsPowerBalancedAt (dOED ω) (schedOED ω).g (schedOED ω).p (schedOED ω).b t)
    (hBalCED : IsPowerBalancedAt dCED schedCED.g schedCED.p schedCED.b t)
    (hKktOED : ∀ ω, IsKKTStationary net (schedOED ω) (dualsOED ω))
    (hKktCED : IsKKTStationary net schedCED dualsCED)
    (hNonnegOED : ∀ ω, (dualsOED ω).IsDualNonneg)
    (hMargOED : ∀ ω, IsMarginalGenAt (dualsOED ω) i t)
    (hMargCED : IsMarginalGenAt dualsCED i t)
    (hClearedOED : ∀ ω, (dualsOED ω).betaUnder s t = 0)
    (hSlackCED : ∀ τ ∈ T_dis, dualsCED.betaUnder s τ = 0 ∧ dualsCED.betaOver s τ = 0)
    (hCov : 1 - ε ≤ P.real {ω |
      marginalGenOutput (dOED ω) (schedOED ω).g (schedOED ω).p (schedOED ω).b i t ≤
        marginalGenOutput dCED schedCED.g schedCED.p schedCED.b i t ∧
      congestionCost net (dualsOED ω).omegaUnder (dualsOED ω).omegaOver (net.storageNode s) t -
          congestionCost net (dualsOED ω).omegaUnder (dualsOED ω).omegaOver (net.genNode i) t ≤
        congestionCost net dualsCED.omegaUnder dualsCED.omegaOver (net.storageNode s) t -
          congestionCost net dualsCED.omegaUnder dualsCED.omegaOver (net.genNode i) t}) :
    1 - ε ≤ P.real {ω |
      hindsightDischargeCost (net.degCost s) (net.η s) ((dualsOED ω).theta s t) ≤
        dischargeBidBound (net.degCost s) (net.η s)
          (T_dis.sup' hT (fun τ ↦ dualsCED.theta s τ))} :=
  prob_hindsightDischargeCost_le_dischargeBidBound P hη
    (prob_thetaOED_le_sup_thetaCED P net schedOED dualsOED dOED schedCED dualsCED dCED
      i s t T_dis hT ht hη hConv hDiff hBalOED hBalCED hKktOED hKktCED hNonnegOED
      hMargOED hMargCED hClearedOED hSlackCED hCov)

/-- **Opportunity-cost minimum bound for cleared charge (eq. (10a))**:
across any nonempty set of cleared charging periods `T_ch`, if CED is cleared to charge on `T_ch`
and OED has non-binding upper charge limits at the CED-minimizing period, then
$\mathbb{P}(\min_{\tau \in T_{\mathrm{ch}}} \theta_{s,\tau}(\omega) \le
\min_{\tau \in T_{\mathrm{ch}}} \hat{\theta}_{s,\tau}) \ge 1 - \epsilon$. -/
theorem prob_inf_thetaOED_le_inf_thetaCED {Ω G S N L : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    [Fintype G] [Fintype S] [Fintype N] [Fintype L] {H : ℕ}
    (net : PowerNetwork G S N L)
    (schedOED : Ω → OEDSchedule G S H) (dualsOED : Ω → CEDDuals G S N L H)
    (dOED : Ω → N → Fin H → ℝ)
    (schedCED : OEDSchedule G S H) (dualsCED : CEDDuals G S N L H)
    (dCED : N → Fin H → ℝ)
    (i : G) (s : S) (T_ch : Finset (Fin H)) (hT : T_ch.Nonempty) {ε : ℝ}
    (hη : 0 < net.η s)
    (hConv : ConvexOn ℝ univ (net.cost i))
    (hDiff : Differentiable ℝ (net.cost i))
    (hBalOED : ∀ τ ∈ T_ch, ∀ ω,
      IsPowerBalancedAt (dOED ω) (schedOED ω).g (schedOED ω).p (schedOED ω).b τ)
    (hBalCED : ∀ τ ∈ T_ch, IsPowerBalancedAt dCED schedCED.g schedCED.p schedCED.b τ)
    (hKktOED : ∀ ω, IsKKTStationary net (schedOED ω) (dualsOED ω))
    (hKktCED : IsKKTStationary net schedCED dualsCED)
    (hNonnegOED : ∀ ω, (dualsOED ω).IsDualNonneg)
    (hNonnegCED : dualsCED.IsDualNonneg)
    (hMargOED : ∀ τ ∈ T_ch, ∀ ω, IsMarginalGenAt (dualsOED ω) i τ)
    (hMargCED : ∀ τ ∈ T_ch, IsMarginalGenAt dualsCED i τ)
    (hUnbindOED : ∀ τ ∈ T_ch, ∀ ω, (dualsOED ω).alphaOver s τ = 0)
    (hClearedCED : ∀ τ ∈ T_ch, dualsCED.alphaUnder s τ = 0)
    (hCov : ∀ τ ∈ T_ch, 1 - ε ≤ P.real {ω |
      marginalGenOutput (dOED ω) (schedOED ω).g (schedOED ω).p (schedOED ω).b i τ ≤
        marginalGenOutput dCED schedCED.g schedCED.p schedCED.b i τ ∧
      congestionCost net (dualsOED ω).omegaUnder (dualsOED ω).omegaOver (net.storageNode s) τ -
          congestionCost net (dualsOED ω).omegaUnder (dualsOED ω).omegaOver (net.genNode i) τ ≤
        congestionCost net dualsCED.omegaUnder dualsCED.omegaOver (net.storageNode s) τ -
          congestionCost net dualsCED.omegaUnder dualsCED.omegaOver (net.genNode i) τ}) :
    1 - ε ≤ P.real {ω |
      T_ch.inf' hT (fun τ ↦ (dualsOED ω).theta s τ) ≤
        T_ch.inf' hT (fun τ ↦ dualsCED.theta s τ)} := by
  obtain ⟨τ₀, hτ₀, hMinEq⟩ :=
    Finset.exists_mem_eq_inf' hT (fun τ ↦ dualsCED.theta s τ)
  have hProbLmp := prob_lmpOED_le_riskAwareLmp P net schedOED dualsOED dOED
    schedCED dualsCED dCED i (net.storageNode s) τ₀ hConv hDiff
    (hBalOED τ₀ hτ₀) (hBalCED τ₀ hτ₀) hKktOED hKktCED
    (hMargOED τ₀ hτ₀) (hMargCED τ₀ hτ₀) (hCov τ₀ hτ₀)
  refine hProbLmp.trans (measureReal_mono (fun ω hLmp ↦ ?_) (measure_ne_top P _))
  dsimp only [mem_ofPred_eq] at hLmp ⊢
  rw [lmp_toOEDDuals] at hLmp
  have hInfLe : T_ch.inf' hT (fun τ ↦ (dualsOED ω).theta s τ) ≤ (dualsOED ω).theta s τ₀ :=
    Finset.inf'_le (f := fun τ ↦ (dualsOED ω).theta s τ) hτ₀
  have hOED := (hKktOED ω).charge_theta_le_of_unbinding_upper (hNonnegOED ω) s τ₀ hη
    (hUnbindOED τ₀ hτ₀ ω)
  have hCED := hKktCED.charge_theta_ge hNonnegCED s τ₀ hη (hClearedCED τ₀ hτ₀)
  have hMid :
      (riskAwareLmp net (dualsOED ω) (net.storageNode s) τ₀ + net.degCost s) / net.η s ≤
      (riskAwareLmp net dualsCED (net.storageNode s) τ₀ + net.degCost s) / net.η s :=
    div_le_div_of_nonneg_right (by linarith) hη.le
  rw [hMinEq]
  exact hInfLe.trans (hOED.trans (hMid.trans hCED))

/-- **Theorem 1 — Multi-period minimum charge bid bound (eqs. (6a)–(6b) & (10a))**:
across any nonempty set of cleared charging periods `T_ch`,
$\mathbb{P}(\min_{\tau \in T_{\mathrm{ch}}} B_{s,\tau}(\omega) \le \overline{B}_{s,t})
\ge 1 - \epsilon$ where
$\overline{B}_{s,t} = (\min_{\tau \in T_{\mathrm{ch}}} \hat{\theta}_{s,\tau})\eta_s - M_s$. -/
theorem theorem_1_charge_bid_bound_inf {Ω G S N L : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    [Fintype G] [Fintype S] [Fintype N] [Fintype L] {H : ℕ}
    (net : PowerNetwork G S N L)
    (schedOED : Ω → OEDSchedule G S H) (dualsOED : Ω → CEDDuals G S N L H)
    (dOED : Ω → N → Fin H → ℝ)
    (schedCED : OEDSchedule G S H) (dualsCED : CEDDuals G S N L H)
    (dCED : N → Fin H → ℝ)
    (i : G) (s : S) (T_ch : Finset (Fin H)) (hT : T_ch.Nonempty) {ε : ℝ}
    (hη : 0 < net.η s)
    (hConv : ConvexOn ℝ univ (net.cost i))
    (hDiff : Differentiable ℝ (net.cost i))
    (hBalOED : ∀ τ ∈ T_ch, ∀ ω,
      IsPowerBalancedAt (dOED ω) (schedOED ω).g (schedOED ω).p (schedOED ω).b τ)
    (hBalCED : ∀ τ ∈ T_ch, IsPowerBalancedAt dCED schedCED.g schedCED.p schedCED.b τ)
    (hKktOED : ∀ ω, IsKKTStationary net (schedOED ω) (dualsOED ω))
    (hKktCED : IsKKTStationary net schedCED dualsCED)
    (hNonnegOED : ∀ ω, (dualsOED ω).IsDualNonneg)
    (hNonnegCED : dualsCED.IsDualNonneg)
    (hMargOED : ∀ τ ∈ T_ch, ∀ ω, IsMarginalGenAt (dualsOED ω) i τ)
    (hMargCED : ∀ τ ∈ T_ch, IsMarginalGenAt dualsCED i τ)
    (hUnbindOED : ∀ τ ∈ T_ch, ∀ ω, (dualsOED ω).alphaOver s τ = 0)
    (hClearedCED : ∀ τ ∈ T_ch, dualsCED.alphaUnder s τ = 0)
    (hCov : ∀ τ ∈ T_ch, 1 - ε ≤ P.real {ω |
      marginalGenOutput (dOED ω) (schedOED ω).g (schedOED ω).p (schedOED ω).b i τ ≤
        marginalGenOutput dCED schedCED.g schedCED.p schedCED.b i τ ∧
      congestionCost net (dualsOED ω).omegaUnder (dualsOED ω).omegaOver (net.storageNode s) τ -
          congestionCost net (dualsOED ω).omegaUnder (dualsOED ω).omegaOver (net.genNode i) τ ≤
        congestionCost net dualsCED.omegaUnder dualsCED.omegaOver (net.storageNode s) τ -
          congestionCost net dualsCED.omegaUnder dualsCED.omegaOver (net.genNode i) τ}) :
    1 - ε ≤ P.real {ω |
      T_ch.inf' hT (fun τ ↦ hindsightChargeCost (net.degCost s) (net.η s)
        ((dualsOED ω).theta s τ)) ≤
        chargeBidBound (net.degCost s) (net.η s)
          (T_ch.inf' hT (fun τ ↦ dualsCED.theta s τ))} := by
  have hProbTheta := prob_inf_thetaOED_le_inf_thetaCED P net schedOED dualsOED dOED
    schedCED dualsCED dCED i s T_ch hT hη hConv hDiff hBalOED hBalCED hKktOED hKktCED
    hNonnegOED hNonnegCED hMargOED hMargCED hUnbindOED hClearedCED hCov
  refine hProbTheta.trans (measureReal_mono (fun ω hθ ↦ ?_) (measure_ne_top P _))
  dsimp only [mem_ofPred_eq] at hθ ⊢
  obtain ⟨τ₁, hτ₁, hInfTheta⟩ :=
    Finset.exists_mem_eq_inf' hT (fun τ ↦ (dualsOED ω).theta s τ)
  have hInfBid :
      T_ch.inf' hT (fun τ ↦ hindsightChargeCost (net.degCost s) (net.η s)
        ((dualsOED ω).theta s τ)) ≤
      hindsightChargeCost (net.degCost s) (net.η s) ((dualsOED ω).theta s τ₁) :=
    Finset.inf'_le
      (f := fun τ ↦ hindsightChargeCost (net.degCost s) (net.η s) ((dualsOED ω).theta s τ)) hτ₁
  rw [← hInfTheta] at hInfBid
  exact hInfBid.trans (hindsightChargeCost_le_chargeBidBound hη hθ)

/-- **Theorem 1 — Slot-specific cleared charge bid bound (eqs. (6a)–(6b))**: at any
cleared charging period `t` where OED upper charge limits are non-binding and CED is cleared
to charge ($\hat{\underline{\alpha}}_{s,t} = 0$),
$\mathbb{P}(B_{s,t}(\omega) \le \hat{\theta}_{s,t}\eta_s - M_s) \ge 1 - \epsilon$. -/
theorem theorem_1_charge_bid_bound_at {Ω G S N L : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    [Fintype G] [Fintype S] [Fintype N] [Fintype L] {H : ℕ}
    (net : PowerNetwork G S N L)
    (schedOED : Ω → OEDSchedule G S H) (dualsOED : Ω → CEDDuals G S N L H)
    (dOED : Ω → N → Fin H → ℝ)
    (schedCED : OEDSchedule G S H) (dualsCED : CEDDuals G S N L H)
    (dCED : N → Fin H → ℝ)
    (i : G) (s : S) (t : Fin H) {ε : ℝ}
    (hη : 0 < net.η s)
    (hConv : ConvexOn ℝ univ (net.cost i))
    (hDiff : Differentiable ℝ (net.cost i))
    (hBalOED : ∀ ω, IsPowerBalancedAt (dOED ω) (schedOED ω).g (schedOED ω).p (schedOED ω).b t)
    (hBalCED : IsPowerBalancedAt dCED schedCED.g schedCED.p schedCED.b t)
    (hKktOED : ∀ ω, IsKKTStationary net (schedOED ω) (dualsOED ω))
    (hKktCED : IsKKTStationary net schedCED dualsCED)
    (hNonnegOED : ∀ ω, (dualsOED ω).IsDualNonneg)
    (hNonnegCED : dualsCED.IsDualNonneg)
    (hMargOED : ∀ ω, IsMarginalGenAt (dualsOED ω) i t)
    (hMargCED : IsMarginalGenAt dualsCED i t)
    (hUnbindOED : ∀ ω, (dualsOED ω).alphaOver s t = 0)
    (hClearedCED : dualsCED.alphaUnder s t = 0)
    (hCov : 1 - ε ≤ P.real {ω |
      marginalGenOutput (dOED ω) (schedOED ω).g (schedOED ω).p (schedOED ω).b i t ≤
        marginalGenOutput dCED schedCED.g schedCED.p schedCED.b i t ∧
      congestionCost net (dualsOED ω).omegaUnder (dualsOED ω).omegaOver (net.storageNode s) t -
          congestionCost net (dualsOED ω).omegaUnder (dualsOED ω).omegaOver (net.genNode i) t ≤
        congestionCost net dualsCED.omegaUnder dualsCED.omegaOver (net.storageNode s) t -
          congestionCost net dualsCED.omegaUnder dualsCED.omegaOver (net.genNode i) t}) :
    1 - ε ≤ P.real {ω |
      hindsightChargeCost (net.degCost s) (net.η s) ((dualsOED ω).theta s t) ≤
        chargeBidBound (net.degCost s) (net.η s) (dualsCED.theta s t)} := by
  have hSing := theorem_1_charge_bid_bound_inf P net schedOED dualsOED dOED schedCED dualsCED
    dCED i s {t} (Finset.singleton_nonempty t) hη hConv hDiff
    (fun τ hτ ↦ by rw [Finset.mem_singleton.mp hτ]; exact hBalOED)
    (fun τ hτ ↦ by rw [Finset.mem_singleton.mp hτ]; exact hBalCED)
    hKktOED hKktCED hNonnegOED hNonnegCED
    (fun τ hτ ↦ by rw [Finset.mem_singleton.mp hτ]; exact hMargOED)
    (fun τ hτ ↦ by rw [Finset.mem_singleton.mp hτ]; exact hMargCED)
    (fun τ hτ ↦ by rw [Finset.mem_singleton.mp hτ]; exact hUnbindOED)
    (fun τ hτ ↦ by rw [Finset.mem_singleton.mp hτ]; exact hClearedCED)
    (fun τ hτ ↦ by rw [Finset.mem_singleton.mp hτ]; exact hCov)
  simpa only [Finset.inf'_singleton] using hSing

/-- **Section III-D → Appendix A residual-output bridge (eqs. (5a) & (13a)–(13b))**: under
the affine netload decomposition
$d_{n,t}(\omega) = \mu_{n,t} + \sigma_{n,t} Z_t(\omega)$ with $\sigma_{n,t} \ge 0$ and reformulated
quantile demand $d^+_{n,t} = \mu_{n,t} + F^{-1}(1 - \epsilon)\sigma_{n,t}$, whenever
$Z_t(\omega) \le F^{-1}(1 - \epsilon)$ and the total non-marginal generation plus net storage
injection in CED does not exceed that in OED, the realized marginal generator output does not
exceed the CED marginal generator output. -/
theorem marginalGenOutput_le_of_quantile {G S N : Type*} [Fintype G] [Fintype S] [Fintype N]
    {H : ℕ} {d : N → Fin H → ℝ} {μ σ : N → Fin H → ℝ} {invCdf : ℝ → ℝ} {ε z : ℝ}
    {gOED gCED : G → Fin H → ℝ} {pOED bOED pCED bCED : S → Fin H → ℝ} {i : G} {t : Fin H}
    (hd : ∀ n : N, d n t = μ n t + σ n t * z)
    (hσ : ∀ n : N, 0 ≤ σ n t)
    (hz : z ≤ invCdf (1 - ε))
    (hNonMarg :
      (∑ s : S, (pCED s t - bCED s t)) +
          ∑ j : G, ({i}ᶜ : Set G).indicator (fun k ↦ gCED k t) j ≤
        (∑ s : S, (pOED s t - bOED s t)) +
          ∑ j : G, ({i}ᶜ : Set G).indicator (fun k ↦ gOED k t) j) :
    marginalGenOutput d gOED pOED bOED i t ≤
      marginalGenOutput (fun n τ ↦ μ n τ + invCdf (1 - ε) * σ n τ) gCED pCED bCED i t := by
  rw [marginalGenOutput_apply, marginalGenOutput_apply]
  have hDem : ∑ n : N, d n t ≤ ∑ n : N, (μ n t + invCdf (1 - ε) * σ n t) :=
    Finset.sum_le_sum fun n _ ↦ by
      rw [hd n]
      have hMul : σ n t * z ≤ σ n t * invCdf (1 - ε) := mul_le_mul_of_nonneg_left hz (hσ n)
      linarith
  linarith

/-- **Quantile-reformulated probabilistic LMP upper bound (eqs. (5a) & (14))**:
under Section III-D's affine netload decomposition $d_{n,t}(\omega) = \mu_{n,t} + \sigma_{n,t}
Z_t(\omega)$ with $\sigma_{n,t} \ge 0$, reformulated quantile demand
$d^+_{n,t} = \mu_{n,t} + F^{-1}(1 - \epsilon)\sigma_{n,t}$, $(1 - \epsilon)$-quantile coverage
$\mathbb{P}(Z_t \le F^{-1}(1 - \epsilon)) \ge 1 - \epsilon$, and non-marginal/storage offset and
congestion compatibility on the quantile event,
$\mathbb{P}(\mathrm{LMP}_{m,t}(\omega) \le \widehat{\mathrm{LMP}}_{m,t}) \ge 1 - \epsilon$. -/
theorem prob_lmpOED_le_riskAwareLmp_of_quantile {Ω G S N L : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    [Fintype G] [Fintype S] [Fintype N] [Fintype L] {H : ℕ}
    (net : PowerNetwork G S N L)
    (schedOED : Ω → OEDSchedule G S H) (dualsOED : Ω → CEDDuals G S N L H)
    (dOED : Ω → N → Fin H → ℝ)
    (schedCED : OEDSchedule G S H) (dualsCED : CEDDuals G S N L H)
    (μ σ : N → Fin H → ℝ) (invCdf : ℝ → ℝ) (Z : Fin H → Ω → ℝ)
    (i : G) (m : N) (t : Fin H) {ε : ℝ}
    (hConv : ConvexOn ℝ univ (net.cost i))
    (hDiff : Differentiable ℝ (net.cost i))
    (hdOED : ∀ ω n, dOED ω n t = μ n t + σ n t * Z t ω)
    (hσ : ∀ n, 0 ≤ σ n t)
    (hBalOED : ∀ ω, IsPowerBalancedAt (dOED ω) (schedOED ω).g (schedOED ω).p (schedOED ω).b t)
    (hBalCED : IsPowerBalancedAt (fun n τ ↦ μ n τ + invCdf (1 - ε) * σ n τ)
      schedCED.g schedCED.p schedCED.b t)
    (hKktOED : ∀ ω, IsKKTStationary net (schedOED ω) (dualsOED ω))
    (hKktCED : IsKKTStationary net schedCED dualsCED)
    (hMargOED : ∀ ω, IsMarginalGenAt (dualsOED ω) i t)
    (hMargCED : IsMarginalGenAt dualsCED i t)
    (hQuantile : 1 - ε ≤ P.real {ω | Z t ω ≤ invCdf (1 - ε)})
    (hNonMarg : ∀ ω, Z t ω ≤ invCdf (1 - ε) →
      (∑ s : S, (schedCED.p s t - schedCED.b s t)) +
          ∑ j : G, ({i}ᶜ : Set G).indicator (fun k ↦ schedCED.g k t) j ≤
        (∑ s : S, ((schedOED ω).p s t - (schedOED ω).b s t)) +
          ∑ j : G, ({i}ᶜ : Set G).indicator (fun k ↦ (schedOED ω).g k t) j)
    (hCong : ∀ ω, Z t ω ≤ invCdf (1 - ε) →
      congestionCost net (dualsOED ω).omegaUnder (dualsOED ω).omegaOver m t -
          congestionCost net (dualsOED ω).omegaUnder (dualsOED ω).omegaOver (net.genNode i) t ≤
        congestionCost net dualsCED.omegaUnder dualsCED.omegaOver m t -
          congestionCost net dualsCED.omegaUnder dualsCED.omegaOver (net.genNode i) t) :
    1 - ε ≤ P.real {ω |
      lmp net (dualsOED ω).toOEDDuals m t ≤ riskAwareLmp net dualsCED m t} := by
  refine prob_lmpOED_le_riskAwareLmp P net schedOED dualsOED dOED schedCED dualsCED
    (fun n τ ↦ μ n τ + invCdf (1 - ε) * σ n τ) i m t hConv hDiff hBalOED hBalCED
    hKktOED hKktCED hMargOED hMargCED
    (hQuantile.trans (measureReal_mono (fun ω hZ ↦ ?_) (measure_ne_top P _)))
  exact ⟨marginalGenOutput_le_of_quantile (hdOED ω) hσ hZ (hNonMarg ω hZ), hCong ω hZ⟩

/-- **Full two-step opportunity-cost chain for cleared discharge (eq. (10b))**:
under joint $(1 - \epsilon)$ residual-demand and congestion dominance across `T_dis` (`t ∈ T_dis`),
$\mathbb{P}\bigl(\theta_{s,t}(\omega) \le \max_{\tau \in T_{\mathrm{dis}}} \theta_{s,\tau}(\omega)
\le \max_{\tau \in T_{\mathrm{dis}}} \hat{\theta}_{s,\tau}\bigr) \ge 1 - \epsilon$. -/
theorem prob_thetaOED_le_sup_thetaOED_le_sup_thetaCED {Ω G S N L : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    [Fintype G] [Fintype S] [Fintype N] [Fintype L] {H : ℕ}
    (net : PowerNetwork G S N L)
    (schedOED : Ω → OEDSchedule G S H) (dualsOED : Ω → CEDDuals G S N L H)
    (dOED : Ω → N → Fin H → ℝ)
    (schedCED : OEDSchedule G S H) (dualsCED : CEDDuals G S N L H)
    (dCED : N → Fin H → ℝ)
    (i : G) (s : S) (t : Fin H) (T_dis : Finset (Fin H)) (hT : T_dis.Nonempty)
    (ht : t ∈ T_dis) {ε : ℝ}
    (hη : 0 < net.η s)
    (hConv : ConvexOn ℝ univ (net.cost i))
    (hDiff : Differentiable ℝ (net.cost i))
    (hBalOED : ∀ τ ∈ T_dis, ∀ ω,
      IsPowerBalancedAt (dOED ω) (schedOED ω).g (schedOED ω).p (schedOED ω).b τ)
    (hBalCED : ∀ τ ∈ T_dis, IsPowerBalancedAt dCED schedCED.g schedCED.p schedCED.b τ)
    (hKktOED : ∀ ω, IsKKTStationary net (schedOED ω) (dualsOED ω))
    (hKktCED : IsKKTStationary net schedCED dualsCED)
    (hNonnegOED : ∀ ω, (dualsOED ω).IsDualNonneg)
    (hMargOED : ∀ τ ∈ T_dis, ∀ ω, IsMarginalGenAt (dualsOED ω) i τ)
    (hMargCED : ∀ τ ∈ T_dis, IsMarginalGenAt dualsCED i τ)
    (hClearedOED : ∀ τ ∈ T_dis, ∀ ω, (dualsOED ω).betaUnder s τ = 0)
    (hSlackCED : ∀ τ ∈ T_dis, dualsCED.betaUnder s τ = 0 ∧ dualsCED.betaOver s τ = 0)
    (hJointCov : 1 - ε ≤ P.real {ω | ∀ τ ∈ T_dis,
      marginalGenOutput (dOED ω) (schedOED ω).g (schedOED ω).p (schedOED ω).b i τ ≤
        marginalGenOutput dCED schedCED.g schedCED.p schedCED.b i τ ∧
      congestionCost net (dualsOED ω).omegaUnder (dualsOED ω).omegaOver (net.storageNode s) τ -
          congestionCost net (dualsOED ω).omegaUnder (dualsOED ω).omegaOver (net.genNode i) τ ≤
        congestionCost net dualsCED.omegaUnder dualsCED.omegaOver (net.storageNode s) τ -
          congestionCost net dualsCED.omegaUnder dualsCED.omegaOver (net.genNode i) τ}) :
    1 - ε ≤ P.real {ω |
      (dualsOED ω).theta s t ≤ T_dis.sup' hT (fun τ ↦ (dualsOED ω).theta s τ) ∧
      T_dis.sup' hT (fun τ ↦ (dualsOED ω).theta s τ) ≤
        T_dis.sup' hT (fun τ ↦ dualsCED.theta s τ)} := by
  have hSupEq := hKktCED.sup'_theta_discharge_eq s hη T_dis hT hSlackCED
  refine hJointCov.trans (measureReal_mono (fun ω hAll ↦ ?_) (measure_ne_top P _))
  dsimp only [mem_ofPred_eq] at hAll ⊢
  refine ⟨Finset.le_sup' (f := fun τ ↦ (dualsOED ω).theta s τ) ht, ?_⟩
  rw [hSupEq]
  refine Finset.sup'_le hT _ fun τ hτ ↦ ?_
  obtain ⟨hOut, hCong⟩ := hAll τ hτ
  have hOED := (hKktOED ω).discharge_theta_le (hNonnegOED ω) s τ hη (hClearedOED τ hτ ω)
  have hLmp : riskAwareLmp net (dualsOED ω) (net.storageNode s) τ ≤
      riskAwareLmp net dualsCED (net.storageNode s) τ := by
    rw [(hKktOED ω).riskAwareLmp_eq_marginalGenLmp (hBalOED τ hτ ω) (hMargOED τ hτ ω) _,
      hKktCED.riskAwareLmp_eq_marginalGenLmp (hBalCED τ hτ) (hMargCED τ hτ) _,
      marginalGenLmp_apply, marginalGenLmp_apply]
    simp only [CEDDuals.toOEDDuals_omegaUnder, CEDDuals.toOEDDuals_omegaOver]
    have hCost := ConvexOn.monotoneOn_deriv hConv (fun x _ ↦ hDiff x) (mem_univ _) (mem_univ _) hOut
    linarith
  have hLeSup : riskAwareLmp net dualsCED (net.storageNode s) τ ≤
      T_dis.sup' hT (fun u ↦ riskAwareLmp net dualsCED (net.storageNode s) u) :=
    Finset.le_sup' (f := fun u ↦ riskAwareLmp net dualsCED (net.storageNode s) u) hτ
  exact hOED.trans (mul_le_mul_of_nonneg_right (by linarith) hη.le)

/-- **Theorem 1 via Section III-D quantile reformulation — Discharge bid bound (eqs. (5a) &
(6a)–(6b))**: connects the affine netload model
$d_{n,t}(\omega) = \mu_{n,t} + \sigma_{n,t} Z_t(\omega)$, reformulated quantile demand
$d^+_{n,t} = \mu_{n,t} + F^{-1}(1 - \epsilon)\sigma_{n,t}$, and $(1 - \epsilon)$-quantile coverage
$\mathbb{P}(Z_t \le F^{-1}(1 - \epsilon)) \ge 1 - \epsilon$ directly to
$\mathbb{P}(A_{s,t}(\omega) \le \overline{A}_{s,t}) \ge 1 - \epsilon$. -/
theorem theorem_1_discharge_bid_bound_of_quantile {Ω G S N L : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    [Fintype G] [Fintype S] [Fintype N] [Fintype L] {H : ℕ}
    (net : PowerNetwork G S N L)
    (schedOED : Ω → OEDSchedule G S H) (dualsOED : Ω → CEDDuals G S N L H)
    (dOED : Ω → N → Fin H → ℝ)
    (schedCED : OEDSchedule G S H) (dualsCED : CEDDuals G S N L H)
    (μ σ : N → Fin H → ℝ) (invCdf : ℝ → ℝ) (Z : Fin H → Ω → ℝ)
    (i : G) (s : S) (t : Fin H) (T_dis : Finset (Fin H)) (hT : T_dis.Nonempty)
    (ht : t ∈ T_dis) {ε : ℝ}
    (hη : 0 < net.η s)
    (hConv : ConvexOn ℝ univ (net.cost i))
    (hDiff : Differentiable ℝ (net.cost i))
    (hdOED : ∀ ω n, dOED ω n t = μ n t + σ n t * Z t ω)
    (hσ : ∀ n, 0 ≤ σ n t)
    (hBalOED : ∀ ω, IsPowerBalancedAt (dOED ω) (schedOED ω).g (schedOED ω).p (schedOED ω).b t)
    (hBalCED : IsPowerBalancedAt (fun n τ ↦ μ n τ + invCdf (1 - ε) * σ n τ)
      schedCED.g schedCED.p schedCED.b t)
    (hKktOED : ∀ ω, IsKKTStationary net (schedOED ω) (dualsOED ω))
    (hKktCED : IsKKTStationary net schedCED dualsCED)
    (hNonnegOED : ∀ ω, (dualsOED ω).IsDualNonneg)
    (hMargOED : ∀ ω, IsMarginalGenAt (dualsOED ω) i t)
    (hMargCED : IsMarginalGenAt dualsCED i t)
    (hClearedOED : ∀ ω, (dualsOED ω).betaUnder s t = 0)
    (hSlackCED : ∀ τ ∈ T_dis, dualsCED.betaUnder s τ = 0 ∧ dualsCED.betaOver s τ = 0)
    (hQuantile : 1 - ε ≤ P.real {ω | Z t ω ≤ invCdf (1 - ε)})
    (hNonMarg : ∀ ω, Z t ω ≤ invCdf (1 - ε) →
      (∑ u : S, (schedCED.p u t - schedCED.b u t)) +
          ∑ j : G, ({i}ᶜ : Set G).indicator (fun k ↦ schedCED.g k t) j ≤
        (∑ u : S, ((schedOED ω).p u t - (schedOED ω).b u t)) +
          ∑ j : G, ({i}ᶜ : Set G).indicator (fun k ↦ (schedOED ω).g k t) j)
    (hCong : ∀ ω, Z t ω ≤ invCdf (1 - ε) →
      congestionCost net (dualsOED ω).omegaUnder (dualsOED ω).omegaOver (net.storageNode s) t -
          congestionCost net (dualsOED ω).omegaUnder (dualsOED ω).omegaOver (net.genNode i) t ≤
        congestionCost net dualsCED.omegaUnder dualsCED.omegaOver (net.storageNode s) t -
          congestionCost net dualsCED.omegaUnder dualsCED.omegaOver (net.genNode i) t) :
    1 - ε ≤ P.real {ω |
      hindsightDischargeCost (net.degCost s) (net.η s) ((dualsOED ω).theta s t) ≤
        dischargeBidBound (net.degCost s) (net.η s)
          (T_dis.sup' hT (fun τ ↦ dualsCED.theta s τ))} := by
  refine theorem_1_discharge_bid_bound P net schedOED dualsOED dOED schedCED dualsCED
    (fun n τ ↦ μ n τ + invCdf (1 - ε) * σ n τ) i s t T_dis hT ht hη hConv hDiff
    hBalOED hBalCED hKktOED hKktCED hNonnegOED hMargOED hMargCED hClearedOED hSlackCED
    (hQuantile.trans (measureReal_mono (fun ω hZ ↦ ?_) (measure_ne_top P _)))
  exact ⟨marginalGenOutput_le_of_quantile (hdOED ω) hσ hZ (hNonMarg ω hZ), hCong ω hZ⟩

/-- **Theorem 1 via Section III-D quantile reformulation — Multi-period charge bid bound
(eqs. (5a), (6a)–(6b) & (10a))**: connects the affine netload model
$d_{n,\tau}(\omega) = \mu_{n,\tau} + \sigma_{n,\tau} Z_\tau(\omega)$, reformulated quantile demand
$d^+_{n,\tau} = \mu_{n,\tau} + F^{-1}(1 - \epsilon)\sigma_{n,\tau}$, and $(1 - \epsilon)$-quantile
coverage directly to $\mathbb{P}(\min_{\tau \in T_{\mathrm{ch}}} B_{s,\tau}(\omega) \le
\overline{B}_{s,t}) \ge 1 - \epsilon$. -/
theorem theorem_1_charge_bid_bound_inf_of_quantile {Ω G S N L : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    [Fintype G] [Fintype S] [Fintype N] [Fintype L] {H : ℕ}
    (net : PowerNetwork G S N L)
    (schedOED : Ω → OEDSchedule G S H) (dualsOED : Ω → CEDDuals G S N L H)
    (dOED : Ω → N → Fin H → ℝ)
    (schedCED : OEDSchedule G S H) (dualsCED : CEDDuals G S N L H)
    (μ σ : N → Fin H → ℝ) (invCdf : ℝ → ℝ) (Z : Fin H → Ω → ℝ)
    (i : G) (s : S) (T_ch : Finset (Fin H)) (hT : T_ch.Nonempty) {ε : ℝ}
    (hη : 0 < net.η s)
    (hConv : ConvexOn ℝ univ (net.cost i))
    (hDiff : Differentiable ℝ (net.cost i))
    (hdOED : ∀ τ ∈ T_ch, ∀ ω n, dOED ω n τ = μ n τ + σ n τ * Z τ ω)
    (hσ : ∀ τ ∈ T_ch, ∀ n, 0 ≤ σ n τ)
    (hBalOED : ∀ τ ∈ T_ch, ∀ ω,
      IsPowerBalancedAt (dOED ω) (schedOED ω).g (schedOED ω).p (schedOED ω).b τ)
    (hBalCED : ∀ τ ∈ T_ch, IsPowerBalancedAt (fun n u ↦ μ n u + invCdf (1 - ε) * σ n u)
      schedCED.g schedCED.p schedCED.b τ)
    (hKktOED : ∀ ω, IsKKTStationary net (schedOED ω) (dualsOED ω))
    (hKktCED : IsKKTStationary net schedCED dualsCED)
    (hNonnegOED : ∀ ω, (dualsOED ω).IsDualNonneg)
    (hNonnegCED : dualsCED.IsDualNonneg)
    (hMargOED : ∀ τ ∈ T_ch, ∀ ω, IsMarginalGenAt (dualsOED ω) i τ)
    (hMargCED : ∀ τ ∈ T_ch, IsMarginalGenAt dualsCED i τ)
    (hUnbindOED : ∀ τ ∈ T_ch, ∀ ω, (dualsOED ω).alphaOver s τ = 0)
    (hClearedCED : ∀ τ ∈ T_ch, dualsCED.alphaUnder s τ = 0)
    (hQuantile : ∀ τ ∈ T_ch, 1 - ε ≤ P.real {ω | Z τ ω ≤ invCdf (1 - ε)})
    (hNonMarg : ∀ τ ∈ T_ch, ∀ ω, Z τ ω ≤ invCdf (1 - ε) →
      (∑ u : S, (schedCED.p u τ - schedCED.b u τ)) +
          ∑ j : G, ({i}ᶜ : Set G).indicator (fun k ↦ schedCED.g k τ) j ≤
        (∑ u : S, ((schedOED ω).p u τ - (schedOED ω).b u τ)) +
          ∑ j : G, ({i}ᶜ : Set G).indicator (fun k ↦ (schedOED ω).g k τ) j)
    (hCong : ∀ τ ∈ T_ch, ∀ ω, Z τ ω ≤ invCdf (1 - ε) →
      congestionCost net (dualsOED ω).omegaUnder (dualsOED ω).omegaOver (net.storageNode s) τ -
          congestionCost net (dualsOED ω).omegaUnder (dualsOED ω).omegaOver (net.genNode i) τ ≤
        congestionCost net dualsCED.omegaUnder dualsCED.omegaOver (net.storageNode s) τ -
          congestionCost net dualsCED.omegaUnder dualsCED.omegaOver (net.genNode i) τ) :
    1 - ε ≤ P.real {ω |
      T_ch.inf' hT (fun τ ↦ hindsightChargeCost (net.degCost s) (net.η s)
        ((dualsOED ω).theta s τ)) ≤
        chargeBidBound (net.degCost s) (net.η s)
          (T_ch.inf' hT (fun τ ↦ dualsCED.theta s τ))} := by
  refine theorem_1_charge_bid_bound_inf P net schedOED dualsOED dOED schedCED dualsCED
    (fun n u ↦ μ n u + invCdf (1 - ε) * σ n u) i s T_ch hT hη hConv hDiff
    hBalOED hBalCED hKktOED hKktCED hNonnegOED hNonnegCED hMargOED hMargCED
    hUnbindOED hClearedCED fun τ hτ ↦
      (hQuantile τ hτ).trans (measureReal_mono (fun ω hZ ↦ ?_) (measure_ne_top P _))
  exact ⟨marginalGenOutput_le_of_quantile (hdOED τ hτ ω) (hσ τ hτ) hZ (hNonMarg τ hτ ω hZ),
    hCong τ hτ ω hZ⟩

/-- **Theorem 1 via Section III-D quantile reformulation — Slot-specific charge bid bound
(eqs. (5a) & (6a)–(6b))**: single-period specialization of
`theorem_1_charge_bid_bound_inf_of_quantile` at a cleared charging period `t`. -/
theorem theorem_1_charge_bid_bound_at_of_quantile {Ω G S N L : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    [Fintype G] [Fintype S] [Fintype N] [Fintype L] {H : ℕ}
    (net : PowerNetwork G S N L)
    (schedOED : Ω → OEDSchedule G S H) (dualsOED : Ω → CEDDuals G S N L H)
    (dOED : Ω → N → Fin H → ℝ)
    (schedCED : OEDSchedule G S H) (dualsCED : CEDDuals G S N L H)
    (μ σ : N → Fin H → ℝ) (invCdf : ℝ → ℝ) (Z : Fin H → Ω → ℝ)
    (i : G) (s : S) (t : Fin H) {ε : ℝ}
    (hη : 0 < net.η s)
    (hConv : ConvexOn ℝ univ (net.cost i))
    (hDiff : Differentiable ℝ (net.cost i))
    (hdOED : ∀ ω n, dOED ω n t = μ n t + σ n t * Z t ω)
    (hσ : ∀ n, 0 ≤ σ n t)
    (hBalOED : ∀ ω, IsPowerBalancedAt (dOED ω) (schedOED ω).g (schedOED ω).p (schedOED ω).b t)
    (hBalCED : IsPowerBalancedAt (fun n u ↦ μ n u + invCdf (1 - ε) * σ n u)
      schedCED.g schedCED.p schedCED.b t)
    (hKktOED : ∀ ω, IsKKTStationary net (schedOED ω) (dualsOED ω))
    (hKktCED : IsKKTStationary net schedCED dualsCED)
    (hNonnegOED : ∀ ω, (dualsOED ω).IsDualNonneg)
    (hNonnegCED : dualsCED.IsDualNonneg)
    (hMargOED : ∀ ω, IsMarginalGenAt (dualsOED ω) i t)
    (hMargCED : IsMarginalGenAt dualsCED i t)
    (hUnbindOED : ∀ ω, (dualsOED ω).alphaOver s t = 0)
    (hClearedCED : dualsCED.alphaUnder s t = 0)
    (hQuantile : 1 - ε ≤ P.real {ω | Z t ω ≤ invCdf (1 - ε)})
    (hNonMarg : ∀ ω, Z t ω ≤ invCdf (1 - ε) →
      (∑ u : S, (schedCED.p u t - schedCED.b u t)) +
          ∑ j : G, ({i}ᶜ : Set G).indicator (fun k ↦ schedCED.g k t) j ≤
        (∑ u : S, ((schedOED ω).p u t - (schedOED ω).b u t)) +
          ∑ j : G, ({i}ᶜ : Set G).indicator (fun k ↦ (schedOED ω).g k t) j)
    (hCong : ∀ ω, Z t ω ≤ invCdf (1 - ε) →
      congestionCost net (dualsOED ω).omegaUnder (dualsOED ω).omegaOver (net.storageNode s) t -
          congestionCost net (dualsOED ω).omegaUnder (dualsOED ω).omegaOver (net.genNode i) t ≤
        congestionCost net dualsCED.omegaUnder dualsCED.omegaOver (net.storageNode s) t -
          congestionCost net dualsCED.omegaUnder dualsCED.omegaOver (net.genNode i) t) :
    1 - ε ≤ P.real {ω |
      hindsightChargeCost (net.degCost s) (net.η s) ((dualsOED ω).theta s t) ≤
        chargeBidBound (net.degCost s) (net.η s) (dualsCED.theta s t)} := by
  have hSing := theorem_1_charge_bid_bound_inf_of_quantile P net schedOED dualsOED dOED
    schedCED dualsCED μ σ invCdf Z i s {t} (Finset.singleton_nonempty t) hη hConv hDiff
    (fun τ hτ ↦ by rw [Finset.mem_singleton.mp hτ]; exact hdOED)
    (fun τ hτ ↦ by rw [Finset.mem_singleton.mp hτ]; exact hσ)
    (fun τ hτ ↦ by rw [Finset.mem_singleton.mp hτ]; exact hBalOED)
    (fun τ hτ ↦ by rw [Finset.mem_singleton.mp hτ]; exact hBalCED)
    hKktOED hKktCED hNonnegOED hNonnegCED
    (fun τ hτ ↦ by rw [Finset.mem_singleton.mp hτ]; exact hMargOED)
    (fun τ hτ ↦ by rw [Finset.mem_singleton.mp hτ]; exact hMargCED)
    (fun τ hτ ↦ by rw [Finset.mem_singleton.mp hτ]; exact hUnbindOED)
    (fun τ hτ ↦ by rw [Finset.mem_singleton.mp hτ]; exact hClearedCED)
    (fun τ hτ ↦ by rw [Finset.mem_singleton.mp hτ]; exact hQuantile)
    (fun τ hτ ↦ by rw [Finset.mem_singleton.mp hτ]; exact hNonMarg)
    (fun τ hτ ↦ by rw [Finset.mem_singleton.mp hτ]; exact hCong)
  simpa only [Finset.inf'_singleton] using hSing

/-! ### Section IV-A: Corollary 1 — Anticipated Storage Bid Bounds Equal Risk-Aware LMP -/

/-- **Corollary 1 — Discharge bid bound equals maximum risk-aware LMP (eq. (7))**:
for any nonempty set `T_dis` of cleared discharge periods with non-binding discharge bounds,
$\overline{A}_{s,t} = M_s + (\max_{\tau \in T_{\mathrm{dis}}} \hat{\theta}_{s,\tau})/\eta_s
= \max_{\tau \in T_{\mathrm{dis}}} \widehat{\mathrm{LMP}}_{m,\tau}$. -/
theorem corollary_1_dischargeBidBound_eq_sup_riskAwareLmp {G S N L : Type*} [Fintype L] {H : ℕ}
    {net : PowerNetwork G S N L} {sched : OEDSchedule G S H} {duals : CEDDuals G S N L H}
    (hKKT : IsKKTStationary net sched duals) (s : S) (hη : 0 < net.η s)
    (T_dis : Finset (Fin H)) (hT : T_dis.Nonempty)
    (hSlack : ∀ t ∈ T_dis, duals.betaUnder s t = 0 ∧ duals.betaOver s t = 0) :
    dischargeBidBound (net.degCost s) (net.η s) (T_dis.sup' hT (fun t ↦ duals.theta s t)) =
      T_dis.sup' hT (fun t ↦ riskAwareLmp net duals (net.storageNode s) t) := by
  rw [hKKT.sup'_theta_discharge_eq s hη T_dis hT hSlack, dischargeBidBound_apply,
    mul_div_cancel_right₀ _ hη.ne']
  ring

/-- **Corollary 1 — Charge bid bound equals minimum risk-aware LMP (eq. (7))**:
for any nonempty set `T_ch` of cleared charge periods with non-binding charge bounds,
$\overline{B}_{s,t} = (\min_{\tau \in T_{\mathrm{ch}}} \hat{\theta}_{s,\tau})\eta_s - M_s
= \min_{\tau \in T_{\mathrm{ch}}} \widehat{\mathrm{LMP}}_{m,\tau}$. -/
theorem corollary_1_chargeBidBound_eq_inf_riskAwareLmp {G S N L : Type*} [Fintype L] {H : ℕ}
    {net : PowerNetwork G S N L} {sched : OEDSchedule G S H} {duals : CEDDuals G S N L H}
    (hKKT : IsKKTStationary net sched duals) (s : S) (hη : 0 < net.η s)
    (T_ch : Finset (Fin H)) (hT : T_ch.Nonempty)
    (hSlack : ∀ t ∈ T_ch, duals.alphaUnder s t = 0 ∧ duals.alphaOver s t = 0) :
    chargeBidBound (net.degCost s) (net.η s) (T_ch.inf' hT (fun t ↦ duals.theta s t)) =
      T_ch.inf' hT (fun t ↦ riskAwareLmp net duals (net.storageNode s) t) := by
  rw [hKKT.inf'_theta_charge_eq s hη T_ch hT hSlack, chargeBidBound_apply,
    div_mul_cancel₀ _ hη.ne']
  ring

/-- Single-period specialization of Corollary 1 for a cleared discharge slot `t`. -/
theorem corollary_1_dischargeBidBound_eq_riskAwareLmp_at {G S N L : Type*} [Fintype L] {H : ℕ}
    {net : PowerNetwork G S N L} {sched : OEDSchedule G S H} {duals : CEDDuals G S N L H}
    (hKKT : IsKKTStationary net sched duals) (s : S) (t : Fin H) (hη : 0 < net.η s)
    (hSlack : duals.betaUnder s t = 0 ∧ duals.betaOver s t = 0) :
    dischargeBidBound (net.degCost s) (net.η s) (duals.theta s t) =
      riskAwareLmp net duals (net.storageNode s) t := by
  simpa only [Finset.sup'_singleton] using
    corollary_1_dischargeBidBound_eq_sup_riskAwareLmp hKKT s hη {t}
      (Finset.singleton_nonempty t) fun τ hτ ↦ by rw [Finset.mem_singleton.mp hτ]; exact hSlack

/-- Single-period specialization of Corollary 1 for a cleared charge slot `t`. -/
theorem corollary_1_chargeBidBound_eq_riskAwareLmp_at {G S N L : Type*} [Fintype L] {H : ℕ}
    {net : PowerNetwork G S N L} {sched : OEDSchedule G S H} {duals : CEDDuals G S N L H}
    (hKKT : IsKKTStationary net sched duals) (s : S) (t : Fin H) (hη : 0 < net.η s)
    (hSlack : duals.alphaUnder s t = 0 ∧ duals.alphaOver s t = 0) :
    chargeBidBound (net.degCost s) (net.η s) (duals.theta s t) =
      riskAwareLmp net duals (net.storageNode s) t := by
  simpa only [Finset.inf'_singleton] using
    corollary_1_chargeBidBound_eq_inf_riskAwareLmp hKKT s hη {t}
      (Finset.singleton_nonempty t) fun τ hτ ↦ by rw [Finset.mem_singleton.mp hτ]; exact hSlack

/-! ### Concrete 3-Bus, 3-Period Intended-Domain Witness for Theorem 1 and Corollary 1 -/

private noncomputable def thm1Net : PowerNetwork (Fin 2) (Fin 1) (Fin 3) (Fin 1) where
  cost i x := if i = 0 then x ^ 2 + 10 * x else 2 * x ^ 2 + 40 * x
  genNode i := if i = 0 then 0 else 2
  gMin _ := 0; gMax _ := 50; rampDown _ := 50; rampUp _ := 50
  gInit i := if i = 0 then 2 else 0
  reserveRatio := 1 / 10
  ptdf _ n := if n = 0 then 0 else if n = 1 then -(1 / 2) else 1 / 2
  fMax _ := 8; storageNode _ := 1; degCost _ := 1; pMax _ := 4
  eMin _ := 1; eMax _ := 10; η _ := 1 / 2; eInit _ := 8

private noncomputable def thm1Density : ℝ → ℝ :=
  (Icc (-Real.sqrt 3) (Real.sqrt 3)).indicator fun _ ↦ 1 / (2 * Real.sqrt 3)

private noncomputable def thm1Measure : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (thm1Density x)

private lemma thm1Density_nonneg (x : ℝ) : 0 ≤ thm1Density x :=
  indicator_nonneg (fun _ _ ↦ by positivity) x

private lemma thm1Density_integrable : Integrable thm1Density volume :=
  (integrableOn_const (C := 1 / (2 * Real.sqrt 3)) (by simp)).integrable_indicator
    measurableSet_Icc

private lemma thm1Density_integral_eq_one : ∫ x, thm1Density x = 1 := by
  have ha : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [thm1Density, integral_indicator measurableSet_Icc, setIntegral_const,
    Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
  field_simp [ha.ne']; norm_num

private instance instIsProbabilityMeasureThm1Measure : IsProbabilityMeasure thm1Measure where
  measure_univ := by
    rw [thm1Measure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal thm1Density_integrable
        (Filter.Eventually.of_forall thm1Density_nonneg),
      thm1Density_integral_eq_one, ENNReal.ofReal_one]

/-- Clamp perturbations onto `[-2, 2]` outside the compact support $[-\sqrt{3}, \sqrt{3}]$. -/
private def clampTwo (ω : ℝ) : ℝ := max (-2) (min 2 ω)

private noncomputable def thm1Mean : Fin 3 → Fin 3 → ℝ :=
  fun n t ↦ if n = 0 then (if t = 2 then 14 else 0) else if n = 1 then (if t = 1 then 20 else 0)
    else 0

private def thm1Std : Fin 3 → Fin 3 → ℝ :=
  fun n t ↦ if n = 0 then (if t = 0 then 1 else if t = 1 then 2 else 0) else 0

private noncomputable def thm1DemandOfZ (z : ℝ) (n : Fin 3) (t : Fin 3) : ℝ :=
  thm1Mean n t + thm1Std n t * z

private noncomputable def thm1Eps : ℝ := 1 / 5

private noncomputable def thm1InvCdf (u : ℝ) : ℝ :=
  ProbabilityTheory.symmetricUnimodalQuantileBound (1 - u)

private noncomputable def thm1Quantile : ℝ := thm1InvCdf (1 - thm1Eps)

private lemma thm1Quantile_eq : thm1Quantile = (3 / 5) * Real.sqrt 3 := by
  simp only [thm1Quantile, thm1InvCdf, sub_sub_cancel]
  rw [symmetricUnimodalQuantileBound_of_sixth_lt_of_le_half
    (by norm_num [thm1Eps]) (by norm_num [thm1Eps])]; norm_num [thm1Eps]; ring

private lemma thm1Quantile_nonneg : 0 ≤ thm1Quantile := by
  rw [thm1Quantile_eq]; exact mul_nonneg (by norm_num) (Real.sqrt_nonneg 3)

private lemma thm1Quantile_le_two : thm1Quantile ≤ 2 := by
  have h3hi : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [thm1Quantile_eq]; linarith

private lemma thm1Measure_real_Iic_quantile : thm1Measure.real (Iic thm1Quantile) = 4 / 5 := by
  let a := Real.sqrt 3
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by norm_num)
  have hq : thm1Quantile = (3 / 5) * a := thm1Quantile_eq
  have hq_ge : -a ≤ thm1Quantile := by rw [hq]; linarith
  have hq_le : thm1Quantile ≤ a := by rw [hq]; linarith
  rw [thm1Measure, measureReal_def, withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal thm1Density_integrable.integrableOn
      (Filter.Eventually.of_forall thm1Density_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg thm1Density_nonneg),
    ← integral_indicator measurableSet_Iic]
  have hInd : (Iic thm1Quantile).indicator thm1Density =
      (Icc (-a) thm1Quantile).indicator (fun _ ↦ 1 / (2 * a)) := by
    ext x; by_cases hxt : x ≤ thm1Quantile
    · by_cases hxa : -a ≤ x
      · simp [thm1Density, a, hxt, show x ∈ Icc (-a) a from ⟨hxa, hxt.trans hq_le⟩,
          show x ∈ Icc (-a) thm1Quantile from ⟨hxa, hxt⟩]
      · simp [thm1Density, a, hxt, show x ∉ Icc (-a) a from fun h ↦ hxa h.1,
          show x ∉ Icc (-a) thm1Quantile from fun h ↦ hxa h.1]
    · simp [hxt, show x ∉ Icc (-a) thm1Quantile from fun h ↦ hxt h.2]
  rw [hInd, integral_indicator measurableSet_Icc, setIntegral_const,
    Real.volume_real_Icc_of_le hq_ge, smul_eq_mul, hq]; field_simp [ha_pos.ne']; ring

private lemma clampTwo_le_thm1Quantile_iff (ω : ℝ) :
    clampTwo ω ≤ thm1Quantile ↔ ω ≤ thm1Quantile := by
  have h3hi : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hq0 : 0 ≤ thm1Quantile := thm1Quantile_nonneg
  have hqlt2 : thm1Quantile < 2 := by rw [thm1Quantile_eq]; linarith
  refine ⟨fun h ↦ ?_, fun h ↦ max_le (by linarith) ((min_le_right 2 ω).trans h)⟩
  have hmin : min 2 ω ≤ thm1Quantile := (le_max_right (-2) (min 2 ω)).trans h
  by_cases hw : 2 ≤ ω
  · rw [min_eq_left hw] at hmin; linarith
  · push Not at hw; rwa [min_eq_right hw.le] at hmin

private noncomputable def thm1SchedOfZ (z : ℝ) : OEDSchedule (Fin 2) (Fin 1) 3 where
  g i t := if i = 0 then (if t = 0 then 2 + z else if t = 1 then 16 + 2 * z else 14) else 0
  r _ _ := 2; p _ t := if t = 1 then 4 else 0; b _ t := if t = 0 then 2 else 0
  e _ t := if t = 0 then 9 else 1

private noncomputable def thm1DualsOfZ (z : ℝ) : CEDDuals (Fin 2) (Fin 1) (Fin 3) (Fin 1) 3 where
  lam t := if t = 0 then 14 + 2 * z else if t = 1 then 42 + 4 * z else 38
  omegaUnder _ _ := 0; omegaOver _ t := if t = 1 then 38 + 8 * z else 0
  nuUnder i t := if i = 0 then 0
    else if t = 0 then 26 - 2 * z else if t = 1 then 17 else 2
  nuOver _ _ := 0; kappaUnder _ _ := 0; kappaOver _ _ := 0
  alphaUnder _ t := if t = 0 then 0 else if t = 1 then 47 + 6 * z else 24 - 2 * z
  alphaOver _ _ := 0
  betaUnder _ t := if t = 0 then 47 + 6 * z else if t = 1 then 0 else 23 + 8 * z
  betaOver _ _ := 0; iotaUnder _ t := if t = 2 then 30 + 4 * z else 0; iotaOver _ _ := 0
  theta _ _ := 30 + 4 * z

private lemma thm1Cost0_deriv (x : ℝ) : deriv (thm1Net.cost 0) x = 2 * x + 10 := by
  have hFun : thm1Net.cost 0 = fun y : ℝ ↦ y ^ 2 + 10 * y := by ext y; simp [thm1Net]
  rw [hFun]
  exact (((hasDerivAt_pow 2 x).add ((hasDerivAt_id x).const_mul 10)).congr_deriv (by ring)).deriv

private lemma thm1Cost1_deriv (x : ℝ) : deriv (thm1Net.cost 1) x = 4 * x + 40 := by
  have hFun : thm1Net.cost 1 = fun y : ℝ ↦ 2 * y ^ 2 + 40 * y := by ext y; simp [thm1Net]
  rw [hFun]
  exact ((((hasDerivAt_pow 2 x).const_mul 2).add
    ((hasDerivAt_id x).const_mul 40)).congr_deriv (by ring)).deriv

private lemma thm1Cost0_diff : Differentiable ℝ (thm1Net.cost 0) := by
  have hFun : thm1Net.cost 0 = fun y : ℝ ↦ y ^ 2 + 10 * y := by ext y; simp [thm1Net]
  rw [hFun]; fun_prop

private lemma thm1Cost_diff (i : Fin 2) : Differentiable ℝ (thm1Net.cost i) := by
  fin_cases i
  · exact thm1Cost0_diff
  · simp only [Fin.mk_one, Fin.isValue]
    have hFun : thm1Net.cost 1 = fun y : ℝ ↦ 2 * y ^ 2 + 40 * y := by ext y; simp [thm1Net]
    rw [hFun]; fun_prop

private lemma thm1Cost0_convex : ConvexOn ℝ univ (thm1Net.cost 0) := by
  refine Monotone.convexOn_univ_of_deriv (fun x ↦ thm1Cost0_diff x) fun x y hxy ↦ ?_
  rw [thm1Cost0_deriv, thm1Cost0_deriv]; linarith

private lemma thm1Cost_convex (i : Fin 2) : ConvexOn ℝ univ (thm1Net.cost i) := by
  refine Monotone.convexOn_univ_of_deriv (fun x ↦ thm1Cost_diff i x) fun x y hxy ↦ ?_
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]; rw [thm1Cost0_deriv, thm1Cost0_deriv]; linarith
  · simp only [Fin.mk_one, Fin.isValue]; rw [thm1Cost1_deriv, thm1Cost1_deriv]; linarith

private lemma thm1_powerBalanced (z : ℝ) (t : Fin 3) :
    IsPowerBalancedAt (thm1DemandOfZ z) (thm1SchedOfZ z).g (thm1SchedOfZ z).p
      (thm1SchedOfZ z).b t := by
  fin_cases t <;> simp only [isPowerBalancedAt_iff, Fin.sum_univ_two, Fin.sum_univ_three,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] <;>
    dsimp [thm1DemandOfZ, thm1Mean, thm1Std, thm1SchedOfZ] <;> ring

private lemma thm1_powerBalanced_ced (t : Fin 3) :
    IsPowerBalancedAt (fun n τ ↦ thm1Mean n τ + thm1InvCdf (1 - thm1Eps) * thm1Std n τ)
      (thm1SchedOfZ thm1Quantile).g (thm1SchedOfZ thm1Quantile).p
      (thm1SchedOfZ thm1Quantile).b t := by
  have hEq : (fun n τ ↦ thm1Mean n τ + thm1InvCdf (1 - thm1Eps) * thm1Std n τ) =
      thm1DemandOfZ thm1Quantile := by ext n τ; dsimp [thm1DemandOfZ, thm1Quantile]; ring
  rw [hEq]; exact thm1_powerBalanced thm1Quantile t

private lemma thm1_isOEDFeasible {z : ℝ} (hzLo : -2 ≤ z) (hzHi : z ≤ 2) :
    IsOEDFeasible thm1Net (thm1DemandOfZ z) (thm1SchedOfZ z) where
  powerBalance t := thm1_powerBalanced z t
  lineFlow l t := by
    fin_cases l; fin_cases t <;>
      simp only [isLineFlowFeasibleAt_iff, nodalInjection_apply, Set.indicator, Fin.sum_univ_two,
        Fin.sum_univ_three, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        abs_le] <;>
      dsimp [thm1Net, thm1DemandOfZ, thm1Mean, thm1Std, thm1SchedOfZ] <;> norm_num
  genBounds i t := by
    fin_cases i <;> fin_cases t <;> simp only [isGenWithinBoundsAt_iff] <;>
      dsimp [thm1Net, thm1SchedOfZ] <;> exact ⟨by linarith, by linarith⟩
  reserve t := by
    fin_cases t <;> simp only [isReserveAdequateAt_iff, Fin.sum_univ_two, Fin.sum_univ_three] <;>
      dsimp [thm1Net, thm1DemandOfZ, thm1Mean, thm1Std, thm1SchedOfZ] <;> linarith
  genRamp i t := by
    fin_cases i <;> fin_cases t <;> simp only [isGenRampFeasibleAt_iff, prevGen_def] <;>
      dsimp [thm1Net, thm1SchedOfZ] <;> exact ⟨by linarith, by linarith⟩
  storagePower s t := by
    fin_cases s; fin_cases t <;>
      simp only [isStoragePowerFeasibleAt_iff] <;> norm_num [thm1Net, thm1SchedOfZ]
  complementarity s t := by
    fin_cases s; fin_cases t <;> simp [isComplementaryAt_iff, thm1SchedOfZ]
  socBounds s t := by
    fin_cases s; fin_cases t <;>
      simp only [isSoCWithinBoundsAt_iff] <;> norm_num [thm1Net, thm1SchedOfZ]
  socDynamics s t := by
    fin_cases s; fin_cases t <;>
      simp [isSoCBalancedAt_iff, prevSoC_def, thm1Net, thm1SchedOfZ] <;> norm_num

private lemma thm1_isCEDReformulatedFeasible :
    IsCEDReformulatedFeasible thm1Net thm1Mean thm1Std thm1InvCdf thm1Eps
      (thm1SchedOfZ thm1Quantile) := by
  have hq0 : 0 ≤ thm1InvCdf (1 - thm1Eps) := thm1Quantile_nonneg
  have hq2 : thm1InvCdf (1 - thm1Eps) ≤ 2 := thm1Quantile_le_two
  have hOED := thm1_isOEDFeasible (by linarith) hq2
  refine ⟨fun t ↦ ?_, fun l t ↦ ?_, hOED.genBounds, fun t ↦ ?_, hOED.genRamp,
    hOED.storagePower, hOED.complementarity, hOED.socBounds, hOED.socDynamics⟩
  · fin_cases t <;> simp only [Fin.sum_univ_two, Fin.sum_univ_three, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton] <;>
      dsimp [thm1Mean, thm1Std, thm1SchedOfZ, thm1Quantile] <;> linarith
  · fin_cases l; fin_cases t <;> simp only [nodalInjection_apply, Set.indicator, Fin.sum_univ_two,
      Fin.sum_univ_three, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] <;>
      dsimp [thm1Net, thm1Mean, thm1Std, thm1SchedOfZ, thm1Quantile] <;> norm_num
  · fin_cases t <;> simp only [Fin.sum_univ_two, Fin.sum_univ_three] <;>
      dsimp [thm1Net, thm1Mean, thm1Std, thm1SchedOfZ, thm1Quantile] <;> linarith

private lemma thm1_isCEDFeasible :
    IsCEDFeasible thm1Measure thm1Net (fun ω ↦ thm1DemandOfZ (clampTwo ω)) thm1Eps
      (thm1SchedOfZ thm1Quantile) := by
  have hRef := thm1_isCEDReformulatedFeasible
  have hLo : ∀ ω, -2 ≤ clampTwo ω := fun ω ↦ le_max_left _ _
  have hHi : ∀ ω, clampTwo ω ≤ 2 := fun ω ↦ max_le (by norm_num) (min_le_left 2 ω)
  have hEps : (1 : ℝ) - thm1Eps = 4 / 5 := by norm_num [thm1Eps]
  refine ⟨fun t ↦ ?_, fun l t ↦ ?_, hRef.genBounds, fun t ↦ ?_, hRef.genRamp,
    hRef.storagePower, hRef.complementarity, hRef.socBounds, hRef.socDynamics⟩
  · rw [isChancePowerBalancedAt_iff, hEps]
    refine (thm1Measure_real_Iic_quantile.symm.le).trans
      (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top thm1Measure _))
    have hcw := (clampTwo_le_thm1Quantile_iff ω).mpr (mem_Iic.mp hω)
    fin_cases t <;> simp only [mem_ofPred_eq, Fin.sum_univ_two, Fin.sum_univ_three,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] <;>
      dsimp [thm1DemandOfZ, thm1Mean, thm1Std, thm1SchedOfZ] <;> linarith
  · rw [isChanceLineFlowFeasibleAt_iff, hEps]
    refine (by norm_num : (4 : ℝ) / 5 ≤ 1).trans (probReal_univ.symm.le.trans
      (measureReal_mono (fun ω _ ↦ ?_) (measure_ne_top thm1Measure _)))
    fin_cases l; fin_cases t <;> simp only [mem_ofPred_eq, nodalInjection_apply, Set.indicator,
      Fin.sum_univ_two, Fin.sum_univ_three, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, abs_le] <;>
      dsimp [thm1Net, thm1DemandOfZ, thm1Mean, thm1Std, thm1SchedOfZ] <;> norm_num
  · rw [isChanceReserveAdequateAt_iff, hEps]
    refine (by norm_num : (4 : ℝ) / 5 ≤ 1).trans (probReal_univ.symm.le.trans
      (measureReal_mono (fun ω _ ↦ ?_) (measure_ne_top thm1Measure _)))
    fin_cases t <;> simp only [mem_ofPred_eq, Fin.sum_univ_two, Fin.sum_univ_three] <;>
      dsimp [thm1Net, thm1DemandOfZ, thm1Mean, thm1Std, thm1SchedOfZ] <;> linarith [hHi ω]

private lemma thm1_kktStationary (z : ℝ) :
    IsKKTStationary thm1Net (thm1SchedOfZ z) (thm1DualsOfZ z) where
  genDifferentiable i t := thm1Cost_diff i ((thm1SchedOfZ z).g i t)
  genStationarity i t := by
    fin_cases i <;> fin_cases t <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, thm1Cost0_deriv, thm1Cost1_deriv] <;>
      simp [thm1Net, thm1SchedOfZ, thm1DualsOfZ, nextKappaUnder_def, nextKappaOver_def] <;> ring
  chargeStationarity s t := by fin_cases s; fin_cases t <;> simp [thm1Net, thm1DualsOfZ] <;> ring
  dischargeStationarity s t := by fin_cases s; fin_cases t <;> simp [thm1Net, thm1DualsOfZ] <;> ring
  socStationarity s t := by fin_cases s; fin_cases t <;> simp [nextTheta_def, thm1DualsOfZ]

private lemma thm1_dualNonneg {z : ℝ} (hzLo : -2 ≤ z) (hzHi : z ≤ 2) :
    (thm1DualsOfZ z).IsDualNonneg where
  lam_nonneg t := by fin_cases t <;> dsimp [thm1DualsOfZ] <;> linarith
  omegaUnder_nonneg _ _ := by norm_num [thm1DualsOfZ]
  omegaOver_nonneg l t := by fin_cases l; fin_cases t <;> dsimp [thm1DualsOfZ] <;> linarith
  nuUnder_nonneg i t := by fin_cases i <;> fin_cases t <;> dsimp [thm1DualsOfZ] <;> linarith
  nuOver_nonneg _ _ := by norm_num [thm1DualsOfZ]
  kappaUnder_nonneg _ _ := by norm_num [thm1DualsOfZ]
  kappaOver_nonneg _ _ := by norm_num [thm1DualsOfZ]
  alphaUnder_nonneg s t := by fin_cases s; fin_cases t <;> dsimp [thm1DualsOfZ] <;> linarith
  alphaOver_nonneg _ _ := by norm_num [thm1DualsOfZ]
  betaUnder_nonneg s t := by fin_cases s; fin_cases t <;> dsimp [thm1DualsOfZ] <;> linarith
  betaOver_nonneg _ _ := by norm_num [thm1DualsOfZ]
  iotaUnder_nonneg s t := by fin_cases s; fin_cases t <;> dsimp [thm1DualsOfZ] <;> linarith
  iotaOver_nonneg _ _ := by norm_num [thm1DualsOfZ]

private lemma thm1_oed_cs (z : ℝ) :
    IsOEDComplementarySlackness thm1Net (thm1DemandOfZ z) (thm1SchedOfZ z) (thm1DualsOfZ z) where
  omegaUnder_cs _ _ := by simp [thm1DualsOfZ]
  omegaOver_cs l t := by
    fin_cases l; fin_cases t
    · simp [thm1DualsOfZ]
    · simp only [nodalInjection_apply, Fin.sum_univ_three, mul_eq_zero]
      right
      dsimp [thm1Net, thm1DemandOfZ, thm1Mean, thm1Std, thm1SchedOfZ]
      norm_num
    · simp [thm1DualsOfZ]
  nuUnder_cs i t := by fin_cases i <;> fin_cases t <;> simp [thm1Net, thm1SchedOfZ, thm1DualsOfZ]
  nuOver_cs _ _ := by simp [thm1DualsOfZ]
  kappaUnder_cs _ _ := by simp [thm1DualsOfZ]
  kappaOver_cs _ _ := by simp [thm1DualsOfZ]
  alphaUnder_cs s t := by fin_cases s; fin_cases t <;> simp [thm1SchedOfZ, thm1DualsOfZ]
  alphaOver_cs _ _ := by simp [thm1DualsOfZ]
  betaUnder_cs s t := by fin_cases s; fin_cases t <;> simp [thm1SchedOfZ, thm1DualsOfZ]
  betaOver_cs _ _ := by simp [thm1DualsOfZ]
  iotaUnder_cs s t := by fin_cases s; fin_cases t <;> simp [thm1Net, thm1SchedOfZ, thm1DualsOfZ]
  iotaOver_cs _ _ := by simp [thm1DualsOfZ]

private lemma thm1_ced_cs :
    IsCEDRefComplementarySlackness thm1Net thm1Mean thm1Std thm1InvCdf thm1Eps
      (thm1SchedOfZ thm1Quantile) (thm1DualsOfZ thm1Quantile) where
  lam_cs t := by
    fin_cases t
    · simp only [Fin.zero_eta, Fin.isValue, Fin.sum_univ_two, Fin.sum_univ_three,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, thm1Mean, thm1Std,
        thm1SchedOfZ, thm1DualsOfZ, show thm1InvCdf (1 - thm1Eps) = thm1Quantile from rfl,
        mul_eq_zero]
      exact Or.inr (by norm_num)
    · simp only [Fin.mk_one, Fin.isValue, Fin.sum_univ_two, Fin.sum_univ_three,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, thm1Mean, thm1Std,
        thm1SchedOfZ, thm1DualsOfZ, show thm1InvCdf (1 - thm1Eps) = thm1Quantile from rfl,
        mul_eq_zero]
      exact Or.inr (by norm_num; ring)
    · simp [thm1Mean, thm1Std, thm1SchedOfZ, thm1DualsOfZ]
  omegaUnder_cs _ _ := by simp [thm1DualsOfZ]
  omegaOver_cs l t := by
    fin_cases l; fin_cases t
    · simp [thm1DualsOfZ]
    · simp only [nodalInjection_apply, Fin.sum_univ_three, mul_eq_zero]
      right
      dsimp [thm1Net, thm1Mean, thm1Std, thm1SchedOfZ]
      rw [show thm1InvCdf (1 - thm1Eps) = thm1Quantile from rfl]
      norm_num
    · simp [thm1DualsOfZ]
  nuUnder_cs i t := (thm1_oed_cs _).nuUnder_cs i t
  nuOver_cs i t := (thm1_oed_cs _).nuOver_cs i t
  kappaUnder_cs i t := (thm1_oed_cs _).kappaUnder_cs i t
  kappaOver_cs i t := (thm1_oed_cs _).kappaOver_cs i t
  alphaUnder_cs s t := (thm1_oed_cs _).alphaUnder_cs s t
  alphaOver_cs s t := (thm1_oed_cs _).alphaOver_cs s t
  betaUnder_cs s t := (thm1_oed_cs _).betaUnder_cs s t
  betaOver_cs s t := (thm1_oed_cs _).betaOver_cs s t
  iotaUnder_cs s t := (thm1_oed_cs _).iotaUnder_cs s t
  iotaOver_cs s t := (thm1_oed_cs _).iotaOver_cs s t

/-- **Intended-domain witness for Theorem 1 and Corollary 1**: there exist a concrete 3-bus,
1-line, 2-generator, 1-storage, 3-period power network with strictly convex quadratic generator
costs, non-trivial PTDF (`-1/2 ≠ 1/2`), active peak line congestion (`omegaOver 0 1 > 0`), a
continuous symmetric unimodal probability measure `thm1Measure`, interior risk level $\epsilon =
1/5$ with quantile $q = \frac{3}{5}\sqrt{3}$ attaining exact non-trivial coverage $4/5 = 1 -
\epsilon < 1$, globally optimal realized OED schedules/duals, and one unified globally optimal
CED schedule/duals pair simultaneously inhabiting `IsOEDFeasible`, `IsCEDReformulatedFeasible`,
`IsCEDFeasible`, full KKT stationarity and complementary slackness,
`prob_thetaOED_le_sup_thetaOED_le_sup_thetaCED`, `theorem_1_discharge_bid_bound_of_quantile`,
`theorem_1_charge_bid_bound_at_of_quantile`, and Corollary 1. -/
theorem exists_nondegenerate_theorem_1_witness :
    ∃ (net : PowerNetwork (Fin 2) (Fin 1) (Fin 3) (Fin 1))
      (P : Measure ℝ) (_ : IsProbabilityMeasure P)
      (schedOED : ℝ → OEDSchedule (Fin 2) (Fin 1) 3)
      (dualsOED : ℝ → CEDDuals (Fin 2) (Fin 1) (Fin 3) (Fin 1) 3)
      (dOED : ℝ → Fin 3 → Fin 3 → ℝ)
      (μ σ : Fin 3 → Fin 3 → ℝ)
      (invCdf : ℝ → ℝ)
      (Z : Fin 3 → ℝ → ℝ)
      (schedCED : OEDSchedule (Fin 2) (Fin 1) 3)
      (dualsCED : CEDDuals (Fin 2) (Fin 1) (Fin 3) (Fin 1) 3)
      (ε : ℝ),
      0 < ε ∧ ε < 1 ∧ net.ptdf 0 1 ≠ net.ptdf 0 2 ∧ 0 < dualsCED.omegaOver 0 1 ∧
      ConvexOn ℝ univ (net.cost 0) ∧ Differentiable ℝ (net.cost 0) ∧
      (∀ ω n t, dOED ω n t = μ n t + σ n t * Z t ω) ∧
      P.real {ω | Z 1 ω ≤ invCdf (1 - ε)} = 1 - ε ∧
      P.real {ω | Z 1 ω ≤ invCdf (1 - ε)} < 1 ∧
      (∀ ω, IsOEDFeasible net (dOED ω) (schedOED ω)) ∧
      IsCEDReformulatedFeasible net μ σ invCdf ε schedCED ∧
      IsCEDFeasible P net dOED ε schedCED ∧
      (∀ ω, IsKKTStationary net (schedOED ω) (dualsOED ω)) ∧
      IsKKTStationary net schedCED dualsCED ∧
      (∀ ω, IsOEDComplementarySlackness net (dOED ω) (schedOED ω) (dualsOED ω)) ∧
      IsCEDRefComplementarySlackness net μ σ invCdf ε schedCED dualsCED ∧
      (∀ ω, (dualsOED ω).IsDualNonneg) ∧ dualsCED.IsDualNonneg ∧
      (∀ ω sched', IsOEDFeasible net (dOED ω) sched' →
        oedObjective net (schedOED ω) ≤ oedObjective net sched') ∧
      (∀ sched', IsCEDReformulatedFeasible net μ σ invCdf ε sched' →
        oedObjective net schedCED ≤ oedObjective net sched') ∧
      (1 - ε ≤ P.real {ω |
        (dualsOED ω).theta 0 1 ≤ ({1} : Finset (Fin 3)).sup' (Finset.singleton_nonempty 1)
          (fun τ ↦ (dualsOED ω).theta 0 τ) ∧
        ({1} : Finset (Fin 3)).sup' (Finset.singleton_nonempty 1)
          (fun τ ↦ (dualsOED ω).theta 0 τ) ≤
          ({1} : Finset (Fin 3)).sup' (Finset.singleton_nonempty 1)
            (fun τ ↦ dualsCED.theta 0 τ)}) ∧
      (1 - ε ≤ P.real {ω |
        hindsightDischargeCost (net.degCost 0) (net.η 0) ((dualsOED ω).theta 0 1) ≤
          dischargeBidBound (net.degCost 0) (net.η 0)
            (({1} : Finset (Fin 3)).sup' (Finset.singleton_nonempty 1)
              (fun τ ↦ dualsCED.theta 0 τ))}) ∧
      P.real {ω |
        hindsightDischargeCost (net.degCost 0) (net.η 0) ((dualsOED ω).theta 0 1) ≤
          dischargeBidBound (net.degCost 0) (net.η 0)
            (({1} : Finset (Fin 3)).sup' (Finset.singleton_nonempty 1)
              (fun τ ↦ dualsCED.theta 0 τ))} < 1 ∧
      (1 - ε ≤ P.real {ω |
        hindsightChargeCost (net.degCost 0) (net.η 0) ((dualsOED ω).theta 0 0) ≤
          chargeBidBound (net.degCost 0) (net.η 0) (dualsCED.theta 0 0)}) ∧
      dischargeBidBound (net.degCost 0) (net.η 0)
          (({1} : Finset (Fin 3)).sup' (Finset.singleton_nonempty 1)
            (fun τ ↦ dualsCED.theta 0 τ)) =
        ({1} : Finset (Fin 3)).sup' (Finset.singleton_nonempty 1)
          (fun τ ↦ riskAwareLmp net dualsCED (net.storageNode 0) τ) ∧
      chargeBidBound (net.degCost 0) (net.η 0)
          (({0} : Finset (Fin 3)).inf' (Finset.singleton_nonempty 0)
            (fun τ ↦ dualsCED.theta 0 τ)) =
        ({0} : Finset (Fin 3)).inf' (Finset.singleton_nonempty 0)
          (fun τ ↦ riskAwareLmp net dualsCED (net.storageNode 0) τ) := by
  let sOED : ℝ → OEDSchedule (Fin 2) (Fin 1) 3 := fun ω ↦ thm1SchedOfZ (clampTwo ω)
  let uOED : ℝ → CEDDuals (Fin 2) (Fin 1) (Fin 3) (Fin 1) 3 := fun ω ↦ thm1DualsOfZ (clampTwo ω)
  let demOED : ℝ → Fin 3 → Fin 3 → ℝ := fun ω ↦ thm1DemandOfZ (clampTwo ω)
  let sCED : OEDSchedule (Fin 2) (Fin 1) 3 := thm1SchedOfZ thm1Quantile
  let uCED : CEDDuals (Fin 2) (Fin 1) (Fin 3) (Fin 1) 3 := thm1DualsOfZ thm1Quantile
  let Z : Fin 3 → ℝ → ℝ := fun _ ω ↦ clampTwo ω
  have hq0 : 0 ≤ thm1Quantile := thm1Quantile_nonneg
  have hq2 : thm1Quantile ≤ 2 := thm1Quantile_le_two
  have hLo : ∀ ω, -2 ≤ clampTwo ω := fun ω ↦ le_max_left _ _
  have hHi : ∀ ω, clampTwo ω ≤ 2 := fun ω ↦ max_le (by norm_num) (min_le_left 2 ω)
  have hEta : 0 < thm1Net.η 0 := by norm_num [thm1Net]
  have hMarg : ∀ (z : ℝ) (t : Fin 3), IsMarginalGenAt (thm1DualsOfZ z) 0 t := fun _ t ↦ by
    fin_cases t <;> simp [isMarginalGenAt_iff, thm1DualsOfZ, nextKappaUnder_def, nextKappaOver_def]
  have hZSet : {ω : ℝ | clampTwo ω ≤ thm1InvCdf (1 - thm1Eps)} = Iic thm1Quantile := by
    ext ω; exact clampTwo_le_thm1Quantile_iff ω
  have hZProb : thm1Measure.real {ω | clampTwo ω ≤ thm1InvCdf (1 - thm1Eps)} =
      1 - thm1Eps := by
    rw [hZSet, thm1Measure_real_Iic_quantile]; norm_num [thm1Eps]
  have hNonMargOfZ : ∀ (t : Fin 3) (ω : ℝ), clampTwo ω ≤ thm1InvCdf (1 - thm1Eps) →
      (∑ u : Fin 1, (sCED.p u t - sCED.b u t)) +
          ∑ j : Fin 2, ({0}ᶜ : Set (Fin 2)).indicator (fun k ↦ sCED.g k t) j ≤
        (∑ u : Fin 1, ((sOED ω).p u t - (sOED ω).b u t)) +
          ∑ j : Fin 2, ({0}ᶜ : Set (Fin 2)).indicator (fun k ↦ (sOED ω).g k t) j := by
    intro t ω _; fin_cases t <;> simp [Fin.sum_univ_two, Set.indicator, sCED, sOED, thm1SchedOfZ]
  have hCong : ∀ (t : Fin 3) (ω : ℝ), clampTwo ω ≤ thm1InvCdf (1 - thm1Eps) →
      congestionCost thm1Net (uOED ω).omegaUnder (uOED ω).omegaOver (thm1Net.storageNode 0) t -
          congestionCost thm1Net (uOED ω).omegaUnder (uOED ω).omegaOver (thm1Net.genNode 0) t ≤
        congestionCost thm1Net uCED.omegaUnder uCED.omegaOver (thm1Net.storageNode 0) t -
          congestionCost thm1Net uCED.omegaUnder uCED.omegaOver (thm1Net.genNode 0) t := by
    intro t ω hcw
    have hcw' : clampTwo ω ≤ thm1Quantile := hcw
    fin_cases t <;> simp only [congestionCost_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton] <;> dsimp [thm1Net, uOED, uCED, thm1DualsOfZ] <;> linarith
  refine ⟨thm1Net, thm1Measure, instIsProbabilityMeasureThm1Measure, sOED, uOED, demOED,
    thm1Mean, thm1Std, thm1InvCdf, Z, sCED, uCED, thm1Eps,
    by norm_num [thm1Eps], by norm_num [thm1Eps], by norm_num [thm1Net],
    by dsimp [uCED, thm1DualsOfZ]; linarith, thm1Cost0_convex, thm1Cost0_diff,
    fun _ _ _ ↦ rfl, hZProb, by rw [hZProb]; norm_num [thm1Eps],
    fun ω ↦ thm1_isOEDFeasible (hLo ω) (hHi ω), thm1_isCEDReformulatedFeasible, thm1_isCEDFeasible,
    fun ω ↦ thm1_kktStationary (clampTwo ω), thm1_kktStationary thm1Quantile,
    fun ω ↦ thm1_oed_cs (clampTwo ω), thm1_ced_cs,
    fun ω ↦ thm1_dualNonneg (hLo ω) (hHi ω), thm1_dualNonneg (by linarith) hq2,
    fun ω sched' hFeas' ↦ (thm1_kktStationary (clampTwo ω)).oedObjective_le_of_isOEDFeasible
      (fun _ ↦ by norm_num [thm1Net]) thm1Cost_convex (fun i _ ↦ thm1Cost_diff i _)
      (thm1_isOEDFeasible (hLo ω) (hHi ω)) (thm1_dualNonneg (hLo ω) (hHi ω))
      (thm1_oed_cs (clampTwo ω)) (fun _ ↦ ⟨0, le_rfl, fun _ ↦ rfl, zero_mul _⟩) hFeas',
    fun sched' hFeas' ↦
      (thm1_kktStationary thm1Quantile).oedObjective_le_of_isCEDReformulatedFeasible
        (fun _ ↦ by norm_num [thm1Net]) thm1Cost_convex (fun i _ ↦ thm1Cost_diff i _)
        thm1_isCEDReformulatedFeasible (thm1_dualNonneg (by linarith) hq2) thm1_ced_cs
        (fun _ ↦ ⟨0, le_rfl, fun _ ↦ rfl, zero_mul _⟩) hFeas',
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine prob_thetaOED_le_sup_thetaOED_le_sup_thetaCED thm1Measure thm1Net sOED uOED demOED
      sCED uCED (fun n τ ↦ thm1Mean n τ + thm1InvCdf (1 - thm1Eps) * thm1Std n τ)
      0 0 1 {1} (Finset.singleton_nonempty 1) (Finset.mem_singleton_self 1) hEta thm1Cost0_convex
      thm1Cost0_diff
      (fun τ hτ ω ↦ by rw [Finset.mem_singleton.mp hτ]; exact thm1_powerBalanced (clampTwo ω) 1)
      (fun τ hτ ↦ by rw [Finset.mem_singleton.mp hτ]; exact thm1_powerBalanced_ced 1)
      (fun ω ↦ thm1_kktStationary (clampTwo ω)) (thm1_kktStationary thm1Quantile)
      (fun ω ↦ thm1_dualNonneg (hLo ω) (hHi ω))
      (fun τ hτ ω ↦ by rw [Finset.mem_singleton.mp hτ]; exact hMarg (clampTwo ω) 1)
      (fun τ hτ ↦ by rw [Finset.mem_singleton.mp hτ]; exact hMarg thm1Quantile 1)
      (fun τ hτ _ ↦ by rw [Finset.mem_singleton.mp hτ]; rfl)
      (fun τ hτ ↦ by rw [Finset.mem_singleton.mp hτ]; exact ⟨rfl, rfl⟩) ?_
    refine hZProb.symm.le.trans (measureReal_mono (fun ω hZ τ hτ ↦ ?_)
      (measure_ne_top thm1Measure _))
    rw [Finset.mem_singleton.mp hτ]
    exact ⟨marginalGenOutput_le_of_quantile (fun _ ↦ rfl)
      (fun n ↦ by fin_cases n <;> norm_num [thm1Std]) hZ (hNonMargOfZ 1 ω hZ), hCong 1 ω hZ⟩
  · exact theorem_1_discharge_bid_bound_of_quantile thm1Measure thm1Net sOED uOED demOED
      sCED uCED thm1Mean thm1Std thm1InvCdf Z 0 0 1 {1} (Finset.singleton_nonempty 1)
      (Finset.mem_singleton_self 1) hEta thm1Cost0_convex thm1Cost0_diff (fun _ _ ↦ rfl)
      (fun n ↦ by fin_cases n <;> norm_num [thm1Std])
      (fun ω ↦ thm1_powerBalanced (clampTwo ω) 1) (thm1_powerBalanced_ced 1)
      (fun ω ↦ thm1_kktStationary (clampTwo ω)) (thm1_kktStationary thm1Quantile)
      (fun ω ↦ thm1_dualNonneg (hLo ω) (hHi ω)) (fun ω ↦ hMarg (clampTwo ω) 1)
      (hMarg thm1Quantile 1) (fun _ ↦ rfl)
      (fun τ hτ ↦ by rw [Finset.mem_singleton.mp hτ]; exact ⟨rfl, rfl⟩)
      hZProb.symm.le (hNonMargOfZ 1) (hCong 1)
  · have hBidSet : {ω : ℝ |
        hindsightDischargeCost (thm1Net.degCost 0) (thm1Net.η 0) ((uOED ω).theta 0 1) ≤
          dischargeBidBound (thm1Net.degCost 0) (thm1Net.η 0)
            (({1} : Finset (Fin 3)).sup' (Finset.singleton_nonempty 1)
              (fun τ ↦ uCED.theta 0 τ))} = Iic thm1Quantile := by
      ext ω
      simp only [mem_ofPred_eq, mem_Iic, Finset.sup'_singleton, hindsightDischargeCost_apply,
        dischargeBidBound_apply]
      dsimp [thm1Net, uOED, uCED, thm1DualsOfZ]
      rw [← clampTwo_le_thm1Quantile_iff]
      constructor <;> intro h <;> linarith
    rw [hBidSet, thm1Measure_real_Iic_quantile]; norm_num
  · exact theorem_1_charge_bid_bound_at_of_quantile thm1Measure thm1Net sOED uOED demOED
      sCED uCED thm1Mean thm1Std thm1InvCdf Z 0 0 0 hEta thm1Cost0_convex thm1Cost0_diff
      (fun _ _ ↦ rfl) (fun n ↦ by fin_cases n <;> norm_num [thm1Std])
      (fun ω ↦ thm1_powerBalanced (clampTwo ω) 0) (thm1_powerBalanced_ced 0)
      (fun ω ↦ thm1_kktStationary (clampTwo ω)) (thm1_kktStationary thm1Quantile)
      (fun ω ↦ thm1_dualNonneg (hLo ω) (hHi ω)) (thm1_dualNonneg (by linarith) hq2)
      (fun ω ↦ hMarg (clampTwo ω) 0) (hMarg thm1Quantile 0) (fun _ ↦ rfl) rfl
      hZProb.symm.le (hNonMargOfZ 0) (hCong 0)
  · exact corollary_1_dischargeBidBound_eq_sup_riskAwareLmp (thm1_kktStationary thm1Quantile) 0
      hEta {1} (Finset.singleton_nonempty 1)
      (fun τ hτ ↦ by rw [Finset.mem_singleton.mp hτ]; exact ⟨rfl, rfl⟩)
  · exact corollary_1_chargeBidBound_eq_inf_riskAwareLmp (thm1_kktStationary thm1Quantile) 0
      hEta {0} (Finset.singleton_nonempty 0)
      (fun τ hτ ↦ by rw [Finset.mem_singleton.mp hτ]; exact ⟨rfl, rfl⟩)

end Papers.arxiv_2502_18598

end
