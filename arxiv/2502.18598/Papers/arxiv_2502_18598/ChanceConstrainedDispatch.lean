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

public import PaperLib.Probability.Concentration.SymmetricUnimodal
public import PaperLib.Probability.Distributions.Benford.DensityFourier
public import PaperLib.Probability.Distributions.Versatile
public import Papers.arxiv_2502_18598.DispatchModels
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Probability.Density

/-!
# Chance-Constrained Economic Dispatch, Deterministic Reformulation, and KKT / LMP Relations

This module formalizes Section III-C, Section III-D (including Remark 2 and Table 1), and the
Appendix A Karush–Kuhn–Tucker (KKT) and risk-aware Locational Marginal Price (LMP) relations of
Ning Qi and Bolun Xu, *Locational Energy Storage Bid Bounds for Facilitating Social Welfare
Convergence* (`arXiv:2502.18598v3`):

1. **Chance-Constrained Multi-Period Economic Dispatch (`IsCEDFeasible`, `CEDDuals`,
   `riskAwareLmp`)**: multi-period dispatch (CED, eqs. (4a)–(4k)) replacing
   deterministic power balance, transmission line limits, and spinning reserve adequacy with
   $1 - \epsilon$ chance constraints (eqs. (4b), (4c), (4e)),
   together with the fourteen dual multiplier families, dual nonnegativity
   (`CEDDuals.IsDualNonneg`), and risk-aware LMP
   $\widehat{\mathrm{LMP}}_{n,t} = \hat{\lambda}_t - \sum_l \pi_{l-n}
   (\hat{\overline{\omega}}_{l,t} - \hat{\underline{\omega}}_{l,t})$.
2. **Deterministic Reformulation, Soundness, and Quantile Monotonicity
   (`IsCEDReformulatedFeasible`, `IsCEDReformulatedFeasible.isCEDFeasible`,
   `IsCEDReformulatedFeasible.mono_quantile`)**: tractable deterministic reformulation
   (eqs. (5a)–(5c)) parameterized by nodal netload means $\mu_{n,t}$, standard
   deviations $\sigma_{n,t}$, and normalized inverse CDF $F^{-1}(1 - \epsilon)$, together with
   measure-theoretic soundness proofs (both joint two-sided and separate one-sided line-flow
   chance constraints) and feasibility preservation across dominating quantile approximations.
3. **Uncertainty Models and Table 1 Quantile Hierarchy (`gaussianUpperQuantile` and
   `ProbabilityTheory.*QuantileBound`)**: Remark 2 and Table 1 covering
   the standard normal quantile $\Phi^{-1}(1 - \epsilon)$, the Cantelli / Chebyshev /
   Vysochanskij–Petunin / Gauss distribution-free and shape-constrained quantile bounds (NA, S, U,
   SU) from `PaperLib.Probability.Concentration.SymmetricUnimodal`, and the three-parameter
   Versatile distribution quantile from `PaperLib.Probability.Distributions.Versatile`, with
   exact piecewise evaluations, domination ordering, and antitonicity in $\epsilon$ for all six
   models and measure-theoretic $(1 - \epsilon)$ probability coverage theorems for Gaussian,
   Versatile, NA, S, and SU.
4. **Appendix A KKT Stationarity and Cleared-Unit Opportunity-Cost Bounds (`IsKKTStationary`)**:
   stationarity equations (KKT, eqs. (9a)–(9d)), linear relations expressing
   $\hat{\theta}_{s,t}$ in terms of $\widehat{\mathrm{LMP}}_{m,t}$ (eqs. (11a)–(11b)), and
   cleared-unit charge/discharge opportunity-cost inequalities and exact
   minimum/maximum boundary identities (eqs. (12a)–(12b)).
5. **Non-degenerate intended-domain witness (`exists_nondegenerate_ced_witness`)**: concrete
   2-node, 1-line, 2-generator, 1-storage, 2-period witness driven by a continuous symmetric
   unimodal uniform law on $[-\sqrt{3}, \sqrt{3}]$, jointly inhabiting
   `IsCEDReformulatedFeasible`, `IsCEDFeasible`, `CEDDuals.IsDualNonneg`, `IsKKTStationary`,
   and the cleared-unit KKT relations (11a)–(12b).

## Main declarations

- `IsChancePowerBalancedAt`, `IsChanceLineFlowFeasibleAt`, `IsOneSidedChanceLineFlowFeasibleAt`,
  `IsChanceReserveAdequateAt`, `IsCEDFeasible`.
- `CEDDuals`, `CEDDuals.toOEDDuals`, `CEDDuals.IsDualNonneg`, `riskAwareLmp`, `lmp_toOEDDuals`,
  `riskAwareLmp_eq_lam_of_uncongested`.
- `IsCEDReformulatedFeasible`, `IsCEDReformulatedFeasible.isCEDFeasible`,
  `IsCEDReformulatedFeasible.isOneSidedChanceLineFlowFeasible`,
  `IsCEDReformulatedFeasible.mono_quantile`.
- `gaussianUpperQuantile`, `antitoneOn_gaussianUpperQuantile`,
  `measureReal_le_gaussianUpperQuantile`, `measureReal_le_versatileQuantile`,
  `measureReal_le_cantelliQuantileBound`, `symmetricChebyshevQuantileBound_of_le_half`,
  `symmetricChebyshevQuantileBound_of_half_lt`, `unimodalQuantileBound_of_le_sixth`,
  `unimodalQuantileBound_of_sixth_lt`, `symmetricUnimodalQuantileBound_of_le_sixth`,
  `symmetricUnimodalQuantileBound_of_sixth_lt_of_le_half`,
  `symmetricUnimodalQuantileBound_of_half_lt`.
- `nextTheta`, `IsKKTStationary`, `IsKKTStationary.theta_eq_charge`,
  `IsKKTStationary.theta_eq_discharge`, `IsKKTStationary.charge_theta_ge`,
  `IsKKTStationary.charge_theta_le_of_unbinding_upper`, `IsKKTStationary.inf'_theta_charge_eq`,
  `IsKKTStationary.discharge_theta_le`, `IsKKTStationary.sup'_theta_discharge_eq`.
- `exists_nondegenerate_ced_witness`.

## Source correspondence

- `CCOP.tex` (`arXiv:2502.18598v3`, Section III-C):
  CED eqs. `(4a)`–`(4k)`, CED dual variables, risk-aware LMP.
- `CCOP.tex` (`arXiv:2502.18598v3`, Section III-D):
  eqs. `(5a)`–`(5c)`, Remark 2, Table 1.
- `CCOP.tex` (`arXiv:2502.18598v3`, Appendix A):
  eqs. (9a)–(9d), eqs. (11a)–(11b), eqs. (12a)–(12b).
-/

public section

namespace Papers.arxiv_2502_18598

open MeasureTheory Set

/-! ### Section III-C: Chance-Constrained Multi-Period Economic Dispatch -/

/-- System-wide chance-constrained power balance (eq. (4b)) at confidence level
$1 - \epsilon$ in period `t`. -/
def IsChancePowerBalancedAt {Ω G S N : Type*} [MeasurableSpace Ω] [Fintype G] [Fintype S]
    [Fintype N] {H : ℕ} (P : Measure Ω) (d : Ω → N → Fin H → ℝ) (ε : ℝ)
    (g : G → Fin H → ℝ) (p b : S → Fin H → ℝ) (t : Fin H) : Prop :=
  1 - ε ≤ P.real {ω | ∑ n : N, d ω n t ≤ (∑ i : G, g i t) + ∑ s : S, (p s t - b s t)}

/-- Equivalence characterizing `IsChancePowerBalancedAt`. -/
@[simp, grind =]
theorem isChancePowerBalancedAt_iff {Ω G S N : Type*} [MeasurableSpace Ω] [Fintype G]
    [Fintype S] [Fintype N] {H : ℕ} (P : Measure Ω) (d : Ω → N → Fin H → ℝ) (ε : ℝ)
    (g : G → Fin H → ℝ) (p b : S → Fin H → ℝ) (t : Fin H) :
    IsChancePowerBalancedAt P d ε g p b t ↔
      1 - ε ≤ P.real {ω | ∑ n : N, d ω n t ≤ (∑ i : G, g i t) + ∑ s : S, (p s t - b s t)} :=
  Iff.rfl

/-- DC-OPF transmission line thermal chance constraint (eq. (4c)) on line `l`
in period `t` at confidence level $1 - \epsilon$. -/
def IsChanceLineFlowFeasibleAt {Ω G S N L : Type*} [MeasurableSpace Ω] [Fintype G] [Fintype S]
    [Fintype N] {H : ℕ} (P : Measure Ω) (net : PowerNetwork G S N L)
    (d : Ω → N → Fin H → ℝ) (ε : ℝ) (g : G → Fin H → ℝ) (p b : S → Fin H → ℝ)
    (l : L) (t : Fin H) : Prop :=
  1 - ε ≤ P.real {ω | |∑ n : N, net.ptdf l n * nodalInjection net (d ω) g p b n t| ≤ net.fMax l}

/-- Equivalence characterizing `IsChanceLineFlowFeasibleAt`. -/
@[simp, grind =]
theorem isChanceLineFlowFeasibleAt_iff {Ω G S N L : Type*} [MeasurableSpace Ω] [Fintype G]
    [Fintype S] [Fintype N] {H : ℕ} (P : Measure Ω) (net : PowerNetwork G S N L)
    (d : Ω → N → Fin H → ℝ) (ε : ℝ) (g : G → Fin H → ℝ) (p b : S → Fin H → ℝ)
    (l : L) (t : Fin H) :
    IsChanceLineFlowFeasibleAt P net d ε g p b l t ↔
      1 - ε ≤
        P.real {ω | |∑ n : N, net.ptdf l n * nodalInjection net (d ω) g p b n t| ≤ net.fMax l} :=
  by rfl

/-- Separate one-sided DC-OPF lower and upper transmission line thermal chance constraints at
confidence level $1 - \epsilon$ on line `l` in period `t`. -/
def IsOneSidedChanceLineFlowFeasibleAt {Ω G S N L : Type*} [MeasurableSpace Ω] [Fintype G]
    [Fintype S] [Fintype N] {H : ℕ} (P : Measure Ω) (net : PowerNetwork G S N L)
    (d : Ω → N → Fin H → ℝ) (ε : ℝ) (g : G → Fin H → ℝ) (p b : S → Fin H → ℝ)
    (l : L) (t : Fin H) : Prop :=
  1 - ε ≤ P.real {ω | -net.fMax l ≤ ∑ n : N, net.ptdf l n * nodalInjection net (d ω) g p b n t} ∧
    1 - ε ≤ P.real {ω | ∑ n : N, net.ptdf l n * nodalInjection net (d ω) g p b n t ≤ net.fMax l}

/-- Equivalence characterizing `IsOneSidedChanceLineFlowFeasibleAt`. -/
@[grind =]
theorem isOneSidedChanceLineFlowFeasibleAt_iff {Ω G S N L : Type*} [MeasurableSpace Ω]
    [Fintype G] [Fintype S] [Fintype N] {H : ℕ} (P : Measure Ω) (net : PowerNetwork G S N L)
    (d : Ω → N → Fin H → ℝ) (ε : ℝ) (g : G → Fin H → ℝ) (p b : S → Fin H → ℝ)
    (l : L) (t : Fin H) :
    IsOneSidedChanceLineFlowFeasibleAt P net d ε g p b l t ↔
      1 - ε ≤
          P.real {ω | -net.fMax l ≤ ∑ n : N, net.ptdf l n * nodalInjection net (d ω) g p b n t} ∧
        1 - ε ≤
          P.real {ω | ∑ n : N, net.ptdf l n * nodalInjection net (d ω) g p b n t ≤ net.fMax l} :=
  by rfl

/-- System spinning reserve chance constraint (eq. (4e)) in period `t` at confidence
level $1 - \epsilon$. -/
def IsChanceReserveAdequateAt {Ω G S N L : Type*} [MeasurableSpace Ω] [Fintype G] [Fintype N]
    {H : ℕ} (P : Measure Ω) (net : PowerNetwork G S N L) (d : Ω → N → Fin H → ℝ) (ε : ℝ)
    (r : G → Fin H → ℝ) (t : Fin H) : Prop :=
  1 - ε ≤ P.real {ω | net.reserveRatio * ∑ n : N, d ω n t ≤ ∑ i : G, r i t}

/-- Equivalence characterizing `IsChanceReserveAdequateAt`. -/
@[simp, grind =]
theorem isChanceReserveAdequateAt_iff {Ω G S N L : Type*} [MeasurableSpace Ω] [Fintype G]
    [Fintype N] {H : ℕ} (P : Measure Ω) (net : PowerNetwork G S N L)
    (d : Ω → N → Fin H → ℝ) (ε : ℝ) (r : G → Fin H → ℝ) (t : Fin H) :
    IsChanceReserveAdequateAt P net d ε r t ↔
      1 - ε ≤ P.real {ω | net.reserveRatio * ∑ n : N, d ω n t ≤ ∑ i : G, r i t} :=
  by rfl

/-- Full primal feasibility of an $H$-period schedule for the Chance-Constrained Multi-Period
Economic Dispatch problem (CED, eqs. (4b)–(4k); objective (4a) coincides with `oedObjective`). -/
structure IsCEDFeasible {Ω G S N L : Type*} [MeasurableSpace Ω] [Fintype G] [Fintype S]
    [Fintype N] [Fintype L] {H : ℕ} (P : Measure Ω)
    (net : PowerNetwork G S N L) (d : Ω → N → Fin H → ℝ) (ε : ℝ)
    (sched : OEDSchedule G S H) : Prop where
  /-- Chance-constrained power balance eq. (4b) holds in every period. -/
  powerBalance : ∀ t : Fin H, IsChancePowerBalancedAt P d ε sched.g sched.p sched.b t
  /-- Chance-constrained line thermal limits eq. (4c) hold on every line and period. -/
  lineFlow : ∀ (l : L) (t : Fin H),
    IsChanceLineFlowFeasibleAt P net d ε sched.g sched.p sched.b l t
  /-- Conventional generator capacity and reserve bounds eq. (4d) hold. -/
  genBounds : ∀ (i : G) (t : Fin H), IsGenWithinBoundsAt net sched.g sched.r i t
  /-- Chance-constrained spinning reserve adequacy eq. (4e) holds in every period. -/
  reserve : ∀ t : Fin H, IsChanceReserveAdequateAt P net d ε sched.r t
  /-- Conventional generator ramping limits eq. (4f) hold in every period. -/
  genRamp : ∀ (i : G) (t : Fin H), IsGenRampFeasibleAt net sched.g i t
  /-- Storage charge and discharge power limits eqs. (4g)–(4h) hold. -/
  storagePower : ∀ (s : S) (t : Fin H), IsStoragePowerFeasibleAt net sched.p sched.b s t
  /-- Storage charge/discharge complementarity eq. (4i) holds in every period. -/
  complementarity : ∀ (s : S) (t : Fin H), IsComplementaryAt sched.p sched.b s t
  /-- Storage state-of-charge bounds eq. (4j) hold in every period. -/
  socBounds : ∀ (s : S) (t : Fin H), IsSoCWithinBoundsAt net sched.e s t
  /-- Storage state-of-charge dynamics eq. (4k) hold in every period. -/
  socDynamics : ∀ (s : S) (t : Fin H), IsSoCBalancedAt net sched.p sched.b sched.e s t

/-- Full fourteen-family dual multipliers for multi-period dispatch (CED, eqs. (4b)–(4k),
Section III-C, and Appendix A KKT). -/
@[ext]
structure CEDDuals (G S N L : Type*) (H : ℕ) where
  /-- Dual variable $\hat{\lambda}_t$ of power balance eq. (4b). -/
  lam : Fin H → ℝ
  /-- Lower line-flow dual variable $\hat{\underline{\omega}}_{l,t}$ of eq. (4c). -/
  omegaUnder : L → Fin H → ℝ
  /-- Upper line-flow dual variable $\hat{\overline{\omega}}_{l,t}$ of eq. (4c). -/
  omegaOver : L → Fin H → ℝ
  /-- Lower generator output dual variable $\hat{\underline{\nu}}_{i,t}$ of eq. (4d). -/
  nuUnder : G → Fin H → ℝ
  /-- Upper generator headroom dual variable $\hat{\overline{\nu}}_{i,t}$ of
  eq. (4d). -/
  nuOver : G → Fin H → ℝ
  /-- Generator ramp-down dual variable $\hat{\underline{\kappa}}_{i,t}$ of eq. (4f). -/
  kappaUnder : G → Fin H → ℝ
  /-- Generator ramp-up dual variable $\hat{\overline{\kappa}}_{i,t}$ of eq. (4f). -/
  kappaOver : G → Fin H → ℝ
  /-- Storage charge lower-bound dual variable $\hat{\underline{\alpha}}_{s,t}$ of
  eq. (4g). -/
  alphaUnder : S → Fin H → ℝ
  /-- Storage charge upper-bound dual variable $\hat{\overline{\alpha}}_{s,t}$ of
  eq. (4g). -/
  alphaOver : S → Fin H → ℝ
  /-- Storage discharge lower-bound dual variable $\hat{\underline{\beta}}_{s,t}$ of
  eq. (4h). -/
  betaUnder : S → Fin H → ℝ
  /-- Storage discharge upper-bound dual variable $\hat{\overline{\beta}}_{s,t}$ of
  eq. (4h). -/
  betaOver : S → Fin H → ℝ
  /-- Storage SoC lower-bound dual variable $\hat{\underline{\iota}}_{s,t}$ of
  eq. (4j). -/
  iotaUnder : S → Fin H → ℝ
  /-- Storage SoC upper-bound dual variable $\hat{\overline{\iota}}_{s,t}$ of
  eq. (4j). -/
  iotaOver : S → Fin H → ℝ
  /-- Dual variable $\hat{\theta}_{s,t}$ of SoC dynamics eq. (4k) (opportunity value). -/
  theta : S → Fin H → ℝ

/-- Project full dispatch dual multipliers `CEDDuals` onto the core price and opportunity-value
duals `OEDDuals`. -/
def CEDDuals.toOEDDuals {G S N L : Type*} {H : ℕ}
    (duals : CEDDuals G S N L H) : OEDDuals S N L H where
  lam := duals.lam
  omegaUnder := duals.omegaUnder
  omegaOver := duals.omegaOver
  theta := duals.theta

/-- Unfolding identity for `CEDDuals.toOEDDuals`. -/
theorem CEDDuals.toOEDDuals_def {G S N L : Type*} {H : ℕ} (duals : CEDDuals G S N L H) :
    duals.toOEDDuals = ⟨duals.lam, duals.omegaUnder, duals.omegaOver, duals.theta⟩ :=
  by rfl

/-- Nonnegativity of all inequality-constraint dual multipliers in `CEDDuals` (Appendix A). -/
structure CEDDuals.IsDualNonneg {G S N L : Type*} {H : ℕ}
    (duals : CEDDuals G S N L H) : Prop where
  /-- Power balance multiplier $\hat{\lambda}_t \ge 0$. -/
  lam_nonneg : ∀ t : Fin H, 0 ≤ duals.lam t
  /-- Lower line-flow multiplier $\hat{\underline{\omega}}_{l,t} \ge 0$. -/
  omegaUnder_nonneg : ∀ (l : L) (t : Fin H), 0 ≤ duals.omegaUnder l t
  /-- Upper line-flow multiplier $\hat{\overline{\omega}}_{l,t} \ge 0$. -/
  omegaOver_nonneg : ∀ (l : L) (t : Fin H), 0 ≤ duals.omegaOver l t
  /-- Lower generator bound multiplier $\hat{\underline{\nu}}_{i,t} \ge 0$. -/
  nuUnder_nonneg : ∀ (i : G) (t : Fin H), 0 ≤ duals.nuUnder i t
  /-- Upper generator bound multiplier $\hat{\overline{\nu}}_{i,t} \ge 0$. -/
  nuOver_nonneg : ∀ (i : G) (t : Fin H), 0 ≤ duals.nuOver i t
  /-- Ramp-down multiplier $\hat{\underline{\kappa}}_{i,t} \ge 0$. -/
  kappaUnder_nonneg : ∀ (i : G) (t : Fin H), 0 ≤ duals.kappaUnder i t
  /-- Ramp-up multiplier $\hat{\overline{\kappa}}_{i,t} \ge 0$. -/
  kappaOver_nonneg : ∀ (i : G) (t : Fin H), 0 ≤ duals.kappaOver i t
  /-- Charge lower-bound multiplier $\hat{\underline{\alpha}}_{s,t} \ge 0$. -/
  alphaUnder_nonneg : ∀ (s : S) (t : Fin H), 0 ≤ duals.alphaUnder s t
  /-- Charge upper-bound multiplier $\hat{\overline{\alpha}}_{s,t} \ge 0$. -/
  alphaOver_nonneg : ∀ (s : S) (t : Fin H), 0 ≤ duals.alphaOver s t
  /-- Discharge lower-bound multiplier $\hat{\underline{\beta}}_{s,t} \ge 0$. -/
  betaUnder_nonneg : ∀ (s : S) (t : Fin H), 0 ≤ duals.betaUnder s t
  /-- Discharge upper-bound multiplier $\hat{\overline{\beta}}_{s,t} \ge 0$. -/
  betaOver_nonneg : ∀ (s : S) (t : Fin H), 0 ≤ duals.betaOver s t
  /-- SoC lower-bound multiplier $\hat{\underline{\iota}}_{s,t} \ge 0$. -/
  iotaUnder_nonneg : ∀ (s : S) (t : Fin H), 0 ≤ duals.iotaUnder s t
  /-- SoC upper-bound multiplier $\hat{\overline{\iota}}_{s,t} \ge 0$. -/
  iotaOver_nonneg : ∀ (s : S) (t : Fin H), 0 ≤ duals.iotaOver s t

/-- Risk-aware Locational Marginal Price
$\widehat{\mathrm{LMP}}_{n,t} = \hat{\lambda}_t - \sum_{l \in \mathcal{L}} \pi_{l-n}
(\hat{\overline{\omega}}_{l,t} - \hat{\underline{\omega}}_{l,t})$ at bus `n` in period `t`
(Section III-C). -/
def riskAwareLmp {G S N L : Type*} [Fintype L] {H : ℕ}
    (net : PowerNetwork G S N L) (duals : CEDDuals G S N L H) (n : N) (t : Fin H) : ℝ :=
  duals.lam t - ∑ l : L, net.ptdf l n * (duals.omegaOver l t - duals.omegaUnder l t)

/-- Function-level unfolding of `riskAwareLmp`. -/
theorem riskAwareLmp_def {G S N L : Type*} [Fintype L] {H : ℕ}
    (net : PowerNetwork G S N L) (duals : CEDDuals G S N L H) :
    riskAwareLmp net duals = fun n t ↦
      duals.lam t - ∑ l : L, net.ptdf l n * (duals.omegaOver l t - duals.omegaUnder l t) :=
  by rfl

/-- Pointwise evaluation of `riskAwareLmp`. -/
@[simp, grind =]
theorem riskAwareLmp_apply {G S N L : Type*} [Fintype L] {H : ℕ}
    (net : PowerNetwork G S N L) (duals : CEDDuals G S N L H) (n : N) (t : Fin H) :
    riskAwareLmp net duals n t =
      duals.lam t - ∑ l : L, net.ptdf l n * (duals.omegaOver l t - duals.omegaUnder l t) :=
  by rfl

/-- Power-balance multiplier component of `CEDDuals.toOEDDuals`. -/
@[simp]
theorem CEDDuals.toOEDDuals_lam {G S N L : Type*} {H : ℕ} (duals : CEDDuals G S N L H) :
    duals.toOEDDuals.lam = duals.lam := by rfl

/-- Lower line-flow multiplier component of `CEDDuals.toOEDDuals`. -/
@[simp]
theorem CEDDuals.toOEDDuals_omegaUnder {G S N L : Type*} {H : ℕ} (duals : CEDDuals G S N L H) :
    duals.toOEDDuals.omegaUnder = duals.omegaUnder := by rfl

/-- Upper line-flow multiplier component of `CEDDuals.toOEDDuals`. -/
@[simp]
theorem CEDDuals.toOEDDuals_omegaOver {G S N L : Type*} {H : ℕ} (duals : CEDDuals G S N L H) :
    duals.toOEDDuals.omegaOver = duals.omegaOver := by rfl

/-- Opportunity-value multiplier component of `CEDDuals.toOEDDuals`. -/
@[simp]
theorem CEDDuals.toOEDDuals_theta {G S N L : Type*} {H : ℕ} (duals : CEDDuals G S N L H) :
    duals.toOEDDuals.theta = duals.theta := by rfl

/-- Compatibility between `lmp` on `CEDDuals.toOEDDuals` and `riskAwareLmp`. -/
theorem lmp_toOEDDuals {G S N L : Type*} [Fintype L] {H : ℕ}
    (net : PowerNetwork G S N L) (duals : CEDDuals G S N L H) (n : N) (t : Fin H) :
    lmp net duals.toOEDDuals n t = riskAwareLmp net duals n t := by
  rw [lmp_apply, riskAwareLmp_apply, duals.toOEDDuals_lam]
  have hDiff : ∀ l : L, net.ptdf l n * (duals.toOEDDuals.omegaOver l t -
      duals.toOEDDuals.omegaUnder l t) =
      net.ptdf l n * (duals.omegaOver l t - duals.omegaUnder l t) := fun _ ↦ rfl
  simp_rw [hDiff]

/-- When line congestion duals vanish on every line in period `t`, the risk-aware LMP at every
bus equals the system energy price $\hat{\lambda}_t$. -/
theorem riskAwareLmp_eq_lam_of_uncongested {G S N L : Type*} [Fintype L] {H : ℕ}
    (net : PowerNetwork G S N L) (duals : CEDDuals G S N L H) (n : N) (t : Fin H)
    (hCong : ∀ l : L, duals.omegaOver l t = duals.omegaUnder l t) :
    riskAwareLmp net duals n t = duals.lam t := by
  rw [riskAwareLmp_apply]
  have hZero : ∑ l : L, net.ptdf l n * (duals.omegaOver l t - duals.omegaUnder l t) = 0 :=
    Finset.sum_eq_zero fun l _ ↦ by simp [hCong l]
  linarith

/-! ### Section III-D: Deterministic Reformulation and Probabilistic Soundness -/

/-- Deterministic reformulation of the Chance-Constrained Multi-Period Economic Dispatch problem
(eqs. (5a)–(5c)) using nodal netload means $\mu_{n,t}$, standard deviations
$\sigma_{n,t}$, risk tolerance $\epsilon$, and normalized inverse CDF `invCdf`. -/
structure IsCEDReformulatedFeasible {G S N L : Type*} [Fintype G] [Fintype S] [Fintype N]
    [Fintype L] {H : ℕ} (net : PowerNetwork G S N L)
    (μ σ : N → Fin H → ℝ) (invCdf : ℝ → ℝ) (ε : ℝ) (sched : OEDSchedule G S H) : Prop where
  /-- Reformulated system power balance (eq. (5a)). -/
  powerBalance : ∀ t : Fin H,
    ∑ n : N, (μ n t + invCdf (1 - ε) * σ n t) ≤
      (∑ i : G, sched.g i t) + ∑ s : S, (sched.p s t - sched.b s t)
  /-- Reformulated two-sided transmission line thermal limits (eq. (5b)). -/
  lineFlow : ∀ (l : L) (t : Fin H),
    -net.fMax l ≤
      ∑ n : N, net.ptdf l n *
        (nodalInjection net μ sched.g sched.p sched.b n t - invCdf (1 - ε) * σ n t) ∧
    ∑ n : N, net.ptdf l n *
      (nodalInjection net μ sched.g sched.p sched.b n t + invCdf (1 - ε) * σ n t) ≤
        net.fMax l
  /-- Conventional generator capacity and reserve headroom bounds eq. (4d). -/
  genBounds : ∀ (i : G) (t : Fin H), IsGenWithinBoundsAt net sched.g sched.r i t
  /-- Reformulated system spinning reserve adequacy (eq. (5c)). -/
  reserve : ∀ t : Fin H,
    net.reserveRatio * ∑ n : N, (μ n t + invCdf (1 - ε) * σ n t) ≤ ∑ i : G, sched.r i t
  /-- Conventional generator ramping limits eq. (4f) hold in every period. -/
  genRamp : ∀ (i : G) (t : Fin H), IsGenRampFeasibleAt net sched.g i t
  /-- Storage charge and discharge power limits eqs. (4g)–(4h) hold. -/
  storagePower : ∀ (s : S) (t : Fin H), IsStoragePowerFeasibleAt net sched.p sched.b s t
  /-- Storage charge/discharge complementarity eq. (4i) holds in every period. -/
  complementarity : ∀ (s : S) (t : Fin H), IsComplementaryAt sched.p sched.b s t
  /-- Storage state-of-charge bounds eq. (4j) hold in every period. -/
  socBounds : ∀ (s : S) (t : Fin H), IsSoCWithinBoundsAt net sched.e s t
  /-- Storage state-of-charge dynamics eq. (4k) hold in every period. -/
  socDynamics : ∀ (s : S) (t : Fin H), IsSoCBalancedAt net sched.p sched.b sched.e s t

/-- **Quantile monotonicity of the deterministic reformulation (eqs. (5a)–(5c))**:
any schedule feasible under a conservative normalized quantile `invCdf₂ (1 - ε)` (such as
Cantelli's distribution-free NA bound) remains feasible under any tighter normalized quantile
`invCdf₁ (1 - ε) ≤ invCdf₂ (1 - ε)` (such as the symmetric, unimodal, or symmetric-unimodal
Table 1 bounds) whenever $\sigma_{n,t} \ge 0$, $\rho \ge 0$, and PTDF-weighted uncertainty is
nonnegative. -/
theorem IsCEDReformulatedFeasible.mono_quantile {G S N L : Type*} [Fintype G] [Fintype S]
    [Fintype N] [Fintype L] {H : ℕ} {net : PowerNetwork G S N L}
    {μ σ : N → Fin H → ℝ} {invCdf₁ invCdf₂ : ℝ → ℝ} {ε : ℝ} {sched : OEDSchedule G S H}
    (hRef : IsCEDReformulatedFeasible net μ σ invCdf₂ ε sched)
    (hq : invCdf₁ (1 - ε) ≤ invCdf₂ (1 - ε))
    (hσ : ∀ (n : N) (t : Fin H), 0 ≤ σ n t)
    (hρ : 0 ≤ net.reserveRatio)
    (hPtdfSigma : ∀ (l : L) (t : Fin H), 0 ≤ ∑ n : N, net.ptdf l n * σ n t) :
    IsCEDReformulatedFeasible net μ σ invCdf₁ ε sched where
  powerBalance t := by
    refine (Finset.sum_le_sum fun n _ ↦ ?_).trans (hRef.powerBalance t)
    have hMul := mul_le_mul_of_nonneg_right hq (hσ n t)
    linarith
  lineFlow l t := by
    obtain ⟨hLow, hHigh⟩ := hRef.lineFlow l t
    have hFactor : ∀ q : ℝ,
        (∑ n : N, net.ptdf l n * (q * σ n t)) = q * ∑ n : N, net.ptdf l n * σ n t := fun q ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      hFactor] at hLow hHigh ⊢
    have hProd := mul_le_mul_of_nonneg_right hq (hPtdfSigma l t)
    exact ⟨by linarith, by linarith⟩
  genBounds := hRef.genBounds
  reserve t := by
    have hSum : ∑ n : N, (μ n t + invCdf₁ (1 - ε) * σ n t) ≤
        ∑ n : N, (μ n t + invCdf₂ (1 - ε) * σ n t) :=
      Finset.sum_le_sum fun n _ ↦ by
        have hMul := mul_le_mul_of_nonneg_right hq (hσ n t); linarith
    exact (mul_le_mul_of_nonneg_left hSum hρ).trans (hRef.reserve t)
  genRamp := hRef.genRamp
  storagePower := hRef.storagePower
  complementarity := hRef.complementarity
  socBounds := hRef.socBounds
  socDynamics := hRef.socDynamics

private lemma ptdf_nodalInjection_decomp {G S N L : Type*} [Fintype G] [Fintype S] [Fintype N]
    {H : ℕ} (net : PowerNetwork G S N L) (μ σ : N → Fin H → ℝ) (z : ℝ)
    (g : G → Fin H → ℝ) (p b : S → Fin H → ℝ) (l : L) (t : Fin H) :
    (∑ n : N, net.ptdf l n * nodalInjection net (fun n' t' ↦ μ n' t' + σ n' t' * z) g p b n t) =
      (∑ n : N, net.ptdf l n * nodalInjection net μ g p b n t) -
        (∑ n : N, net.ptdf l n * σ n t) * z := by
  have hTerm : ∀ n : N,
      net.ptdf l n * nodalInjection net (fun n' t' ↦ μ n' t' + σ n' t' * z) g p b n t =
      net.ptdf l n * nodalInjection net μ g p b n t -
        (net.ptdf l n * σ n t) * z := fun n ↦ by
    simp only [nodalInjection_apply]; ring
  simp only [hTerm, Finset.sum_sub_distrib, ← Finset.sum_mul]

/-- **One-sided line-flow soundness of the deterministic reformulation (eq. (5b))**:
under standardized netload perturbations $d_{n,t}(\omega) = \mu_{n,t} + \sigma_{n,t} Z_t(\omega)$
with nonnegative PTDF-weighted uncertainty and one-sided upper- and lower-tail quantile coverage
$\mathbb{P}(Z_t \le F^{-1}(1 - \epsilon)) \ge 1 - \epsilon$ and
$\mathbb{P}(-F^{-1}(1 - \epsilon) \le Z_t) \ge 1 - \epsilon$, eq. (5b) implies separate lower and
upper line-flow chance constraints at confidence level $1 - \epsilon$. -/
theorem IsCEDReformulatedFeasible.isOneSidedChanceLineFlowFeasible {Ω G S N L : Type*}
    [MeasurableSpace Ω] [Fintype G] [Fintype S] [Fintype N] [Fintype L] {H : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {net : PowerNetwork G S N L} {d : Ω → N → Fin H → ℝ} {ε : ℝ}
    {μ σ : N → Fin H → ℝ} {invCdf : ℝ → ℝ} {sched : OEDSchedule G S H}
    (hRef : IsCEDReformulatedFeasible net μ σ invCdf ε sched)
    (Z : Fin H → Ω → ℝ)
    (hd : ∀ (ω : Ω) (n : N) (t : Fin H), d ω n t = μ n t + σ n t * Z t ω)
    (hPtdfSigma : ∀ (l : L) (t : Fin H), 0 ≤ ∑ n : N, net.ptdf l n * σ n t)
    (hUpper : ∀ t : Fin H, 1 - ε ≤ P.real {ω | Z t ω ≤ invCdf (1 - ε)})
    (hLower : ∀ t : Fin H, 1 - ε ≤ P.real {ω | -invCdf (1 - ε) ≤ Z t ω})
    (l : L) (t : Fin H) :
    IsOneSidedChanceLineFlowFeasibleAt P net d ε sched.g sched.p sched.b l t := by
  obtain ⟨hLow, hHigh⟩ := hRef.lineFlow l t
  have hFactor :
      (∑ n : N, net.ptdf l n * (invCdf (1 - ε) * σ n t)) =
      invCdf (1 - ε) * ∑ n : N, net.ptdf l n * σ n t := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    hFactor] at hLow hHigh
  rw [isOneSidedChanceLineFlowFeasibleAt_iff]
  refine ⟨(hUpper t).trans (measureReal_mono (fun ω hZ ↦ ?_) (measure_ne_top P _)),
    (hLower t).trans (measureReal_mono (fun ω hZ ↦ ?_) (measure_ne_top P _))⟩
  · dsimp only [mem_ofPred_eq] at hZ ⊢
    have hdω : d ω = fun n' t' ↦ μ n' t' + σ n' t' * Z t' ω := by ext n' t'; exact hd ω n' t'
    have hEq :
        (∑ n : N, net.ptdf l n * nodalInjection net (d ω) sched.g sched.p sched.b n t) =
        ∑ n : N, net.ptdf l n *
          nodalInjection net (fun n' t' ↦ μ n' t' + σ n' t' * Z t ω) sched.g sched.p sched.b n t :=
      Finset.sum_congr rfl fun n _ ↦ by simp [nodalInjection_apply, hdω]
    rw [hEq, ptdf_nodalInjection_decomp]
    have hProd := mul_le_mul_of_nonneg_left hZ (hPtdfSigma l t)
    nlinarith
  · dsimp only [mem_ofPred_eq] at hZ ⊢
    have hdω : d ω = fun n' t' ↦ μ n' t' + σ n' t' * Z t' ω := by ext n' t'; exact hd ω n' t'
    have hEq :
        (∑ n : N, net.ptdf l n * nodalInjection net (d ω) sched.g sched.p sched.b n t) =
        ∑ n : N, net.ptdf l n *
          nodalInjection net (fun n' t' ↦ μ n' t' + σ n' t' * Z t ω) sched.g sched.p sched.b n t :=
      Finset.sum_congr rfl fun n _ ↦ by simp [nodalInjection_apply, hdω]
    rw [hEq, ptdf_nodalInjection_decomp]
    have hProd := mul_le_mul_of_nonneg_left hZ (hPtdfSigma l t)
    nlinarith

/-- **Soundness of the deterministic reformulation (eqs. (5a)–(5c))**: if random
nodal netload decomposes as $d_{n,t}(\omega) = \mu_{n,t} + \sigma_{n,t} Z_t(\omega)$ with
$\sigma_{n,t} \ge 0$, $\rho \ge 0$, and nonnegative PTDF-weighted uncertainty
$\sum_n \pi_{l-n}\sigma_{n,t} \ge 0$, and $Z_t$ satisfies one-sided and two-sided $1 - \epsilon$
quantile coverage at $F^{-1}(1 - \epsilon)$, then `IsCEDReformulatedFeasible` implies
`IsCEDFeasible`. -/
theorem IsCEDReformulatedFeasible.isCEDFeasible {Ω G S N L : Type*} [MeasurableSpace Ω]
    [Fintype G] [Fintype S] [Fintype N] [Fintype L] {H : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {net : PowerNetwork G S N L} {d : Ω → N → Fin H → ℝ} {ε : ℝ}
    {μ σ : N → Fin H → ℝ} {invCdf : ℝ → ℝ} {sched : OEDSchedule G S H}
    (hRef : IsCEDReformulatedFeasible net μ σ invCdf ε sched)
    (Z : Fin H → Ω → ℝ)
    (hd : ∀ (ω : Ω) (n : N) (t : Fin H), d ω n t = μ n t + σ n t * Z t ω)
    (hσ : ∀ (n : N) (t : Fin H), 0 ≤ σ n t)
    (hρ : 0 ≤ net.reserveRatio)
    (hPtdfSigma : ∀ (l : L) (t : Fin H), 0 ≤ ∑ n : N, net.ptdf l n * σ n t)
    (hOneSided : ∀ t : Fin H, 1 - ε ≤ P.real {ω | Z t ω ≤ invCdf (1 - ε)})
    (hTwoSided : ∀ t : Fin H, 1 - ε ≤ P.real {ω | |Z t ω| ≤ invCdf (1 - ε)}) :
    IsCEDFeasible P net d ε sched where
  powerBalance t := by
    rw [isChancePowerBalancedAt_iff]
    refine (hOneSided t).trans (measureReal_mono (fun ω hZ ↦ ?_) (measure_ne_top P _))
    dsimp only [mem_ofPred_eq] at hZ ⊢
    have hSum : ∑ n : N, d ω n t ≤ ∑ n : N, (μ n t + invCdf (1 - ε) * σ n t) :=
      Finset.sum_le_sum fun n _ ↦ by
        rw [hd]; have := mul_le_mul_of_nonneg_left hZ (hσ n t); linarith
    exact hSum.trans (hRef.powerBalance t)
  lineFlow l t := by
    rw [isChanceLineFlowFeasibleAt_iff]
    refine (hTwoSided t).trans (measureReal_mono (fun ω hZ ↦ ?_) (measure_ne_top P _))
    dsimp only [mem_ofPred_eq] at hZ ⊢
    rw [abs_le] at hZ ⊢
    obtain ⟨hLow, hHigh⟩ := hRef.lineFlow l t
    have hEq :
        (∑ n : N, net.ptdf l n * nodalInjection net (d ω) sched.g sched.p sched.b n t) =
        ∑ n : N, net.ptdf l n *
          nodalInjection net (fun n' t' ↦ μ n' t' + σ n' t' * Z t ω) sched.g sched.p sched.b n t :=
      Finset.sum_congr rfl fun n _ ↦ by simp [nodalInjection_apply, hd ω]
    have hFactor :
        (∑ n : N, net.ptdf l n * (invCdf (1 - ε) * σ n t)) =
        invCdf (1 - ε) * ∑ n : N, net.ptdf l n * σ n t := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      hFactor] at hLow hHigh
    have hProdLow := mul_le_mul_of_nonneg_left hZ.1 (hPtdfSigma l t)
    have hProdHigh := mul_le_mul_of_nonneg_left hZ.2 (hPtdfSigma l t)
    rw [hEq, ptdf_nodalInjection_decomp]
    exact ⟨by nlinarith, by nlinarith⟩
  genBounds := hRef.genBounds
  reserve t := by
    rw [isChanceReserveAdequateAt_iff]
    refine (hOneSided t).trans (measureReal_mono (fun ω hZ ↦ ?_) (measure_ne_top P _))
    dsimp only [mem_ofPred_eq] at hZ ⊢
    have hSum : ∑ n : N, d ω n t ≤ ∑ n : N, (μ n t + invCdf (1 - ε) * σ n t) :=
      Finset.sum_le_sum fun n _ ↦ by
        rw [hd]; have := mul_le_mul_of_nonneg_left hZ (hσ n t); linarith
    exact (mul_le_mul_of_nonneg_left hSum hρ).trans (hRef.reserve t)
  genRamp := hRef.genRamp
  storagePower := hRef.storagePower
  complementarity := hRef.complementarity
  socBounds := hRef.socBounds
  socDynamics := hRef.socDynamics

/-! ### Section III-D (Remark 2 & Table 1): Canonical Uncertainty Quantiles and Coverage -/

/-- Standard normal upper-tail quantile $\Phi^{-1}(1 - \epsilon)$ for Remark 2 (case 1), defined on
`TauCeti`'s canonical `ProbabilityTheory.gaussianReal 0 1` CDF and generalized inverse. -/
noncomputable def gaussianUpperQuantile (ε : ℝ) : ℝ :=
  ProbabilityTheory.genInvCdf
    (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)) (1 - ε)

/-- Function-level unfolding of `gaussianUpperQuantile`. -/
theorem gaussianUpperQuantile_def :
    gaussianUpperQuantile = fun ε ↦
      ProbabilityTheory.genInvCdf
        (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)) (1 - ε) :=
  (rfl)

/-- Pointwise evaluation of `gaussianUpperQuantile`. -/
@[simp, grind =]
theorem gaussianUpperQuantile_apply (ε : ℝ) :
    gaussianUpperQuantile ε =
      ProbabilityTheory.genInvCdf
        (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)) (1 - ε) :=
  (rfl)

/-- Antitonicity of the standard normal upper-tail quantile
$\epsilon \mapsto \Phi^{-1}(1 - \epsilon)$ on $(0, 1)$. -/
theorem antitoneOn_gaussianUpperQuantile :
    AntitoneOn gaussianUpperQuantile (Ioo 0 1) := by
  intro ε₁ hε₁ ε₂ hε₂ hle
  simp only [gaussianUpperQuantile_apply]
  exact (ProbabilityTheory.isCdf_cdf (ProbabilityTheory.gaussianReal 0 1)).genInvCdf_mono
    (sub_pos.mpr hε₂.2) (sub_le_sub_left hle 1) (sub_lt_self 1 hε₁.1)

/-- Standard normal one-sided quantile coverage (Remark 2, case 1): for a standard normal random
variable $Z$ and $\epsilon > 0$, $\mathbb{P}(Z \le \Phi^{-1}(1 - \epsilon)) \ge 1 - \epsilon$. -/
theorem measureReal_le_gaussianUpperQuantile {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ}
    (hZ : ProbabilityTheory.HasLaw Z (ProbabilityTheory.gaussianReal 0 1) P)
    {ε : ℝ} (hε0 : 0 < ε) :
    1 - ε ≤ P.real {ω | Z ω ≤ gaussianUpperQuantile ε} := by
  set q := gaussianUpperQuantile ε
  have hq : 1 - ε ≤ ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) q :=
    (ProbabilityTheory.isCdf_cdf (ProbabilityTheory.gaussianReal 0 1)).le_apply_genInvCdf
      (sub_lt_self 1 hε0)
  rw [TauCeti.Probability.measureReal_le_of_hasLaw_gaussianReal 0 one_ne_zero hZ q,
    ← TauCeti.Probability.cdf_gaussianReal_eq 0 one_ne_zero q]
  exact hq

/-- Three-parameter Versatile quantile coverage (Remark 2, case 3): if $Z$ has cumulative
distribution function `ProbabilityTheory.versatileCdf a b c` with $a > 0, b > 0$, then for
$\epsilon \in (0, 1)$, $\mathbb{P}(Z \le F^{-1}_{a,b,c}(1 - \epsilon)) = 1 - \epsilon$. -/
theorem measureReal_le_versatileQuantile {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → ℝ} {a b c ε : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hCdf : ∀ x : ℝ, P.real {ω | Z ω ≤ x} = ProbabilityTheory.versatileCdf a b c x)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    P.real {ω | Z ω ≤ ProbabilityTheory.versatileQuantile a b c (1 - ε)} = 1 - ε := by
  rw [hCdf, ProbabilityTheory.versatileCdf_versatileQuantile ha hb
    (sub_pos.mpr hε1) (sub_lt_self 1 hε0)]

/-- Distribution-free Cantelli (Table 1, NA) one-sided coverage: for any standardized $L^2$
random variable $Z$ with $\mathbb{E}[Z] = 0$ and $\mathrm{Var}(Z) = 1$, and $\epsilon \in (0, 1]$,
$\mathbb{P}(Z \le \sqrt{(1 - \epsilon)/\epsilon}) \ge 1 - \epsilon$. -/
theorem measureReal_le_cantelliQuantileBound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZ : MemLp Z 2 P) (hMean : ∫ ω, Z ω ∂P = 0) (hVar : ProbabilityTheory.variance Z P = 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    1 - ε ≤ P.real {ω | Z ω ≤ ProbabilityTheory.cantelliQuantileBound ε} := by
  have h := ProbabilityTheory.measureReal_le_integral_add_sqrt_variance_mul_cantelliQuantileBound
    hZ hε0 hε1
  simpa [hMean, hVar] using h

/-- Table 1 formula for the Symmetric (S) bound when $\epsilon \le 1/2$: $\sqrt{1/(2\epsilon)}$. -/
theorem symmetricChebyshevQuantileBound_of_le_half {ε : ℝ} (hε : ε ≤ 1 / 2) :
    ProbabilityTheory.symmetricChebyshevQuantileBound ε = Real.sqrt (1 / (2 * ε)) := by
  rw [ProbabilityTheory.symmetricChebyshevQuantileBound_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hε h

/-- Table 1 formula for the Symmetric (S) bound when $1/2 < \epsilon$: $0$. -/
theorem symmetricChebyshevQuantileBound_of_half_lt {ε : ℝ} (hε : 1 / 2 < ε) :
    ProbabilityTheory.symmetricChebyshevQuantileBound ε = 0 := by
  rw [ProbabilityTheory.symmetricChebyshevQuantileBound_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hε)

/-- Table 1 formula for the Unimodal (U) bound when $\epsilon \le 1/6$:
$\sqrt{(4 - 9\epsilon)/(9\epsilon)}$. -/
theorem unimodalQuantileBound_of_le_sixth {ε : ℝ} (hε : ε ≤ 1 / 6) :
    ProbabilityTheory.unimodalQuantileBound ε = Real.sqrt ((4 - 9 * ε) / (9 * ε)) := by
  rw [ProbabilityTheory.unimodalQuantileBound_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hε h

/-- Table 1 formula for the Unimodal (U) bound when $1/6 < \epsilon$:
$\sqrt{(3 - 3\epsilon)/(1 + 3\epsilon)}$. -/
theorem unimodalQuantileBound_of_sixth_lt {ε : ℝ} (hε : 1 / 6 < ε) :
    ProbabilityTheory.unimodalQuantileBound ε = Real.sqrt ((3 - 3 * ε) / (1 + 3 * ε)) := by
  rw [ProbabilityTheory.unimodalQuantileBound_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hε)

/-- Table 1 formula for the Symmetric & Unimodal (SU) bound when $\epsilon \le 1/6$:
$\sqrt{2/(9\epsilon)}$. -/
theorem symmetricUnimodalQuantileBound_of_le_sixth {ε : ℝ} (hε : ε ≤ 1 / 6) :
    ProbabilityTheory.symmetricUnimodalQuantileBound ε = Real.sqrt (2 / (9 * ε)) := by
  rw [ProbabilityTheory.symmetricUnimodalQuantileBound_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hε h

/-- Table 1 formula for the Symmetric & Unimodal (SU) bound when $1/6 < \epsilon \le 1/2$:
$\sqrt{3}(1 - 2\epsilon)$. -/
theorem symmetricUnimodalQuantileBound_of_sixth_lt_of_le_half {ε : ℝ}
    (hε1 : 1 / 6 < ε) (hε2 : ε ≤ 1 / 2) :
    ProbabilityTheory.symmetricUnimodalQuantileBound ε = Real.sqrt 3 * (1 - 2 * ε) := by
  rw [ProbabilityTheory.symmetricUnimodalQuantileBound_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hε1),
    ite_eq_left_iff.mpr fun h ↦ absurd hε2 h]

/-- Table 1 formula for the Symmetric & Unimodal (SU) bound when $1/2 < \epsilon$: $0$. -/
theorem symmetricUnimodalQuantileBound_of_half_lt {ε : ℝ} (hε : 1 / 2 < ε) :
    ProbabilityTheory.symmetricUnimodalQuantileBound ε = 0 := by
  rw [ProbabilityTheory.symmetricUnimodalQuantileBound_def,
    ite_eq_right_iff.mpr fun h ↦ by linarith,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hε)]

/-! ### Appendix A: KKT Stationarity, Global Optimality, and Cleared-Unit Opportunity-Cost Bounds -/

/-- Next-period storage opportunity value dual $\hat{\theta}_{s,t+1}$ (`duals.theta s ⟨k + 1, hk⟩`
for interior periods `t.val + 1 < H`, and `0` at the terminal period `t.val + 1 = H`). -/
def nextTheta {G S N L : Type*} {H : ℕ}
    (duals : CEDDuals G S N L H) (s : S) (t : Fin H) : ℝ :=
  if h : t.val + 1 < H then duals.theta s ⟨t.val + 1, h⟩ else 0

/-- Function-level unfolding of `nextTheta`. -/
theorem nextTheta_def {G S N L : Type*} {H : ℕ} (duals : CEDDuals G S N L H) :
    nextTheta duals = fun s t ↦
      if h : t.val + 1 < H then duals.theta s ⟨t.val + 1, h⟩ else 0 := by rfl

/-- At any interior period `k.castSucc` (`k : Fin m`), `nextTheta` equals `duals.theta s k.succ`. -/
@[simp] theorem nextTheta_castSucc {G S N L : Type*} {m : ℕ}
    (duals : CEDDuals G S N L (m + 1)) (s : S) (k : Fin m) :
    nextTheta duals s k.castSucc = duals.theta s k.succ := by
  rw [nextTheta_def duals]
  exact (dite_eq_left (Nat.succ_lt_succ k.isLt)).trans (congrArg (duals.theta s) (Fin.ext rfl))

/-- At the terminal period `Fin.last m`, `nextTheta` vanishes. -/
@[simp] theorem nextTheta_last {G S N L : Type*} {m : ℕ}
    (duals : CEDDuals G S N L (m + 1)) (s : S) :
    nextTheta duals s (Fin.last m) = 0 := by
  rw [nextTheta_def duals]
  exact dite_eq_right (Nat.lt_irrefl _)

/-- Next-period generator ramp-down dual $\hat{\underline{\kappa}}_{i,t+1}$ (`0` at terminal). -/
def nextKappaUnder {G S N L : Type*} {H : ℕ}
    (duals : CEDDuals G S N L H) (i : G) (t : Fin H) : ℝ :=
  if h : t.val + 1 < H then duals.kappaUnder i ⟨t.val + 1, h⟩ else 0

/-- Function-level unfolding of `nextKappaUnder`. -/
theorem nextKappaUnder_def {G S N L : Type*} {H : ℕ} (duals : CEDDuals G S N L H) :
    nextKappaUnder duals = fun i t ↦
      if h : t.val + 1 < H then duals.kappaUnder i ⟨t.val + 1, h⟩ else 0 := by rfl

/-- At any interior period `k.castSucc`, `nextKappaUnder` equals `duals.kappaUnder i k.succ`. -/
@[simp] theorem nextKappaUnder_castSucc {G S N L : Type*} {m : ℕ}
    (duals : CEDDuals G S N L (m + 1)) (i : G) (k : Fin m) :
    nextKappaUnder duals i k.castSucc = duals.kappaUnder i k.succ := by
  rw [nextKappaUnder_def duals]
  exact (dite_eq_left (Nat.succ_lt_succ k.isLt)).trans (congrArg (duals.kappaUnder i) (Fin.ext rfl))

/-- At the terminal period `Fin.last m`, `nextKappaUnder` vanishes. -/
@[simp] theorem nextKappaUnder_last {G S N L : Type*} {m : ℕ}
    (duals : CEDDuals G S N L (m + 1)) (i : G) :
    nextKappaUnder duals i (Fin.last m) = 0 := by
  rw [nextKappaUnder_def duals]
  exact dite_eq_right (Nat.lt_irrefl _)

/-- Next-period generator ramp-up dual $\hat{\overline{\kappa}}_{i,t+1}$ (`0` at terminal `t`). -/
def nextKappaOver {G S N L : Type*} {H : ℕ}
    (duals : CEDDuals G S N L H) (i : G) (t : Fin H) : ℝ :=
  if h : t.val + 1 < H then duals.kappaOver i ⟨t.val + 1, h⟩ else 0

/-- Function-level unfolding of `nextKappaOver`. -/
theorem nextKappaOver_def {G S N L : Type*} {H : ℕ} (duals : CEDDuals G S N L H) :
    nextKappaOver duals = fun i t ↦
      if h : t.val + 1 < H then duals.kappaOver i ⟨t.val + 1, h⟩ else 0 := by rfl

/-- At any interior period `k.castSucc`, `nextKappaOver` equals `duals.kappaOver i k.succ`. -/
@[simp] theorem nextKappaOver_castSucc {G S N L : Type*} {m : ℕ}
    (duals : CEDDuals G S N L (m + 1)) (i : G) (k : Fin m) :
    nextKappaOver duals i k.castSucc = duals.kappaOver i k.succ := by
  rw [nextKappaOver_def duals]
  exact (dite_eq_left (Nat.succ_lt_succ k.isLt)).trans (congrArg (duals.kappaOver i) (Fin.ext rfl))

/-- At the terminal period `Fin.last m`, `nextKappaOver` vanishes. -/
@[simp] theorem nextKappaOver_last {G S N L : Type*} {m : ℕ}
    (duals : CEDDuals G S N L (m + 1)) (i : G) :
    nextKappaOver duals i (Fin.last m) = 0 := by
  rw [nextKappaOver_def duals]
  exact dite_eq_right (Nat.lt_irrefl _)

/-- Exact Karush–Kuhn–Tucker (KKT) first-order stationarity conditions for multi-period dispatch
(repaired from Appendix A eqs. (9a)–(9d): includes forward ramp coupling
$\hat{\underline{\kappa}}_{i,t+1} - \hat{\overline{\kappa}}_{i,t+1}$ in eq. (9a) and omits the
double-counted SoC-bound multipliers $\hat{\underline{\iota}}_{s,t}, \hat{\overline{\iota}}_{s,t}$
from eqs. (9b)–(9c), so that KKT stationarity with dual nonnegativity and complementary slackness
is sound for global optimality of both OED and the deterministic reformulation of CED). -/
structure IsKKTStationary {G S N L : Type*} [Fintype L] {H : ℕ}
    (net : PowerNetwork G S N L) (sched : OEDSchedule G S H)
    (duals : CEDDuals G S N L H) : Prop where
  /-- Differentiability of generator cost $C_i$ at dispatched output $g_{i,t}$. -/
  genDifferentiable : ∀ (i : G) (t : Fin H), DifferentiableAt ℝ (net.cost i) (sched.g i t)
  /-- Stationarity with respect to conventional generation $g_{i,t}$ (repaired eq. (9a)). -/
  genStationarity : ∀ (i : G) (t : Fin H),
    deriv (net.cost i) (sched.g i t) +
      (∑ l : L, net.ptdf l (net.genNode i) * (duals.omegaOver l t - duals.omegaUnder l t)) -
      duals.lam t - duals.nuUnder i t + duals.nuOver i t -
      duals.kappaUnder i t + duals.kappaOver i t +
      nextKappaUnder duals i t - nextKappaOver duals i t = 0
  /-- Stationarity with respect to storage charge $b_{s,t}$ (repaired eq. (9b)). -/
  chargeStationarity : ∀ (s : S) (t : Fin H),
    net.degCost s -
      (∑ l : L, net.ptdf l (net.storageNode s) * (duals.omegaOver l t - duals.omegaUnder l t)) -
      duals.alphaUnder s t + duals.alphaOver s t + duals.lam t -
      duals.theta s t * net.η s = 0
  /-- Stationarity with respect to storage discharge $p_{s,t}$ (repaired eq. (9c)). -/
  dischargeStationarity : ∀ (s : S) (t : Fin H),
    net.degCost s +
      (∑ l : L, net.ptdf l (net.storageNode s) * (duals.omegaOver l t - duals.omegaUnder l t)) -
      duals.betaUnder s t + duals.betaOver s t - duals.lam t +
      duals.theta s t / net.η s = 0
  /-- Stationarity with respect to storage state of charge $e_{s,t}$ (eq. (9d)). -/
  socStationarity : ∀ (s : S) (t : Fin H),
    duals.theta s t - nextTheta duals s t - duals.iotaUnder s t + duals.iotaOver s t = 0

/-- Complementary slackness conditions for deterministic OED (eqs. (1c)–(1k)) paired with
dual multipliers `CEDDuals`. -/
structure IsOEDComplementarySlackness {G S N L : Type*} [Fintype G] [Fintype S] [Fintype N]
    {H : ℕ} (net : PowerNetwork G S N L) (d : N → Fin H → ℝ)
    (sched : OEDSchedule G S H) (duals : CEDDuals G S N L H) : Prop where
  /-- Lower line-flow complementary slackness. -/
  omegaUnder_cs : ∀ (l : L) (t : Fin H),
    duals.omegaUnder l t *
      (net.fMax l + ∑ n : N, net.ptdf l n * nodalInjection net d sched.g sched.p sched.b n t) =
      0
  /-- Upper line-flow complementary slackness. -/
  omegaOver_cs : ∀ (l : L) (t : Fin H),
    duals.omegaOver l t *
      (net.fMax l - ∑ n : N, net.ptdf l n * nodalInjection net d sched.g sched.p sched.b n t) =
      0
  /-- Lower generator bound complementary slackness. -/
  nuUnder_cs : ∀ (i : G) (t : Fin H), duals.nuUnder i t * (sched.g i t - net.gMin i) = 0
  /-- Upper generator headroom complementary slackness. -/
  nuOver_cs : ∀ (i : G) (t : Fin H),
    duals.nuOver i t * (net.gMax i - sched.r i t - sched.g i t) = 0
  /-- Generator ramp-down complementary slackness. -/
  kappaUnder_cs : ∀ (i : G) (t : Fin H),
    duals.kappaUnder i t * (sched.g i t - prevGen net sched.g i t + net.rampDown i) = 0
  /-- Generator ramp-up complementary slackness. -/
  kappaOver_cs : ∀ (i : G) (t : Fin H),
    duals.kappaOver i t * (net.rampUp i - (sched.g i t - prevGen net sched.g i t)) = 0
  /-- Storage charge lower-bound complementary slackness. -/
  alphaUnder_cs : ∀ (s : S) (t : Fin H), duals.alphaUnder s t * sched.b s t = 0
  /-- Storage charge upper-bound complementary slackness. -/
  alphaOver_cs : ∀ (s : S) (t : Fin H), duals.alphaOver s t * (net.pMax s - sched.b s t) = 0
  /-- Storage discharge lower-bound complementary slackness. -/
  betaUnder_cs : ∀ (s : S) (t : Fin H), duals.betaUnder s t * sched.p s t = 0
  /-- Storage discharge upper-bound complementary slackness. -/
  betaOver_cs : ∀ (s : S) (t : Fin H), duals.betaOver s t * (net.pMax s - sched.p s t) = 0
  /-- Storage SoC lower-bound complementary slackness. -/
  iotaUnder_cs : ∀ (s : S) (t : Fin H), duals.iotaUnder s t * (sched.e s t - net.eMin s) = 0
  /-- Storage SoC upper-bound complementary slackness. -/
  iotaOver_cs : ∀ (s : S) (t : Fin H), duals.iotaOver s t * (net.eMax s - sched.e s t) = 0

/-- Complementary slackness conditions for the deterministic reformulation of CED
(eqs. (5a)–(5c) and (4d)–(4k)) paired with dual multipliers `CEDDuals`. -/
structure IsCEDRefComplementarySlackness {G S N L : Type*} [Fintype G] [Fintype S] [Fintype N]
    {H : ℕ} (net : PowerNetwork G S N L) (μ σ : N → Fin H → ℝ) (invCdf : ℝ → ℝ) (ε : ℝ)
    (sched : OEDSchedule G S H) (duals : CEDDuals G S N L H) : Prop where
  /-- Reformulated power-balance complementary slackness (eq. (5a)). -/
  lam_cs : ∀ t : Fin H,
    duals.lam t *
      (((∑ i : G, sched.g i t) + ∑ s : S, (sched.p s t - sched.b s t)) -
        ∑ n : N, (μ n t + invCdf (1 - ε) * σ n t)) = 0
  /-- Lower reformulated line-flow complementary slackness (eq. (5b)). -/
  omegaUnder_cs : ∀ (l : L) (t : Fin H),
    duals.omegaUnder l t *
      (net.fMax l + ∑ n : N, net.ptdf l n *
        (nodalInjection net μ sched.g sched.p sched.b n t - invCdf (1 - ε) * σ n t)) = 0
  /-- Upper reformulated line-flow complementary slackness (eq. (5b)). -/
  omegaOver_cs : ∀ (l : L) (t : Fin H),
    duals.omegaOver l t *
      (net.fMax l - ∑ n : N, net.ptdf l n *
        (nodalInjection net μ sched.g sched.p sched.b n t + invCdf (1 - ε) * σ n t)) = 0
  /-- Lower generator bound complementary slackness. -/
  nuUnder_cs : ∀ (i : G) (t : Fin H), duals.nuUnder i t * (sched.g i t - net.gMin i) = 0
  /-- Upper generator headroom complementary slackness. -/
  nuOver_cs : ∀ (i : G) (t : Fin H),
    duals.nuOver i t * (net.gMax i - sched.r i t - sched.g i t) = 0
  /-- Generator ramp-down complementary slackness. -/
  kappaUnder_cs : ∀ (i : G) (t : Fin H),
    duals.kappaUnder i t * (sched.g i t - prevGen net sched.g i t + net.rampDown i) = 0
  /-- Generator ramp-up complementary slackness. -/
  kappaOver_cs : ∀ (i : G) (t : Fin H),
    duals.kappaOver i t * (net.rampUp i - (sched.g i t - prevGen net sched.g i t)) = 0
  /-- Storage charge lower-bound complementary slackness. -/
  alphaUnder_cs : ∀ (s : S) (t : Fin H), duals.alphaUnder s t * sched.b s t = 0
  /-- Storage charge upper-bound complementary slackness. -/
  alphaOver_cs : ∀ (s : S) (t : Fin H), duals.alphaOver s t * (net.pMax s - sched.b s t) = 0
  /-- Storage discharge lower-bound complementary slackness. -/
  betaUnder_cs : ∀ (s : S) (t : Fin H), duals.betaUnder s t * sched.p s t = 0
  /-- Storage discharge upper-bound complementary slackness. -/
  betaOver_cs : ∀ (s : S) (t : Fin H), duals.betaOver s t * (net.pMax s - sched.p s t) = 0
  /-- Storage SoC lower-bound complementary slackness. -/
  iotaUnder_cs : ∀ (s : S) (t : Fin H), duals.iotaUnder s t * (sched.e s t - net.eMin s) = 0
  /-- Storage SoC upper-bound complementary slackness. -/
  iotaOver_cs : ∀ (s : S) (t : Fin H), duals.iotaOver s t * (net.eMax s - sched.e s t) = 0

/-- Linear relationship between storage opportunity value $\hat{\theta}_{s,t}$ and nodal LMP
under charge stationarity (eq. (11a)):
$\hat{\theta}_{s,t} = (\widehat{\mathrm{LMP}}_{m,t} + M_s - \hat{\underline{\alpha}}_{s,t}
+ \hat{\overline{\alpha}}_{s,t}) / \eta_s$. -/
theorem IsKKTStationary.theta_eq_charge {G S N L : Type*} [Fintype L] {H : ℕ}
    {net : PowerNetwork G S N L} {sched : OEDSchedule G S H} {duals : CEDDuals G S N L H}
    (hKKT : IsKKTStationary net sched duals) (s : S) (t : Fin H) (hη : net.η s ≠ 0) :
    duals.theta s t =
      (riskAwareLmp net duals (net.storageNode s) t + net.degCost s -
        duals.alphaUnder s t + duals.alphaOver s t) / net.η s := by
  have hStat := hKKT.chargeStationarity s t
  simp only [riskAwareLmp_apply]
  have hMul : duals.theta s t * net.η s = duals.lam t -
      (∑ l : L, net.ptdf l (net.storageNode s) * (duals.omegaOver l t - duals.omegaUnder l t)) +
      net.degCost s - duals.alphaUnder s t + duals.alphaOver s t := by linarith
  calc duals.theta s t = duals.theta s t * net.η s / net.η s := by rw [mul_div_cancel_right₀ _ hη]
    _ = _ := by rw [hMul]

/-- Linear relationship between storage opportunity value $\hat{\theta}_{s,t}$ and nodal LMP
under discharge stationarity (eq. (11b)):
$\hat{\theta}_{s,t} = (\widehat{\mathrm{LMP}}_{m,t} - M_s + \hat{\underline{\beta}}_{s,t}
- \hat{\overline{\beta}}_{s,t}) \eta_s$. -/
theorem IsKKTStationary.theta_eq_discharge {G S N L : Type*} [Fintype L] {H : ℕ}
    {net : PowerNetwork G S N L} {sched : OEDSchedule G S H} {duals : CEDDuals G S N L H}
    (hKKT : IsKKTStationary net sched duals) (s : S) (t : Fin H) (hη : net.η s ≠ 0) :
    duals.theta s t =
      (riskAwareLmp net duals (net.storageNode s) t - net.degCost s +
        duals.betaUnder s t - duals.betaOver s t) * net.η s := by
  have hStat := hKKT.dischargeStationarity s t
  simp only [riskAwareLmp_apply]
  have hDiv : duals.theta s t / net.η s = duals.lam t -
      (∑ l : L, net.ptdf l (net.storageNode s) * (duals.omegaOver l t - duals.omegaUnder l t)) -
      net.degCost s + duals.betaUnder s t - duals.betaOver s t := by linarith
  calc duals.theta s t = (duals.theta s t / net.η s) * net.η s := by rw [div_mul_cancel₀ _ hη]
    _ = _ := by rw [hDiv]

/-- **Cleared-unit charge opportunity-cost lower bound (eq. (12a))**: when
storage unit `s` is cleared to charge ($\hat{\underline{\alpha}}_{s,t} = 0$) with $\eta_s > 0$
and nonnegative duals, $(\widehat{\mathrm{LMP}}_{m,t} + M_s)/\eta_s \le \hat{\theta}_{s,t}$. -/
theorem IsKKTStationary.charge_theta_ge {G S N L : Type*} [Fintype L] {H : ℕ}
    {net : PowerNetwork G S N L} {sched : OEDSchedule G S H} {duals : CEDDuals G S N L H}
    (hKKT : IsKKTStationary net sched duals) (hNonneg : duals.IsDualNonneg)
    (s : S) (t : Fin H) (hη : 0 < net.η s) (hAlpha : duals.alphaUnder s t = 0) :
    (riskAwareLmp net duals (net.storageNode s) t + net.degCost s) / net.η s ≤
      duals.theta s t := by
  rw [hKKT.theta_eq_charge s t hη.ne', hAlpha]
  exact div_le_div_of_nonneg_right (by linarith [hNonneg.alphaOver_nonneg s t]) hη.le

/-- **Unbinding-upper-bound charge opportunity-cost upper bound (eq. (11a))**:
when upper charging power limit is non-binding ($\overline{\alpha}_{s,t} = 0$) with $\eta_s > 0$
and nonnegative duals, $\theta_{s,t} \le (\mathrm{LMP}_{m,t} + M_s)/\eta_s$. -/
theorem IsKKTStationary.charge_theta_le_of_unbinding_upper {G S N L : Type*} [Fintype L] {H : ℕ}
    {net : PowerNetwork G S N L} {sched : OEDSchedule G S H} {duals : CEDDuals G S N L H}
    (hKKT : IsKKTStationary net sched duals) (hNonneg : duals.IsDualNonneg)
    (s : S) (t : Fin H) (hη : 0 < net.η s) (hAlphaOver : duals.alphaOver s t = 0) :
    duals.theta s t ≤
      (riskAwareLmp net duals (net.storageNode s) t + net.degCost s) / net.η s := by
  rw [hKKT.theta_eq_charge s t hη.ne', hAlphaOver]
  exact div_le_div_of_nonneg_right (by linarith [hNonneg.alphaUnder_nonneg s t]) hη.le

/-- Exact minimum identity for cleared charge opportunity cost over any nonempty set of charge
periods `T_ch` (eq. (12a)) when charge power bounds are slack on `T_ch`. -/
theorem IsKKTStationary.inf'_theta_charge_eq {G S N L : Type*} [Fintype L] {H : ℕ}
    {net : PowerNetwork G S N L} {sched : OEDSchedule G S H} {duals : CEDDuals G S N L H}
    (hKKT : IsKKTStationary net sched duals) (s : S) (hη : 0 < net.η s)
    (T_ch : Finset (Fin H)) (hT : T_ch.Nonempty)
    (hSlack : ∀ t ∈ T_ch, duals.alphaUnder s t = 0 ∧ duals.alphaOver s t = 0) :
    T_ch.inf' hT (fun t ↦ duals.theta s t) =
      (T_ch.inf' hT (fun t ↦ riskAwareLmp net duals (net.storageNode s) t) + net.degCost s) /
        net.η s := by
  have hPt : ∀ t ∈ T_ch, duals.theta s t =
      (riskAwareLmp net duals (net.storageNode s) t + net.degCost s) / net.η s := fun t ht ↦ by
    obtain ⟨h1, h2⟩ := hSlack t ht; rw [hKKT.theta_eq_charge s t hη.ne', h1, h2]; ring
  rw [Finset.inf'_congr hT rfl hPt]
  refine le_antisymm ?_ (Finset.le_inf' hT _ fun t ht ↦ div_le_div_of_nonneg_right
    (by linarith [Finset.inf'_le (f := fun τ ↦ riskAwareLmp net duals (net.storageNode s) τ) ht])
    hη.le)
  obtain ⟨t₀, ht₀, hMin⟩ :=
    Finset.exists_mem_eq_inf' hT (fun t ↦ riskAwareLmp net duals (net.storageNode s) t)
  rw [hMin]; exact Finset.inf'_le _ ht₀

/-- **Cleared-unit discharge opportunity-cost upper bound (eq. (12b))**: when
storage unit `s` is cleared to discharge ($\hat{\underline{\beta}}_{s,t} = 0$) with $\eta_s > 0$
and nonnegative duals, $\hat{\theta}_{s,t} \le (\widehat{\mathrm{LMP}}_{m,t} - M_s)\eta_s$. -/
theorem IsKKTStationary.discharge_theta_le {G S N L : Type*} [Fintype L] {H : ℕ}
    {net : PowerNetwork G S N L} {sched : OEDSchedule G S H} {duals : CEDDuals G S N L H}
    (hKKT : IsKKTStationary net sched duals) (hNonneg : duals.IsDualNonneg)
    (s : S) (t : Fin H) (hη : 0 < net.η s) (hBeta : duals.betaUnder s t = 0) :
    duals.theta s t ≤
      (riskAwareLmp net duals (net.storageNode s) t - net.degCost s) * net.η s := by
  rw [hKKT.theta_eq_discharge s t hη.ne', hBeta]
  exact mul_le_mul_of_nonneg_right (by linarith [hNonneg.betaOver_nonneg s t]) hη.le

/-- Exact maximum identity for cleared discharge opportunity cost over any nonempty set of
discharge periods `T_dis` (eq. (12b)) when discharge power bounds are slack on `T_dis`. -/
theorem IsKKTStationary.sup'_theta_discharge_eq {G S N L : Type*} [Fintype L] {H : ℕ}
    {net : PowerNetwork G S N L} {sched : OEDSchedule G S H} {duals : CEDDuals G S N L H}
    (hKKT : IsKKTStationary net sched duals) (s : S) (hη : 0 < net.η s)
    (T_dis : Finset (Fin H)) (hT : T_dis.Nonempty)
    (hSlack : ∀ t ∈ T_dis, duals.betaUnder s t = 0 ∧ duals.betaOver s t = 0) :
    T_dis.sup' hT (fun t ↦ duals.theta s t) =
      (T_dis.sup' hT (fun t ↦ riskAwareLmp net duals (net.storageNode s) t) - net.degCost s) *
        net.η s := by
  have hPt : ∀ t ∈ T_dis, duals.theta s t =
      (riskAwareLmp net duals (net.storageNode s) t - net.degCost s) * net.η s := fun t ht ↦ by
    obtain ⟨h1, h2⟩ := hSlack t ht; rw [hKKT.theta_eq_discharge s t hη.ne', h1, h2]; ring
  rw [Finset.sup'_congr hT rfl hPt]
  refine le_antisymm (Finset.sup'_le hT _ fun t ht ↦ mul_le_mul_of_nonneg_right
    (by linarith [Finset.le_sup' (f := fun τ ↦ riskAwareLmp net duals (net.storageNode s) τ) ht])
    hη.le) ?_
  obtain ⟨t₀, ht₀, hMax⟩ :=
    Finset.exists_mem_eq_sup' hT (fun t ↦ riskAwareLmp net duals (net.storageNode s) t)
  rw [hMax]
  exact Finset.le_sup'
    (f := fun t ↦ (riskAwareLmp net duals (net.storageNode s) t - net.degCost s) * net.η s) ht₀

/-- A density `g : ℝ → ℝ` is unimodal at `m` if it is nondecreasing on `(-∞, m]` and
nonincreasing on `[m, ∞)`. -/
def IsUnimodalAt (g : ℝ → ℝ) (m : ℝ) : Prop :=
  PaperLib.ProbabilityTheory.IsUnimodalAt g m

/-- Equivalence characterizing `IsUnimodalAt`. -/
@[grind =]
theorem isUnimodalAt_iff (g : ℝ → ℝ) (m : ℝ) :
    IsUnimodalAt g m ↔ MonotoneOn g (Iic m) ∧ AntitoneOn g (Ici m) := by
  rw [IsUnimodalAt, PaperLib.ProbabilityTheory.isUnimodalAt_iff]

/-! ### Intended-Domain Non-Vacuity Witness (Continuous Symmetric Unimodal Law) -/

private noncomputable def cedWitnessNetwork : PowerNetwork (Fin 2) (Fin 1) (Fin 2) (Fin 1) where
  cost i x := if i = 0 then x ^ 2 + 11 * x else 2 * x ^ 2 + 73 * x
  genNode i := i; gMin _ := 0; gMax _ := 10; rampDown _ := 5; rampUp _ := 5
  gInit i := if i = 0 then 4 else 1; reserveRatio := 1 / 10
  ptdf _ n := if n = 0 then 1 / 2 else -(1 / 2); fMax _ := 4; storageNode _ := 1
  degCost _ := 1; pMax _ := 4; eMin _ := 1; eMax _ := 10; η _ := 1 / 2; eInit _ := 2

private def cedWitnessMean : Fin 2 → Fin 2 → ℝ
  | 0, 0 => 0 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 6

private noncomputable def cedWitnessStd : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2

private noncomputable def cedWitnessDensity : ℝ → ℝ :=
  (Icc (-Real.sqrt 3) (Real.sqrt 3)).indicator fun _ ↦ 1 / (2 * Real.sqrt 3)

private noncomputable def cedWitnessMeasure : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (cedWitnessDensity x)

private lemma cedWitnessDensity_nonneg (x : ℝ) : 0 ≤ cedWitnessDensity x :=
  indicator_nonneg (fun _ _ ↦ by positivity) x

private lemma cedWitnessDensity_integrable : Integrable cedWitnessDensity volume :=
  (integrableOn_const (C := 1 / (2 * Real.sqrt 3)) (by simp)).integrable_indicator
    measurableSet_Icc

private lemma cedWitnessDensity_integral_eq_one : ∫ x, cedWitnessDensity x = 1 := by
  have ha : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [cedWitnessDensity, integral_indicator measurableSet_Icc, setIntegral_const,
    Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
  field_simp [ha.ne']; norm_num

private instance instIsProbabilityMeasureCedWitnessMeasure :
    IsProbabilityMeasure cedWitnessMeasure where
  measure_univ := by
    rw [cedWitnessMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal cedWitnessDensity_integrable
        (Filter.Eventually.of_forall cedWitnessDensity_nonneg),
      cedWitnessDensity_integral_eq_one, ENNReal.ofReal_one]

private lemma cedWitnessDensity_isUnimodalAt_zero :
    PaperLib.ProbabilityTheory.IsUnimodalAt cedWitnessDensity 0 := by
  rw [PaperLib.ProbabilityTheory.isUnimodalAt_iff]
  have ha : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · by_cases hx_mem : x ∈ Icc (-Real.sqrt 3) (Real.sqrt 3)
    · have hy_mem : y ∈ Icc (-Real.sqrt 3) (Real.sqrt 3) :=
        ⟨hx_mem.1.trans hxy, (mem_Iic.mp hy).trans ha.le⟩
      simp [cedWitnessDensity, hx_mem, hy_mem]
    · simp only [cedWitnessDensity, hx_mem, not_false_eq_true, indicator_of_notMem]
      exact cedWitnessDensity_nonneg y
  · by_cases hy_mem : y ∈ Icc (-Real.sqrt 3) (Real.sqrt 3)
    · have hx_mem : x ∈ Icc (-Real.sqrt 3) (Real.sqrt 3) :=
        ⟨(neg_nonpos.mpr ha.le).trans (mem_Ici.mp hx), hxy.trans hy_mem.2⟩
      simp [cedWitnessDensity, hx_mem, hy_mem]
    · simp only [cedWitnessDensity, hy_mem, not_false_eq_true, indicator_of_notMem]
      exact cedWitnessDensity_nonneg x

private lemma cedWitnessDensity_even : Function.Even cedWitnessDensity := by
  intro x
  have hmem : -x ∈ Icc (-Real.sqrt 3) (Real.sqrt 3) ↔ x ∈ Icc (-Real.sqrt 3) (Real.sqrt 3) := by
    simp only [mem_Icc]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  by_cases hx : x ∈ Icc (-Real.sqrt 3) (Real.sqrt 3)
  · simp [cedWitnessDensity, hx, hmem.mpr hx]
  · have hnx : -x ∉ Icc (-Real.sqrt 3) (Real.sqrt 3) := fun h ↦ hx (hmem.mp h)
    simp [cedWitnessDensity, hx, hnx]

private noncomputable def cedWitnessDemand (ω : ℝ) (n : Fin 2) (t : Fin 2) : ℝ :=
  cedWitnessMean n t + cedWitnessStd n t * ω

private noncomputable def cedWitnessEps : ℝ := 1 / 18

private def cedWitnessSchedule : OEDSchedule (Fin 2) (Fin 1) 2 where
  g i t := if i = 0 then (if t = 0 then 4 else 5) else if t = 0 then 0 else 2
  r _ _ := 1; p _ t := if t = 0 then 0 else 1; b _ t := if t = 0 then 2 else 0
  e _ t := if t = 0 then 3 else 1

private def cedWitnessDuals : CEDDuals (Fin 2) (Fin 1) (Fin 2) (Fin 1) 2 where
  lam t := if t = 0 then 19 else 51
  omegaUnder _ _ := 0; omegaOver _ t := if t = 0 then 0 else 60
  nuUnder i t := if i = 1 ∧ t = 0 then 54 else 0
  nuOver _ _ := 0; kappaUnder _ _ := 0; kappaOver _ _ := 0
  alphaUnder _ t := if t = 0 then 0 else 62; alphaOver _ _ := 0
  betaUnder _ t := if t = 0 then 62 else 0; betaOver _ _ := 0
  iotaUnder _ t := if t = 0 then 0 else 40; iotaOver _ _ := 0
  theta _ _ := 40

private noncomputable def cedWitnessInvCdf (u : ℝ) : ℝ :=
  ProbabilityTheory.symmetricUnimodalQuantileBound (1 - u)

private lemma cedWitnessInvCdf_one_sub : cedWitnessInvCdf (1 - cedWitnessEps) = 2 := by
  simp only [cedWitnessInvCdf, sub_sub_cancel]
  rw [symmetricUnimodalQuantileBound_of_le_sixth (by norm_num [cedWitnessEps])]
  have hFour : (2 : ℝ) / (9 * cedWitnessEps) = 2 ^ 2 := by norm_num [cedWitnessEps]
  rw [hFour, Real.sqrt_sq (by norm_num)]

private lemma cedWitnessSchedule_isReformulatedFeasible :
    IsCEDReformulatedFeasible cedWitnessNetwork cedWitnessMean cedWitnessStd
      cedWitnessInvCdf cedWitnessEps cedWitnessSchedule where
  powerBalance t := by
    have hq := cedWitnessInvCdf_one_sub
    fin_cases t <;>
      simp [hq, cedWitnessMean, cedWitnessStd, cedWitnessSchedule, Fin.sum_univ_two] <;> norm_num
  lineFlow l t := by
    have hq := cedWitnessInvCdf_one_sub
    fin_cases l; fin_cases t <;>
      simp [hq, nodalInjection_apply, Set.indicator, cedWitnessNetwork, cedWitnessMean,
        cedWitnessStd, cedWitnessSchedule, Fin.sum_univ_two] <;> norm_num
  genBounds i t := by
    fin_cases i <;> fin_cases t <;>
      simp [isGenWithinBoundsAt_iff, cedWitnessNetwork, cedWitnessSchedule] <;> norm_num
  reserve t := by
    have hq := cedWitnessInvCdf_one_sub
    fin_cases t <;> simp [hq, cedWitnessNetwork, cedWitnessMean, cedWitnessStd,
      cedWitnessSchedule, Fin.sum_univ_two] <;> norm_num
  genRamp i t := by
    fin_cases i <;> fin_cases t <;>
      simp [isGenRampFeasibleAt_iff, prevGen_def, cedWitnessNetwork, cedWitnessSchedule] <;>
      norm_num
  storagePower s t := by
    fin_cases s; fin_cases t <;>
      simp [isStoragePowerFeasibleAt_iff, cedWitnessNetwork, cedWitnessSchedule]; norm_num
  complementarity s t := by
    fin_cases s; fin_cases t <;> simp [isComplementaryAt_iff, cedWitnessSchedule]
  socBounds s t := by
    fin_cases s; fin_cases t <;>
      simp [isSoCWithinBoundsAt_iff, cedWitnessNetwork, cedWitnessSchedule]; norm_num
  socDynamics s t := by
    fin_cases s; fin_cases t <;>
      simp [isSoCBalancedAt_iff, prevSoC_def, cedWitnessNetwork, cedWitnessSchedule] <;> norm_num

private lemma cedWitnessDuals_isNonneg : cedWitnessDuals.IsDualNonneg where
  lam_nonneg t := by fin_cases t <;> norm_num [cedWitnessDuals]
  omegaUnder_nonneg _ _ := by norm_num [cedWitnessDuals]
  omegaOver_nonneg l t := by fin_cases l; fin_cases t <;> norm_num [cedWitnessDuals]
  nuUnder_nonneg i t := by fin_cases i <;> fin_cases t <;> norm_num [cedWitnessDuals]
  nuOver_nonneg _ _ := by norm_num [cedWitnessDuals]
  kappaUnder_nonneg _ _ := by norm_num [cedWitnessDuals]
  kappaOver_nonneg _ _ := by norm_num [cedWitnessDuals]
  alphaUnder_nonneg s t := by fin_cases s; fin_cases t <;> norm_num [cedWitnessDuals]
  alphaOver_nonneg _ _ := by norm_num [cedWitnessDuals]
  betaUnder_nonneg s t := by fin_cases s; fin_cases t <;> norm_num [cedWitnessDuals]
  betaOver_nonneg _ _ := by norm_num [cedWitnessDuals]
  iotaUnder_nonneg s t := by fin_cases s; fin_cases t <;> norm_num [cedWitnessDuals]
  iotaOver_nonneg _ _ := by norm_num [cedWitnessDuals]

private lemma cedWitnessDuals_isKKTStationary :
    IsKKTStationary cedWitnessNetwork cedWitnessSchedule cedWitnessDuals where
  genDifferentiable i t := by
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · rw [show cedWitnessNetwork.cost 0 = fun y : ℝ ↦ y ^ 2 + 11 * y by
        ext y; simp [cedWitnessNetwork]]
      exact ((hasDerivAt_pow 2 _).add ((hasDerivAt_id _).const_mul 11)).differentiableAt
    · rw [show cedWitnessNetwork.cost 1 = fun y : ℝ ↦ 2 * y ^ 2 + 73 * y by
        ext y; simp [cedWitnessNetwork]]
      exact (((hasDerivAt_pow 2 _).const_mul 2).add
        ((hasDerivAt_id _).const_mul 73)).differentiableAt
  genStationarity i t := by
    have hD0 : ∀ x : ℝ, deriv (cedWitnessNetwork.cost 0) x = 2 * x + 11 := fun x ↦ by
      rw [show cedWitnessNetwork.cost 0 = fun y : ℝ ↦ y ^ 2 + 11 * y by
        ext y; simp [cedWitnessNetwork]]
      exact (((hasDerivAt_pow 2 x).add ((hasDerivAt_id x).const_mul 11)).congr_deriv
        (by ring)).deriv
    have hD1 : ∀ x : ℝ, deriv (cedWitnessNetwork.cost 1) x = 4 * x + 73 := fun x ↦ by
      rw [show cedWitnessNetwork.cost 1 = fun y : ℝ ↦ 2 * y ^ 2 + 73 * y by
        ext y; simp [cedWitnessNetwork]]
      exact ((((hasDerivAt_pow 2 x).const_mul 2).add
        ((hasDerivAt_id x).const_mul 73)).congr_deriv (by ring)).deriv
    fin_cases i <;> fin_cases t <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [hD0]; simp [cedWitnessNetwork, cedWitnessSchedule, cedWitnessDuals,
        nextKappaUnder, nextKappaOver]; norm_num
    · rw [hD0]; simp [cedWitnessNetwork, cedWitnessSchedule, cedWitnessDuals,
        nextKappaUnder, nextKappaOver]; norm_num
    · rw [hD1]; simp [cedWitnessNetwork, cedWitnessSchedule, cedWitnessDuals,
        nextKappaUnder, nextKappaOver]; norm_num
    · rw [hD1]; simp [cedWitnessNetwork, cedWitnessSchedule, cedWitnessDuals,
        nextKappaUnder, nextKappaOver]; norm_num
  chargeStationarity s t := by
    fin_cases s; fin_cases t <;> simp [cedWitnessNetwork, cedWitnessDuals] <;> norm_num
  dischargeStationarity s t := by
    fin_cases s; fin_cases t <;> simp [cedWitnessNetwork, cedWitnessDuals] <;> norm_num
  socStationarity s t := by
    fin_cases s; fin_cases t <;> simp [cedWitnessDuals, nextTheta]

private lemma cedWitness_isComplementarySlack :
    IsCEDRefComplementarySlackness cedWitnessNetwork cedWitnessMean cedWitnessStd
      cedWitnessInvCdf cedWitnessEps cedWitnessSchedule cedWitnessDuals where
  lam_cs t := by
    have hq := cedWitnessInvCdf_one_sub
    fin_cases t <;> simp [hq, cedWitnessMean, cedWitnessStd, cedWitnessSchedule,
      cedWitnessDuals, Fin.sum_univ_two] <;> norm_num
  omegaUnder_cs _ _ := by simp [cedWitnessDuals]
  omegaOver_cs l t := by
    have hq := cedWitnessInvCdf_one_sub
    fin_cases l; fin_cases t <;> simp [hq, nodalInjection_apply, Set.indicator,
      cedWitnessNetwork, cedWitnessMean, cedWitnessStd, cedWitnessSchedule, cedWitnessDuals,
      Fin.sum_univ_two]; norm_num
  nuUnder_cs i t := by
    fin_cases i <;> fin_cases t <;> simp [cedWitnessNetwork, cedWitnessSchedule, cedWitnessDuals]
  nuOver_cs _ _ := by simp [cedWitnessDuals]
  kappaUnder_cs _ _ := by simp [cedWitnessDuals]
  kappaOver_cs _ _ := by simp [cedWitnessDuals]
  alphaUnder_cs s t := by fin_cases s; fin_cases t <;> simp [cedWitnessSchedule, cedWitnessDuals]
  alphaOver_cs _ _ := by simp [cedWitnessDuals]
  betaUnder_cs s t := by fin_cases s; fin_cases t <;> simp [cedWitnessSchedule, cedWitnessDuals]
  betaOver_cs _ _ := by simp [cedWitnessDuals]
  iotaUnder_cs s t := by
    fin_cases s; fin_cases t <;> simp [cedWitnessNetwork, cedWitnessSchedule, cedWitnessDuals]
  iotaOver_cs _ _ := by simp [cedWitnessDuals]

/-- **Non-degenerate intended-domain witness**: there exist a concrete 2-node, 1-line, 2-generator,
1-storage power network with strictly convex quadratic costs, non-trivial PTDF, strictly positive
nodal netload uncertainty, a continuous symmetric unimodal density `g` on `ℝ`, a globally optimal
dispatch schedule, and nonnegative KKT multipliers that jointly satisfy
`IsCEDReformulatedFeasible` under the Table 1 Symmetric & Unimodal quantile bound, `IsCEDFeasible`,
`IsKKTStationary`, `IsCEDRefComplementarySlackness`, active arbitrage (`0 < b_{0,0}` and
`0 < p_{0,1}`), a positive risk-aware LMP spread across buses, and the cleared-unit
opportunity-cost bounds `(12a)`–`(12b)`. -/
theorem exists_nondegenerate_ced_witness :
    ∃ (net : PowerNetwork (Fin 2) (Fin 1) (Fin 2) (Fin 1))
      (g : ℝ → ℝ)
      (d : ℝ → Fin 2 → Fin 2 → ℝ)
      (ε : ℝ)
      (μ σ : Fin 2 → Fin 2 → ℝ)
      (invCdf : ℝ → ℝ)
      (sched : OEDSchedule (Fin 2) (Fin 1) 2)
      (duals : CEDDuals (Fin 2) (Fin 1) (Fin 2) (Fin 1) 2),
      let P := volume.withDensity fun x ↦ ENNReal.ofReal (g x)
      IsProbabilityMeasure P ∧
      PaperLib.ProbabilityTheory.IsUnimodalAt g 0 ∧
      Function.Even g ∧
      0 < ε ∧ ε < 1 ∧
      (∀ i : Fin 2, ∀ x y : ℝ, x ≠ y → ∀ α β : ℝ, 0 < α → 0 < β → α + β = 1 →
        net.cost i (α * x + β * y) < α * net.cost i x + β * net.cost i y) ∧
      net.ptdf 0 0 ≠ net.ptdf 0 1 ∧
      (∀ n t, 0 < σ n t) ∧
      invCdf (1 - ε) = ProbabilityTheory.symmetricUnimodalQuantileBound ε ∧
      IsCEDReformulatedFeasible net μ σ invCdf ε sched ∧
      IsCEDFeasible P net d ε sched ∧
      duals.IsDualNonneg ∧
      IsKKTStationary net sched duals ∧
      IsCEDRefComplementarySlackness net μ σ invCdf ε sched duals ∧
      0 < sched.b 0 0 ∧
      0 < sched.p 0 1 ∧
      riskAwareLmp net duals 1 1 ≠ riskAwareLmp net duals 0 1 ∧
      (riskAwareLmp net duals (net.storageNode 0) 0 + net.degCost 0) / net.η 0 ≤ duals.theta 0 0 ∧
      duals.theta 0 1 ≤
        (riskAwareLmp net duals (net.storageNode 0) 1 - net.degCost 0) * net.η 0 := by
  have hQuant := cedWitnessInvCdf_one_sub
  have hSqrt3Le2 : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hMeasSupp : cedWitnessMeasure.real (Icc (-2 : ℝ) 2) = 1 := by
    rw [cedWitnessMeasure, measureReal_def, withDensity_apply _ measurableSet_Icc,
      ← ofReal_integral_eq_lintegral_ofReal cedWitnessDensity_integrable.integrableOn
        (Filter.Eventually.of_forall cedWitnessDensity_nonneg),
      ENNReal.toReal_ofReal (integral_nonneg cedWitnessDensity_nonneg)]
    have hEqInd : (Icc (-2 : ℝ) 2).indicator cedWitnessDensity = cedWitnessDensity := by
      ext x
      by_cases hx : x ∈ Icc (-Real.sqrt 3) (Real.sqrt 3)
      · simp [show x ∈ Icc (-2 : ℝ) 2 from ⟨by linarith [hx.1], by linarith [hx.2]⟩]
      · by_cases hx2 : x ∈ Icc (-2 : ℝ) 2 <;> simp [cedWitnessDensity, hx, hx2]
    rw [← integral_indicator measurableSet_Icc, hEqInd, cedWitnessDensity_integral_eq_one]
  have hCEDFeas : IsCEDFeasible cedWitnessMeasure cedWitnessNetwork cedWitnessDemand
      cedWitnessEps cedWitnessSchedule := by
    refine cedWitnessSchedule_isReformulatedFeasible.isCEDFeasible
      (fun _ ω ↦ ω) (fun _ _ _ ↦ rfl) (fun _ _ ↦ by norm_num [cedWitnessStd])
      (by norm_num [cedWitnessNetwork])
      (fun l t ↦ by fin_cases l; fin_cases t <;> simp [cedWitnessNetwork, cedWitnessStd,
        Fin.sum_univ_two])
      (fun _ ↦ by
        rw [hQuant]
        have hSub : Icc (-2 : ℝ) 2 ⊆ {ω : ℝ | ω ≤ 2} := fun _ h ↦ h.2
        have hGe := measureReal_mono hSub (measure_ne_top cedWitnessMeasure _)
        rw [hMeasSupp] at hGe; norm_num [cedWitnessEps] at hGe ⊢; linarith)
      (fun _ ↦ by
        rw [hQuant, show {ω : ℝ | |ω| ≤ 2} = Icc (-2 : ℝ) 2 by ext; simp [abs_le], hMeasSupp]
        norm_num [cedWitnessEps])
  refine ⟨cedWitnessNetwork, cedWitnessDensity, cedWitnessDemand, cedWitnessEps,
    cedWitnessMean, cedWitnessStd, cedWitnessInvCdf, cedWitnessSchedule, cedWitnessDuals,
    instIsProbabilityMeasureCedWitnessMeasure, cedWitnessDensity_isUnimodalAt_zero,
    cedWitnessDensity_even, by norm_num [cedWitnessEps], by norm_num [cedWitnessEps],
    ?_, by norm_num [cedWitnessNetwork], fun _ _ ↦ by norm_num [cedWitnessStd],
    by simp [cedWitnessInvCdf], cedWitnessSchedule_isReformulatedFeasible, hCEDFeas,
    cedWitnessDuals_isNonneg, cedWitnessDuals_isKKTStationary,
    cedWitness_isComplementarySlack, by norm_num [cedWitnessSchedule],
    by norm_num [cedWitnessSchedule],
    by norm_num [riskAwareLmp_apply, cedWitnessNetwork, cedWitnessDuals, Fin.sum_univ_one],
    cedWitnessDuals_isKKTStationary.charge_theta_ge cedWitnessDuals_isNonneg 0 0
      (by norm_num [cedWitnessNetwork]) (by simp [cedWitnessDuals]),
    cedWitnessDuals_isKKTStationary.discharge_theta_le cedWitnessDuals_isNonneg 0 1
      (by norm_num [cedWitnessNetwork]) (by simp [cedWitnessDuals])⟩
  · intro i x y hxy α β hα hβ hSum
    have hSq : 0 < α * β * (x - y) ^ 2 :=
      mul_pos (mul_pos hα hβ) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
    obtain rfl : β = 1 - α := by linarith
    fin_cases i <;> dsimp [cedWitnessNetwork]
    · linarith [show α * (x ^ 2 + 11 * x) + (1 - α) * (y ^ 2 + 11 * y) -
        ((α * x + (1 - α) * y) ^ 2 + 11 * (α * x + (1 - α) * y)) =
        α * (1 - α) * (x - y) ^ 2 by ring]
    · linarith [show α * (2 * x ^ 2 + 73 * x) + (1 - α) * (2 * y ^ 2 + 73 * y) -
        (2 * (α * x + (1 - α) * y) ^ 2 + 73 * (α * x + (1 - α) * y)) =
        2 * (α * (1 - α) * (x - y) ^ 2) by ring]

end Papers.arxiv_2502_18598

end
