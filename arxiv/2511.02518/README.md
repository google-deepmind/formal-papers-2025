# Option Market Making with Hedging-Induced Market Impact

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, structural microstructure results, no-arbitrage and
no-manipulation theorems, coupled jump-ODE state dynamics, moment stability estimates, and
well-posedness bounds from `arXiv:2511.02518v2` under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

All entries below reference the compiled source `main.tex`
(`arXiv:2511.02518v2`, DOI `10.1080/1350486X.2026.2671725`).

### 1. Non-negativity preservation of bid–ask quotes (Lemma 2.2)

- **Source location**: `main.tex`, lines 418–467 (Lemma 2.2, `arXiv:2511.02518v2`).
- **Note**: Lemma 2.2 assumes only the initial conditions $B_0 = p - s/2 \ge 0$ and
  $B_0 \ge D_0$. While jumps preserve $B_{t^+} \ge 0$ under the admissibility constraint
  $q^- \le \Phi_B(B_{t^-})$, a bid-side trade shifts the bid by $-\Phi_B^{-1}(q^-)$ and the
  transient component by $-\tfrac{1-\eta}{2}\Phi_B^{-1}(q^-)$, so $B_{t^+} - D_{t^+} =
  (B_{t^-} - D_{t^-}) - \tfrac{1+\eta}{2}\Phi_B^{-1}(q^-)$ decreases across bid-side jumps and
  need not remain nonnegative after a jump. When $B_{u^+} < D_{u^+}$ at the start $u$ of a
  subsequent inter-jump interval, the transient component $D_t = D_u e^{-r(t-u)}$ decays toward
  zero, driving $B_t = B_u - D_u(1 - e^{-r(t-u)}) + \tfrac{1}{2}(S_u - \delta)(1 - e^{-\rho(t-u)})$
  strictly negative for sufficiently large $t - u$ whenever $r$ is sufficiently large or
  $S_u = \delta$.
- **Formalized counterexample**: `Papers.arxiv_2511_02518.exists_neg_interJumpBid_after_admissible_jump`
  (`Papers/arxiv-2511.02518/UnderlyingDynamics.lean`), using the Section 4.2 Table 1 baseline
  parameters ($c_B = c_A = 100$, $U_B = U_A = 0.5$, $\delta = 0.02$, $\eta = 0.3$, $r = 15120$,
  $\rho = 50400$, $t = 25/252$) with initial state $p_0 = 0.21$, $s_0 = 0.02$, $d_0 = 0.20 = B_0$,
  and an admissible bid sell of size $q^- = \Phi_B(B_0) = 20$.
- **Amended statements**: `Papers.arxiv_2511_02518.interJumpBid_nonneg`,
  `Papers.arxiv_2511_02518.interJumpAsk_nonneg`,
  `Papers.arxiv_2511_02518.ae_nonneg_quotes_of_interJump` (`UnderlyingDynamics.lean`),
  `Papers.arxiv_2511_02518.IsPostJumpAnchorInvariant` (`AnalyticRegularity.lean`), and
  `Papers.arxiv_2511_02518.coupledState_isPostJumpAnchorInvariant_of_eta_one`
  (`CoupledTrajectory.lean`), requiring $D_u \le B_u$ at the start $u$ of each inter-jump interval.

### 2. Terminal no-arbitrage condition in the coupled market (Proposition 3.3 and Equations (3.2), (3.5))

- **Source location**: `main.tex`, lines 674–743 (Proposition 3.3, Equation (3.2), and Equation
  (3.5), `arXiv:2511.02518v2`).
- **Discrepancies**:
  1. Proposition 3.3 assumes only an upper bound $f_A(u) \le m$ ($u \ge 0$) and $f_B(u) \le m$
     ($u \le 0$) with $m > 0$, from which line 724 correctly deduces $\Phi^{-1}(y) \ge y/m$ and
     then applies it in the opposite direction to write $\Delta_T \le \tfrac{1}{2m}(\sum \xi_j^+ +
     \sum \xi_i^-)$ in Equation (3.5) (line 728) and the quadratic bound Equation (3.2) (lines
     684–686). When the order-book density is strictly smaller than $m$, $\Delta_T$ can exceed
     $\tfrac{1}{2m} V_T$ and $\Delta \widehat{\Pi}_T$ can exceed the right-hand side of Equation
     (3.2).
  2. Lines 720 and 742 also state that if $|i| L^{(\varphi)} \le \delta m$ and $\overline{H}_T \ge 1$,
     the right-hand side is strictly negative (`< 0`). When $c = 0$ and $\Delta_T = 0$ (for example,
     a zero-size impulse $\xi_0^+ = 0$ with $\overline{H}_T = 1$, or offsetting buy and sell
     impulses yielding $\Delta_T = 0$), both $\Delta \widehat{\Pi}_T$ and the right-hand side
     of Equation (3.2) equal $0$.
- **Formalized counterexamples**:
  `Papers.arxiv_2511_02518.exists_coupled_terminal_pnl_gt_rhs_of_upper_density_bound`
  (`Papers/arxiv-2511.02518/CoupledManipulation.lean`, linear book $c_B = c_A = 1$,
  $U_B = U_A = 1/2$, $m = 100$, $\delta = 0.02$, $c = 0$, $\eta = 1$, $r = 1$, $T = 1$, $i = 0$,
  and $\xi_0^+ = 0.4$) and
  `Papers.arxiv_2511_02518.exists_coupled_terminal_pnl_eq_zero_of_const_density`
  (`Papers/arxiv-2511.02518/CoupledManipulation.lean`, constant book $c_B = c_A = 100$,
  $U_B = U_A = 1/2$, $m = 100$, $\delta = 0.02$, $c = 0$, $\eta = 1$, $i = 1$,
  $L^{(\varphi)} = 1$, $\xi_0^+ = 0$, $\overline{H}_T = 1$).
- **Amended statements**: `Papers.arxiv_2511_02518.terminalPriceDistortion_le_div_mul_volume`,
  `Papers.arxiv_2511_02518.coupledTerminalPnLDiff_le_of_twoSided_density`,
  `Papers.arxiv_2511_02518.coupledTerminalPnLDiff_lt_zero_of_twoSided_density`,
  `Papers.arxiv_2511_02518.coupledTerminalPnLDiff_le_of_const_density`, and
  `Papers.arxiv_2511_02518.coupledTerminalPnLDiff_lt_zero_of_const_density`
  (`Papers/arxiv-2511.02518/CoupledManipulation.lean`), adding a positive lower density bound
  $m_{\min} \le f_B$ on $(-U_B, 0]$ and $m_{\min} \le f_A$ on $(0, U_A]$ (recovering Equation
  (3.2) when $m_{\min} = m$) and requiring $0 < \Delta_T \lor 0 < c$ for strict negativity.

### 3. Well-posedness and upper growth bound of the value function (Proposition A.3 and Theorem 3.1)

- **Source location**: `main.tex`, lines 398–415 (Definition 2.2), lines 754–764 (Theorem 3.1),
  and lines 1839–1919 (Proposition A.3, `arXiv:2511.02518v2`).
- **Note**: Definition 2.2 (line 412) requires only
  strategy-by-strategy moment finiteness $\mathbb{E}[H_T^\pm] < \infty$ and
  $\mathbb{E}[(H_T^\pm)^2] < \infty$, without a uniform bound across $\gamma \in \mathcal{A}(p,s,q)$.
  In the proof of Proposition A.3 (lines 1911–1916), both $\mathbb{E}[H_T^-]$ and the state-moment
  constant $C_T^{(L)}$ (which depends on $\mathbb{E}[(H_T^\pm)^2]$ via Lemma A.2 and
  Proposition A.1) depend on $\gamma$, yet are treated as absorbed into a strategy-independent
  constant $C_T^{(+)}$. When the fixed impulse cost is $c = 0$ (as in the Section 4.2 Table 1
  baseline parameters) and the ask density vanishes near $0$, each tiny buy impulse shifts the
  mid-price up by at least a fixed positive step while costing $O(M^{-2})$ in cash. Splitting a
  total volume $1/(4(M+1))$ across $M+1$ tiny buy impulses in $(0, 1/2]$ generates linear mid-price
  growth in $M$ at bounded underlying cost, so with a long call position $i = 1$ and payoff
  $\varphi(p) = (p - 2)_+$, both `reducedObjective` and `controlledObjective` diverge to $+\infty$
  as $M \to \infty$ even under genuinely coupled `coupledState*` dynamics driven by exogenous
  Poisson arrivals.
- **Formalized counterexample**: `Papers.arxiv_2511_02518.exists_unbounded_reducedObjective_on_admissible`
  (`Papers/arxiv-2511.02518/WellPosednessCounterexample.lean`), constructed via
  `pumpControlledSystem` (`Papers/arxiv-2511.02518/PumpBuyCounterexample.lean`) on the canonical
  unit-rate Poisson probability space (`exists_pathwise_unit_poisson_space`,
  `Papers/arxiv-2511.02518/PoissonMarketCarrier.lean`) with gapped admissible densities
  `gapDensityBid` ($U_B = 1/100$), `gapDensityAsk` ($U_A = 1$, vanishing on $[0, 1/2)$), $c = 0$,
  $\eta = 1$, $i = 1$, $\varphi = \mathrm{ProbabilityTheory.callPayoff}\ 2$, and the deterministic $(M+1)$-buy family
  `pumpBuyStrategy Ω (M + 1)` satisfying Definition 2.2, `IsDynamicallyAdmissibleBidSizes`,
  `IsOptionFlowIntegrable`, `IsControlledMarketSystem`, and Assumptions 2.1–2.6.
- **Amended statements**: `Papers.arxiv_2511_02518.boundedMomentAdmissibleSet`,
  `Papers.arxiv_2511_02518.controlledBoundedAdmissibleSet`,
  `Papers.arxiv_2511_02518.reducedObjective_upper_bound_of_intervention_moments`,
  `Papers.arxiv_2511_02518.reducedValueFun_bddAbove_and_upper_bound`, and
  `Papers.arxiv_2511_02518.valueFunction_wellPosed_bounds`
  (`Papers/arxiv-2511.02518/WellPosednessUpperBound.lean`), restricting the supremum to
  controlled admissible strategies with uniform intervention-moment bounds
  $\sup_{u \in [0,T]} \mathbb{E}[H_u^\pm] \le \overline{H}_1$ and
  $\sup_{u \in [0,T]} \mathbb{E}[(H_u^\pm)^2] \le \overline{H}_2$.

### 4. No transaction-triggered price manipulation on the underlying (Proposition 3.2)

- **Source location**: `main.tex`, lines 620–653 (Proposition 3.2, `arXiv:2511.02518v2`).
- **Discrepancies**:
  1. In the proof of Proposition 3.2 (lines 638, 642, and 646), the displays for $\Pi_T^{(z)}$ and
     $\Pi_T^{(0)}$ include extra terms $-\tfrac{\eta}{2} z \Phi_A^{-1}(z)$ and
     $-\tfrac{\eta}{2} q \Phi_B^{-1}(q)$ that are absent from Equation (3.1) (lines 604–606),
     because mid-price variations are
     already neutralized by $\int_{(0,T]} P_u^- dQ_u$ in the definition of $\Pi_T$. For $\eta > 0$
     and $z > 0$, the Equation (3.1) P&L differs strictly from the display on line 638 (though
     subtracting $\Pi_T^{(z)} - \Pi_T^{(0)}$ cancels $-\tfrac{\eta}{2} q \Phi_B^{-1}(q)$ and
     leaves $-\tfrac{\eta}{2} z \Phi_A^{-1}(z) \le 0$ unused in the upper bound).
  2. Lines 630 and 650 state a strict inequality $\Pi_T^{(z)} - \Pi_T^{(0)} \le -\tfrac{\delta}{2}
     z - c < 0$ for any admissible $z \ge 0$ and $c \ge 0$, justifying `< 0` solely from
     $\delta > 0$. When $z = 0$ and $c = 0$, every stated hypothesis holds ($0 \le \nu < \tau \le T$,
     $\delta > 0$, $c \ge 0$, $z \in [0, \Phi_A(+\infty)]$, $q \in [0, \Phi_B(B_\nu)]$), yet
     $\Pi_T^{(0)} - \Pi_T^{(0)} = -\tfrac{\delta}{2} \cdot 0 - 0 = 0$.
- **Formalized counterexamples**:
  `Papers.arxiv_2511_02518.exists_ttpm_ne_main_tex_formula_of_pos_eta` and
  `Papers.arxiv_2511_02518.exists_ttpm_eq_zero_when_z_c_zero`
  (`Papers/arxiv-2511.02518/UnderlyingNoArbitrage.lean`), on the admissible linear order book
  $c_B = c_A = 1$, $U_B = U_A = 1$ with $\delta = 1/2$, $c = 0$, $p_\nu = 2$, $s_\nu = 1/2$.
- **Amended statements**: `Papers.arxiv_2511_02518.ttpmPnLWithPreTrade`,
  `Papers.arxiv_2511_02518.ttpmPnLWithoutPreTrade` (defined directly from Equation (3.1)
  `pureExecPnL`), `Papers.arxiv_2511_02518.no_ttpm_underlying`,
  `Papers.arxiv_2511_02518.no_ttpm_underlying_strict`,
  `Papers.arxiv_2511_02518.no_ttpm_underlying_interJump`, and
  `Papers.arxiv_2511_02518.no_arbitrage_no_manipulation_underlying`
  (`Papers/arxiv-2511.02518/UnderlyingNoArbitrage.lean`), adding `0 < z ∨ 0 < c` for strict
  negativity `< 0`.

### 5. Admissible inventory domain boundary and ask-liquidity inverse domain (Definition 2.2, Proposition A.2, and Theorem 3.1)

- **Source location**: `main.tex`, lines 411 (Definition 2.2), 757 (Theorem 3.1), and 1792, 1815
  (Proposition A.2 and its terminal ask-cost bound, `arXiv:2511.02518v2`).
- **Discrepancies**:
  1. Definition 2.2 (line 411) requires $q - \xi_i^- > -\Phi_A(+\infty)$ for all $i$ with
     $\xi_i^- \ge 0$. Whenever $q \le -\Phi_A(+\infty)$, no strategy can satisfy this constraint,
     so $\mathcal{A}(p, s, q) = \emptyset$. Both Theorem 3.1 (line 757) and Proposition A.2 (line
     1792) quantify over all $(t, q, i, e) \in [0,T] \times \mathbb{R} \times \mathbb{Z} \times
     (\mathbb{R}^+)^5$, where $\mathcal{A}(p, s, q)$ is empty on $(-\infty, -\Phi_A(+\infty)]$.
  2. In the proof of Proposition A.2 (line 1815), the terminal ask cost bound $P_A(P_T +
     \tfrac{1}{2} S_T, |q|) \le (P_T + \tfrac{1}{2} S_T)|q| + U_A |q|$ is written uniformly via
     $\Phi_A^{-1} \le U_A$, whereas $\Phi_A^{-1}(y)$ is only finitely inhabited on
     $[0, \Phi_A(+\infty)]$ and $|q| > \Phi_A(+\infty)$ for $q > \Phi_A(+\infty)$ (where Equation
     (2.20) uses $P_B(\cdot, \min\{q, \Phi_B(B_T)\}) \ge 0$ rather than $P_A(\cdot, |q|)$).
- **Formalized counterexample and witnesses**:
  `Papers.arxiv_2511_02518.isAdmissibleStrategy_eq_empty_of_le_neg_totalLiquidityAsk` and
  `Papers.arxiv_2511_02518.exists_empty_admissibleSet_and_unbounded_invLiquidityAsk_of_q_domain_gap`
  (`Papers/arxiv-2511.02518/WellPosednessCounterexample.lean`), proving that on the canonical
  unit-rate Poisson carrier with linear order book $c_B = c_A = 1$, $U_B = U_A = 1/2$
  ($\Phi_A(+\infty) = 1/2$), both `{γ | IsAdmissibleStrategy ...}` and
  `controlledBoundedAdmissibleSet` are empty for all $q \le -1/2$, and
  `{x : ℝ | 0 ≤ x ∧ |(1 : ℝ)| ≤ cumLiquidityAsk fA x} = ∅` at $q = 1$.
- **Amended statements**: `Papers.arxiv_2511_02518.lower_bound_passive_objective`,
  `Papers.arxiv_2511_02518.lower_bound_value_function` (`Papers/arxiv-2511.02518/WellPosedness.lean`),
  `Papers.arxiv_2511_02518.valueFunction_wellPosed_bounds`
  (`Papers/arxiv-2511.02518/WellPosednessUpperBound.lean`), and
  `Papers.arxiv_2511_02518.exists_wellPosed_bounds_witness`
  (`Papers/arxiv-2511.02518/PoissonMarketCarrier.lean`), restricting the initial inventory domain
  to $-\Phi_A(+\infty) < q$ and treating $q \ge 0$ via `execRevenueBid_nonneg`.

## Source & Attribution

- **Title**: *Option market making with hedging-induced market impact*
- **Author(s)**: Paulin Aubert, Etienne Chevalier, Vathana Ly Vath
- **Copyright**: Copyright © 2026 Paulin Aubert, Etienne Chevalier, Vathana Ly Vath (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.02518 (`arXiv:2511.02518v2`); DOI: https://doi.org/10.1080/1350486X.2026.2671725; Applied Mathematical Finance (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Boundaries

- **Standard Lean axioms only**: Every declaration in `Papers.arxiv_2511_02518` compiles under
  `propext`, `Classical.choice`, and `Quot.sound`, with zero custom axioms.
- **Theoretical coverage**: Covers the assumptions, definitions, propositions, lemmas, corollaries,
  and main well-posedness theorem in Sections 2, 3, and Appendix A of
  `main.tex` (`arXiv:2511.02518v2`), together with the §4.1 coupled
  discrete-time simulator and §4.2 parametric model formulas (logistic option arrival intensities
  using Mathlib's `Real.sigmoid`, Beta mark second moments via `TauCeti.Probability.betaMeasure`,
  Black–Scholes effective-volatility reference prices and deltas via `TauCeti.BlackScholes`,
  hedging/activity penalties, and naive benchmark agent).
- **Controlled-system hypotheses and optimization domain**: State moment stability (Proposition A.1),
  Proposition A.2, Proposition A.3, and Theorem 3.1 are proved for trajectories solving Equations
  (2.6)–(2.8) via the piecewise jump-ODE rollout `coupledState*` (`IsControlledStateTrajectory`,
  `IsControlledMarketSystem`) satisfying the repaired post-jump anchor invariant
  `IsPostJumpAnchorInvariant`. Value-function well-posedness (`valueFunction_wellPosed_bounds`) is
  proved over `controlledBoundedAdmissibleSet` (which equips admissible strategies `𝒜` with
  uniform intervention-moment bounds `(H1Bar, H2Bar)` on `[0, T]`, dynamic pre-trade bid-depth
  admissibility `IsDynamicallyAdmissibleBidSizes`, `L¹` option-flow integrability
  `IsOptionFlowIntegrable`, and `IsControlledMarketSystem`) across the non-empty initial inventory
  domain `-Φ_A(+∞) < q`. Both existence of a non-trivial controlled market system and Theorem 3.1
  even for `q > Φ_A(+∞)` are witnessed on the canonical unit-rate Poisson probability space
  (`PoissonMarketCarrier.lean`).
- **Amended statements**: Five compiled-source statement discrepancies in `arXiv:2511.02518v2`
  (Lemma 2.2, Proposition 3.3, Proposition A.3 / Theorem 3.1, Proposition 3.2, and Definition 2.2 /
  Proposition A.2's `q`-domain boundary) require strengthened hypotheses or corrected formulas; each
  compiling counterexample on genuine canonical objects and its sharp amended theorem are
  documented in `## Formalization Notes`.
- **Empirical experiments (§4.2.2–§4.2.6)**: The neural-network training experiments, Monte Carlo
  summary tables, and trajectory plots in Section 4.2 are empirical simulation results rather than
  mathematical theorems and are omitted.

## Section-to-Module Mapping

| Source Section | Content | Lean Module(s) |
|:--- |:--- |:--- |
| §2.1.1 | Order book densities (`Assump. 2.1–2.2`), cumulative liquidity, generalized inverses (`Def. 2.1`) | `OrderBook.lean` |
| §2.1.2 | Execution revenue/cost functionals, concavity/convexity, Lipschitz/AC, a.e. derivatives (`Lemma 2.1`) | `ExecutionCosts.lean` |
| §4.2.1 | Constant-density linear order book formulas | `LinearOrderBook.lean` |
| §2.1.3 | Quote dynamics, subcritical Hawkes intensities (`Assump. 2.3`), inter-jump ODEs, quote positivity (`Lemma 2.2`, repaired) | `UnderlyingDynamics.lean` |
| §3.1 | No instantaneous round-trip (`Lemma 3.1`), no dynamic round-trip (`Prop. 3.1`), no TTPM (`Prop. 3.2`, repaired), underlying consistency (`Cor. 3.1`) | `UnderlyingNoArbitrage.lean` |
| §3.2 | Terminal coupled-market manipulation bound (`Prop. 3.3`, repaired with two-sided density bounds and strictness guard) | `CoupledManipulation.lean` |
| §2.2–§2.3 | Market state (`IsDomainValid`), payoff/reference growth (`Assump. 2.4`), option intensities (`Assump. 2.5`), penalties (`Assump. 2.6`), liquidation | `Defs.lean` |
| §2.3.1–§2.3.2 | Filtered admissible strategies (`Def. 2.2`), counting processes, option cash Stieltjes integral, inventories, objectives `J_γ`, `ṽ`, `v` | `Strategies.lean` |
| §2.3.3 | Reduction by cash additivity and compensated option-arrival martingale identity for predictable quotes (`Prop. 2.1`) | `MarketMakerProblem.lean` |
| §4.1 | Discrete-time simulator grid, coupled inventory/cash recursion, `ℱd` compensator reduction | `DiscreteSimulator.lean` |
| §4.2 | Logistic intensities (`Real.sigmoid`), Beta second moments (`betaMeasure`), Black–Scholes `σ_eff`, hedging/activity penalties, naive agent | `ParametricModel.lean` |
| Appendix A.1 | Stopped right-continuous martingales, first-exceedance localization, dyadic martingale-transform `L²` bound | `StoppedCountingMartingale.lean` |
| Appendix A.1 | Counting-martingale `L²` bounds, Stieltjes integrals, and isometry | `CountingMartingaleBounds.lean` |
| Appendix A.1 | Exponential Stieltjes variation of constants and pathwise impact bounds | `VariationOfConstants.lean` |
| §2.1.3, Lemma 2.2 | Linear Hawkes SDE integrability, right-continuous product measurability, `leftLim` pre-jump regularity, `IsPostJumpAnchorInvariant` | `AnalyticRegularity.lean` |
| §2.1.3 | Single-step jump/ODE operators and single-interval integral identities for coupled Eqs. (2.6)–(2.8) | `CoupledTrajectoryStep.lean` |
| §2.1.3, §2.3 | Generalized-inverse measurability, explicit event sorting, and single-step measurability | `CoupledSortMeasurability.lean` |
| §2.1.3 | Padded-sort rollout measurability for piecewise coupled jump-SDE trajectories | `CoupledRollMeasurability.lean` |
| §2.1.3, Lemma 2.2 | Full coupled trajectory `coupledState*`, specification, product measurability, anchor invariant, pathwise pump bound | `CoupledTrajectory.lean` |
| Appendix A.1 | Option inventory moments (`Lemma A.1`), controlled Hawkes moments (`Lemma A.2`) | `HawkesMoments.lean` |
| Appendix A.1 | Coupled state trajectory `IsControlledStateTrajectory` and full 5-dimensional state moments (`Prop. A.1`) | `StabilityMoments.lean` |
| §2.3, Appendix A.2 | Pathwise order-book bounds, `optionInventoryInt` bridge, Fubini helper, stopping/pre-jump/execution measurability | `ControlledMeasurability.lean` |
| §§2.1–2.3, App. A.2 | Non-oracle `IsControlledMarketSystem`, derived quote positivity, domain validity, joint measurability, impulse-cash integrability | `ControlledSystem.lean` |
| §2.3.3, App. A.2 | Liquidation/penalty/payoff integrability and non-oracle `IsControlledMarketSystem.controlledObjective_eq_add_reducedObjective` | `ControlledPayoffIntegrability.lean` |
| §3.3, Appendix A.2 | Passive no-impulse strategy and value-function lower bound (`Prop. A.2`) across `-Φ_A(+∞) < q` | `WellPosedness.lean` |
| §3.3, Appendix A.2 | Repaired quadratic upper bound (`Prop. A.3`) and well-posedness (`Theorem 3.1`) on `controlledBoundedAdmissibleSet` for `v` and `ṽ` | `WellPosednessUpperBound.lean` |
| §2.3, §3.3 | Canonical unit-rate Poisson probability space, non-degenerate `IsControlledMarketSystem`, and `q > Φ_A(+∞)` well-posedness witnesses | `PoissonMarketCarrier.lean` |
| §3.3, Appendix A.2 | Gapped order book `(gapDensityBid, gapDensityAsk)`, deterministic `M`-buy family, and coupled `pumpControlledSystem` carrier | `PumpBuyCounterexample.lean` |
| §3.3, Appendix A.2 | Unbounded-objective (`c = 0`) counterexample to unmodified Prop. A.3/Thm. 3.1 and `q`-domain boundary/empty-set witnesses | `WellPosednessCounterexample.lean` |
