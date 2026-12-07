# Aging-Aware Battery Control via Convex Optimization (`arXiv:2505.09030`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statement discrepancies observed in the compiled TeX source `manuscript.tex` of Obidike Nnorom Jr., Giray Ogut, Stephen Boyd, and Philip Levis, *"Aging-Aware Battery Control via Convex Optimization"* (`arXiv:2505.09030`, submitted `2025-05-13`). Each entry cites the exact compiled source location, describes the discrepancy and its correction, and links the formal Lean counterexample and amended theorem(s).

### 1. Constant-Rate Cell Lifetime Formula (§2.2, `manuscript.tex:487-489`)

- **Compiled text**: "A cell with a constant aging rate $\rho$ has a lifetime around $L = 0.2/\delta$ hours, which is $2.28 \times 10^{-5}/\delta$ in years, a more commonly used time unit for cell lifetime."
- **Note**: Normalized capacity loss accumulates as $l_t = \delta \sum_{\tau=1}^{t-1} \rho_\tau$ (`manuscript.tex:483`). When $\rho_\tau = \rho$ is constant (in $\mathrm{h}^{-1}$), reaching $80\%$ retention ($l_t > 0.2$) requires elapsed time $(t - 1)\delta \approx 0.2 / \rho$ hours, which is $0.2 / (24 \cdot 365 \cdot \rho) \approx 2.283 \times 10^{-5} / \rho$ years—dividing by the aging rate $\rho$, not the interval duration $\delta$. (As noted in the immediately following sentence at `manuscript.tex:490-491`, $\rho \in [10^{-6}, 10^{-5}]\,\mathrm{h}^{-1}$ indeed yields lifetimes of roughly $2$ to $20$ years.) Under the paper's standing values $\delta = 0.25\,\mathrm{h}$ and $\rho = 10^{-5}\,\mathrm{h}^{-1}$, the printed formula gives $0.2/\delta = 0.8 < 1\,\mathrm{h}$ ($< 0.001$ years), whereas the actual $80\%$-retention lifetime exceeds $20{,}000\,\mathrm{h}$ ($> 2$ years).
- **Lean counterexample**: `constRate_printed_lifetime_counterexample` in [ErrataCounterexamples.lean](Papers/arxiv_2505_09030/ErrataCounterexamples.lean) constructs `constRateCounterCap` satisfying `agingRate 0.25 constRateCounterCap k = 1e-5` for all $k$ and `IsCellLifetimeAt constRateCounterCap 0.8 80001`, proving `(20000 : ℝ) < 80001 * 0.25` and `0.2 / 0.25 < 1`.
- **Amended formalization**: `const_agingRate_lifetime_bounds` and `const_agingRate_year_conversion` in [CellAging.lean](Papers/arxiv_2505_09030/CellAging.lean) prove exact existence, uniqueness, and bounds $(1 - \theta)/\rho < L\delta$ and $(L - 1)\delta \leq (1 - \theta)/\rho$.

### 2. Benchmark Battery Capacity in MWh (§2.4, `manuscript.tex:599`)

- **Compiled text**: "The battery has $N=5000000$ cells, corresponding to a capacity $Q_1 = 4.125$ (MWh)."
- **Note**: By §2.1 (`manuscript.tex:422`) and §2.3 (`manuscript.tex:589`), each cell has nominal capacity $\tilde Q_1 = 2.5\,\mathrm{Ah}$ at nominal voltage $3.3\,\mathrm{V}$, and $Q_1 = 3.3 N \tilde Q_1\,\mathrm{Wh}$. For $N = 5{,}000{,}000$ cells, this gives $Q_1 = 3.3 \times 5{,}000{,}000 \times 2.5\,\mathrm{Wh} = 41{,}250{,}000\,\mathrm{Wh} = 41.25\,\mathrm{MWh}$, which differs from $4.125\,\mathrm{MWh}$ by a factor of $10$ (corresponding to $N = 500{,}000$ cells).
- **Lean counterexample**: `exampleBatteryCap_mwh_ne_printed` in [ErrataCounterexamples.lean](Papers/arxiv_2505_09030/ErrataCounterexamples.lean) verifies `batteryCap nominalCellVoltage exampleBatteryCells nominalCellCapAh / 1000000 = 41.25` and `≠ 4.125`.
- **Amended formalization**: `exampleBatteryCapWh_eq` in [CellAging.lean](Papers/arxiv_2505_09030/CellAging.lean) proves `batteryCap nominalCellVoltage exampleBatteryCells nominalCellCapAh = 41250000`.

### 3. Horizon Index Shift in Short-Term MPC Formulations (§3.2, `manuscript.tex:677-693`, and §4.2, `manuscript.tex:839-855`)

- **Compiled text**:
  - In §3.2 (`manuscript.tex:677-693`), the arbitrage MPC problem optimizes over $b_\tau, q_\tau$ for $\tau = t+1, \ldots, t+H$ subject to $q_\tau = q_{\tau-1} - \delta b_{\tau-1}$, $|b_\tau| \leq C Q_t$, and $0 \leq q_\tau \leq Q_t$ for $\tau = t+1, \ldots, t+H$, and states: *"Our policy uses the first battery power $b_t$ in our plan."*
  - In §4.2 (`manuscript.tex:839-855`), the load-smoothing MPC problem enforces $z_t = w_t + b_t$, $z_\tau = \hat w_{\tau \mid t} + b_\tau$, $0 \leq z_\tau$, $q_\tau = q_{\tau-1} - \delta b_{\tau-1}$, $|b_\tau| \leq C Q_t$, and $0 \leq q_\tau \leq Q_t$ for $\tau = t+1, \ldots, t+H$, and states: *"The solution of this problem gives us a plan for $b_t, \ldots, b_{t+H}$; we use as $b_t$ the first battery charge in this plan."*
- **Note**: In both problems, the dynamics at $\tau = t+1$ depend on $b_t$ ($q_{t+1} = q_t - \delta b_t$) and the receding-horizon controller executes $b_t$, yet the objective sum, the C-rate constraint $|b_\tau| \leq C Q_t$, and (in load smoothing) the net-load constraint $0 \leq z_\tau$ are indexed over $\tau = t+1, \ldots, t+H$, leaving $b_t$ outside the C-rate bound and $z_t = w_t + b_t$ outside $0 \leq z_\tau$ (while $b_{t+H}$ enters the objective and bounds without influencing $q_{t+1},\ldots,q_{t+H}$). Consequently, optimal plans under the printed index range can prescribe an executed power $b_t$ violating $|b_t| \leq C Q_t$ and (in load smoothing) feasible plans can produce $z_t < 0$.
- **Lean counterexamples**:
  - `exists_rawFeasible_violating_firstPowerBound` in [Arbitrage.lean](Papers/arxiv_2505_09030/Arbitrage.lean) and `arbitrageRaw_optimal_counterexample` in [ErrataCounterexamples.lean](Papers/arxiv_2505_09030/ErrataCounterexamples.lean) exhibit an instance ($H=2$, $\delta=1$, $C=0.33$, $Q_0=10$, $q_0=10$, $p=(0,0)$) whose unique global minimizer `(5, ![0, 0])` violates `0.33 * 10 < |5|`.
  - `smoothingRawFeasible_violating_netLoad_and_cRate` and `smoothingRaw_optimal_counterexample` in [ErrataCounterexamples.lean](Papers/arxiv_2505_09030/ErrataCounterexamples.lean) exhibit feasible points with `z_t = -5 < 0` and `|b_t| = 10 > 3`, and an instance ($H=2$, $\delta=1$, $C=0.3$, $Q_0=10$, $q_0=10$, $w_t=5$, $\hat w=(5,5)$, $\eta=10$, $\gamma=100$) where every optimal minimizer strictly violates `|b_t| ≤ 0.3 * 10`.
- **Amended formalization**: [Arbitrage.lean](Papers/arxiv_2505_09030/Arbitrage.lean) (`ArbitrageFeasible`, `arbitrageMpcObj`, `arbitrageClosedLoop_admissible`, `isAdmissible_arbitrageClosedLoop`) and [LoadSmoothing.lean](Papers/arxiv_2505_09030/LoadSmoothing.lean) (`SmoothingFeasible`, `smoothingMpcObj`, `smoothing_mpc_closed_loop_admissible`) formalize the consistent $H$-step horizon over $b_t, \ldots, b_{t+H-1}$ driving $q_{t+1}, \ldots, q_{t+H}$, where closed-loop admissibility and $0 \leq z_t$ hold at every step.

### 4. Markov Forecast Matrix Exponent Sign (§4.4, `manuscript.tex:896`)

- **Compiled text**: "We use a simple conditional mean forecast $\hat{w}_{\tau \mid t}$ for $\tau=t+1,\ldots,t+H$, obtained as $\hat w_{\tau \mid t} = (5,20,35) P^{t-\tau} s_t, \quad \tau=t+1, \ldots, t+H$"
- **Note**: Because $P_{ij}$ is the transition probability from state $j$ to state $i$ (`manuscript.tex:878`) and $\tau > t$, propagating the state distribution forward $\tau - t > 0$ periods requires the positive matrix power $P^{\tau - t} s_t$, giving $\hat w_{\tau \mid t} = (5,20,35) P^{\tau - t} s_t \in [5, 35]\,\mathrm{kW}$. The transition matrix $P$ is nonsingular ($\det P = 1649/5000$), so the printed negative exponent $t - \tau < 0$ evaluates to $(P^{-1})^{\tau - t} s_t$, which need not be a probability vector and yields forecasts outside the physical range $[5, 35]\,\mathrm{kW}$ (including negative values).
- **Lean counterexample**: `loadTransMatrix_det_eq`, `loadTransMatrix_inv_eq`, and `loadForecastPrintedInv_counterexample` in [ErrataCounterexamples.lean](Papers/arxiv_2505_09030/ErrataCounterexamples.lean) compute $P^{-1}$ explicitly and show that at $k = 1$, `loadForecastPrintedInv (Pi.single 0 1) 1 = -355 / 97 < 0` and `loadForecastPrintedInv (Pi.single 2 1) 1 = 68215 / 1649 > 35`.
- **Amended formalization**: `loadForecast`, `loadForecast_mem_Icc`, `exists_norm_pow_loadTransMatrix_exp_bound`, and `tendsto_loadForecast_stationary` in [LoadSmoothing.lean](Papers/arxiv_2505_09030/LoadSmoothing.lean) use $P^k$ ($k = \tau - t$) and prove that forecasts stay in $[5, 35]\,\mathrm{kW}$ for all $k \ge 0$ and converge exponentially to the stationary expectation $18965/1099\,\mathrm{kW}$.

## Source & Attribution

- **Title**: *Aging-Aware Battery Control via Convex Optimization*
- **Author(s)**: Obidike Nnorom Jr., Giray Ogut, Stephen Boyd, Philip Levis
- **Copyright**: Copyright © 2025 Obidike Nnorom Jr., Giray Ogut, Stephen Boyd, Philip Levis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.09030 (`arXiv:2505.09030v1`, submitted `2025-05-13`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository entry formalizes the mathematical models, analytical approximations, convexity and uniqueness proofs, multi-objective efficiency characterizations, monotone trade-off results, closed-loop admissibility guarantees, Markov load convergence bounds, benchmark parameter identities, and source discrepancy counterexamples from `manuscript.tex` (`arXiv:2505.09030`, submitted `2025-05-13`).

- **Boundary of formalization**: Multi-year numerical experiments in the preprint—specifically the ERCOT 2012 day-ahead market simulation over 6–22 years (Section 3.3–3.4), the 25-year synthetic 657,000-step Markov load simulation (Section 4.3–4.5), and the plotted numerical curves in the figures and Table 1—depend on external empirical datasets and floating-point solvers not re-executed inside Lean. The underlying analytical identities (including the exact 2:1 daily approximate loss ratio between 4 and 2 cycles/day, exact stationary distribution of the 3-state Markov chain, discounted NPV monotonicity, and two-period cycling/idling witnesses) are verified formally.

All paper-specific declarations live under `namespace Papers.arxiv_2505_09030`, exported through [Papers/arxiv_2505_09030.lean](Papers/arxiv_2505_09030/).

## Modules & Section Correspondence

| Source Section (`manuscript.tex`) | Lean Module | Contents |
|:--- |:--- |:--- |
| Section 2 (§2.1–2.4, Cell aging model) | [CellAging.lean](Papers/arxiv_2505_09030/CellAging.lean) | Discrete cell dynamics, admissibility, normalized capacity loss, aging rate, end-of-life bounds, Suri et al. aging rate, convex Taylor approximation and error bounds, non-convexity of $u^{0.6}$, multi-cell pack scaling invariance, symmetric full-cycle throughput scaling. |
| Section 3 (§3.1–3.4, Arbitrage) | [Arbitrage.lean](Papers/arxiv_2505_09030/Arbitrage.lean) | Daily/total revenue and NPV functionals, greedy bounds, consistent-horizon convex arbitrage MPC, existence of minimizers, Pareto and Geoffrion proper efficiency characterization, monotone revenue/aging trade-offs, Topkis single-step monotonicity, zero-cycling idle thresholds, receding-horizon closed-loop admissibility, ERCOT 2012 benchmark constants and 2-period witnesses. |
| Section 4 (§4.1–4.5, Load smoothing) | [LoadSmoothing.lean](Papers/arxiv_2505_09030/LoadSmoothing.lean) | Net load and RMS difference, strictly convex load-smoothing MPC, existence and uniqueness of optimal plans, Pareto and Geoffrion efficiency, smoothness/aging trade-off monotonicity, closed-loop admissibility and net-load nonnegativity, 3-state Markov load transition matrix, primitivity, exponential convergence, and benchmark parameters. |
| §2.2, §2.4, §3.2, §4.2, §4.4 | [ErrataCounterexamples.lean](Papers/arxiv_2505_09030/ErrataCounterexamples.lean) | Formal Lean counterexamples on the paper's exact models verifying the four statement discrepancies cataloged in `## Formalization Notes`. |
| Umbrella re-export | [Papers/arxiv_2505_09030.lean](Papers/arxiv_2505_09030/) | Public re-export of all four modules. |

## Source Notes & Discrepancies

Four statement discrepancies in the compiled preprint are documented with explicit Lean counterexamples and amended formulations in `## Formalization Notes`.
