# Minimal Shortfall Strategies for Liquidation of a Basket of Stocks using Reinforcement Learning

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Moustapha Pemy and Na Zhang, *Minimal Shortfall Strategies for Liquidation of a Basket of Stocks using Reinforcement Learning* (`arXiv:2502.07868v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record five minor statement and typographical discrepancies in the compiled source `LiquidationBasketofStocks.tex` (`arXiv:2502.07868v1`), together with the corresponding repairs formalized in `Papers/arxiv_2502_07868/` and compiling counterexamples in `Papers/arxiv_2502_07868/Errata.lean`.

1. **Double summation index in the multi-asset price and tracking-error dynamics (`\label{dynamics}`, line 185; `\label{error dynamics}`, lines 431–432)**
   - **Source text**: Writes the diffusion term for stock $i$ as $\sqrt{\tau}\sum_{i,j=1}^n \sigma_{ij}\xi_{j,k} S_{i,k}$ (summing over both $i$ and $j$ even though $i$ is fixed on the left-hand side $S_{i,k+1}$).
   - **Formalization**: Sum over $j = 1, \dots, n$ only: $\sqrt{\tau}\sum_{j=1}^n \sigma_{ij}\xi_{j,k} S_{i,k}$ (`priceStep` in `TradingModel.lean`, `trackingErrorStep` in `ShortfallExecution.lean`).
   - **Counterexample**: `erratum_double_sum_priceStep_ne` (`Errata.lean`).

2. **Omitted time-step factor $\tau$ in the tracking-error drift (`\label{error dynamics}`, line 432)**
   - **Source text**: Expanding $x_{i,k+1} = S_{i,k+1} - \bar{s}_i$ via $S_{i,k} = x_{i,k} + \bar{s}_i$ drops the factor $\tau$ in $+\bar{s}_i(f_i(a_{i,k}) + \mu_i)$.
   - **Formalization**: Include the factor $\tau$, giving $+\tau \bar{s}_i(f_i(a_{i,k}) + \mu_i)$ (`trackingErrorStep` and `trackingError_recurrence` in `ShortfallExecution.lean`).
   - **Counterexample**: `erratum_omitted_tau_trackingError_ne` (`Errata.lean`).

3. **Final-time index $x_{i,k}$ vs summand index $x_{i,j}$ in expected shortfall (`\label{shortfalli_trackingerror}`, line 440)**
   - **Source text**: Rewrites equation (4) (`F_{i,k} = \sum_{j=1}^k \mathbb{E}[a_{i,j}(S_{i,j} - \bar{s}_i)]`) as $F_{i,k} = \sum_{j=1}^k \mathbb{E}[a_{i,j} x_{i,k}]$ with $x_{i,k}$ instead of $x_{i,j}$.
   - **Formalization**: Evaluate the tracking error at the trade index $j$: $F_{i,k} = \sum_{j=1}^k \mathbb{E}[a_{i,j} x_{i,j}]$ (`stockExpectedShortfall_eq_trackingError` in `ShortfallExecution.lean`).
   - **Counterexample**: `erratum_shortfall_index_ne` (`Errata.lean`).

4. **Cumulative shortfall stabilization $F_n = F_K$ vs $F_n = 0$ after liquidation (Proof of Theorem 3.2, line 594)**
   - **Source text**: States that once liquidation finishes after step $K$, $F_n = 0$ for all $n > K$. Under equation (4), $F_n$ is a cumulative sum up to time $n$, so $F_n = F_K$ is constant (and hence uniformly bounded) for $n > K$, whereas the single-period shortfall increment $F_n - F_{n-1}$ vanishes for $n > K$. (Similarly, the step size $1/k$ in Theorem 3.2, line 577, is indexed from $k \ge 1$, i.e., $1/(k+1)$ for $k \in \mathbb{N}$.)
   - **Formalization**: Prove both vanishing of single-period increments $F_n - F_{n-1} = 0$, stabilization $F_n = F_K$ for $n > K$, and uniform boundedness of $(F_k)_{k \in \mathbb{N}}$ (`basketExpectedShortfall_increment_eq_zero_of_vanish` and `exists_bound_basketExpectedShortfall_of_vanish` in `ShortfallExecution.lean`), and use step size $1 / (k + 1)$ (`minimal_shortfall_actor_critic_convergence` in `Convergence.lean`).
   - **Counterexample**: `erratum_cumulative_shortfall_nonzero_after_horizon` (`Errata.lean`).

5. **Off-diagonal entry asymmetry in the printed 6-stock covariance matrix (Section 5, lines 653–659)**
   - **Source text**: In the $6 \times 6$ matrix $(\sigma_{ij})_{1 \le i,j \le 6}$, entry $(2, 5)$ is printed as $-0.012 \times 10^{-8}$ whereas entry $(5, 2)$ is printed as $-0.12 \times 10^{-8}$.
   - **Formalization**: Formalize the printed matrix verbatim (`sixStockCov` in `TradingModel.lean`) without assuming symmetry where symmetry is not required.
   - **Counterexample**: `erratum_sixStockCov_not_symmetric` (`Errata.lean`).

## Source & Attribution

- **Title**: *Minimal Shortfall Strategies for Liquidation of a Basket of Stocks using Reinforcement Learning*
- **Author(s)**: Moustapha Pemy, Na Zhang
- **Copyright**: Copyright © 2025 Moustapha Pemy, Na Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.07868 (`arXiv:2502.07868v1`); arXiv q-fin.TR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations reside in `namespace Papers.arxiv_2502_07868` and are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Multi-asset trading model & VWAP benchmarks** (`TradingModel.lean`): discrete-time correlated multi-stock price dynamics, linear market impact $f_i(x) = \lambda_i x$ with $\lambda_i \in (-1, 1)$, finitely supported admissible liquidation policies (`Definition 2.1(1)`), market and trader volume-weighted average prices (`Definition 2.1(2)`), convex-hull bounds, and the 6-stock empirical calibration (`AAPL`, `GOOG`, `IBM`, `T`, `VZ`, `XOM`) from Section 5.
- **Minimal shortfall execution & dynamic programming** (`ShortfallExecution.lean`): individual and basket expected shortfall, arrival-price tracking error recurrence, eventual stabilization and uniform boundedness of shortfall when trading finishes in finite time, finite- and infinite-horizon $Q$-functions (`Definition 3.1`), geometric convergence as $p \to \infty$, and Bellman dynamic programming equations.
- **Policy gradient, compatible approximation & Boltzmann policy bounds** (`PolicyGradient.lean`): finite discounted MDP value, state-action value, and discounted state-visitation functionals, the Policy Gradient Theorem, mean-squared critic error and Compatible Function Approximation Theorem, Boltzmann (Gibbs) softmax policy, compatible linear critic, and uniform first- and second-derivative bounds.
- **Actor-critic convergence & algorithm step** (`Convergence.lean`): global Lipschitz continuity of the Boltzmann policy gradient, smooth gradient ascent convergence under diminishing step sizes, convergence of the compatible actor-critic policy gradient iteration (`Theorem 3.2`), the mini-batch replay-buffer update with periodic target-network synchronization (`Algorithm 1`), and constructive non-vacuity witness verification.
- **Source statement notes** (`Errata.lean`, `## Formalization Notes`): compiling counterexamples on genuine carriers for five minor typographical and indexing discrepancies in `arXiv:2502.07868v1` (empirical numerical plots in Figures 1–3 are out of scope for formal theorem proving, while the calibrated model parameters from Section 5 are formalized in `TradingModel.lean`).

## Module Map

- `Papers/arxiv_2502_07868.lean`: root module importing all five leaf modules below.
- `Papers/arxiv_2502_07868/TradingModel.lean`: basket price parameters, discrete-time price dynamics, admissible policies, market/trader VWAP, and 6-stock calibration.
- `Papers/arxiv_2502_07868/ShortfallExecution.lean`: expected shortfall, tracking error recurrence, eventual boundedness under finite liquidation, and finite/infinite-horizon Bellman equations.
- `Papers/arxiv_2502_07868/PolicyGradient.lean`: discounted MDP functionals, Policy Gradient Theorem, compatible function approximation, and Boltzmann softmax derivative bounds.
- `Papers/arxiv_2502_07868/Convergence.lean`: Lipschitz policy gradient, smooth gradient ascent convergence, actor-critic convergence (`Theorem 3.2`), Algorithm 1 step, and non-vacuity witness.
- `Papers/arxiv_2502_07868/Errata.lean`: compiling counterexamples for the five discrepancies recorded in `## Formalization Notes`.
