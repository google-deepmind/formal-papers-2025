# Optimal Online Bookmaking for Any Number of Outcomes (`arXiv:2506.16253v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Hadar Tal and Oron Sabag, *"Optimal Online Bookmaking for Any Number of Outcomes"* (`arXiv:2506.16253v1`), placed inside `namespace Papers.arxiv_2506_16253`.

## Source & Attribution

- **Title**: *Optimal Online Bookmaking for Any Number of Outcomes*
- **Author(s)**: Hadar Tal, Oron Sabag
- **Copyright**: Copyright © 2025 Hadar Tal, Oron Sabag (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.16253 (`arXiv:2506.16253v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, theorems, lemmas, corollaries, and counterexamples verify strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms or external theorem postulates.

The formalization covers all mathematical definitions, lemmas, theorems, remarks, and algebraic complexity bounds in `main.tex` (`arXiv:2506.16253v1`) (modulo the external Turing/RAM runtime commentary noted below), including:
- The finite-horizon $K$-outcome minimax online bookmaking game ($L^\star_{T,K}$ and $L^\star_{H,K}(s)$) over the probability simplex $\Delta^{K-1}$ (`Convexity.StdSimplex`), with Berge's maximum theorem (`PaperLib.MeasureTheory.Constructions.BergeMaximum`), Stirling numbers (`PaperLib.Combinatorics.Enumerative.Stirling`), probabilists' Hermite polynomials (`TauCeti.RingTheory.Polynomial.Hermite.*`), and Airy asymptotics (`PaperLib.Analysis.SpecialFunctions.AiryAsymptotics`).
- **Theorem 9** (`\label{theorem:nash}`, `nash_equilibrium`) and **Lemma 10** (`\label{lemma:last_gamblers_bet}`, `last_gamblers_bet`): convexity and coordinate-wise monotonicity of the Bellman value function $\mathcal{V}_{H,K}(s)$, sufficiency of decisive gambler bets, existence and uniqueness of the equalizing action $r^\star \in \mathrm{Int}(\Delta^{K-1})$, and final-bet maximization.
- **Theorem 12** (`\label{theorem:characterization_of_bpf}`, `bellmanParetoFrontier_eq_image`, `opportunisticOptimalLoss_eq_largestRealRoot`): exact characterization of the Bellman-Pareto frontier $\mathfrak{P}_{H,K}$ and $L^\star_{H,K}(s) = \arg\max \mathrm{Roots}(\mathcal{F}_{H,s})$.
- **Theorem C** (`\label{theorem:optimal_bookmaking_algorithm}`, `optimal_bookmaking_algorithm`) and **Algorithm 1** (`\label{algo:optimal_bookmaking}`, `algoBookmakerStrategy`, `algoOddsSeq`): forward stateful optimal opportunistic bookmaking strategy and step-by-step agreement with `nashOptimalStrategy`.
- **Theorem A** (`\label{theorem:optimal_loss}`, `optimalBookmakingLoss_eq_largestRealRoot`): $L^\star_{T,K} = \arg\max\mathrm{Roots}(\mathcal{P}_{T,K})$, closed forms for $K = 2, 3$ (`optimalBookmakingLoss_two`, `optimalBookmakingLoss_three`), overround profitability (`overround_positive_profit_iff`), and vanishing excess overround $L^\star_{T,K}/T \to 1$ (`tendsto_optimalBookmakingLoss_div_atTop_one`).
- **Theorem B** (`\label{theorem:regret_factor}`, `tendsto_regret_div_sqrt`): Hermite scaling limit $\lim_{T\to\infty} R_{T,K}/\sqrt{T} = \beta_K$, explicit values for $K = 1..5$, two-sided Krasikov–Szegő bounds $A_K \le \beta_K \le B_K$ (`hermiteLargestRoot_bounds`), and $\beta_K = 2\sqrt{K} + o(\sqrt{K})$ (`isLittleO_hermiteLargestRoot_sub_two_mul_sqrt`).
- **Lemma 43** (`\label{lemma:simulating_bookmaker_m_times}`, `optimalBookmakingLoss_mul_le`), outcome monotonicity (`optimalBookmakingLoss_mono_outcomes`), and **Remark 2** (`\label{remark:opt_loss_grows_to_infinity_for_fixed_T}`, `tendsto_regret_div_sqrt_outcomes_atTop`): $\lim_{K\to\infty} R_{T,K}/\sqrt{T} = \infty$ for fixed $T \ge 1$.
- **Remarks 4, 5, 6, 44 and Lemma 45**: `PESP` reconstruction and exact quadratic per-step polynomial operation bounds (`pespDenomVal_eq_denomVal`, `perStepPolyOps_le_three_mul_sq`), explicit binary comparison against Bhatt et al. (2025) (`algoOddsSeq_four_two_decisive`, `bhattMixtureOdds_suboptimal_example`), and repaired $\varepsilon$-approximate root-finding Algorithm 3 (`repairedOracleStrategy_loss_le`).

Algorithmic Turing/RAM complexity commentary in the preprint concerning external subroutines (FFT polynomial multiplication in $O(K\log K)$, Newton–Raphson/Laguerre root-finding iterations in $O(K\log\varepsilon^{-1})$, and Monte Carlo simulation costs of Bhatt et al.) is outside this game-theoretic formalization; all algebraic recurrences, per-round arithmetic term bounds, comparison counterexamples, and approximate-oracle regret guarantees are proved directly. Three mathematical discrepancies in `arXiv:2506.16253v1` are recorded with compiling counterexamples and repaired statements in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents |
| :--- | :--- |
| [../arxiv-2506.16253.lean](Papers/arxiv_2506_16253/) | Top-level barrel re-exporting all 13 modules |
| [Defs.lean](Papers/arxiv_2506_16253/Defs.lean) | Simplices, vector operations, correspondences, Berge's maximum theorem, strategies, $L^\star_{H,K}(s)$ and $L^\star_{T,K}$ |
| [SymmetricPoly.lean](Papers/arxiv_2506_16253/SymmetricPoly.lean) | Falling/rising factorials, Stirling numbers, ESPs $\sigma_m(s)$, and `PESP` matrix recurrence |
| [CharacteristicPoly.lean](Papers/arxiv_2506_16253/CharacteristicPoly.lean) | Characteristic polynomials $\mathcal{D}_{H,K}, \mathcal{N}_{H,K}, \mathcal{F}_{H,s}, \mathcal{P}_{T,K}$, partial derivatives, positivity |
| [BellmanPareto.lean](Papers/arxiv_2506_16253/BellmanPareto.lean) | Bellman-Pareto frontier $\mathfrak{P}_{H,K}$, necessary constraints (Lemma 14), optimal odds validity, step invariance |
| [ValueFunction.lean](Papers/arxiv_2506_16253/ValueFunction.lean) | Bellman value function $\mathcal{V}_{H,K}(s)$, `EReal` boundary bridge, DP equivalence, translation, continuity |
| [NashEquilibrium.lean](Papers/arxiv_2506_16253/NashEquilibrium.lean) | Convexity and CWM of $\mathcal{V}_{H,K}$, Theorem 9 (`nash_equilibrium`), Lemma 10 (`last_gamblers_bet`) |
| [HermiteStirling.lean](Papers/arxiv_2506_16253/HermiteStirling.lean) | Probabilists' Hermite polynomials $\mathrm{He}_K$, Gaussian Rodrigues identity, Stirling codiagonals, Gould's identity |
| [HermiteRoots.lean](Papers/arxiv_2506_16253/HermiteRoots.lean) | Interlacing real roots of $\mathrm{He}_K$, $\beta_K$, $K = 1..5$ closed forms, root convergence for monic limits |
| [HermiteBounds.lean](Papers/arxiv_2506_16253/HermiteBounds.lean) | Two-sided Krasikov–Szegő bounds $A_K \le \beta_K \le B_K$ and $\beta_K = 2\sqrt{K} + o(\sqrt{K})$ |
| [RegretPoly.lean](Papers/arxiv_2506_16253/RegretPoly.lean) | $K = 1, 2, 3$ closed forms, shifted/scaled regret polynomials, $T^{-K/2}$ normalization, Hermite convergence |
| [OptimalLoss.lean](Papers/arxiv_2506_16253/OptimalLoss.lean) | Theorem 12, Algorithm 1 & Theorem C, Theorem A, Theorem B, Lemma 43, Remark 2, `(D.13)` counterexample |
| [AlgorithmComparison.lean](Papers/arxiv_2506_16253/AlgorithmComparison.lean) | `PESP` arithmetic bounds, Bhatt et al. (2025) comparison, `ApproxRootOracle`, printed Algorithm 3 counterexamples |
| [ApproximateBookmaking.lean](Papers/arxiv_2506_16253/ApproximateBookmaking.lean) | Repaired Algorithm 3 (`repairedOracleStrategy`), $2\varepsilon$-per-call and $2T\varepsilon$ regret bounds, non-vacuity witness |

## Selected Main Declarations (`namespace Papers.arxiv_2506_16253`)

- `nash_equilibrium`: Theorem 9 (decisive-gambler optimality and unique equalizing $r^\star \in \mathrm{Int}(\Delta^{K-1})$)
- `last_gamblers_bet`: Lemma 10 (final decisive bet determines the maximizing outcome)
- `bellmanParetoFrontier_eq_image`, `opportunisticOptimalLoss_eq_largestRealRoot`: Theorem 12
- `algoBookmakerStrategy`, `algoOddsSeq`, `optimal_bookmaking_algorithm`: Algorithm 1 and Theorem C
- `optimalBookmakingLoss_eq_largestRealRoot`, `optimalBookmakingLoss_two`, `optimalBookmakingLoss_three`: Theorem A and small-$K$ formulas
- `tendsto_regret_div_sqrt`, `hermiteLargestRoot_bounds`, `isLittleO_hermiteLargestRoot_sub_two_mul_sqrt`: Theorem B and Krasikov–Szegő bounds
- `optimalBookmakingLoss_mul_le`, `tendsto_regret_div_sqrt_outcomes_atTop`: Lemma 43 and Remark 2
- `pespDenomVal_eq_denomVal`, `perStepPolyOps_le_three_mul_sq`, `bhattMixtureOdds_suboptimal_example`: Remarks 4, 5, 44 and Lemma 45
- `repairedOracleStrategy_worstCaseOutcomePayout_lt`, `repairedOracleStrategy_loss_le`: Remark 6 and repaired Algorithm 3
- `approximate_bookmaking_nonvacuity_witness`: joint non-degenerate $T=3, K=3$ verification

## Formalization Notes

All references below are to the compiled LaTeX source `main.tex` (`arXiv:2506.16253v1`). Each statement discrepancy is witnessed by a compiling counterexample inside `Papers.arxiv_2506_16253` and paired with its repaired theorem under standard Lean axioms.

### 1. Missing $T^{-K/2}$ normalization factor in Appendix D.1, display `(D.8)`

- **Compiled location**: Appendix D.1, `main.tex:2728`.
- **Discrepancy**: Display `(D.8)` writes $\lim_{T\to\infty} \widetilde{\mathcal{P}}_{T,K}(x) = \mathrm{He}_K(x)$, omitting the factor $T^{-K/2}$. By `(D.6)` (`\label{eq:expnasion_of_betapoly}`, `main.tex:2700-2703`), $\widetilde{\mathcal{P}}_{T,K}(x)$ carries a leading $T^{K/2}$ factor and therefore diverges pointwise as $T \to \infty$ whenever $\mathrm{He}_K(x) \neq 0$. (For $T \ge 1$, multiplying by $T^{-K/2} > 0$ preserves real roots, so the root-convergence argument itself is unaffected.)
- **Counterexample**: [`unnormalized_scaledRegretPoly_diverges_example`](Papers/arxiv_2506_16253/RegretPoly.lean) shows that at $K = 2, x = 2$, $\widetilde{\mathcal{P}}_{T,2}(2) = 3T \to +\infty$ as $T \to \infty$ rather than converging to $\mathrm{He}_2(2) = 3$.
- **Repair**: [`normalizedScaledRegretPoly`](Papers/arxiv_2506_16253/RegretPoly.lean) defines $T^{-K/2}\widetilde{\mathcal{P}}_{T,K}(x)$, and [`tendsto_normalizedScaledRegretPoly_eval`](Papers/arxiv_2506_16253/RegretPoly.lean), [`realRoots_normalizedScaledRegretPoly`](Papers/arxiv_2506_16253/RegretPoly.lean), and [`tendsto_largestRealRoot_scaledRegretPoly`](Papers/arxiv_2506_16253/RegretPoly.lean) complete the Hermite convergence proof.

### 2. Over-quantified intermediate bound in Appendix D.2, display `(D.13)`

- **Compiled location**: Appendix D.2, `main.tex:2865-2868`.
- **Discrepancy**: In the proof of Remark 2, the text writes that Krasikov's Hermite-root lower bound implies $\exists m \in \mathbb{N}_+$ such that $\forall K \in \mathbb{N}_+$, $\beta_{m\widehat{T}, K} \ge \sqrt{K}$. However, for every $T \ge 1$, $R_{T,1} = 0$ and $R_{T,2} = \sqrt{T}$, giving $\beta_{m\widehat{T}, 1} = 0 < 1 = \sqrt{1}$ and $\beta_{m\widehat{T}, 2} = 1 < \sqrt{2}$ regardless of $\widehat{T}$ and $m$. (For the contradiction in Remark 2, restricting the bound to large $K$, or using the direct bound $R_{T,K} \ge K - 1$, suffices.)
- **Counterexample**: [`lower_bound_on_redundancy_counterexample`](Papers/arxiv_2506_16253/OptimalLoss.lean) proves that for all $\widehat{T} \ge 1$ and $m \ge 1$, both $R_{m\widehat{T},1}/\sqrt{m\widehat{T}} < \sqrt{1}$ and $R_{m\widehat{T},2}/\sqrt{m\widehat{T}} < \sqrt{2}$.
- **Repair**: Remark 2 is proved unconditionally in [`regret_ge_sub_one`](Papers/arxiv_2506_16253/OptimalLoss.lean) ($R_{T,K} \ge K - 1$ for $T, K \ge 1$) and [`tendsto_regret_div_sqrt_outcomes_atTop`](Papers/arxiv_2506_16253/OptimalLoss.lean) ($\lim_{K\to\infty} R_{T,K}/\sqrt{T} = \infty$ for fixed $T \ge 1$).

### 3. In-place state mutation in printed Algorithm 3, Appendix D.6

- **Compiled location**: Appendix D.6, `main.tex:3233, 3245, 3251`.
- **Discrepancy**: The printed pseudocode mutates the state vector $s$ in-place by adding $\varepsilon\mathbf{1}_K$ both at initialization ($s \gets \varepsilon\mathbf{1}_K$, line 3233) and on every non-decisive step ($s \gets s + \varepsilon\mathbf{1}_K$, line 3245), before computing the residual vector $v \gets L\mathbf{1}_K - s$ (line 3251). Subtracting the shifted $s$ shifts $v$ downward by $\varepsilon\mathbf{1}_K$ relative to the true remaining loss margin $L\mathbf{1}_K - s_{\mathrm{true}}$, whereas the proof (`main.tex:3280-3341`) analyzes querying $\mathbf{O}_\varepsilon(\mathcal{F}_{H, s_{\mathrm{true}} + \varepsilon\mathbf{1}_K})$ without adding $\varepsilon\mathbf{1}_K$ to the state $s_{\mathrm{true}}$ used in $v \gets L\mathbf{1}_K - s_{\mathrm{true}}$.
- **Counterexamples** (`AlgorithmComparison.lean`):
  - [`printedOracleBookmaking_exceeds_bound`](Papers/arxiv_2506_16253/AlgorithmComparison.lean): at $T = 2, K = 2$ against decisive bets $q = (\mathbf{e}_0, \mathbf{e}_1)$ (zero non-decisive rounds), valid $\varepsilon$-approximate oracles exist for $\varepsilon = 1/10$ (incurring worst-case payout strictly above $L^\star_{2,2} + 0$) and for $\varepsilon = 5/2$ (yielding payout $22 > L^\star_{2,2} + 2T\varepsilon = 12 + \sqrt{2}$).
  - [`printedOracleBookmaking_leaves_simplex`](Papers/arxiv_2506_16253/AlgorithmComparison.lean): at $T = 2, K = 2, \varepsilon = 3$, a valid oracle response $L_1 = 4$ produces $v = (-1, 1)$ and raw weights $r = (1, -1)$ with $\|r\|_1 = 2$, yielding $\ell_1$-normalized output $r_2 = r / \|r\|_1 = (1/2, -1/2) \notin \Delta^1$ (`-1/2 < 0`).
- **Repair**: [`repairedOracleStep`](Papers/arxiv_2506_16253/ApproximateBookmaking.lean), [`repairedOracleOddsSeq`](Papers/arxiv_2506_16253/ApproximateBookmaking.lean), and [`repairedOracleStrategy`](Papers/arxiv_2506_16253/ApproximateBookmaking.lean) pass $s + \varepsilon\mathbf{1}_K$ only to the oracle query while preserving the true committed-payout state $s$, restoring interior-simplex validity ([`oddsSeq_repairedOracleStrategy_eq`](Papers/arxiv_2506_16253/ApproximateBookmaking.lean)), the sharp $< 2\varepsilon$-per-call bound ([`repairedOracleStrategy_worstCaseOutcomePayout_lt`](Papers/arxiv_2506_16253/ApproximateBookmaking.lean)), the non-decisive subgame bound ([`repairedOracleAuxStrategy_nondecisive_subgame_bound`](Papers/arxiv_2506_16253/ApproximateBookmaking.lean)), and `strategyLoss 0 (repairedOracleStrategy T hT hK O) ≤ optimalBookmakingLoss T K + 2 * T * ε` ([`repairedOracleStrategy_loss_le`](Papers/arxiv_2506_16253/ApproximateBookmaking.lean)).
