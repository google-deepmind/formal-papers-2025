# Robust Optimality of Bundling Goods Beyond Finite Variance (`arXiv:2510.04343v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled LaTeX source `Main.tex` (`arXiv:2510.04343v2`). Each note documents a mathematical discrepancy under the paper's standing assumptions, records the compiling Lean counterexample inside `namespace Papers.arxiv_2510_04343`, and gives the sharp amended statement proved in this repository.

### 1. Upper-Tail Partial Expectation Supremum (`Lemma `, `Main.tex:556-563`)

- **Printed statement**: For fixed $t \ge \mu + d/2$,
  $$\sup_{\mathbb{P} \in \mathcal{P}(\mu, d)} \mathbb{E}_{\mathbb{P}}[X \cdot \mathbf{1}_{\ge t}(X)] = \frac{d}{2(t - \mu)}\mu + \frac{d}{2}.$$
- **Note**: When $0 < d < 2\mu$ and $\mu + d/2 \le t < \tau_2 := \mu + \frac{d\mu}{2\mu - d}$, the candidate two-point mass $1 - \alpha = \frac{d}{2(t - \mu)}$ gives $\alpha < \frac{d}{2\mu}$, which places the lower support atom $x(\alpha) = \mu - \frac{d}{2\alpha} < 0$ outside $[0, \infty)$. Over nonnegative random variables, the true supremum on $[\mu + d/2, \tau_2)$ is $\mu < \frac{d}{2(t - \mu)}\mu + \frac{d}{2}$.
- **Formalized counterexample & repair** (`MaximinBundling.lean`):
  - `erratum_prop_tails` proves that for $0 < d < 2\mu$ and $\mu + d/2 \le t < \tau_2$, the supremum over `ProbabilityTheory.meanMadAmbiguitySet μ d` equals $\mu$ and is strictly less than $\frac{d}{2(t-\mu)}\mu + \frac{d}{2}$.
  - `erratum_prop_tails_at_witness` instantiates $(\mu, d, t) = (1, 1, 7/4)$, where $\mu + d/2 = 3/2 < 7/4 = t$, the true supremum is $1$, and the printed expression equals $7/6$.
  - `sup_tail_expectation_eq` establishes the sharp formula $\min\left\{\mu,\, \frac{d}{2(t - \mu)}\mu + \frac{d}{2}\right\}$ for all $t > \mu$, and `sup_tail_expectation_eq_of_ge_tau2` shows equality with the printed expression holds on $t \ge \tau_2$ (which covers the application in Proposition ).

### 2. Boundary $d = \mu$ in Two-Point i.i.d. Minimax Lower Bound (`Proposition `, `Main.tex:842-850`, `\eqref{eq:asymptotic_p_main}`)

- **Printed statement**: Stated for $\mu \le d < 2\mu$, claiming that for i.i.d. $X_1, \dots, X_m$ drawn from $\mathcal{P}_2(\mu, d)$, the asymptotic minimax deterministic bundling revenue (and general deterministic mechanism revenue) is at least $\mu - d/2 + \xi$ for some $\xi(\mu, d) > 0$. (Line 861 of the proof remarks that $\mu < d < 2\mu$ is assumed in the argument.)
- **Note**: At the boundary $d = \mu$ (for every $\mu > 0$), choosing the sequence $\alpha(m) = 1 - m^{-2}$ yields normalized bundling revenue whose supremum converges to $\mu/2 = \mu - d/2$ as $m \to \infty$, so no positive slack $\xi > 0$ holds at $d = \mu$.
- **Formalized counterexample & repair** (`AppendixTwoPointMinimax.lean`):
  - `tendsto_sup_bundlingRevenue_counterexample_at_eq` proves that `iidTwoPointProd m μ μ (1 - m⁻²)` belongs to `iidTwoPointProdSet m μ μ` for $m \ge 2$ and its normalized bundling supremum tends to $\mu / 2$.
  - `erratum_cor_asymptotic_minmax_at_eq` and `erratum_cor_asymptotic_minmax_at_one` (for $(\mu, d) = (1, 1)$) prove $\neg\,\exists \xi > 0$ satisfying the asymptotic lower bound at $d = \mu$.
  - `exists_gap_iidTwoPointMinimaxBundling` and `exists_gap_iidTwoPointMinimaxDet` prove the intended strict positive slack $\xi > 0$ on the open regime $0 < \mu < d < 2\mu$.

### 3. Case 3 Second Branch and $d = 0$ in Exact-MAD Inner Regret (`Lemma `, `Main.tex:1003-1013`, `\eqref{eq:sup_ar2}`)

- **Printed statement**: For $p \in [\mu, \tau_2]$, Case 3 prints $\max\{(\mu - d/2)\frac{p}{\mu},\, \mu - p + \frac{dp}{2\mu}\}$, and at $d = 0$ the second and third branches both include $p = \mu$ and evaluate to $\mu$.
- **Discrepancies**:
  1. For $\mu < d < 2\mu$ and $p \in [\mu, \tau_2]$, in Scenario 3e ($t > \tau_2$) the dual objective $\frac{d(t - p)}{2(t - \mu)}$ has derivative $\frac{d(p - \mu)}{2(t - \mu)^2} \ge 0$, so it increases toward $\lim_{t \to \infty} \frac{d(t - p)}{2(t - \mu)} = \frac{d}{2}$ rather than decreasing to $\mu - p + \frac{dp}{2\mu}$. Thus the true second branch in Case 3 is $\frac{d}{2}$ (achieved asymptotically by `twoPointRightMeasure μ d y` as $y \to \infty$). When $0 < d \le \mu$, $\frac{d}{2} \le (\mu - \frac{d}{2})\frac{p}{\mu}$ so `\eqref{eq:sup_ar2}` remains numerically exact; when $\mu < d < 2\mu$ and $\mu < p < \frac{d\mu}{2\mu - d}$, the printed maximum is strictly smaller than $\frac{d}{2}$.
  2. When $d = 0$, $\mathcal{P}(\mu, 0) = \{\delta_\mu\}$, so at $p = \mu$ the worst-case regret is $0$ rather than $\mu$.
- **Formalized counterexamples & repair** (`SingleGoodRegretInner.lean`):
  - `erratum_lem_sup_ar_case3_gap` proves that for $\mu < d < 2\mu$ and $\mu < p < \tau_2$, the printed Case 3 formula is strictly less than `singleGoodMaxRegret μ d p` if and only if $p < \frac{d\mu}{2\mu - d}$.
  - `erratum_lem_sup_ar_at_witness` instantiates $(\mu, d, p) = (1, 3/2, 2)$, where the printed formula equals $1/2$ while `singleGoodMaxRegret 1 (3/2) 2 = 3/4`.
  - `erratum_sup_singleGoodRegret_at_zero_mad` establishes `singleGoodMaxRegret μ 0 μ = 0 ≠ μ`.
  - `sup_singleGoodRegret_eq`, `sup_singleGoodRegret_eq_paper_of_le`, and `sup_singleGoodRegret_zero_mad` give the exact formula for all $0 < d < 2\mu$, confirm `\eqref{eq:sup_ar2}` on $0 < d \le \mu$, and treat $d = 0$ cleanly.

### 4. Least-Minimizer Tie-Breaking in `Proposition ` (`Main.tex:804-813`, `\eqref{eq:regret_price}`)

- **Printed statement**: Section 7 (`Main.tex:802`) specifies choosing the smallest optimal price when indifferent, and `\eqref{eq:regret_price}` prints $p^*_{ar} = \mu \cdot \frac{\mu}{2\mu - d}$ for $d \in [\mu, 2\mu)$.
- **Note**: Using the amended Case 3 inner supremum $\max\{(\mu - d/2)\frac{p}{\mu}, \frac{d}{2}\}$ from Item 3, for $\mu \le d < 2\mu$ the optimal worst-case regret is $\frac{d}{2}$ and the set of all optimal prices is the closed interval $[\mu, \frac{d\mu}{2\mu - d}]$. Hence $\mu \cdot \frac{\mu}{2\mu - d}$ (`singleGoodPaperRegretPrice`) is indeed an optimal minimizer (`singleGoodMaxRegret_at_paperPrice`), and satisfies `singleGoodOptCRPrice < singleGoodPaperRegretPrice`, leaving `Proposition ` intact for either convention; however, under the smallest-minimizer rule, the least minimizer on $(\mu, 2\mu)$ is $\mu$ rather than $\mu \cdot \frac{\mu}{2\mu - d}$.
- **Formalized comparison & repair** (`SingleGoodPrices.lean`):
  - `singleGoodMaxRegret_eq_opt_iff_of_mu_le` characterizes the exact optimal price set `Set.Icc μ (d * μ / (2 * μ - d))`.
  - `singleGoodOptRegretPrice_isLeast` proves `singleGoodOptRegretPrice μ d = μ` is the least minimizer for $\mu < d < 2\mu$, and `singleGoodOptRegretPrice_lt_singleGoodPaperRegretPrice` proves strict inequality against the printed formula.

### 5. Upper-Bounded Inner Regret at $d = 0$ and Scenario 2c Dual Multiplier (`Lemma `, `Main.tex:1214-1260`)

- **Printed statement & proof**: Lemma  is stated for $0 \le \bar{d} < 2\mu$, where the middle/third branches give $\mu$ at $p = \mu$ when $\bar{d} = 0$. In the proof of Scenario 2c (`Main.tex:1260`, $p \in [\mu - \bar{d}/2, \mu)$ and $t \in (\mu, \mu + \frac{\bar{d}\mu}{2\mu - \bar{d}}]$), the dual choice is written as $\lambda_0 = 0, \lambda_1 = \frac{t - p}{2(t - \mu)}, \lambda_2 = 0$.
- **Discrepancies**:
  1. At $\bar{d} = 0$ and $p = \mu$, $\mathcal{P}(\mu, \le 0) = \{\delta_\mu\}$ yields worst-case regret $0 \ne \mu$.
  2. In Scenario 2c, the printed linear dual multiplier $\lambda_1 = \frac{t - p}{2(t - \mu)}$ violates dual feasibility $\lambda_1 t \ge t - p$ whenever $t > 2\mu$ (which occurs inside $(\mu, \mu + \frac{\bar{d}\mu}{2\mu - \bar{d}}]$ whenever $\frac{2}{3}\mu < \bar{d} < 2\mu$, for example at the interior Case 2 witness $(\mu, \bar{d}, p, t) = (1, 3/2, 1/2, 3)$, where $\mu - \bar{d}/2 = 1/4 \le 1/2 = p < 1 = \mu < 3 = t \le 4$ and $\lambda_1 = 5/8$ gives $\lambda_1 t = 15/8 < 5/2 = t - p$) and produces dual objective $\lambda_1 \mu \ne (t - p)\frac{\mu}{t}$ for all $t \ne 2\mu$.
- **Formalized counterexamples & repair** (`SingleGoodRegretUpperInner.lean`, `SingleGoodDualEnvelope.lean`):
  - `erratum_sup_singleGoodRegretUpper_at_zero_mad` establishes `singleGoodMaxRegretUpper μ 0 μ = 0 ≠ μ`, and `sup_singleGoodRegretUpper_zero_mad` gives the exact $\bar{d} = 0$ formula.
  - `erratum_lem_sup_ar2_scenario2c_dual` formalizes the interior Case 2 witness $(\mu, \bar{d}, p, t) = (1, 3/2, 1/2, 3)$ showing $\lambda_1 = 5/8$, $\lambda_1 t < t - p$, and $\lambda_1 \mu \ne (t - p)\frac{\mu}{t}$.
  - Replacing $\lambda_1$ with $\frac{t - p}{t}$ via `dual_bound_linear_upper` repairs Scenario 2c and proves `sup_singleGoodRegretUpper_eq` for all $0 < \bar{d} < 2\mu$.

### 6. Cubic Root Typo in Proof of `Proposition ` (`Main.tex:825`)

- **Printed proof**: The roots of $h(d) = 2\mu(2\mu + d)^2 - d(6\mu - d)^2$ are listed as $d_1 = (6 - 4\sqrt{2})\mu$, $d_2 = 2\mu$, and $d_3 = (6 + 2\sqrt{2})\mu$.
- **Note**: The third root is $(6 + 4\sqrt{2})\mu$; at $\mu = 1$ and $d_3 = 6 + 2\sqrt{2}$, $h(d_3) = 96 + 48\sqrt{2} \ne 0$. Because only the interval $(d_1, d_2)$ enters the proof of `Proposition `, `singleGood_prices_strict_lt` is unaffected.
- **Formalized witness** (`SingleGoodPrices.lean`):
  - `erratum_price_cubic_roots` proves both the exact factorization `-(d - (6 - 4√2)μ)(d - 2μ)(d - (6 + 4√2)μ)` and the nonzero evaluation at `(μ, d₃) = (1, 6 + 2√2)`.

## Source & Attribution

- **Title**: *Robust Optimality of Bundling Goods Beyond Finite Variance*
- **Author(s)**: Tim S. G. van Eck, Pieter Kleer, Johan S. H. van Leeuwaarden
- **Copyright**: Copyright © 2026 Tim S. G. van Eck, Pieter Kleer, Johan S. H. van Leeuwaarden (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.04343 (`arXiv:2510.04343v2`); arXiv cs.GT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the compiled mathematical results of `Main.tex` (`arXiv:2510.04343v2`) in Lean 4 inside `namespace Papers.arxiv_2510_04343`, re-exported via `Papers/arxiv_2510_04343.lean`.

- **Coverage**: All 17 compiled definitions, lemmas, propositions, and theorems in `Main.tex` (Sections 2–7 and Appendices A–C) are formalized and proved faithfully. The PDF figures (`Figures/3_prices_MAD_hard_constraint.pdf` and `Figures/Scenario_1a.pdf`–`Figures/Scenario_3c.pdf`) are illustrative plots of the exact formulas and primal-dual scenarios formalized in `SingleGoodPrices.lean` and `SingleGoodRegretInner.lean`.
- **Statement and boundary notes**: Six compiled statement/formula/boundary discrepancies in `arXiv:2510.04343v2`—each accompanied by a compiling Lean witness and the sharp amended statement—are documented in `## Formalization Notes`.

## Module Map

### Reusable Foundation (`PaperLib`)

Built on `Mathlib`, `TauCeti.Probability.StochasticOrder`, `PaperLib.Probability.PopoviciuVariance`, and `PaperLib.Probability.Concentration.Cantelli`:

- `PaperLib/Probability/Concentration/MeanMadAmbiguity.lean`: exact and upper-bounded mean–MAD ambiguity sets (`ProbabilityTheory.meanMadAmbiguitySet`, `ProbabilityTheory.meanMadUpperAmbiguitySet`), dispersion bound $d < 2\mu$, two-point extremal measure family (`ProbabilityTheory.twoPointMeanMadMeasure`), nonemptiness characterization $0 \le d < 2\mu$, and sharp upper-tail partial expectation bounds.
- `PaperLib/Probability/Concentration/MeanMadSum.lean`: Cantelli/Chebyshev lower-tail inequalities for independent $L^2$ sums, upper-truncated conditioned measures (`ProbabilityTheory.condIioMeasure`) and first-order stochastic dominance on finite products via quantile couplings, and the one-sided mean–MAD product concentration inequality (`ProbabilityTheory.measureReal_sum_ge_of_mem_meanMad`).

### Paper Formalization (`Papers/arxiv_2510_04343/`)

- `Papers/arxiv_2510_04343.lean`: root umbrella module exporting all 14 submodules below.
- `Model.lean` (Sections 2.1–2.2, 3.2): direct mechanisms (`DirectMechanism`), buyer utility, IC/IR/truthfulness/determinism predicates, grand-bundling and separate posted-price mechanisms, mean–MAD product ambiguity sets (`meanMadProdSet`), `expectedRevenue`, `bundlingRevenue`, full-information benchmark `optRevenue`, and the IR upper bound `optRevenue_le_mul_mean`.
- `BenchmarkAndBinomial.lean` (Sections 2.2, 3.1, 6.1): separate posted-pricing lower bound, positive lower bound on `optRevenue`, exact binomial sum law for i.i.d. two-point mean–MAD laws (`iidTwoPointProd_sum_eq_binomial`), and the asymptotically optimal bundling price sequence `optPriceStar`.
- `MaximinBundling.lean` (Sections 3.1, 5): normalized maximin/minimax objectives, one-sided Chebyshev lemma (`chebyshev_sum_le`), repaired upper-tail expectation supremum (`sup_tail_expectation_eq`, `erratum_prop_tails`), one-sided concentration bound (`inf_bundling_tail_prob_ge`), sharp finite-$m$ upper bound `μ - d / 2`, and `tendsto_maximinBundlingRevenue`.
- `MinimaxDistribution.lean` (Sections 2.2, 3.1, 4): `minimaxRevenue`, equivalence with `sInf` of normalized `optRevenue`, and the $(N + 1)$-point adversarial distribution family `wcdProbMeasure` / `wcdProdMeasure`.
- `MinimaxRevenue.lean` (Sections 3.1, 4): weak duality hierarchy, coordinatewise allocation monotonicity (`wcd_alloc_monotonicity`), payment recursion, `minimaxRevenue_limsup_le`, and convergence of general/deterministic maximin and minimax revenue objectives to `μ - d / 2` (`tendsto_minimaxRevenue`, `tendsto_maximinRevenue`, `tendsto_minimaxBundlingRevenue`, `tendsto_maximinDeterministicRevenue`).
- `AppendixTwoPointMinimax.lean` (Appendix A): i.i.d. two-point product minimax objectives (`iidTwoPointMinimaxBundling`, `iidTwoPointMinimaxDet`), strict asymptotic gap `μ - d / 2 + ξ` for `0 < μ < d < 2 * μ` (`exists_gap_iidTwoPointMinimaxBundling`, `exists_gap_iidTwoPointMinimaxDet`), and boundary counterexample at $d = \mu$ (`erratum_cor_asymptotic_minmax_at_eq`).
- `PriceAlignment.lean` (Sections 3.2, 6): robust competitive ratio (`maximinRatio`) and absolute regret (`minimaxRegret`) under deterministic grand bundling, full-information truthful benchmark remarks (`sup_truthfulRatio_eq_one`, `inf_truthfulRegret_eq_zero`), asymptotic convergence (`tendsto_maximinRatio`, `tendsto_minimaxRegret`), and the unified bundling price theorem (`unified_bundling_price_asymptotic`).
- `SingleGoodBasic.lean` (Section 7, Appendix B.1): single-good full-information optimum `singleGoodOpt`, uniform bounds, and primal two- and three-point mean–MAD distributions (`twoPointLeftMeasure`, `twoPointRightMeasure`, `threePointLeftMeasure`, `threePointRightMeasure`).
- `SingleGoodDualEnvelope.lean` (Appendices B.2, C): general piecewise-linear convex majorant dual envelope theorems (`dual_envelope_piecewise_exact`, `dual_envelope_piecewise_upper`) and nine specialized dual bounds.
- `SingleGoodRevenue.lean` (Section 7): single-good worst-case expected revenue inner infimum, `singleGoodOptRevPrice`, `sup_inf_singleGoodRev_eq`, and uniqueness.
- `SingleGoodCompetitiveRatio.lean` (Section 7): single-good worst-case competitive ratio inner infimum, `singleGoodOptCRPrice`, `sup_inf_singleGoodCR_eq`, and uniqueness.
- `SingleGoodRegretInner.lean` (Appendix B.2): exact-MAD inner worst-case single-good absolute regret (`sup_singleGoodRegret_eq`, `sup_singleGoodRegret_eq_paper_of_le`, `sup_singleGoodRegret_zero_mad`) and Case 3 / $d = 0$ counterexamples.
- `SingleGoodRegretUpperInner.lean` (Appendix C): upper-bounded MAD inner worst-case single-good absolute regret (`sup_singleGoodRegretUpper_eq`, `sup_singleGoodRegretUpper_zero_mad`) and Scenario 2c dual witness.
- `SingleGoodPrices.lean` (Sections 3.2, 7, Appendices B.3, C): outer minimax regret solutions (`inf_sup_singleGoodRegret_eq`, `inf_sup_singleGoodRegretUpper_eq`), complete optimal price-set characterizations, zero worst-case revenue/ratio at $p^*_{ar}$ for $(3 - \sqrt{5})\mu \le d < 2\mu$, strict single-good price ordering (`singleGood_prices_strict_lt`), and corrected cubic roots (`erratum_price_cubic_roots`).

## Source Correspondence

| Source label (`Main.tex`) | Primary Lean declaration(s) |
|:--- |:--- |
| Sec. 2.1–2.2 (`sec:md`, `sec:robust_design`) | `DirectMechanism`, `IsTruthful`, `IsDeterministic`, `meanMadProdSet`, `expectedRevenue`, `bundlingRevenue`, `optRevenue` |
| `\eqref{eq:sum_Xi}` | `iidTwoPointProd_sum_eq_binomial` |
| Theorem  (`\eqref{eq:bound}`) | `minimaxRevenue_limsup_le`, `tendsto_minimaxRevenue` |
| Theorem  (, `\eqref{eq:mu-d/2}`) | `optPriceStar`, `tendsto_inf_bundlingRevenue_optPriceStar_div`, `tendsto_maximinBundlingRevenue` |
| Theorem  | `unified_bundling_price_asymptotic` |
| Proposition  | `singleGood_prices_strict_lt`, `singleGoodOptRevPrice_lt_singleGoodOptCRPrice`, `singleGoodOptCRPrice_lt_singleGoodOptRegretPrice` |
| Lemma  | `wcd_alloc_monotonicity` |
| Lemma  | `chebyshev_sum_le` |
| Proposition  (`\eqref{eq:concentration}`) | `bundling_tail_prob_ge`, `inf_bundling_tail_prob_ge` |
| Lemma  | `sup_tail_expectation_eq`, `sup_tail_expectation_eq_of_ge_tau2` |
| Proposition  (`\eqref{eq:ratio_m}`) | `tendsto_inf_ratio_optPriceStar`, `tendsto_maximinRatio` |
| Proposition  (`\eqref{eq:regret_m}`) | `tendsto_sup_regret_optPriceStar`, `tendsto_minimaxRegret` |
| Proposition  (`\eqref{eq:regret_price}`) | `inf_sup_singleGoodRegret_eq`, `singleGoodOptRegretPrice_isLeast`, `singleGoodMaxRegret_at_paperPrice` |
| Proposition  (`\eqref{eq:asymptotic_p_main}`) | `exists_gap_iidTwoPointMinimaxBundling`, `exists_gap_iidTwoPointMinimaxDet` |
| Definition  | `twoPointLeftMeasure`, `twoPointRightMeasure` |
| Definition  | `threePointLeftMeasure`, `threePointRightMeasure` |
| Lemma  (`\eqref{eq:sup_ar2}`) | `sup_singleGoodRegret_eq`, `sup_singleGoodRegret_eq_paper_of_le`, `sup_singleGoodRegret_zero_mad` |
| Lemma  | `sup_singleGoodRegretUpper_eq`, `sup_singleGoodRegretUpper_zero_mad` |
| Appendix C Proposition (`\eqref{eq:regret_price2}`) | `inf_sup_singleGoodRegretUpper_eq`, `singleGoodOptRegretUpperPrice_isLeast` |
