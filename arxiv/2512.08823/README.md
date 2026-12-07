# Formalization of *Point and interval estimators of a changepoint in stochastical dominance between two distributions*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Notes below refer strictly to active compiled lines of `stoch_dominance.tex` (arXiv:`2512.08823v1`, submitted 2025-12-09, updated 2025-12-10; `%\end{document}` at line 287 is commented out, so Appendices A–C on lines 289–477 are compiled).

### 1. Proof of Lemma 2.1 — unguarded rearrangement of z-score inequality (`stoch_dominance.tex`, lines 120–121)

- **Source text**: In the proof of Lemma 2.1 (referred to as Lemma 1 in Section 3 prose), lines 120–121 state that $(A - \mu_2)/\sigma_2 \le (A - \mu_1)/\sigma_1$ "can be rewritten as $A \le \mu_2 + (\mu_1 - \mu_2)/(1 - \sigma_1/\sigma_2)$."
- **Note**: Multiplying through by $1 - \sigma_1/\sigma_2$ preserves the inequality direction only when $\sigma_1 > \sigma_2$; when $\sigma_1 = \sigma_2$ the denominator vanishes, and when $\sigma_1 < \sigma_2$ the inequality reverses to $A \ge \mu_2 + (\mu_1 - \mu_2)/(1 - \sigma_1/\sigma_2)$. Notice that the formal statements of Lemma 2.1(1)–(3) on lines 112–116 themselves already carry the correct directional inequalities.
- **Lean counterexample**: `Papers.arxiv_2512_08823.erratum_lemma1_proof_zscore_counterexample` in [`Papers/arxiv_2512_08823/BootstrapAndSimulation.lean`](Papers/arxiv_2512_08823/BootstrapAndSimulation.lean) instantiates the paper's own Section 2 normal distributions $N(1, 1)$ and $N(1, 2^2)$ ($\mu_1 = 1, \sigma_1 = 1, \mu_2 = 1, \sigma_2 = 2$, changepoint $\mathsf{A} = 1$) and proves that at $A = 2$, $(2 - 1)/2 \le (2 - 1)/1$ and $P(N(1,1) > 2) < P(N(1, 4) > 2)$ hold while $2 \le 1$ is false, whereas at $A = 0$, $0 \le 1$ holds while $(0 - 1)/2 \le (0 - 1)/1$ fails and $P(N(1, 4) > 0) < P(N(1, 1) > 0)$.
- **Amended formalization**: `Papers.arxiv_2512_08823.locationScale_zscore_le_iff_of_gt` ($\sigma_2 < \sigma_1$) and `Papers.arxiv_2512_08823.locationScale_zscore_le_iff_of_lt` ($\sigma_1 < \sigma_2$) in [`Papers/arxiv_2512_08823/StochasticDominance.lean`](Papers/arxiv_2512_08823/StochasticDominance.lean), combined in `Papers.arxiv_2512_08823.erratum_lemma1_proof_repair` in [`Papers/arxiv_2512_08823/BootstrapAndSimulation.lean`](Papers/arxiv_2512_08823/BootstrapAndSimulation.lean).

### 2. Parameter-grid cardinality in Section 4.1 (`stoch_dominance.tex`, line 182 vs Table 1, lines 195–204)

- **Source text**: Line 182 states "Overall, we considered 600 combinations of parameters," referencing Table 1 (lines 185–208). (Separately, line 246 mentions $\sigma_C = 0.3$ in the coverage discussion, whereas Table 1 lists $\sigma_C \in \{0.2, 0.5, 1, 1.5, 2\}$.)
- **Note**: Table 1 lists 6 values of $n$, 1 value of $\mu_C$, 4 values of $\Delta$, 5 values of $\sigma_C$, and 4 values of $\alpha$, yielding $6 \times 1 \times 4 \times 5 \times 4 = 480$ combinations rather than $600$.
- **Lean verification**: `Papers.arxiv_2512_08823.erratum_table1_count_mismatch` (`Papers.arxiv_2512_08823.table1CombinationCount_eq`) in [`Papers/arxiv_2512_08823/BootstrapAndSimulation.lean`](Papers/arxiv_2512_08823/BootstrapAndSimulation.lean) proves `480 ≠ 600` directly from the Table 1 parameter lists.

### 3. Truncation order `k_max = max(n - 2, 500)` in Appendices A and B (`stoch_dominance.tex`, lines 305 and 370)

- **Source text**: Line 305 (Appendix A) and line 370 (Appendix B) write $k = k_{\max} = \max(n - 2, 500)$ for $n \in \{20, 50, 100, 250, 500, 1000\}$.
- **Note**: This contradicts Section 4.1 line 174 ($k_{\max} = \min(n - 2, 500)$) and violates the Section 3 integrability condition $k < n_2 - 1$ (line 149) for $n \in \{20, 50, 100, 250\}$, since $\max(n - 2, 500) = 500 \ge n - 1$.
- **Lean counterexample**: `Papers.arxiv_2512_08823.erratum_appendix_kmax_nonintegrable_counterexample` in [`Papers/arxiv_2512_08823/BootstrapAndSimulation.lean`](Papers/arxiv_2512_08823/BootstrapAndSimulation.lean) proves for $n = 20$ under the Table 1 normal product model `twoSampleNormalProdMeasure 20 20 2 (3 / 10) 1 1` that with $k_{\text{bad}} = \max(20 - 2, 500) = 500$, the 500th SD-ratio power $(s_1 / s_2)^{500}$, the series scale estimator $\hat{\Sigma}_{500}$, and the changepoint estimator $\hat{\mathsf{A}}_{500}$ all fail to be integrable (`¬ Integrable`).
- **Amended formalization**: `Papers.arxiv_2512_08823.erratum_appendix_kmax_repair` in [`Papers/arxiv_2512_08823/BootstrapAndSimulation.lean`](Papers/arxiv_2512_08823/BootstrapAndSimulation.lean) shows that `Papers.arxiv_2512_08823.simKMax n = min (n - 2) 500` gives $k_{\max} = 18 < 19$ for $n = 20$, where `seriesChangepointEstimator 18` is integrable with exact finite expectation and bias.

## Source & Attribution

- **Title**: *Point and interval estimators of a changepoint in stochastical dominance between two distributions*
- **Authors**: Elena Kulinskaya and David C. Hoaglin
- **Source**: https://arxiv.org/abs/2512.08823 (`arXiv:2512.08823v1`, submitted 2025-12-09, updated 2025-12-10; compiled from `stoch_dominance.tex`)
- **Copyright**: Copyright © 2025 Elena Kulinskaya and David C. Hoaglin, retained under the source license.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/ (legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided without warranties (Section 5 of CC BY 4.0).
- **Modifications & Adaptation**: These Lean 4 modules, and `README.md` are an AI-generated formalization adapted from the source preprint. No endorsement by the original authors is implied.

## Scope & Formalization Summary

All formalizable mathematical definitions, lemmas, distributional identities, integrability criteria, expectation and bias formulas, finite-variance thresholds, parametric bootstrap Markov kernels, quantile confidence-interval properties, and simulation-design bounds in Sections 1–4 and compiled Appendices A–C of `stoch_dominance.tex` (where `%\end{document}` at line 287 is commented out, leaving Appendices A–C active in the compiled document) are proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with every declaration placed inside `namespace Papers.arxiv_2512_08823`.

- **Outside formal proof scope**: Section 4.1 (line 172) reports 18 pre-tabulated 3-decimal 5% and 1% $F$-test critical values (`0.596`–`0.890` and `0.473`–`0.848`), and Section 4.2 and Appendices A–C report empirical Monte Carlo bias percentages, bootstrap coverage rates, relative-width plots, and simulated quantiles generated externally in R; those numerical critical-value approximations and empirical simulation runs and figures are not verified or executed inside Lean, whereas the exact underlying F-distribution reductions, parametric bootstrap Markov kernel, `Measure.quantile` confidence intervals, relative-width identities, and Table 1 parameter bounds are formalized.
- **Statement & proof discrepancies**: Three discrepancies in the compiled preprint—an unguarded inequality inversion in the proof of Lemma 2.1 (lines 120–121), a parameter-grid count of `600` at line 182 versus the `480` combinations listed in Table 1 (lines 195–204), and `k_max = max(n - 2, 500)` in Appendices A and B (lines 305, 370) versus `min(n - 2, 500)` at line 174—have verified Lean counterexamples and adjusted formulations documented in [Formalization Notes](#formalization-notes).

## Source-to-Module Mapping

| Source location | Topic | Lean module |
|:--- |:--- |:--- |
| Reusable probability prerequisite | Real-power moments `M_{m,n}(q)`, half-integer moments, `HasLaw` transfers, and pole non-integrability of `(1 - c √F)⁻¹` | `PaperLib.Probability.Moments.FisherSnedecor` |
| Sections 1–2 (Eq. (2.1), Lemma 2.1, line 126) | Pooled variance, SMD, first-order and interval stochastic dominance, location-scale changepoint `A`, Lemma 2.1, and normal examples | [`Papers/arxiv_2512_08823/StochasticDominance.lean`](Papers/arxiv_2512_08823/StochasticDominance.lean) |
| Section 3 (lines 133–145) | Two-sample Cochran independence of `(X̄₁, X̄₂)` from `s₁ / s₂`, F-law of variance ratio, and canonical product measure | [`Papers/arxiv_2512_08823/VarianceRatio.lean`](Papers/arxiv_2512_08823/VarianceRatio.lean) |
| Section 3 (Eqs. (3.1)–(3.4), lines 133–162) | Plug-in non-integrability, moments `M_{j/2}`, truncated series estimators `Σ̂_k` and `Â_k`, bias, and `2k < n₂ - 1` variance threshold | [`Papers/arxiv_2512_08823/ChangepointEstimator.lean`](Papers/arxiv_2512_08823/ChangepointEstimator.lean) |
| Section 4 & Appendices A–C (Table 1, lines 162–477) | First simulation F-reduction, parametric bootstrap Markov kernel, quantile CIs, relative half-widths, Table 1 bounds, joint witness, and formalization notes disproofs/repairs | [`Papers/arxiv_2512_08823/BootstrapAndSimulation.lean`](Papers/arxiv_2512_08823/BootstrapAndSimulation.lean) |
| Umbrella export | Public re-export of all four paper modules | [`Papers/arxiv_2512_08823.lean`](Papers/arxiv_2512_08823/) |
