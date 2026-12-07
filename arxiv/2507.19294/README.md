# Formalization of *A Better Linear Unbiased Estimator for Averages over Discrete Structures* (`arXiv:2507.19294v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record a minor algebraic discrepancy identified while formalizing Bastiaan J. Braams, *A Better Linear Unbiased Estimator for Averages over Discrete Structures* (`arXiv:2507.19294v1`, `main.tex`).

### 1. Exponent in the second-derivative factorization of $\eta(t) = (1 - e^{-t})^{-1}$ (`main.tex`, line 168)

- **Source location**: `main.tex` (`arXiv:2507.19294v1`), line 168 (inline equation in the discussion of the $N \to \infty$ limit function $\eta(t) = 1/(1 - e^{-t})$).
- **Published statement**: The paper writes
  $$t^2 (t^2 \eta'(t))' = t^3 e^{-t} (1 - e^{-t}) (2 + t) \left(e^{-t} - \frac{1 - t/2}{1 + t/2}\right).$$
- **Note**: Differentiating $-t^2 \eta'(t) = t^2 e^{-t} (1 - e^{-t})^{-2}$ yields
  $$(t^2 \eta'(t))' = -\frac{t e^{-t} \left((2 - t)(1 - e^{-t}) + 2 t e^{-t}\right)}{(1 - e^{-t})^3} = \frac{t e^{-t} (1 + t/2)}{(1 - e^{-t})^3} (2 + t) \left(e^{-t} - \frac{1 - t/2}{1 + t/2}\right),$$
  so the factor $(1 - e^{-t})$ in the displayed product should have exponent $-3$ rather than $+1$:
  $$t^2 (t^2 \eta'(t))' = t^3 e^{-t} (1 - e^{-t})^{-3} (2 + t) \left(e^{-t} - \frac{1 - t/2}{1 + t/2}\right).$$
  Note that the finite-$N$ analogue in `eq:psipp` (`main.tex`, lines 177–183) has the exact denominator exponent via the product $\psi(t) (-\psi'(t)) (1 - t/N)^{-1} = N^{-1} (1 - t/N)^{N-2} (1 - (1 - t/N)^N)^{-3}$.
- **Impact on downstream results**: None. For every $t > 0$, both $(1 - e^{-t})$ and $(1 - e^{-t})^{-3}$ are strictly positive, so the paper's sign conclusion $0 < t^2 (t^2 \eta'(t))'$ for $t > 0$ (`main.tex`, line 173) holds verbatim.
- **Formalization**:
  - Corrected identity: `Papers.arxiv_2507_19294.sq_mul_deriv_sq_mul_deriv_iterLimitEta_corrected` in `Papers/arxiv_2507_19294/AuxFunctions.lean`.
  - Explicit counterexample to the literal line-168 equality (witnessed at $t = 1 > 0$): `Papers.arxiv_2507_19294.exists_counterexample_eta_paper_formula` in `Papers/arxiv_2507_19294/AuxFunctions.lean`.

## Source & Attribution

- **Title**: *A Better Linear Unbiased Estimator for Averages over Discrete Structures*
- **Author**: Bastiaan J. Braams
- **Copyright**: Copyright © 2025 Bastiaan J. Braams (retained by the author under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2507.19294> (`arXiv:2507.19294v1`, arXiv `math.ST`, 2025-07-25; TeX source in `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The original paper and this adapted formalization are provided "as is", without warranties or conditions of any kind, either express or implied (see Section 5 of the CC BY 4.0 legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2507_19294.lean` and `Papers/arxiv_2507_19294/*.lean`) and its accompanying documentation (`README.md`) are an AI-generated adaptation of `arXiv:2507.19294v1`, translating and proving the mathematical definitions, lemmas, and theorems of `main.tex` in Lean 4 inside `namespace Papers.arxiv_2507_19294`. No endorsement by or affiliation with the original author is implied.

## Overview & Scope

This formalization covers the complete mathematical content of `arXiv:2507.19294v1` (`main.tex`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Inclusion-probability Horvitz–Thompson estimator** (`Defs.lean`): Given a finite discrete state space $D$ with unnormalized nonnegative weights $p : D \to \mathbb{R}$, total mass $Z = \sum_{i \in D} p(i)$, and $N$ independent multinomial draws yielding count vector $c : D \to \mathbb{N}$ and sampled subset $S = \{i \in D \mid 1 \le c(i)\}$ of cardinality $M = |S|$, the inclusion probabilities $q(i) = 1 - (1 - p(i)/Z)^N$ define the Horvitz–Thompson weights $w(i) = p(i)/q(i)$ for $i \in S$ ($0$ otherwise) and the linear estimator $\widehat{f}_{\mathrm{HT}} = Z^{-1} \sum_{i \in S} w(i) f(i)$.
2. **Self-consistent normalization equation $Z = \phi(Z)$** (`AuxFunctions.lean`, `Normalization.lean`): When $Z$ is unknown, the normalization equation $Z = \phi(Z) := \sum_{i \in S} p(i) / (1 - (1 - p(i)/Z)^N)$ is analyzed across all regimes:
   - Degenerate regimes ($N = 0$, $N = 1$, $M = 1$ with monotone Picard convergence, $M = N$ with divergence to $+\infty$ and convergence to BLUE, and concentrated mass $P(S) = Z$ as $N \to \infty$).
   - Interior regime ($2 \le M < N$): strict monotonicity ($0 < \phi'(Z)$), strict convexity ($0 < \phi''(Z)$), asymptotic slope $\phi(Z)/Z \to M/N < 1$ as $Z \to \infty$, strict contraction on $[P(S), \infty)$, existence and uniqueness of the fixed point $Z^* > P(S)$, Good–Turing initializer bounds ($P(S) \le Z_{\mathrm{GT}} = P(S)/(1 - M'/N)$ when $M' < N$), global monotone convergence of Picard iteration, Newton's method, and the secant method, and a concrete non-vacuity witness (`exists_interior_normalization_witness`).
3. **Moments, covariances, survey-sampling bridge, and variance dominance** (`Moments.lean`, `SurveyBridge.lean`): Under the multinomial law `samplingLaw` (built on `TauCeti.Probability.multinomialMeasure` and `Convexity.StdSimplex`), both the classical BLUE estimator $N^{-1} \sum_{i} c(i) f(i)$ and the proposed estimator are proved unbiased and identified with the canonical `PaperLib.Statistics.SurveySampling` Horvitz–Thompson API (`ProbabilityTheory.inclusionProb`, `ProbabilityTheory.secondOrderInclusionProb`, `ProbabilityTheory.horvitzThompsonEst`). Their closed-form covariance matrices (`eq:covblue` and `eq:covnew`) and general-observable quadratic-form variances are derived, Loewner positive-semidefinite dominance on constant observables is refuted ($M \ge 2$, $N \ge 2$), pointwise diagonal variance dominance $\mathrm{Var}(w(i)/Z) \le \mathrm{Var}(c(i)/N)$ (strict for $2 \le N$ and $0 < p(i) < Z$) is established alongside small-mass asymptotic equivalence, large-mass exponential variance decay, large-$N$ zero-variance convergence, and bijection invariance ("only the density of states matters"). The synthetic Fortran numerical test section (`main.tex`, lines 275–287) contains no additional theorem statements; its density-of-states invariance and telescoping Lomax finite-difference weights (`lomaxCdf`, `lomaxBinMass`) are formalized alongside a concrete non-vacuity witness (`exists_sampling_moment_witness`).

## Module Structure

| Module | Source correspondence (`main.tex`) | Key declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2507_19294.lean` | Root export module | Re-exports all five submodules |
| `Papers/arxiv_2507_19294/Defs.lean` | Lines 62–198 (`eq:avf`, `eq:itz`) | `totalMass`, `subsetMass`, `weightedAvg`, `sampledSet`, `sampledCard`, `singletonCount`, `inclusionProb`, `htWeight`, `blueEstimator`, `htEstimator`, `normIterMap`, `iterAuxPsi`, `iterLimitEta`, `goodTuringMissingMass`, `goodTuringInitialZ` |
| `Papers/arxiv_2507_19294/AuxFunctions.lean` | Lines 159–188 (`eq:psipp`) | `iterLimitEta_pos`, `exp_neg_sub_pade_pos`, `sq_mul_deriv_sq_mul_deriv_iterLimitEta_corrected`, `exists_counterexample_eta_paper_formula`, `sq_mul_deriv_sq_mul_deriv_iterAuxPsi`, `one_sub_div_pow_sub_pade_pos`, `deriv_sq_mul_deriv_iterAuxPsi_pos`, `neg_sq_mul_deriv_iterAuxPsi_lt_one` |
| `Papers/arxiv_2507_19294/Normalization.lean` | Lines 119–198 | `normIterMap_one_trial`, `normIterMap_singleton_unique_fixedPt`, `tendsto_normIterMap_div_atTop`, `deriv_normIterMap_pos`, `deriv_deriv_normIterMap_pos`, `existsUnique_fixedPt_normIterMap`, `tendsto_iterate_normIterMap`, `tendsto_iterate_normIterMap_goodTuring`, `tendsto_iterate_newtonStep`, `tendsto_secantSeq`, `tendsto_iterate_normIterMap_singleton`, `tendsto_htEstimator_atTop_trials_of_full_support`, `exists_interior_normalization_witness` |
| `Papers/arxiv_2507_19294/Moments.lean` | Lines 199–279 (`eq:covblue`, `eq:covnew`) | `samplingLaw`, `sum_multinomialWeight_eq_totalMass_pow`, `integral_blueEstimator_samplingLaw`, `cov_count_div_samplingLaw`, `integral_htEstimator_samplingLaw`, `cov_htWeight_div_samplingLaw`, `not_htCovEntry_psd_le_blueCovEntry`, `htCovEntry_diag_le_blueCovEntry_diag`, `htCovEntry_diag_lt_blueCovEntry_diag`, `tendsto_htCovEntry_diag_div_blueCovEntry_diag_nhdsWithin_zero`, `htCovEntry_diag_le_exp_bound`, `htEstimator_equiv` |
| `Papers/arxiv_2507_19294/SurveyBridge.lean` | Lines 80–91, 221–281 | `inclusionProb_eq_surveySampling`, `secondOrderInclusionProb_eq_surveySampling`, `htEstimator_eq_surveySampling`, `variance_blueEstimator_eq`, `variance_htEstimator_eq`, `tendsto_htCovEntry_diag_atTop`, `tendsto_variance_htEstimator_atTop`, `variance_htEstimator_eq_zero_of_singleton_support`, `lomaxCdf`, `lomaxBinMass`, `sum_lomaxBinMass`, `lomaxBinMass_pos`, `exists_sampling_moment_witness` |
