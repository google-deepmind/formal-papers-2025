# Formalization of `arXiv:2506.04554v1`: Non-linear Multi-objective Optimization with Probabilistic Branch and Bound

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Hao Huang and Zelda B. Zabinsky, *Non-linear Multi-objective Optimization with Probabilistic Branch and Bound* (`arXiv:2506.04554v1`, June 2025). All paper definitions, algorithms, lemmas, theorems, benchmark characterizations, and counterexamples are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, with zero external axiomatized megatheorems or `sorry`.

## Formalization Notes

The following mathematical statement boundaries occur in the compiled LaTeX source `MCDA-articleMOPBnB_FINAL.tex` (`arXiv:2506.04554v1`). Each entry below records the exact location, a minimal genuine-carrier counterexample in Lean 4 satisfying all standing assumptions of the preprint, and the sharp amended theorem proved under standard Lean axioms.

### 1. Remark 1 (`MCDA-articleMOPBnB_FINAL.tex:610--614`, Section 3): Strict Positivity of `y(\delta, S)` and `\epsilon > 0`

- **Source statement**: For any `0 < \delta < 1`, Remark 1 asserts that `\exists \epsilon > 0` satisfying `\sqrt{m \epsilon^2} = y(\delta, S)` and the coordinate-ball inclusion into the `\delta`-quantile level set `Q_\delta`.
- **Issue**: When the uniform probability of the zero-distance Pareto locus `\{x \in S : D(x) = 0\}` is at least `\delta`, the uniform quantile is `y(\delta, S) = 0`, so no strictly positive `\epsilon > 0` can solve `\sqrt{m \epsilon^2} = y(\delta, S)`.
- **Counterexample**: `Papers.arxiv_2506_04554.counterexample_remark1_zero_quantile` (`Papers/arxiv_2506_04554/Counterexamples.lean`) on `S = [0, 1] \subseteq MixedSpace 1 0` with `\delta = 1/2`, `m = 2`, and `f(u) = (\max(u - 1/2, 0), \max(u - 1/2, 0))`, where the Pareto set `[0, 1/2]` has measure `1/2 = \delta` and `qualityQuantile 1 0 S f (1 / 2) = 0`.
- **Formalization**: `qualityQuantile_pos_iff` (`0 < qualityQuantile n₁ n₂ S f δ ↔ (uniformOnSubregion n₁ n₂ S).real {x ∈ S | frontierDist S f x = 0} < δ`), `mem_highQualitySet_of_coord_lt`, and `remark1_exists_eps_of_pos_quantile` (`Papers/arxiv_2506_04554/Defs.lean`).

### 2. Theorem 1 (`MCDA-articleMOPBnB_FINAL.tex:645--651`, Section 3): Dominance Closure of `Q_\delta` (`m \ge 2`) and `MOPBnB(so)` Active Union (`K \ge 2`)

- **Source statement**: Theorem 1 asserts that for general multi-objective problems (`m \ge 1`), the unpruned union `S \setminus \bigcup_{k=1}^K \sigma_p^k` intersects `Q_\delta` (containing a point in `Q_\delta`) with probability at least `1 - \alpha`, reasoning that any sample Pareto-dominating a hit point `x \in Q_\delta` also lies in `Q_\delta`.
- **Issue**: First, for `m \ge 2` objectives without an ideal point, frontier Euclidean distance `D(x)` is not monotone under Pareto dominance `f(y) \le f(x)`: a sample `y \in S \setminus Q_\delta` can strictly Pareto-dominate every sample in a subregion containing `x \in Q_\delta` (causing that subregion to be pruned), without `y` itself lying in `Q_\delta`. Second, for `MOPBnB(so)`, pruned subregions can be reclassified as active at later iterations, so for `K \ge 2` the unpruned region is the step-`K` active union `\Sigma_{K+1}` (which contains `S \setminus \bigcup_{k=1}^K \sigma_p^k`, coinciding at `K = 1`).
- **Counterexample**: `Papers.arxiv_2506_04554.counterexample_theorem1_nonMonotone_frontierDist` (`Papers/arxiv_2506_04554/Counterexamples.lean`) on a 20-point domain in `MixedSpace 0 1` (`m = 2`, `B = 2`, `K = 1`, `\delta = 1/2`, `\alpha = 1/2`) partitioned into equal-measure subregions `\sigma_1 = \{0,\dots,9\}` and `\sigma_2 = \{10,\dots,19\}`, where points in `\sigma_2 \setminus Q_\delta` dominate `\{2,\dots,9\} \subseteq \sigma_1 = Q_\delta`, giving `Q_\delta`-retention probability `9 / 25 < 1 - \alpha`.
- **Formalization**: Unconditional `(1 - \alpha)` retention for `paretoDomClosure S f (highQualitySet ...)` (`theorem1_mopbnbWr_paretoDomClosure_ge`, `theorem1_mopbnbSo_paretoDomClosure_ge`), and exact `(1 - \alpha)` retention in `highQualitySet` under `IsDominanceClosedOn S f (highQualitySet ...)` (`theorem1_mopbnbWr_highQualitySet_ge`, `theorem1_mopbnbSo_highQualitySet_ge`), together with sufficient domain conditions `isDominanceClosedOn_highQualitySet_of_le_one` and `isDominanceClosedOn_highQualitySet_of_ideal_point` (`Papers/arxiv_2506_04554/FiniteTime.lean`).

### 3. Theorem 2 (`MCDA-articleMOPBnB_FINAL.tex:700--706`, Section 3): Indifference-Zone Calibration for Two-Stage Normal Noise

- **Source statement**: Theorem 2 asserts `(1 - \alpha)(1 - m \alpha)` retention of `Q_\delta` for `MOPBnB(wr)` under common-variance normal noise using two-stage sampling without an explicit indifference-zone margin `\Delta` separated from the objective gap between `Q_\delta` and `S \setminus Q_\delta` (nor explicit `r_0 \ge 2`, `B \ge 2` constraints).
- **Issue**: Without an indifference-zone threshold `\Delta > 0` below the dominance gap separating dominated samples from `Q_\delta` (or exact variance-free simultaneous confidence relative to the gap), no fixed two-stage parameters `(r_0, \Delta, h)` prevent mis-ranking when true objective differences are arbitrarily small (`0 < \eta \ll \Delta`), and a fixed common-variance estimator cannot guarantee bounded error probability uniformly over all `\sigma \ge 0` without two-stage sample-size scaling (Bechhofer--Dunnett--Sobel, 1954).
- **Counterexample**: `Papers.arxiv_2506_04554.counterexample_theorem2_zeroGap_twoStage` (`Papers/arxiv_2506_04554/Counterexamples.lean`) on `\{0, 1\} \subseteq MixedSpace 0 1` (`m = 1`, `B = 2`, `K = 1`, `\delta = 1/2`, `\alpha = 1/10`), showing that for any `r_0 \ge 2`, `\Delta > 0`, `h > 0`, there exists `\eta > 0` with `highQualitySet = \{0\}` dominance-closed yet retention probability strictly below `(1 - \alpha)(1 - m\alpha)`.
- **Formalization**: Unconditional `(K\Delta)`-relaxed dominance retention `theorem2_mopbnbWr_indifferenceRelaxed_ge` and exact `highQualitySet` retention `theorem2_mopbnbWr_highQualitySet_ge` under indifference-zone gap separation (proved automatically positive on finite or compact integer-bounded domains via `exists_pos_delta_highQualitySet_of_finite` and `exists_pos_delta_highQualitySet_of_isCompact_intDomain` in `Papers/arxiv_2506_04554/FiniteTime.lean`).

### 4. Theorem 3 (`MCDA-articleMOPBnB_FINAL.tex:826--831`, Section 3 & Appendix `1309--1394`): Objective Separation on `\overline{S \setminus \sigma}`, Uniform Consistency, and Non-Branchability

- **Source statement**: Theorem 3 asserts that if `\sigma` contains a Pareto-optimal solution `x \in S_E`, then under `MOPBnB(so)` with bounded unbiased noise and shrinking balls around `x`, `\mathrm{Pr}(\sigma \in \Sigma_k \text{ i.o.}) = 0` or `\sigma` eventually remains active.
- **Issue**: First, without objective separation `\forall y \in \overline{S \setminus \sigma},\; f(y) \neq f(x)` (which holds in particular if `x \in \mathrm{int}(\sigma)` and `f^{-1}(f(x)) \cap S = \{x\}`), a zero-mean noisy tie across `\sigma` and `S \setminus \sigma` can cause a sample outside `\sigma` to strictly dominate every sample inside `\sigma` infinitely often almost surely. Second, passing from `\sigma` not being pruned infinitely often (`theorem3_mopbnbSo_pruned_io_eq_zero`) to `\sigma \in \Sigma_k` eventually (`theorem3_mopbnbSo_eventually_unpruned`) requires `\sigma` not to be split away by branching (`¬ isBranchable σ`), and ensuring dominating samples elsewhere do not inaccurately dominate `\sigma` requires uniform sample-point ball consistency (`IsUniformShrinkingBallSchedule`) in addition to pointwise consistency at `x`.
- **Counterexample**: `Papers.arxiv_2506_04554.counterexample_theorem3_unseparated_pareto` (`Papers/arxiv_2506_04554/Counterexamples.lean`) on `S = \{0, 1\} \subseteq MixedSpace 0 1` with `f \equiv 0`, `r_k = 1/(k + 2)`, and centered Rademacher noise `\pm 1/2`, satisfying all continuity, uniform-sampling, bounded-noise, and shrinking-ball conditions while `\sigma_1 = \{0\}` enters the pruned list infinitely often with probability `1`.
- **Formalization**: `theorem3_mopbnbSo_pruned_io_eq_zero`, `theorem3_mopbnbSo_eventually_unpruned`, and `theorem3_mopbnbSo_eventually_unpruned_of_uniformSampling` (`Papers/arxiv_2506_04554/Asymptotic.lean`).

### 5. Theorem 4 (`MCDA-articleMOPBnB_FINAL.tex:859--865`, Section 3 & Appendix `1396--1434`): Quantile Positivity `y(\delta, S) > 0`

- **Source statement**: Theorem 4 concludes from shrinking active subregion diameters and Remark 1 that for every `0 < \delta < 1`, active subregions intersecting the Pareto set are eventually subsets of `Q_\delta` with probability `1`.
- **Issue**: As in Remark 1, when `y(\delta, S) = 0` (i.e., `\mathbb{P}(D(X) = 0) \ge \delta`), `Q_\delta` reduces to the Pareto set (modulo closure), and shrinking subregions containing an isolated Pareto-optimal point always contain non-Pareto points outside `Q_\delta` at every depth `k`.
- **Counterexample**: `Papers.arxiv_2506_04554.counterexample_theorem4_zero_quantile` (`Papers/arxiv_2506_04554/CounterexamplesAsymptotic.lean`) on `S = [0, 1] \subseteq MixedSpace 1 0` with `m = 2`, `\delta = 1/2`, contractive midpoint bisection (`B = 2`, `\theta = 1/2`), and `qualityQuantile 1 0 S f (1 / 2) = 0`, where the Pareto set is `\{1/5\} \cup [1/2, 1]` and the active dyadic interval containing `1/5` contains non-`Q_\delta` points at every `k \in \mathbb{N}` with probability `1`.
- **Formalization**: `theorem4_mopbnbSo_not_subset_io_eq_zero`, `theorem4_mopbnbSo_subset_highQualitySet_prob_one`, `theorem4_mopbnbSo_subset_highQualitySet_of_contractive`, and `mopbnbSo_subset_highQualitySet_of_zero_locus_lt_delta` (`Papers/arxiv_2506_04554/Asymptotic.lean`).

### 6. Section 4 (`MCDA-articleMOPBnB_FINAL.tex:922`, Appendix `1473--1479`): Pareto Set Domain of the Fonseca--Fleming Test Problem

- **Source statement**: In Section 4, prose accompanying the numerical benchmarks states that the Pareto optimal set of the 2-variable Fonseca--Fleming test function (defined in the Appendix) is `x_1 = x_2` for `x_1, x_2 \in [-1, 1]`.
- **Issue**: Under the explicit objective formula for the Fonseca--Fleming test function in the Appendix, `f_1(x) = 1 - \exp(-\sum_{i=1}^n (x_i - 1/\sqrt{n})^2)` and `f_2(x) = 1 - \exp(-\sum_{i=1}^n (x_i + 1/\sqrt{n})^2)` on `[-4, 4]^n`, the Pareto optimal set is the diagonal segment `x_1 = \dots = x_n = u` with `u \in [-1/\sqrt{n}, 1/\sqrt{n}]`; for `n = 2`, `1/\sqrt{2} < 1`, so `(1, 1)` (and `(u, u)` for `1/\sqrt{2} < |u| \le 1`) is strongly dominated by `(1/\sqrt{2}, 1/\sqrt{2})`.
- **Counterexample & Exact Characterization**: `paretoSet_fonsecaFlemingObj` and `not_mem_paretoSet_fonsecaFleming_two_ones` (`Papers/arxiv_2506_04554/Benchmarks.lean`).

## Source & Attribution

- **Title**: *Non-linear Multi-objective Optimization with Probabilistic Branch and Bound*
- **Author(s)**: Hao Huang, Zelda B. Zabinsky
- **Copyright**: Copyright © 2025 Hao Huang, Zelda B. Zabinsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.04554 (`arXiv:2506.04554v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

### Supporting `PaperLib` Library Additions

- `PaperLib/Statistics/Sequential/TwoStageNormal.lean`: Two-stage normal estimation and Bechhofer--Dunnett--Sobel indifference-zone ranking under unknown common variance (`stageOneSampleMean`, `pooledWeightedSampleVar`, `twoStageCriticalConst`, `twoStageRepCount`, `twoStageSampleMean`), simultaneous confidence bounds, indifference-zone ranking probability bounds, and fixed-sample impossibility sharpness.
- `PaperLib/Statistics/Nonparametric/ShrinkingBallConsistency.lean`: Uniform and pointwise almost-sure consistency of shrinking-ball local-average estimators (`openBallKernel`, `shrinkingBallCount`, `shrinkingBallEstimator`) on continuous functions under bounded centered observation noise and Borel--Cantelli ball-count schedules.

### Paper Formalization Modules (`Papers.arxiv_2506_04554`)

| Module | Contents & Correspondence (`arXiv:2506.04554v1`) |
| --- | --- |
| `Papers/arxiv_2506_04554/Defs.lean` | `MixedSpace n₁ n₂`, `mixedRefMeasure`, `uniformOnSubregion`, Weierstrass compactness/nonemptiness of `paretoSet`, `frontierDist`, `qualityQuantile`, `highQualitySet`, Remark 1 (`remark1_exists_eps_of_pos_quantile`), schedules, estimators, subregion transitions (`MOPBnB(wr)`, `MOPBnB(so)`), and Assumptions 1--4. |
| `Papers/arxiv_2506_04554/FiniteTime.lean` | Dominance closure (`paretoDomClosure`, `IsDominanceClosedOn`), Step-1 subregion hit bounds, deterministic finite-time retention (`theorem1_mopbnbWr_*`, `theorem1_mopbnbSo_*`), two-stage normal noisy retention (`theorem2_mopbnbWr_*`), and joint finite-time mixed-integer witness. |
| `Papers/arxiv_2506_04554/Asymptotic.lean` | Lemma 1 pointwise/uniform ball-estimator consistency (`lemma1_*`), Theorem 3 asymptotic non-pruning (`theorem3_mopbnbSo_*`), Theorem 4 asymptotic high-quality inclusion (`theorem4_mopbnbSo_*`), and joint asymptotic intended-domain witness. |
| `Papers/arxiv_2506_04554/Benchmarks.lean` | Deb performance metrics `metricM1`, `metricM2`, `metricM3`, exponential radius schedule `expBallRadius`, multiplicative noise wrapper `multNoisyObj`, and Pareto set/front characterizations for ZDT1, ZDT2, ZDT3, and Fonseca--Fleming. |
| `Papers/arxiv_2506_04554/Counterexamples.lean` | Genuine-carrier `MixedSpace` counterexamples showing necessity of the amended hypotheses in Remark 1 (`counterexample_remark1_zero_quantile`), Theorem 1 (`counterexample_theorem1_nonMonotone_frontierDist`), Theorem 2 (`counterexample_theorem2_zeroGap_twoStage`), and Theorem 3 (`counterexample_theorem3_unseparated_pareto`). |
| `Papers/arxiv_2506_04554/CounterexamplesAsymptotic.lean` | Contractive midpoint-bisection `MixedSpace` counterexample showing necessity of `0 < qualityQuantile` in Theorem 4 (`counterexample_theorem4_zero_quantile`). |
| `## Formalization Notes` | Mathematical notes on six statement boundaries in `arXiv:2506.04554v1` and their exact Lean repairs and counterexamples. |

## Scope

- **Scope**: Formalizes all mathematical definitions, algorithmic update rules, finite-time and asymptotic theorems, analytical test-problem properties (ZDT1--ZDT3, Fonseca--Fleming), and metric properties in `arXiv:2506.04554v1`. Empirical simulation tables, plots, and MATLAB runtime comparisons in Section 4 are computational experiments rather than mathematical theorems; their underlying performance metrics (`metricM1`--`metricM3`), parameter schedules (`expBallRadius`), and test functions are formalized, and explicit counterexamples clarify the exact boundary hypotheses of Remark 1, Theorems 1--4, and the Fonseca--Fleming prose range (see `## Formalization Notes`).
