# Sparse Random Matrices for Dimensionality Reduction (`arXiv:2512.23756`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of the mathematical definitions, lemmas, and theorems in Pierre Mackenzie, *Sparse Random Matrices for Dimensionality Reduction* (`arXiv:2512.23756`), verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on top of `Mathlib`, `TauCeti`, and `CslibFrontier`.

## Source & Attribution

- **Title**: *Sparse Random Matrices for Dimensionality Reduction*
- **Author(s)**: Pierre Mackenzie
- **Copyright**: Copyright © 2025 Pierre Mackenzie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.23756 (`arXiv:2512.23756v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All 12 mathematical definitions, lemmas, and theorems in Sections 1 and 2 of `main.tex` are formalized without `sorry`, together with the zero-distortion remark on 1-sparse unit vectors in Section 3 (`main.tex:507`), literal-logarithm corollaries for $\delta \in (0, 1/2]$, and concrete non-degenerate joint-hypothesis witnesses. Section 3 (`Experiments`, `main.tex:466-527`) consists of empirical Monte Carlo distortion plots and contains no additional theorems beyond that 1-sparse property.

All declarations live in `namespace Papers.arxiv_2512_23756` and are re-exported by `Papers/arxiv_2512_23756.lean`.

## Module Overview

- `Papers/arxiv_2512_23756/Preliminaries.lean` — Section 1.2 (`sec:preliminaries`): Markov's inequality, Frobenius and Euclidean operator norms, and the $L^t$ moment form of the Hanson–Wright inequality (`thm:hanson-wright`) derived from the exponential tail inequality in `TauCeti.Probability.Moments.HansonWright`.
- `Papers/arxiv_2512_23756/StandardJL.lean` — Section 2.1 (`sec:standard_jl`): JL guarantee predicate (`eq:jl_guarantees`), i.i.d. random matrix measures, chi-squared two-sided concentration, Distributional JL (`lemma:distributional_jl`), and the Standard Gaussian JL transform (`thm:jl`).
- `Papers/arxiv_2512_23756/SparseJL.lean` — Section 2.2 (`sec:achlioptas`): Achlioptas discrete $\pm 1$ (`eq:binarycoins`, recalling `TauCeti.Probability.rademacherMeasure`) and sparse $\pm\sqrt{3} / 0$ (`eq:sparsebinarycoins`) distributions, even-moment Gaussian comparison (`eq:even_moment_comparison`), exponential-square and fourth-moment row bounds (`lemma:binary_coins_moment_bounds`), Sparse JL (`thm:jl_binary_coins`), and a bridge to `CslibFrontier.Probability.JohnsonLindenstrauss`.
- `Papers/arxiv_2512_23756/SparserJL.lean` — Section 2.3 (`sec:sparser`): Kane–Nelson graph construction (`def:graph_construction`), quadratic-form identity $\|R v\|_2^2 - 1 = \sigma^\top A \sigma$, 1-sparse zero-distortion property (`main.tex:507`), hypergeometric upper-tail Chernoff bound via `TauCeti.Probability.Distributions.Hypergeometric`, Collision Bound (`lemma:collision_bound`), Frobenius and operator norm bounds on the block-diagonal collision matrix (`lemma:norm_bounds`), and the Sparser JL theorem (`thm:sparser_jl`).
- `Papers/arxiv_2512_23756/Examples.lean` — Literal `log (1 / δ)` / `log (d / δ)` corollaries on $\delta \in (0, 1/2]$ and concrete non-degenerate joint-hypothesis witnesses for all headline theorems.

## Statement Correspondence

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2512_23756.*`) | Notes |
| :--- | :--- | :--- |
| Markov Inequality (`L71-76`) | `markov_inequality` | Derived from `MeasureTheory.mul_meas_ge_le_integral_of_nonneg` |
| Frobenius Norm (`L79-84`) | `frobeniusNorm`, `frobeniusNorm_sq`, `frobeniusNorm_eq_norm` | Standard $\sqrt{\sum_{i,j} A_{i,j}^2}$ on `Matrix ι ι ℝ` |
| Operator Norm (`L87-92`) | `operatorNorm`, `operatorNorm_eq_sSup` | Operator norm of `Matrix.toEuclideanLin A`, equal to $\sup_{\|x\|_2 = 1} \|Ax\|_2$ |
| Hanson–Wright Inequality (`thm:hanson-wright`, `L96-102`) | `hanson_wright_moment_bound`, `hanson_wright_inequality` | Proved unconditionally for all square matrices $B$ and $t \ge 2$ via `TauCeti.Probability.Moments.HansonWright` |
| JL Transform (`thm:jl`, `eq:jl_guarantees`, `L115-123`) | `SatisfiesJLGuarantee`, `gaussianJLMeasure`, `johnson_lindenstrauss_gaussian_of_le`, `johnson_lindenstrauss_gaussian` | Explicit threshold $k \ge 32 \log n / \varepsilon^2$ and asymptotic $O(\varepsilon^{-2} \log n)$ form ($n \ge 2$) |
| Distributional JL (`lemma:distributional_jl`, `L137-142`) | `chiSquaredMeasure_tail_le`, `distributional_jl_tail`, `distributional_jl`, `distributional_jl_le_half` | Two-sided $\chi^2_k$ tail bound $2\exp(-k\varepsilon^2/8)$; $O(\varepsilon^{-2}\log(2/\delta))$ for all $\delta \in (0,1)$ and $O(\varepsilon^{-2}\log(1/\delta))$ for $\delta \in (0,1/2]$ |
| Binary / Sparse Binary Coins (`eq:binarycoins`, `eq:sparsebinarycoins`, `L206-223`) | `binaryCoinsMeasure`, `sparseBinaryCoinsMeasure`, `IsAchlioptasLaw` | Recalls `TauCeti.Probability.rademacherMeasure` for $\pm 1$; defines $\pm\sqrt{3}$ ($1/6$ each) / $0$ ($2/3$) |
| Sparse JL (`thm:jl_binary_coins`, `L229-231`) | `sparse_jl_distributional_tail`, `sparse_jl_of_le`, `sparse_jl`, `sparse_jl_signProjection_bridge` | Explicit threshold $k \ge 48 \log n / \varepsilon^2$, asymptotic $O(\varepsilon^{-2} \log n)$ form, and bridge to `Cslib.Probability.signProjection` |
| Row Moment Bounds (`lemma:binary_coins_moment_bounds`, `L235-245`) | `binary_coins_even_moment_le_gaussian`, `binary_coins_exp_sq_le`, `binary_coins_fourth_moment_le`, `binary_coins_second_moment_eq` | Proves $\mathbb{E}[(R_j v)^{2m}] \le (2m-1)!!$, $\mathbb{E}[\exp(h(R_j v)^2)] \le 1/\sqrt{1-2h}$, and $\mathbb{E}[(R_j v)^4] \le 3$ |
| Graph Construction (`def:graph_construction`, `L360-372`) | `rowIndicator`, `graphConstructionMatrix`, `uniformPowersetCard`, `graphConstructionMeasure`, `norm_sq_graphConstructionMatrix_sub_one`, `norm_sq_graphConstructionMatrix_one_sparse` | Uniform $s$-subsets per column with independent Rademacher signs, plus quadratic form and 1-sparse exactness (`L507`) |
| Sparser JL Theorem (`thm:sparser_jl`, `L376-381`) | `sparser_jl`, `sparser_jl_le_half` | Proved via Fubini conditioning, hypergeometric collision bound, norm bounds, and Hanson–Wright moment bound |
| Collision Bound (`lemma:collision_bound`, `L419-421`) | `hypergeometricMeasure_real_gt_two_mul_mean_le`, `hasLaw_card_inter_of_indep`, `collision_bound_of_le`, `collision_bound`, `collision_bound_le_half` | Falling-factorial Chernoff bound on `TauCeti.Probability.hypergeometricMeasure` and union bound over column pairs |
| Norm Bounds (`lemma:norm_bounds`, `L423-431`) | `collisionMatrix`, `collisionMatrix_frobeniusNorm_sq_le`, `collisionMatrix_operatorNorm_le` | $\|A\|_F^2 \le M/k$ (under $\le M s^2/k$ collisions) and $\|A\|_2 \le 1/s$ |

## Upstream Dependencies Reused

- `Mathlib.Analysis.InnerProductSpace.PiL2`, `Mathlib.Analysis.Matrix.Normed`, `Mathlib.Probability.Distributions.Gaussian.Real`, `Mathlib.Probability.UniformOn`, `Mathlib.Probability.Moments.SubGaussian`, `Mathlib.Probability.Independence.*`
- `TauCeti.Probability.Moments.HansonWright` (exponential-tail Hanson–Wright inequality and quadratic-form expectation)
- `TauCeti.Probability.Moments.SubGaussian` (exponential-square integrability and bound)
- `TauCeti.Probability.Distributions.ChiSquared.Basic` and `TauCeti.Probability.Distributions.Gaussian.ChiSquared`
- `TauCeti.Probability.Distributions.Gaussian.Moments` and `TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp`
- `TauCeti.Probability.Distributions.Rademacher.Basic`
- `TauCeti.Probability.Distributions.Hypergeometric.{Basic,Moments,Sampling}`
- `CslibFrontier.Probability.JohnsonLindenstrauss` (`Cslib.Probability.signProjection` bridge)
