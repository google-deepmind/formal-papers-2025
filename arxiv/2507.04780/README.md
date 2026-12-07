# Retrodicting Chaotic Systems: An Algorithmic Information Theory Approach

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled LaTeX source `main_PhysD_revision.tex` of Kamal Dingle, Boumediene Hamzi, Marcus Hutter, and Houman Owhadi, *Retrodicting Chaotic Systems: An Algorithmic Information Theory Approach* (`arXiv:2507.04780v2`).

### 1. Complex Julia Map Local Stretch Density (Appendix B, `main_PhysD_revision.tex:1438`)

- **Source location**: Appendix B ("Local density=stretch-based reconstruction"), `\paradot{Julia map}`, line 1438 of `main_PhysD_revision.tex` (`arXiv:2507.04780v2`).
- **Printed statement**: For the complex quadratic iteration $f_c(z) = z^2 + c$ and its $n$-step iterate $g = f_c^n$, line 1438 writes
  $$\rho(x) = 1 / |g'(z)|_2^2 = |4z|^{-1},$$
  immediately followed on line 1439 by the general $d > 1$ formula $\rho(x) = 1 / |\det(\nabla g(x))|$.
- **Note**: Identifying $\mathbb{C}$ with $\mathbb{R}^2$, the Cauchy–Riemann equations yield $|\det(\nabla_{\mathbb{R}} g(z))| = \|g'(z)\|^2$ (`Papers.arxiv_2507_04780.abs_det_fderiv_real_of_differentiableAt_complex`). By the chain rule, the complex derivative of the $n$-fold iterate $g = f_c^n$ is $(f_c^n)'(z) = 2^n \prod_{k=0}^{n-1} f_c^k(z)$ (`deriv_iterate_quadraticMap`), so its real Jacobian determinant is
  $$|\det(\nabla_{\mathbb{R}} f_c^n(z))| = \|(f_c^n)'(z)\|^2 = 4^n \prod_{k=0}^{n-1} \|f_c^k(z)\|^2$$
  (`abs_det_fderiv_real_iterate_quadraticMap`). Consequently, the inverse real Jacobian determinant is
  $$\rho(z) = \left(4^n \prod_{k=0}^{n-1} \|f_c^k(z)\|^2\right)^{-1}$$
  (`juliaStretchDensity`, satisfying both `juliaStretchDensity_eq_inv_abs_det_fderiv` and `juliaStretchDensity_eq_inv_norm_deriv_sq`), which specializes at $n = 1$ to $(4\|z\|^2)^{-1}$ (`juliaStretchDensity_one`) rather than $|4z|^{-1} = (4\|z\|)^{-1}$ (missing the exponent $2$ on $\|z\|$ at $n = 1$, as well as the remaining orbit factors for $n > 1$).
- **Lean 4 counterexample & amended theorem**:
  - Counterexample: `Papers.arxiv_2507_04780.juliaStretchDensity_one_half_ne_inv_norm_four_mul` in `Papers/arxiv_2507_04780/StretchAndAppendixB.lean` proves that for every parameter $c \in \mathbb{C}$ at $n = 1$ and $z = 1/2$, the true $2\mathrm{D}$ local stretch density is `juliaStretchDensity c 1 (1 / 2) = 1`, whereas `‖(4 : ℂ) * (1 / 2 : ℂ)‖⁻¹ = 1 / 2`.
  - Amended statement: `Papers.arxiv_2507_04780.juliaStretchDensity_eq_inv_abs_det_fderiv` proves `juliaStretchDensity c n z = |LinearMap.det (fderiv ℝ ((Complex.quadraticMap c)^[n]) z).toLinearMap|⁻¹` for all $c, z \in \mathbb{C}$ and $n \in \mathbb{N}$.

### 2. Bernoulli Doubling Map Domain $[0, 1)$ vs. $[0, 1]$ (Section III.A, `main_PhysD_revision.tex:281-285`)

- **Source location**: Section III.A ("Maps and example"), lines 281–285, Eq. (7) of `main_PhysD_revision.tex` (`arXiv:2507.04780v2`).
- **Printed statement**: The Bernoulli map $f(x) = (2x \bmod 1)$ is written with $x \in [0, 1]$ and inverse branches $f^{-1}(x) = x/2, 0.5 + x/2$.
- **Note**: Under the canonical definition `Dynamics.betaMap 2 x = Int.fract (2 * x)`, `betaMap 2 1 = 0`. On the closed interval $[0, 1]$ (`Set.Icc 0 1`), the target $y = 0$ therefore has $3$ one-step preimages $\{0, 1/2, 1\}$ (`ncard_preimage_betaMap_two_Icc_zero`) and $2^n + 1$ $n$-step preimages for $n \ge 1$ (`ncard_preimage_iterate_betaMap_two_Icc_zero`), while $y = 1$ has $0$ preimages (`ncard_preimage_iterate_betaMap_two_Icc_one`). On the half-open interval $[0, 1)$ (`Set.Ico 0 1`), `Dynamics.betaMap 2` is strictly $2$-to-$1$ (`ncard_preimage_betaMap_two`) and $2^n$-to-$1$ (`ncard_preimage_iterate_betaMap_two`) for every $y \in [0, 1)$; on the open interior $(0, 1)$, both $[0, 1)$ and $[0, 1]$ yield the exact same $2^n$-element preimage set (`ncard_preimage_iterate_betaMap_two_Icc_of_mem_Ioo`).

## Source & Attribution

- **Title**: *Retrodicting Chaotic Systems: An Algorithmic Information Theory Approach*
- **Author(s)**: Kamal Dingle, Boumediene Hamzi, Marcus Hutter, Houman Owhadi
- **Copyright**: Copyright © 2025 Kamal Dingle, Boumediene Hamzi, Marcus Hutter, Houman Owhadi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.04780 (`arXiv:2507.04780v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers the mathematical definitions, constructions, propositions, and analytical arguments of Kamal Dingle, Boumediene Hamzi, Marcus Hutter, and Houman Owhadi, *Retrodicting Chaotic Systems: An Algorithmic Information Theory Approach* (`arXiv:2507.04780v2`, compiled source `main_PhysD_revision.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized content**:
  - Deterministic retrodiction set-up, candidate preimage sets, uniform Shannon entropy baseline $\log_2 m$, strict and tie-broken rank coding, survival-function prefix codes (uniform, harmonic, and logarithmic), and unnormalized density posterior coding (Section II, Eqs. 1–4 and Comments 1–2).
  - Chaotic dynamical systems and their inverse branches: logistic map ($\mu = 4$ and general $\mu$), tent map, Bernoulli doubling map (on $[0, 1)$ and on $[0, 1]$ with boundary counts at $y \in \{0, 1\}$), and complex quadratic (Julia/Mandelbrot) map, including exact $2^n$ preimage counts, postcritical boundary drops, backward preimage equidistribution, and the explicit worked examples for the logistic map ($x_0 = 0.35, n = 3$) and tent map ($x_0 = 0.68, n = 7$) (Sections III, V.A, and Appendix A).
  - Algorithmic retrodiction via prefix Kolmogorov complexity $K$: universal invariance, uncomputability of $K$, forward iterate complexity upper bounds, preimage enumeration upper bounds via bounded search, rational tent and Bernoulli bounds, counting/Kraft lower bounds, rank collapse, vanishing simpler-candidate fractions, expected rank formulas ($\mathbb{E}[r] = (2^n + 1)/2$ under uniform guessing and $\mathbb{E}[r] \le 2^{K(x_0)}$ under complexity ranking), dynamically-constrained minimal trajectory complexity reductions, and algorithmic posterior weights $2^{-K(x \mid y)}$ (Sections IV.A–IV.D and IV.F, Eqs. 9–21).
  - Typical Martin-Löf random real starting values: equivalence with fair-coin binary sequences under the $\beta = 2$ doubling map, diverging prefix complexity of finite rational approximations, dynamical preservation under forward and backward iteration, and contrast with finite-decimal rationals (Section IV.E).
  - Nearest-neighbor density reconstruction ($S^i$), unique dyadic recovery from nearest-neighbor distances, density posterior code-length bounds, algorithmic-information outlier bounds (Eqs. 29–30), and the non-converse low-complexity non-outlier construction (Sections VI.A–VI.B).
  - Local stretch factor and Jacobian determinant retrodiction method, Gaussian variance propagation, constant $2^n$ stretch for tent/Bernoulli maps, $\sqrt{x(1-x)}$ cancellation against the $\mathrm{Beta}(0.5, 0.5)$ arcsine density for the $\mu = 4$ logistic map, and the Cauchy–Riemann real Jacobian determinant $|\det(\nabla_{\mathbb{R}} f_c^n(z))| = 4^n \prod_{k=0}^{n-1} \|f_c^k(z)\|^2$ for the complex Julia map (Section VI.D and Appendix B).
- **Scope boundary**: Numerical simulation plots and empirical rank-histogram figures (Section V numerical experiments and Section VI.C empirical figures) are computational visualizations rather than mathematical theorems and are not formalized; the analytical examples in Section V.A and Appendix A are proved directly.

## Module Organization

| Paper Section | Lean 4 Module | Key Formalized Results |
|:--- |:--- |:--- |
| Section II (Eqs. 1–4) | `Papers/arxiv_2507_04780/OrbitsAndRank.lean` | `retrodictionCandidates`, `retrodictionCandidatesOn`, `pmfEntropyBase_two_uniformFintype`, `strictRank`, `tieBrokenRank`, `plainRankCodeLength`, `rankBitsSaved` |
| Section II (Comments 1–2) | `Papers/arxiv_2507_04780/PrefixCodes.lean` | `survivalProb`, `survivalCodeLength`, `exists_isPrefixFreeCode_survivalCodeLength`, `densityPosterior`, `exists_isPrefixFreeCode_densityCodeLength`, `ceil_logb_inv_lt_add_one` |
| Section III.A | `Papers/arxiv_2507_04780/IntervalMaps.lean` | `logisticInvMinus`, `logisticInvPlus`, `tentInvLeft`, `tentInvRight`, `bernoulliInvLeft`, `bernoulliInvRight`, `bernoulliPreimage`, `ncard_preimage_iterate_fullLogisticMap`, `ncard_preimage_iterate_tentMap`, `ncard_preimage_iterate_betaMap_two`, `ncard_preimage_iterate_betaMap_two_Icc_of_mem_Ioo`, `ncard_preimage_iterate_betaMap_two_Icc_zero` |
| Sections III, V.A & Appendix A | `Papers/arxiv_2507_04780/EquidistributionAndExamples.lean` | `quadraticInvPlus`, `quadraticInvMinus`, `tendsto_bernoulliPreimage_average`, `tendsto_tentPreimage_average`, `tendsto_logisticFourPreimage_average_arcsine`, `ncard_preimage_logistic_example`, `ncard_rational_preimage_logistic_example`, `ncard_irrational_preimage_logistic_example`, `ncard_preimage_tent_example`, `two_decimal_preimage_tent_example_eq`, `ncard_two_decimal_preimage_tent_example` |
| Sections IV.A–IV.B | `Papers/arxiv_2507_04780/AlgorithmicRetrodiction.lean` | `prefixComplexityOf_iterate_le`, `prefixComplexity_preimageCode_le`, `prefixComplexityOf_searchPreimage_le`, `uncomputable_prefixComplexity`, `not_computable_prefixComplexityOf_nat`, `not_computable_prefixComplexityOf_rat` |
| Sections IV.B–IV.D & IV.F | `Papers/arxiv_2507_04780/AlgorithmicProbability.lean` | `prefixComplexityOf_tentPreimageRat_le`, `card_filter_prefixComplexity_lt`, `expectedRank_uniform_two_pow`, `expectedRank_uniformFintype_tieBrokenRank_two_pow`, `expectedRank_tieBrokenRank_prefixComplexity_le`, `tendsto_tentPreimageRat_fraction_lt_zero`, `tendsto_tentPreimageRat_rankBitsSaved_atTop`, `IsDynamicalTrajectory`, `minDynamicalTrajectoryComplexityCond`, `minDynamicalTrajectoryComplexityCond_range_eq_sInf`, `prefixComplexityCond_orbitList_given_nat_eq`, `algoPosteriorWeight` |
| Section IV.E | `Papers/arxiv_2507_04780/RandomRealsAndComplexity.lean` | `realBinarySeq`, `ae_isMartinLofRandom_realBinarySeq`, `ae_tendsto_prefixComplexity_realBinarySeq_atTop`, `isMartinLofRandom_realBinarySeq_betaMap_two_iff`, `ae_isMartinLofRandom_all_preimages_betaMap_two`, `prefixComplexity_realBinarySeq_decimal_le` |
| Sections VI.A–VI.B | `Papers/arxiv_2507_04780/NearestNeighborAndOutliers.lean` | `nnDist`, `nnWeight`, `nnPosterior`, `eq_of_forall_dist_le_of_dist_lt_nnDist_half`, `injOn_dyadicCellCode_of_lt_nnDist_half`, `outlierItemComplexity_le_of_computable`, `outlierItemComplexity_le_logb_of_computable`, `exists_nonConverse_lowComplexity_nonOutlier` |
| Section VI.D & Appendix B | `Papers/arxiv_2507_04780/StretchAndAppendixB.lean` | `stretchDensity`, `map_linearizedMap_gaussianReal`, `map_linearizedMap_iterate_gaussianReal`, `stretchDensity_tentMap`, `stretchDensity_logisticMap_four_mul_arcsineDensity`, `abs_det_fderiv_real_iterate_quadraticMap`, `juliaStretchDensity_eq_inv_norm_deriv_sq`, `juliaStretchDensity_one_half_ne_inv_norm_four_mul` |
| Section IV.A (background) | `PaperLib/Computability/KolmogorovComplexity/Uncomputability.lean` | `Computability.not_computable_plainComplexity`, `Computability.not_computable_prefixComplexity`, `Computability.not_computable_prefixComplexityCond`, `Computability.not_computable₂_prefixComplexityCond` |
