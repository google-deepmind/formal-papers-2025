# Variations on the Expectation due to Changes in the Probability Measure

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Samir M. Perlaza and Gaetan Bisson, *"Variations on the Expectation due to Changes in the Probability Measure"* (`arXiv:2502.02887v2`).

## Formalization Notes

All references below refer to `arXiv:2502.02887v2` (`V2-PerlazaBisson-Arxiv.tex`, compiled lines 1–713 before `\end{document}`). Each discrepancy below is verified by a compiling Lean 4 counterexample on `EuclideanSpace ℝ (Fin 1)` in [`Errata.lean`](Papers/arxiv_2502_02887/Errata.lean) satisfying all standing and local assumptions of the paper, accompanied by a sharp amended statement.

### 1. Missing Total-Mass Factor in Lemma 2, Eq. (12)

- **Source location**: Section 2, Lemma 2, Eq. (12) (`\label{EqDecember19at14h36in2024Nice}`, `V2-PerlazaBisson-Arxiv.tex`, lines 270–275, `arXiv:2502.02887v2`).
- **Note**: Lemma 2 is stated for a general $\sigma$-finite reference measure $Q$ (in particular any finite measure $Q$) and asserts
  $$-\frac{1}{\lambda}\,\mathsf{K}_{h,Q,x}(-\lambda) = \int h(x,y)\,\mathrm{d}Q(y) - \frac{1}{\lambda}\,D\bigl(Q \Vert P_{Y|X=x}^{(h,Q,\lambda)}\bigr).$$
  Integrating the Gibbs log-Radon–Nikodym identity $\log\bigl(\frac{\mathrm{d}P_0}{\mathrm{d}Q}(y)\bigr) = -\lambda h(x,y) - \mathsf{K}_{h,Q,x}(-\lambda)$ against $Q$ multiplies the constant $\mathsf{K}_{h,Q,x}(-\lambda)$ by the total mass $Q(\mathbb{R}^m)$. Consequently, when $Q$ is a finite measure with $Q(\mathbb{R}^m) \neq 1$, the identity fails unless the left-hand side is weighted by $Q(\mathbb{R}^m)$ (or $Q$ is restricted to be a probability measure).
- **Counterexample**: [`Papers.arxiv_2502_02887.erratum1_lemma2_eq12_counterexample`](Papers/arxiv_2502_02887/Errata.lean) takes $Q = 2\,\mathrm{Leb}|_{[0,1]}$ on $\mathbb{R}^1$, $h(x, y) = 0$, and $\lambda = 1$, for which $P_0 = \mathrm{Leb}|_{[0,1]}$ is an $(h, Q, 1)$-Gibbs probability measure with $-\frac{1}{\lambda}\mathsf{K}_{h,Q,x}(-\lambda) = -\log 2$, whereas $\int h\,\mathrm{d}Q - \frac{1}{\lambda}D(Q \Vert P_0) = -2\log 2$ (and under the unnormalized `klDiv` convention, $1 - 2\log 2$).
- **Amended statements**: [`Papers.arxiv_2502_02887.lemma2_repaired_dual_identity`](Papers/arxiv_2502_02887/Preliminaries.lean) proves the exact finite-measure identity
  $$-\frac{Q(\mathbb{R}^m)}{\lambda}\,\mathsf{K}_{h,Q,x}(-\lambda) = \int h(x,y)\,\mathrm{d}Q(y) - \frac{1}{\lambda}\,D\bigl(Q \Vert P_0\bigr),$$
  and [`Papers.arxiv_2502_02887.lemma2_prob_dual_identity`](Papers/arxiv_2502_02887/Preliminaries.lean) recovers the printed Eq. (12) verbatim when $Q$ is a probability measure.

### 2. Sign of $\lambda$ in the Exponential-Integrability Remark after Definition 2

- **Source location**: Section 2, remark following Definition 2 (`V2-PerlazaBisson-Arxiv.tex`, line 240, `arXiv:2502.02887v2`).
- **Note**: The remark asserts that if $h$ is nonnegative and $Q$ is a finite measure, then the finiteness condition $\mathsf{K}_{h,Q,x}(-\lambda) < +\infty$ (Eq. (8)) holds for all $\lambda \in (-\infty, 0)$. Because $\mathsf{K}_{h,Q,x}(-\lambda) = \log \int \exp(-\lambda h(x,y))\,\mathrm{d}Q(y)$, nonnegativity $h \ge 0$ implies $\exp(-\lambda h) \le 1$ when $-\lambda \le 0$, i.e., for $\lambda \in [0, \infty)$. For $\lambda < 0$, the exponent $-\lambda h = |\lambda| h$ is nonnegative and $\exp(-\lambda h)$ need not be $Q$-integrable even when $Q$ is a probability measure.
- **Counterexample**: [`Papers.arxiv_2502_02887.erratum2_eq8_neg_lambda_counterexample`](Papers/arxiv_2502_02887/Errata.lean) takes $Q$ to be the standard Gaussian probability measure $\mathcal{N}(0, 1)$ on $\mathbb{R}^1$, $h(x, y) = \|y\|^2 \ge 0$, and $\lambda = -1 < 0$, proving $\int \exp(y^2)\,\mathrm{d}Q(y) = +\infty$ and that no $(h, Q, -1)$-Gibbs probability measure exists.
- **Formalized statement**: [`Papers.arxiv_2502_02887.sufficient_condition_eq8_nonneg_lambda`](Papers/arxiv_2502_02887/Preliminaries.lean) proves that when $h(x, \cdot) \ge 0$ is measurable and $Q$ is finite, $y \mapsto \exp(-\lambda h(x, y))$ is $Q$-integrable for all $\lambda \in [0, \infty)$.

### 3. Weight Typo in the Convex-Combination Reference Measure Remark

- **Source location**: Section 3, remark following Corollary 5 (`V2-PerlazaBisson-Arxiv.tex`, lines 453–454, `arXiv:2502.02887v2`).
- **Note**: For probability measures $P_1$ and $P_2$ without mutual domination, the remark writes the convex-combination reference measure as $Q(A) = \alpha P_1(A) + (1 - \lambda) P_2(A)$ with $\alpha \in (0, 1)$, using the temperature parameter $\lambda$ in place of $\alpha$ in the second coefficient. When $\lambda \neq \alpha$, the expression fails to produce a probability measure dominating $P_2$ (e.g., for $\lambda = 1$ the weight on $P_2$ vanishes, and for $\lambda > 1$ the coefficient $1 - \lambda$ is negative).
- **Counterexample**: [`Papers.arxiv_2502_02887.erratum3_convex_comb_lambda_counterexample`](Papers/arxiv_2502_02887/Errata.lean) takes mutually singular Dirac measures $P_1 = \delta_0$ and $P_2 = \delta_{e_0}$ on $\mathbb{R}^1$ with $\alpha = 1/2$ and $\lambda = 2$, showing that the printed real set function $\alpha P_1(A) + (1 - \lambda) P_2(A)$ evaluates to $-1 < 0$ on $\{e_0\}$ and its nonnegative clamping fails to define a probability measure or dominate $P_2$.
- **Amended statements**: [`Papers.arxiv_2502_02887.convexCombRef`](Papers/arxiv_2502_02887/MeasureVariation.lean) defines $Q_\alpha = \alpha P_1 + (1 - \alpha) P_2$ for $\alpha \in (0, 1)$, proves it is a probability measure dominating both $P_1$ and $P_2$ with integrable log-likelihood ratios, and establishes [`Papers.arxiv_2502_02887.theorem4_convex_comb_reference`](Papers/arxiv_2502_02887/MeasureVariation.lean).

## Source & Attribution

- **Title**: *Variations on the Expectation due to Changes in the Probability Measure*
- **Author(s)**: Samir M. Perlaza, Gaetan Bisson
- **Copyright**: Copyright © 2025 Samir M. Perlaza, Gaetan Bisson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.02887 (`arXiv:2502.02887v2`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source version**: `arXiv:2502.02887v2` (`V2-PerlazaBisson-Arxiv.tex`, compiled lines 1–713 up to `\end{document}`, excluding `%`-commented draft passages).
- **Coverage**: All compiled definitions, lemmas, theorems, corollaries, Figure 1 Pythagorean geometry, and entropy/mixture specializations across Sections 1–5 are formalized inside `namespace Papers.arxiv_2502_02887`.
- **Discrepancies**: Three minor statement discrepancies in `arXiv:2502.02887v2` (Lemma 2 Eq. (12) for non-unit-mass finite reference measures $Q$, the sign of $\lambda$ in the Section 2 remark on Eq. (8), and the weight $(1 - \lambda)$ in the Section 3 convex-combination remark following Corollary 5) are documented with compiling counterexamples and sharp amended statements in `## Formalization Notes`.

## Mathematical Carriers

All definitions and results are stated on canonical Euclidean and measure-theoretic types:

- Euclidean Borel measurable spaces `EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin m)` with Lebesgue measure `volume` and counting measure restricted to countable subsets $\mathcal{Y} \subseteq \mathbb{R}^m$.
- Probability and conditional probability measures on `MeasureTheory.Measure` (`IsProbabilityMeasure`) and `ProbabilityTheory.Kernel` (`IsMarkovKernel`), with joint laws `PX ⊗ₘ PYX` and output marginals `PYX ∘ₘ PX`.
- Cumulant generating functions and Gibbs measures bridged to `ProbabilityTheory.cgf`, `MeasureTheory.logPartition`, `MeasureTheory.gibbsMeasure`, and `MeasureTheory.Measure.tilted`.
- Relative entropy, differential entropy, discrete Shannon entropy, mutual information, and lautum information bridged to `MeasureTheory.llr`, `InformationTheory.klDiv`, `TauCeti.boltzmannEntropy`, `InformationTheory.relDiffEntropy`, `InformationTheory.shannonEntropy`, `InformationTheory.channelMutualInfo`, and `InformationTheory.channelLautumInfo`.

## Module Structure

| Module | Paper Section | Key Formalized Results |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2502_02887/Defs.lean) | Section 1 | Pointwise variation `G`, conditional measures `CondProbMeasure`, expected variation `GBar`, composition-product identity `GBar_eq_integral_compProd_sub`, output marginal `marginalMeasure`, marginal variation `GBar_marginal_eq`, and `relEntropy` bridges to `klDiv`, `TauCeti.boltzmannEntropy`, and `relDiffEntropy`. |
| [`Preliminaries.lean`](Papers/arxiv_2502_02887/Preliminaries.lean) | Section 2 | Cumulant generating function `K`, `(h, Q, λ)`-Gibbs measures `IsGibbsProbMeasure` / `gibbsProbMeasure` / `gibbsCondProbMeasure`, repaired exponential-integrability criterion `sufficient_condition_eq8_nonneg_lambda`, unweakened Lemma 1 (`lemma1_isGibbs_of_isMinOn`, `lemma1_isGibbs_of_isMaxOn`, uniqueness), Lemma 2 (`lemma2_primal_identity`, `lemma2_repaired_dual_identity`, `lemma2_prob_dual_identity`, `lemma2_min_val`, `lemma2_max_val`), Lemma 3 (`lemma3_variation_gibbs`), and Figure 1 Pythagorean geometry (`fig1_pythagorean_identity`, `fig1_converse_pythagorean`, `fig1_triangle_realization`). |
| [`MeasureVariation.lean`](Papers/arxiv_2502_02887/MeasureVariation.lean) | Section 3 | Theorem 4 (`theorem4_measure_variation`, `theorem4_measure_variation_klDiv`), Corollary 5 (`corollary5_ac_left`, `corollary5_ac_right`), repaired convex-combination reference `convexCombRef` and `theorem4_convex_comb_reference`, Lebesgue differential entropy (`lebesgueDiffEntropy`, `lebesgueGibbsPDF`, `theorem4_lebesgue_diffEntropy`), and counting-measure discrete entropy bridged to `InformationTheory.shannonEntropy` (`countingMeasureOn`, `discreteEntropy`, `shannonEntropy_eq_ofReal_discreteEntropy`, `discreteEntropy_eq_toReal_shannonEntropy`, `countingGibbsPMF`, `theorem4_counting_discreteEntropy`, `theorem4_counting_shannonEntropy`). |
| [`ExpectedVariation.lean`](Papers/arxiv_2502_02887/ExpectedVariation.lean) | Section 4 | Theorem 6 (`theorem6_expected_variation`, `theorem6_expected_variation_klDiv`), Corollary 7 (`corollary7_ac_left`, `corollary7_ac_right`), conditional differential entropy (`condDiffEntropy`, `theorem6_lebesgue_condDiffEntropy`), and conditional discrete entropy bridged to `InformationTheory.shannonEntropy` (`condDiscreteEntropy`, `condDiscreteEntropy_eq_integral_toReal_shannonEntropy`, `theorem6_counting_condDiscreteEntropy`). |
| [`MarginalVariation.lean`](Papers/arxiv_2502_02887/MarginalVariation.lean) | Section 5 | Mutual information `mutualInfo` and lautum information `lautumInfo` bridged to `InformationTheory.channelMutualInfo` and `InformationTheory.channelLautumInfo`, intermediate identities (`integral_relEntropy_eq_mutualInfo_add`, `integral_relEntropy_marginal_gibbs_eq`), Theorem 8 (`theorem8_marginal_variation`, `theorem8_marginal_variation_channelInfo`), Corollary 9 (`corollary9_gibbs_marginal_variation`, `corollary9_gibbs_marginal_variation_channelInfo`), and non-degenerate witness `exists_nondegenerate_gibbs_marginal_variation_witness`. |
| [`Errata.lean`](Papers/arxiv_2502_02887/Errata.lean) | Sections 2–3 | Compiling counterexamples `erratum1_lemma2_eq12_counterexample`, `erratum2_eq8_neg_lambda_counterexample`, and `erratum3_convex_comb_lambda_counterexample`. |
