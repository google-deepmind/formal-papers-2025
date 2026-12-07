# Bounds on the Excess Minimum Risk via Generalized Information Divergence Measures

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *"Bounds on the Excess Minimum Risk via Generalized Information Divergence Measures"* (`arXiv:2505.24117v1`) by Ananya Omanwar, Fady Alajaji, and Tamás Linder.

## Formalization Notes

The notes below record mathematical statement discrepancies and typographical issues identified in the compiled LaTeX source (`paper.tex`) of *"Bounds on the Excess Minimum Risk via Generalized Information Divergence Measures"* (`arXiv:2505.24117v1`) by Ananya Omanwar, Fady Alajaji, and Tamás Linder, together with the corresponding repairs and compiling counterexamples in the Lean 4 formalization.

### 1. Lautum-Information Chain-Rule Identity in Remark 4 (`paper.tex:594`)

- **Source statement**: In Remark 4 (`paper.tex:590–596`), taking the limit as $\alpha \to 1$ in Theorem 2 yields the conditional reverse-KL excess minimum risk bound
  $$L_l^*(Y \mid Z) - L_l^*(Y \mid X) \le \sqrt{2 \mathbb{E}[\sigma^2(Y)] \, D_{\mathrm{KL}}(P_{Y \mid Z} P_{X \mid Z} \Vert P_{Y,X \mid Z} \mid P_Z)},$$
  and the display (`paper.tex:594`) then writes
  $$D_{\mathrm{KL}}(P_{Y \mid Z} P_{X \mid Z} \Vert P_{Y,X \mid Z} \mid P_Z) = L(X; Y) - L(Z; Y),$$
  where $L(U; V) := D_{\mathrm{KL}}(P_U P_V \Vert P_{U,V})$ denotes Lautum information.
- **Note**: While the conditional reverse-KL upper bound itself holds (`Papers.arxiv_2505_24117.excessMinRisk_le_condRevKlDiv` in [`AlphaJSLimits.lean`](Papers/arxiv_2505_24117/AlphaJSLimits.lean)), the equality $D_{\mathrm{KL}}(P_{Y \mid Z} P_{X \mid Z} \Vert P_{Y,X \mid Z} \mid P_Z) = L(X; Y) - L(Z; Y)$ does not hold in general for Markov chains $Y \to X \to Z$. Unlike standard forward mutual information $I(X; Y \mid Z) = I(X; Y) - I(Z; Y)$, integrating the fiberwise reverse KL divergence $D_{\mathrm{KL}}(P_{Y \mid Z = z} P_{X \mid Z = z} \Vert P_{Y,X \mid Z = z})$ against $P_Z$ weights the $(Y, Z)$-marginal by $P_{Y,Z}$ rather than the product $P_Y P_Z$.
- **Counterexample & formalization**: [`LautumCounterexample.lean`](Papers/arxiv_2505_24117/LautumCounterexample.lean) (`Papers.arxiv_2505_24117.exists_markov_lautum_chain_rule_counterexample`) constructs a non-degenerate binary Markov chain $Y \to X \to Z$ on finite probability spaces with finite positive Lautum information $L(X; Y)$ and $L(Z; Y)$ for which
  $$D_{\mathrm{KL}}(P_{Y \mid Z} P_{X \mid Z} \Vert P_{Y,X \mid Z} \mid P_Z) \ne L(X; Y) - L(Z; Y).$$
  [`AlphaJSLimits.lean`](Papers/arxiv_2505_24117/AlphaJSLimits.lean) formalizes the valid $\alpha \to 1^-$ conditional reverse-KL bound `excessMinRisk_le_condRevKlDiv` directly alongside `lautumInfo`.

### 2. Sub-Gaussian Linear Scaling Constant in Lemma 5 (`paper.tex:645–648`)

- **Source statement**: Lemma 5 (`paper.tex:645–648`) states that if $X$ is a $\sigma_X^2$-sub-Gaussian random variable, then for any $\alpha \in \mathbb{R}$, $\alpha X$ is $|\alpha| \sigma_X^2$-sub-Gaussian.
- **Note**: Under the paper's definition of $\sigma^2$-sub-Gaussianity (`paper.tex:188–194`), $\log \mathbb{E}[e^{\lambda(U - \mathbb{E}[U])}] \le \frac{\sigma^2 \lambda^2}{2}$ for all $\lambda \in \mathbb{R}$, scaling a centered $\sigma_X^2$-sub-Gaussian random variable $X$ by $\alpha \in \mathbb{R}$ multiplies $\lambda$ by $\alpha$ inside the cumulant generating function, yielding $\frac{\sigma_X^2 (\alpha \lambda)^2}{2} = \frac{(\alpha^2 \sigma_X^2)\lambda^2}{2}$. Thus $\alpha X$ is $\alpha^2 \sigma_X^2$-sub-Gaussian rather than $|\alpha| \sigma_X^2$-sub-Gaussian whenever $|\alpha| \notin \{0, 1\}$.
- **Counterexample and formalization**: [`SibsonBound.lean`](Papers/arxiv_2505_24117/SibsonBound.lean) proves the sharp quadratic scaling law `Papers.arxiv_2505_24117.IsCenteredSubgaussian.const_mul` (showing $\alpha X$ is $\alpha^2 \sigma_X^2$-sub-Gaussian) and establishes counterexamples `not_isCenteredSubgaussian_two_mul_gaussianReal` and `exists_subgaussian_const_mul_abs_counterexample` for $X \sim \mathcal{N}(0, 1)$ ($\sigma_X^2 = 1$) and $\alpha = 2$, where $2 X \sim \mathcal{N}(0, 4)$ fails to be $|\alpha| \sigma_X^2 = 2$-sub-Gaussian. At $\alpha = -1$, where $|\alpha| = \alpha^2 = 1$, both formulas coincide (`IsCenteredSubgaussian.neg`), which is the only case used in the proof of Lemma 6.

### 3. Minor Typographical Notes

- **Definition 1 (`paper.tex:105`)**: In the second branch of the piecewise formula for Rényi divergence $D_\alpha(P_U \Vert P_V)$, the condition reads `if \alpha > 1 and P_U \ll P_V` instead of `if \alpha > 1 and P_U \not\ll P_V`. The formalization uses `InformationTheory.renyiDiv`, which implements the standard absolute-continuity condition $\neg (P_U \ll P_V)$.
- **Cross-reference before Theorem 3 (`paper.tex:771`)**: The prose immediately preceding Theorem 3 refers to Lemma 6 as "Lemma 3.2".

## Source & Attribution

- **Title**: *Bounds on the Excess Minimum Risk via Generalized Information Divergence Measures*
- **Author(s)**: Ananya Omanwar, Fady Alajaji, Tamás Linder
- **Copyright**: Copyright © 2025 Ananya Omanwar, Fady Alajaji, Tamás Linder (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.24117 (`arXiv:2505.24117v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, theorems, corollaries, asymptotic limit remarks, and analytical example models in `arXiv:2505.24117v1` are formalized and proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`), with no external axioms or `sorry`s.

- **Main theoretical results (Sections 2–3)**: Minimum expected risk, Bayes-risk equivalence, and data-processing inequality; Rényi divergence variational representation, decoupling lemma, excess minimum risk upper bound, $\alpha \to 1^-$ conditional Kullback–Leibler and Shannon mutual-information limits, and bounded-loss Hoeffding specialization; skewed $\alpha$-Jensen–Shannon decoupling lemma, excess minimum risk upper bound, bounded-loss specialization, and $\alpha \to 0^+$ / $\alpha \to 1^-$ endpoint limits; Sibson mutual information tilted-joint variational identity, decoupling lemma, excess minimum risk upper bound, and bounded-loss specialization.
- **Examples (Section 4)**: Exact probability-space constructions, Markov-chain verifications, state-dependent sub-Gaussian parameters, optimal estimator existence, closed-form Gaussian moment evaluations, and full instantiations of the divergence bounds for concatenated $q$-ary symmetric channels under $0$--$1$ loss (Example 1) and forward and reverse Gaussian additive noise channels under truncated absolute-error loss (Examples 2 and 3). Empirical numerical plots in Figures 1–3 illustrating curve comparisons over $\alpha \in (0, 1)$ are outside the theorem scope.
- **Statement discrepancies**: Two minor algebraic/identity discrepancies in `arXiv:2505.24117v1` (the displayed Lautum-information equality in Remark 4 and the linear scaling constant for sub-Gaussian random variables in Lemma 5) are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

All declarations for this paper live inside `namespace Papers.arxiv_2505_24117`:

- [`Papers/arxiv_2505_24117.lean`](Papers/arxiv_2505_24117/): Root umbrella module re-exporting all eight paper modules.
- [`Papers/arxiv_2505_24117/Defs.lean`](Papers/arxiv_2505_24117/Defs.lean): Problem setup (`expectedRisk`, `minExpectedRisk`, `excessMinRisk`, `IsOptimalEstimator`), Bayes-risk equivalence and conditional-independence data processing, generalized divergence mixtures (`alphaJointMixture`, `alphaCondMixture`, `sibsonJointInfo`), and centered/conditional sub-Gaussian API (`IsCenteredSubgaussian`, `IsCondCenteredSubgaussian`).
- [`Papers/arxiv_2505_24117/RenyiBound.lean`](Papers/arxiv_2505_24117/RenyiBound.lean): Rényi variational bound (Lemma 1), non-constant sub-Gaussian decoupling inequality (Lemma 2), Rényi excess minimum risk bounds (Theorem 1), $\alpha \to 1^-$ conditional KL and mutual-information limits (Remarks 2–3), and bounded-loss corollaries (Corollary 1).
- [`Papers/arxiv_2505_24117/AlphaJSBound.lean`](Papers/arxiv_2505_24117/AlphaJSBound.lean): Skewed $\alpha$-Jensen–Shannon decoupling inequality (Lemma 3), excess minimum risk bound (Theorem 2), and bounded-loss corollary (Corollary 2).
- [`Papers/arxiv_2505_24117/AlphaJSLimits.lean`](Papers/arxiv_2505_24117/AlphaJSLimits.lean): Endpoint limit regimes $\alpha \to 0^+$ and $\alpha \to 1^-$ for conditional skewed $\alpha$-Jensen–Shannon divergence, mutual-information specialization, and conditional reverse-KL excess minimum risk bound (Remark 4).
- [`Papers/arxiv_2505_24117/LautumCounterexample.lean`](Papers/arxiv_2505_24117/LautumCounterexample.lean): Non-degenerate binary Markov-chain counterexample (`exists_markov_lautum_chain_rule_counterexample`) to the displayed Lautum-information identity in Remark 4.
- [`Papers/arxiv_2505_24117/SibsonBound.lean`](Papers/arxiv_2505_24117/SibsonBound.lean): Sibson tilted joint distribution (`sibsonTiltedJoint_eq_withDensity_of_ac`), Sibson–KL variational identity (Lemma 4), sub-Gaussian scaling counterexample and quadratic repair (Lemma 5), Sibson decoupling bound (Lemma 6), and Sibson mutual information excess minimum risk bounds (Theorem 3, Corollary 3).
- [`Papers/arxiv_2505_24117/ExamplesDiscrete.lean`](Papers/arxiv_2505_24117/ExamplesDiscrete.lean): Markov-chain innovation helpers and concatenated $q$-ary symmetric channels under $0$--$1$ loss (`example1_qary_concatenated_channels`, `example1_concrete_witness`).
- [`Papers/arxiv_2505_24117/ExamplesGaussian.lean`](Papers/arxiv_2505_24117/ExamplesGaussian.lean): Truncated absolute-error loss, state-dependent Hoeffding parameter, Gaussian moment identities, optimal estimator existence (`exists_isOptimalEstimator_truncatedAbsLoss`), and forward and reverse Gaussian additive noise channels (`example2_gaussian_additive_channel`, `example3_reverse_gaussian_channel`, and concrete witnesses).

### Reusable Library Modules (`PaperLib`)

The formalization builds on `Mathlib`, `TauCeti`, and three paper-independent information-theory modules in `PaperLib`:

- `PaperLib.InformationTheory.KullbackLeibler.AlphaJensenShannon`: Skewed $\alpha$-Jensen–Shannon divergence, conditional skewed $\alpha$-Jensen–Shannon divergence, convexity/KL representations, and $\alpha \to 0^+$ / $\alpha \to 1^-$ limit theorems.
- `PaperLib.InformationTheory.Renyi.Variational`: Variational lower bound for Rényi divergence across $\alpha \in (0, 1) \cup (1, \infty)$.
- `PaperLib.InformationTheory.Renyi.SibsonTilting`: Tilted joint distribution and Sibson–KL variational identity for Sibson mutual information.
