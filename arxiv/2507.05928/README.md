# Sharp Constants Relating the Sub-Gaussian Norm and the Sub-Gaussian Parameter (`arXiv:2507.05928v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lasse Leskelä and Matvei Zhukov, *Sharp constants relating the sub-Gaussian norm and the sub-Gaussian parameter*, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### 1. Boundary Condition in the Characterization of Extreme Points of $\mathcal{H}$ (Lemma 2.6)

- **Source location**: `Paper.tex`, Section 2.1.2, Lemma 2.6 (lines 701–708), in `arXiv:2507.05928v1` (2025 preprint; published in *Electronic Communications in Probability*, 2026, DOI `10.1214/26-ecp761`).
- **Note**: Lemma 2.6 states the set equality
  $$\mathrm{ex}(\mathcal{H}) = \mathcal{H}_1 \cup \mathcal{H}_2 \cup \mathcal{H}_3,$$
  where $\mathcal{H} = \{ \mu \in \mathcal{P}(\mathbb{R}) : \int x\,\mu(dx) = 0,\ \int e^{x^2}\,\mu(dx) \le 2 \}$ and $\mathcal{H}_m$ is the subset of laws in $\mathcal{H}$ supported on $m$ distinct points with strictly positive weights. While the forward inclusion $\mathrm{ex}(\mathcal{H}) \subseteq \mathcal{H}_1 \cup \mathcal{H}_2 \cup \mathcal{H}_3$ holds unconditionally (which is the direction used in Lemma 2.7), the reverse inclusion fails for three-point laws in the strict interior $\int e^{x^2}\,\mu(dx) < 2$.
  Specifically, for any $\mu = \sum_{j=1}^3 p_j \delta_{x_j} \in \mathcal{H}_3$ with distinct $x_1, x_2, x_3$ and $\sum_{j=1}^3 p_j e^{x_j^2} < 2$, the $3 \times 3$ gradient matrix $V$ with columns $(1, x_j, e^{x_j^2})^\top$ is invertible (Lemma A.1), so $V c = (0, 0, 1)^\top$ has a unique nonzero solution $c \in \mathbb{R}^3$. For sufficiently small $\varepsilon > 0$, the perturbed weights $p_j \pm \varepsilon c_j > 0$ define two distinct probability laws $\mu_+, \mu_- \in \mathcal{H}_3 \subset \mathcal{H}$ satisfying $\mu = \frac{1}{2}\mu_+ + \frac{1}{2}\mu_-$, so $\mu \notin \mathrm{ex}(\mathcal{H})$.
- **Compiling Lean counterexample**: In `Papers/arxiv_2507_05928/ExtremalElements.lean`, the symmetric three-point law
  $$\mu_0 = \tfrac{1}{4}\delta_{-1} + \tfrac{1}{2}\delta_0 + \tfrac{1}{4}\delta_1$$
  (`Papers.arxiv_2507_05928.threePointStrictInterior`) is proved to satisfy $\mu_0 \in \mathcal{H}_3$ (`threePointStrictInterior_mem_finiteSupportMomentSet_three`) with $\int e^{x^2}\,\mu_0(dx) = \frac{e+1}{2} < 2$ (`integral_exp_sq_threePointStrictInterior`) and $\mu_0 \notin \mathrm{ex}(\mathcal{H})$ (`not_isExtremalInMomentSet_threePointStrictInterior`), realized as the midpoint of $\frac{26}{100}\delta_{-1} + \frac{48}{100}\delta_0 + \frac{26}{100}\delta_1$ and $\frac{24}{100}\delta_{-1} + \frac{52}{100}\delta_0 + \frac{24}{100}\delta_1$ in $\mathcal{H}$, yielding the explicit set-inequality disproof `extremalMomentSet_ne_union_three`.
- **Sharp amended statement**: Both the exact characterization
  $$\mathrm{ex}(\mathcal{H}) = \mathcal{H}_1 \cup \mathcal{H}_2 \cup \Bigl\{ \nu \in \mathcal{H}_3 : \int e^{x^2}\,\nu(dx) = 2 \Bigr\}$$
  (`isExtremalInMomentSet_iff_union`) and the inclusion $\mathrm{ex}(\mathcal{H}) \subseteq \mathcal{H}_1 \cup \mathcal{H}_2 \cup \mathcal{H}_3$ (`isExtremalInMomentSet_subset_union_three`) are proved in `Papers/arxiv_2507_05928/ExtremalElements.lean` under standard Lean axioms.

## Source & Attribution

- **Title**: *Sharp constants relating the sub-Gaussian norm and the sub-Gaussian parameter*
- **Author(s)**: Lasse Leskelä, Matvei Zhukov
- **Copyright**: Copyright © 2025–2026 Lasse Leskelä, Matvei Zhukov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.05928 (`arXiv:2507.05928v1`, 2025 preprint; published in *Electronic Communications in Probability*, 2026, DOI: https://doi.org/10.1214/26-ecp761)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

For any centered real-valued random variable $X$ on a probability space $(\Omega, \mathcal{F}, \mathbb{P})$, let $\|X\|_{\psi_2}$ denote its $\psi_2$-Orlicz (sub-Gaussian) norm and $\sigma_X$ denote its optimal sub-Gaussian parameter (variance proxy):
$$\sqrt{\frac{3}{8}}\,\|X\|_{\psi_2} \le \sigma_X \le \sqrt{\log 2}\,\|X\|_{\psi_2}.$$
Both constants $\sqrt{3/8}$ and $\sqrt{\log 2}$ are sharp, attained respectively by the standard normal distribution $\mathcal{N}(0, 1)$ (where $\sigma_X = 1$ and $\|X\|_{\psi_2} = \sqrt{8/3}$) and the symmetric Rademacher distribution on $\{-1, 1\}$ (where $\sigma_X = 1$ and $\|X\|_{\psi_2} = (\sqrt{\log 2})^{-1}$).

All compiled results of `Paper.tex` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including the exact boundary refinement of Lemma 2.6 documented in `## Formalization Notes`.

## Module Structure

- **`Papers/arxiv_2507_05928.lean`**: Top-level module re-exporting all formalization components.
- **`Papers/arxiv_2507_05928/Defs.lean`**: Defines the centered $\psi_2$-unit-ball moment set $\mathcal{H}$ (`momentSet`, Eq. (2.1)) and its $m$-point strata $\mathcal{H}_m$ (`finiteSupportMomentSet`, Eq. (2.2)), measure-level MGF (`measureMGF`) and sub-Gaussian parameter wrappers (`momentSubgaussianParam`, `rmomentSubgaussianParam`), uniform integrability tail bounds (`integral_indicator_exp_abs_mul_le`, `integral_indicator_abs_le`, Lemma 2.3), and non-singularity of the $3 \times 3$ gradient matrix `(1, x_j, exp(x_j^2))` (`gradMomentMatrix`, Lemma A.1).
- **`Papers/arxiv_2507_05928/Compactness.lean`**: Proves weak continuity of $\mu \mapsto M_\mu(s)$ on $\mathcal{H}$ (`continuousOn_measureMGF_momentSet`, Lemma 2.4), tightness and Prokhorov weak compactness of $\mathcal{H}$ (`isTightMeasureSet_coe_momentSet`, `isClosed_momentSet`, `isCompact_momentSet`, Lemma 2.5), and attainment of the maximum MGF on $\mathcal{H}$ (`exists_isMaxOn_measureMGF_momentSet`, Proposition 2.2).
- **`Papers/arxiv_2507_05928/ExtremalElements.lean`**: Embeds `ProbabilityMeasure ℝ` continuously and affinely into `WeakDual ℝ (ℝ →ᵇ ℝ)` (`probMeasureToWeakDual`), characterizes $\mathrm{ex}(\mathcal{H})$ as $\mathcal{H}_1 \cup \mathcal{H}_2 \cup \{\nu \in \mathcal{H}_3 \mid \int e^{x^2}\,d\nu = 2\}$ (`isExtremalInMomentSet_iff_union`, `isExtremalInMomentSet_subset_union_three`, Lemma 2.6), and provides the explicit strict-interior counterexample $\mu_0 = \frac{1}{4}\delta_{-1} + \frac{1}{2}\delta_0 + \frac{1}{4}\delta_1$ (`threePointStrictInterior`, `integral_exp_sq_threePointStrictInterior`, `not_isExtremalInMomentSet_threePointStrictInterior`, `extremalMomentSet_ne_union_three`).
- **`Papers/arxiv_2507_05928/NoMaxOnH3.lean`**: Proves via smooth implicit perturbation of the gradient system and Rolle's theorem that for every $s \ne 0$, $\mu \mapsto M_\mu(s)$ attains no maximum on $\mathcal{H}_3$ (`not_exists_isMaxOn_measureMGF_finiteSupportMomentSet_three`, Lemma 2.8).
- **`Papers/arxiv_2507_05928/BinaryBound.lean`**: Uses the Buldygin–Moskvichova binary variance-proxy formula and higher-derivative monotonicity along the threshold curve $\alpha(u) = 2\log 2 \frac{\log u}{u^2 - 1}$ to establish $\sigma_\mu \le \sqrt{\log 2}$ for every $\mu \in \mathcal{H}_2$ (`momentSubgaussianParam_le_sqrt_log_two_of_mem_finiteSupportMomentSet_two`, `rmomentSubgaussianParam_le_sqrt_log_two_of_mem_finiteSupportMomentSet_two`, Proposition 2.9).
- **`Papers/arxiv_2507_05928/Reduction.lean`**: Proves weak closedness of $\mathcal{H}_1 \cup \mathcal{H}_2 \cup \mathcal{H}_3$ (`isClosed_union_finiteSupportMomentSet_three`), non-closedness of $\mathcal{H}_3$ (`not_isClosed_finiteSupportMomentSet_three`), Krein–Milman reduction of $\sup_{\mu \in \mathcal{H}} M_\mu(s)$ to $\mathcal{H}_2 \cup \mathcal{H}_3$ (`exists_mem_finiteSupportMomentSet_two_or_three_isMaxOn_measureMGF`, Lemma 2.7), and reduction to centered binary laws $\mathcal{H}_2$ (`exists_mem_finiteSupportMomentSet_two_isMaxOn_measureMGF`, Proposition 2.1).
- **`Papers/arxiv_2507_05928/Main.lean`**: Concludes the upper bound (`mgf_le_exp_log_two_of_eOrliczPsiNorm_two_le_one`, `subgaussianParam_le_sqrt_log_two_mul_eOrliczPsiNorm_two`, Section 2.3), proves the lower bound via the Gaussian MGF identity (`integral_exp_div_sq_le_one_sub_inv_sqrt`, `sqrt_three_eighths_mul_eOrliczPsiNorm_two_le_subgaussianParam`, Section 3), and establishes Theorem 1.1 (`subgaussianParam_bounds_the_Main`, `rsubgaussianParam_bounds_the_Main`), Examples 1.2 and 1.3 (`standardGaussian_sharp_lower_bound`, `rademacher_sharp_upper_bound`), and sharpness (`sharpness_constants_the_Main`).
- **`## Formalization Notes`**: Documents the boundary refinement in Lemma 2.6.
