# Formalization of Ce Xu, *On the Proof of the Genčev–Rucki Conjecture for Multiple Apéry-Like Series*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two convergence-domain discrepancies in Section 4 of Ce Xu, *"On the Proof of the Genčev-Rucki Conjecture for Multiple Apéry-Like Series"* (`arXiv:2510.09052v1`, `ConjectureGPAperySeries20251010.tex`), together with compiling counterexamples in [`Errata.lean`](Papers/arxiv_2510_09052/Errata.lean) and sharp amended statements.

### 1. Convergence Condition in Proposition 4.1

- **Source location (`arXiv:2510.09052v1`)**: Section 4, Proposition 4.1 (Eq. (4.1)).
- **Note**: The preprint states the hypergeometric reduction for real parameters $a, b \in \mathbb{R} \setminus (\mathbb{Z} \setminus \{0, 1\})$ subject to $a + b \notin \{3, 4, 5, \ldots\}$. However, the generalized hypergeometric series
  $${}_3F_2\left({1, a, b \atop 2 - x, 2 + x}; 1\right) = \sum_{n=0}^\infty \frac{(a)_n (b)_n}{(2 - x)_n (2 + x)_n}$$
  has $n$-th term asymptotic to $\frac{\Gamma(2 - x)\Gamma(2 + x)}{\Gamma(a)\Gamma(b)} n^{a + b - 3}$ as $n \to \infty$, and therefore diverges whenever $a, b \notin \{0, -1, -2, \ldots\}$ and $a + b \ge 3$ (even when $a + b$ is not an integer). Moreover, the bilateral series
  $$\sum_{\substack{k=-\infty \\ k \neq 0}}^\infty \frac{(-1)^k}{x + k} \frac{(a)_{|k|-1}(b)_{|k|-1}\,\mathrm{sign}(k)|k|\,\Gamma(3 - a - b)}{\Gamma(2 + |k| - a)\Gamma(2 + |k| - b)}$$
  converges unconditionally (in the sense of `Summable` over $\mathbb{Z}$) for $a + b < 5/2$ (or $a = 0$ or $b = 0$), and conditionally via symmetric partial sums $\sum_{1 \le |k| \le N}$ for $5/2 \le a + b < 3$.
- **Compiling counterexample**: `Papers.arxiv_2510_09052.erratum_proposition_4_1_not_summable` in [`Errata.lean`](Papers/arxiv_2510_09052/Errata.lean) verifies that at $x = 1/2$, $a = 5/2$, and $b = 7/4$ ($a + b = 17/4 \notin \{3, 4, 5, \ldots\}$), all stated hypotheses of Proposition 4.1 hold while the series ${}_3F_2(1, 5/2, 7/4; 3/2, 5/2; 1)$ is not summable.
- **Amended formalization**: [`HypergeometricReduction.lean`](Papers/arxiv_2510_09052/HypergeometricReduction.lean) proves both the symmetric partial-sum identity for all $a + b < 3$ (`proposition_4_1_paired`) and the unconditional `tsum` identity over $\mathbb{Z}$ (`proposition_4_1_bilateral` and `proposition_4_1_bilateral_of_lt`).

### 2. Upper Bound $a < 1$ in Theorem 4.2

- **Source location (`arXiv:2510.09052v1`)**: Section 4, Theorem 4.2.
- **Note**: The preprint states the parametric identity
  $$\sum_{n=1}^\infty \frac{(a)_n}{n!\,n}\,\zeta_n^\star(\{2\}_r)\,\zeta_n(\{1\}_k; a) = 2 \sum_{i + j = k,\, i, j \ge 0} \sum_{n=1}^\infty \frac{(-1)^{n-1}}{n^{2r + 1}} \frac{(a)_n}{(1 - a)_n}\,\zeta_n(\{1\}_i; a)\,\zeta_n^\star(\{1\}_j; 1 - a)$$
  for all integers $k, r \ge 0$ and all $a \notin \mathbb{Z}$, omitting the upper bound $a < 1$. Because $\frac{(a)_n}{n!\,n} \sim \frac{n^{a - 2}}{\Gamma(a)}$ and $\frac{(a)_n}{(1 - a)_n} \sim \frac{\Gamma(1 - a)}{\Gamma(a)} n^{2a - 1}$ as $n \to \infty$, the left-hand series diverges for $a \ge 1$ (and the right-hand alternating series diverges for $a \ge r + 1$).
- **Compiling counterexample**: `Papers.arxiv_2510_09052.erratum_theorem_4_2_not_summable` in [`Errata.lean`](Papers/arxiv_2510_09052/Errata.lean) verifies that at $k = 0$, $r = 0$, and $a = 7/2 \notin \mathbb{Z}$, the left-hand series $\sum_{n=1}^\infty \frac{(7/2)_n}{n!\,n}$ is not summable.
- **Amended formalization**: [`ParametricAperySeries.lean`](Papers/arxiv_2510_09052/ParametricAperySeries.lean) (`eq_hypergenfunction0_main_result3`) and [`ParametricAperyDifferentiation.lean`](Papers/arxiv_2510_09052/ParametricAperyDifferentiation.lean) (`theorem_4_2`) formalize the sharp identity under $a < 1$ and $a \notin \mathbb{Z}$.

## Source & Attribution

- **Title**: *On the Proof of the Genčev-Rucki Conjecture for Multiple Apéry-Like Series*
- **Author(s)**: Ce Xu
- **Copyright**: Copyright © 2025 Ce Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.09052 (`arXiv:2510.09052v1`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory contains a Lean 4 formalization of Ce Xu, *"On the Proof of the Genčev-Rucki Conjecture for Multiple Apéry-Like Series"* (`arXiv:2510.09052v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2510_09052`.

All definitions and theorems are stated on canonical mathematical types (`MultipleZeta.multipleZeta`, `MultipleZeta.multipleZetaStar`, `MultipleZeta.unsignedHarmonicStar`, `MultipleZeta.multiplePolylog`, `MultipleZeta.polylog`, `Real.centralBinomHalf`, `Hypergeometric.generalized`, `ascPochhammer`, `riemannZeta`, and `Complex.digamma`).

Two convergence-domain omissions in Section 4 of `arXiv:2510.09052v1` (Proposition 4.1 omitting $a + b < 3$ and Theorem 4.2 omitting $a < 1$) are documented in `## Formalization Notes`, accompanied by compiling divergence counterexamples in [`Errata.lean`](Papers/arxiv_2510_09052/Errata.lean) and sharp amended theorems in [`HypergeometricReduction.lean`](Papers/arxiv_2510_09052/HypergeometricReduction.lean), [`ParametricAperySeries.lean`](Papers/arxiv_2510_09052/ParametricAperySeries.lean), and [`ParametricAperyDifferentiation.lean`](Papers/arxiv_2510_09052/ParametricAperyDifferentiation.lean).

## Section-to-Module Map

| Source Section (`arXiv:2510.09052v1`) | Source Theorem / Equation | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 1 (Definitions & Notation) | $\zeta_n(\mathbf{k})$, $\zeta_n(\mathbf{k}; \alpha)$, $\zeta_n^\star(\mathbf{k}; \alpha)$, $t_n(\mathbf{k})$, $t_n^\star(\mathbf{k})$, $\xi(s; \mathbf{k})$ | [`Defs.lean`](Papers/arxiv_2510_09052/Defs.lean) | `unsignedHarmonic`, `hurwitzHarmonic`, `hurwitzHarmonicStar`, `tHarmonic`, `tHarmonicStar`, `harmonicNum`, `oddHarmonicNum`, `altHarmonicEven`, `arakawaKanekoMultiZeta` |
| Section 1 (Conjecture 1.1) | Conjecture 1.1 (Eq. (1.3), Genčev–Rucki) | [`DigammaEvaluations.lean`](Papers/arxiv_2510_09052/DigammaEvaluations.lean) | `conjecture_1_1` |
| Section 2 (Theorem 2.1) | Theorem 2.1 (Eq. (2.3)) | [`DigammaEvaluations.lean`](Papers/arxiv_2510_09052/DigammaEvaluations.lean) | `theorem_2_1` |
| Section 2 (Theorem 2.2) | Theorem 2.2 (Eq. (2.10)) | [`DigammaEvaluations.lean`](Papers/arxiv_2510_09052/DigammaEvaluations.lean) | `eq_proof_thm_two_process_two`, `hasSum_apery_generating_series`, `theorem_2_2` |
| Section 2 (Theorem 2.3) | Theorem 2.3 (Eq. (2.12)) | [`ParametricPolylog.lean`](Papers/arxiv_2510_09052/ParametricPolylog.lean) | `theorem_2_3_mul`, `theorem_2_3`, `theorem_2_3_mul_tendsto`, `theorem_2_3_tendsto` |
| Section 2 (Theorem 2.4) | Theorem 2.4 (Eq. (2.13)) | [`ParametricPolylogEval.lean`](Papers/arxiv_2510_09052/ParametricPolylogEval.lean) | `theorem_2_4`, `theorem_2_4_of_one_le`, `theorem_2_4_zero_left` |
| Section 3 (Theorem 3.1) | Theorem 3.1 (Eq. (3.1)) | [`MixedValues.lean`](Papers/arxiv_2510_09052/MixedValues.lean) | `theorem_3_1` |
| Section 3 (Odd Harmonic & Arakawa–Kaneko) | Odd harmonic identity; Arakawa–Kaneko zeta value $\xi(2; \{2\}_r)$ | [`MixedValues.lean`](Papers/arxiv_2510_09052/MixedValues.lean) | `sum_oddHarmonicNum_mul_unsignedHarmonic_div_sq`, `arakawaKanekoMultiZeta_two_replicate_two` |
| Section 4 (Proposition 4.1) | Proposition 4.1 (Eq. (4.1)) | [`HypergeometricReduction.lean`](Papers/arxiv_2510_09052/HypergeometricReduction.lean) | `proposition_4_1_paired`, `proposition_4_1_bilateral`, `proposition_4_1_bilateral_of_lt` |
| Section 4 (Parametric Series) | Parametric Apéry-like series identity | [`ParametricAperySeries.lean`](Papers/arxiv_2510_09052/ParametricAperySeries.lean) | `eq_hypergenfunction0_main_result3` |
| Section 4 (Theorem 4.2 & Corollary 4.3) | Theorem 4.2, Corollary 4.3 | [`ParametricAperyDifferentiation.lean`](Papers/arxiv_2510_09052/ParametricAperyDifferentiation.lean) | `theorem_4_2`, `corollary_4_3` |
| Section 4 (Convergence Domain Notes) | Proposition 4.1 & Theorem 4.2 domain bounds | [`Errata.lean`](Papers/arxiv_2510_09052/Errata.lean) | `erratum_proposition_4_1_not_summable`, `erratum_theorem_4_2_not_summable` |
