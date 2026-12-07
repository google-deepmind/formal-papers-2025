# Sharp large deviation estimates for Gaussian extrema (`arXiv:2512.18297`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of José M. Zapata, *Sharp large deviation estimates for Gaussian extrema* (`arXiv:2512.18297`), proven under standard Lean axioms.

## Source & Attribution

- **Title**: *Sharp large deviation estimates for Gaussian extrema*
- **Author(s)**: José M. Zapata
- **Copyright**: Copyright © 2025 José M. Zapata (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.18297 (`arXiv:2512.18297v1`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Formalized Results

For i.i.d. standard Gaussian random variables $(X_i)_{i \in \mathbb{N}}$ with maximum order statistic $X_{(n)} = \max_{1 \le i \le n} X_i$ and classical extreme-value normalizations
$$a_n = \sqrt{2\log n}, \qquad b_n = a_n - \frac{\log(\sqrt{2\pi}\,a_n)}{a_n},$$
the large-deviation rescaled maximum is defined by
$$Z_n = \frac{a_n(X_{(n)} - b_n)}{\log n} = \frac{X_{(n)} - b_n}{a_n / 2}.$$
With $t_n(x) = b_n + \frac{1}{2}a_n x$ and rate function $I(x) = x + x^2 / 4$, the formalization establishes every numbered result in `paper.tex` under standard Lean axioms:

1. **Finite-sample distribution and density identities (`Defs.lean`)**:
   - Equivalence $Z_n = (X_{(n)} - b_n)/(a_n/2)$ for $n \ge 2$ (`rescaledMax_eq_div_half_normScale`).
   - Exact cumulative distribution function $F_n(x) = \mathbb{P}(Z_n \le x) = \Phi^n(t_n(x))$ (`probReal_rescaledMax_le_eq_cdf`) and upper tail $\mathbb{P}(Z_n > x) = 1 - F_n(x)$ (`probReal_rescaledMax_gt_eq_one_sub_cdf`).
   - Exact Lebesgue density $f_n(x) = \frac{n a_n}{2}\,\Phi^{n-1}(t_n(x))\,\phi(t_n(x))$ (`map_rescaledMax_eq_withDensity`, `probReal_rescaledMax_mem_eq_integral`).

2. **Normal tail inequalities and asymptotic estimates (`Asymptotics.lean`)**:
   - Standard normal logarithmic and power tail bounds: $0 \le -\log \Phi(t) \le 2\phi(t)/t$ for $t > t_0$ (`neg_log_cdf_gaussianReal_le`, `exists_threshold_neg_log_cdf_gaussianReal_le`) and $1 - \Phi(t)^n \le n\,\phi(t)/t$ for all $t > 0$ and $n \in \mathbb{N}$ (`one_sub_cdf_gaussianReal_pow_le`).
   - Asymptotic limits $b_n/a_n \to 1$, $t_n(x)/a_n \to 1 + x/2$, $\log t_n(x)/\log n \to 0$, $\log \phi(t_n(x))/\log n \to -(1 + x/2)^2$, and $n\,\phi(b_n)/b_n \to 1$ (`tendsto_nat_mul_gaussianPDFReal_normShift_div_atTop`).
   - Upper-tail `limsup` bound $\limsup_{n\to\infty} (\log n)^{-1} \log \mathbb{P}(Z_n > x) \le -I(x)$ for every $x > 0$ (`limsup_log_probReal_rescaledMax_gt_le`).
   - Uniform logarithmic convergence $\lim_{n\to\infty} (\log n)^{-1} \log f_n(x) = -I(x)$ on $[0, M]$ (`tendstoUniformlyOn_log_rescaledMaxPDF`).

3. **Main sharp large deviation theorem (`MainTheorem.lean`)**:
   - Matching logarithmic `liminf` lower bound (`liminf_log_probReal_rescaledMax_ge`) and `limsup` upper bound (`limsup_log_probReal_rescaledMax_le`).
   - Sharp large deviation limit for every Borel subset $A \subset [0, \infty)$ of positive Lebesgue measure (`tendsto_log_probReal_rescaledMax`) and for every Borel subset $A \subset [0, \infty)$ in extended real arithmetic, including Lebesgue-null sets (`tendsto_log_prob_rescaledMax`).
   - Concrete evaluation on $A = [1, \infty)$ over the canonical infinite product space `Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)` (`essInf_rateFunction_Ici`, `tendsto_log_probReal_rescaledMax_infinitePi_Ici`, `tendsto_log_prob_rescaledMax_infinitePi_Ici`).

## Module Map

- `Papers/arxiv_2512_18297.lean`: root module importing all sub-modules.
- `Papers/arxiv_2512_18297/Defs.lean`: core definitions and finite-sample distribution/density identities.
- `Papers/arxiv_2512_18297/Asymptotics.lean`: normal tail bounds, normalization asymptotics, upper-tail `limsup`, and uniform log-density convergence.
- `Papers/arxiv_2512_18297/MainTheorem.lean`: essential infimum properties, matching `liminf`/`limsup` bounds, main theorem, and canonical product-space instantiation.
- `## Formalization Notes`: formalization discrepancy log (`None.`).

## Scope Notes

- All mathematical theorems, lemmas, and definitions in `paper.tex` are formalized under standard Lean axioms. Figure 1 (`fig:Zn`, referencing an external plot `Rplot03` omitted from the source archive) is a numerical illustration comparing exact, Gumbel, and large-deviation tail approximations and is not a mathematical theorem; Remark 5 is a literature comparison remark.
