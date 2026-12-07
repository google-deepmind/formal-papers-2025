# Evaluating Six Apéry-like Series of Weight $5$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This section records statements verified against `main.tex` (`arXiv:2510.15008v1`, Jorge Antonio González Layja, *Evaluating Six Apéry-like Series of Weight $5$*) that require domain restrictions under standard principal branches.

### Equation (1.5) (`main.tex:97`)

- **Compiled statement**:
  $$\ln(1 + iz) = \frac{1}{2}\ln(1 + z^2) + i\arctan(z), \quad z \in \mathbb{C} \wedge z \neq \pm i.$$
- **Why false under standing assumptions**: Using the standard principal branches `Complex.log` ($\arg \in (-\pi, \pi]$) and `Complex.arctan` ($\arctan(z) = \frac{1}{2i}\ln\frac{1+iz}{1-iz}$), the identity fails on the ray $\{bi : b \in \mathbb{R},\ b < -1\}$, where $1 + iz = 1 - b > 2 > 0$ has imaginary part $0$ and positive real part, whereas $1 + z^2 = 1 - b^2 < 0$ crosses the branch cut $(-\infty, 0]$ of the principal logarithm, introducing an imaginary discrepancy of $\pi i$ (equivalently $\ln(1 + iz) = \frac{1}{2}\ln(1 + z^2) + i\arctan(z) - \pi i$ for $z = bi$ with $b < -1$).
- **Counterexample (`Papers.arxiv_2510_15008.log_one_add_I_mul_counterexample_neg_two_I`, `Papers/arxiv_2510_15008/Defs.lean`)**: At $z = -2i$ (so $z \neq \pm i$),
  $$\ln(1 + i(-2i)) = \ln 3 \neq \frac{1}{2}\ln(-3) + i\arctan(-2i).$$
- **Exact domain characterization (`Papers.arxiv_2510_15008.log_one_add_I_mul_iff`, `Papers/arxiv_2510_15008/Defs.lean`)**: For $z \in \mathbb{C}$ with $z \neq \pm i$, Equation `(1.5)` holds if and only if $\Re(z) \neq 0 \lor -1 < \Im(z)$ (in particular, it holds unconditionally for all real $x \in \mathbb{R}$, formalized in `Papers.arxiv_2510_15008.log_one_add_I_mul_ofReal`, which is the only form used in Section 2).

## Source & Attribution

- **Title**: *Evaluating Six Apéry-like Series of Weight $5$*
- **Author(s)**: Jorge Antonio González Layja
- **Copyright**: Copyright © 2025 Jorge Antonio González Layja (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.15008 (`arXiv:2510.15008v1`); DOI: https://doi.org/10.1080/10652469.2025.2507205; Published (`math.CO`, DOI `10.1080/10652469.2025.2507205`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This directory contains a Lean 4 formalization of `main.tex` (`arXiv:2510.15008v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with every declaration placed strictly inside `namespace Papers.arxiv_2510_15008`. All definitions, Section 1 preliminaries (`(1.1)`–`(1.5)`), Section 2 lemmas (`Lemma 1`–`Lemma 8` and Equations `(2.1)`–`(2.20)`), and Section 3 main theorem (`(3.1)`–`(3.3)` and the six closed-form evaluations `(i)`–`(vi)`) are stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- Harmonic and generalized harmonic numbers: `harmonic` (`Mathlib.NumberTheory.Harmonic.Defs`), `Harmonic.genHarmonic` (`PaperLib.NumberTheory.Harmonic.Defs`)
- Central binomial coefficients: `Nat.centralBinom` (`Mathlib.Data.Nat.Choose.Central`)
- Riemann zeta and polylogarithms: `riemannZeta` (`Mathlib.NumberTheory.LSeries.RiemannZeta`), `MultipleZeta.polylog` (`PaperLib.NumberTheory.MultipleZeta.ArakawaKaneko`), `TauCeti.Polylog.polylog` (`TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic`), `Complex.polylog` (`PaperLib.Analysis.SpecialFunctions.ComplexPolylog`)
- Polygamma, digamma, and beta functions: `Real.polygamma`, `Complex.polygamma` (`PaperLib.Analysis.SpecialFunctions.Polygamma`), `Real.digamma`, `ProbabilityTheory.beta` (`TauCeti.Analysis.SpecialFunctions.Beta`), `Complex.betaIntegral` (`Mathlib.Analysis.SpecialFunctions.Gamma.Beta`)

Where the source paper leaves analytic convergence conditions or branch cuts implicit, the formalization proves explicit unconditional `Summable`, `IntervalIntegrable`, `IntegrableOn`, and ordered partial-sum convergence statements (including the non-unconditional-summability witness `not_summable_cos_two_mul_div_at_pi_div_two` for Lemma 3 `(i)` and the sharp branch-cut characterization `log_one_add_I_mul_iff` with counterexample `log_one_add_I_mul_counterexample_neg_two_I` for Equation `(1.5)`, recorded in `## Formalization Notes`).

## Module Map

- `Papers/arxiv_2510_15008.lean` — root export module for `Papers.arxiv_2510_15008`.
- `Papers/arxiv_2510_15008/Defs.lean` — Apéry-like series definitions (`aperyWeight`, `aperyHarmonicTerm`, `aperyHarmonicSeries`), analytic generalized harmonic numbers (`analyticGenHarmonic`), and Section 1 preliminaries `(1.1)`–`(1.5)`.
- `Papers/arxiv_2510_15008/GeneratingAndLogMoments.lean` — Lemma 1 (`(i)`–`(iii)`, inverse-sine central-binomial generating functions) and Lemma 2 (`(i)`–`(v)`, unit-interval logarithmic beta moments).
- `Papers/arxiv_2510_15008/FourierLogTrig.lean` — Lemma 3 (`(i)`–`(viii)`, Fourier cosine expansions of $\ln(\sin x)$ and $\ln(\cos x)$ and moment integrals $\int_0^{\pi/2} x^r \ln(\sin x)\,dx$, $\int_0^{\pi/2} x^r \ln(\cos x)\,dx$ for $r \in \{1, 2, 3\}$).
- `Papers/arxiv_2510_15008/LowerWeightAndCotangent.lean` — Lemma 4 (`(i)`–`(iv)`, lower-weight Apéry-like series and $\int_0^{\pi/2} \cot(x)\ln^2(\cos x)\,dx$) and Lemma 6 (`(i)`–`(ii)`, Equations `(2.2)`–`(2.7)`).
- `Papers/arxiv_2510_15008/CubicLogTrigIntegrals.lean` — Lemma 5 (`(i)`–`(iii)` and Equation `(2.1)`, cubic logarithmic-trigonometric integrals).
- `Papers/arxiv_2510_15008/PolylogLogTrigIntegrals.lean` — unit-interval logarithmic moments, complex derivative and unit-argument evaluation of `TauCeti.Polylog.polylog`, and the principal-branch evaluation of $\mathrm{Li}_5(2)$.
- `Papers/arxiv_2510_15008/RealLogTrigReductions.lean` — real improper integral reductions `(2.8)`, `(2.10)`, `(2.11)`, `(2.13)`, `(2.15)`, and `(2.16)` entering Lemma 7.
- `Papers/arxiv_2510_15008/ComplexPolylogIntegrals.lean` — complex improper integral evaluations `(2.12)` and `(2.17)` entering Lemma 7.
- `Papers/arxiv_2510_15008/WeightFiveLogTrigIntegrals.lean` — Lemma 7 (`(i)`–`(ii)`, Equations `(2.9)` and `(2.14)`) and Lemma 8 (`(i)`–`(ii)`, Equations `(2.18)`–`(2.20)`).
- `Papers/arxiv_2510_15008/MainTheorem.lean` — Equations `(3.1)`–`(3.3)`, unconditional summability guards, closed-form evaluations `(i)`–`(vi)` (`main_theorem_i`–`main_theorem_vi`, bundled `main_theorem`), and `aperyHarmonicSeries` specializations.
- `## Formalization Notes` — verified branch-cut note for Equation `(1.5)`.
