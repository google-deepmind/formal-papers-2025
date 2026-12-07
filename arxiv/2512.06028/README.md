# The Relationship Between Euler Numbers and Bernoulli Numbers with Ordered Partitions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kamyar Sepehri Pirayvatloo and Kazem Haghnejad Azar, *The Relationship Between Euler Numbers and Bernoulli Numbers with Ordered Partitions* (`arXiv:2512.06028v1`).

## Formalization Notes

1. **Gamma function shift and divergent series equality in `Lemma 3` (`Euler_Numbers_and_Bernoulli_Numbers.tex`, Eq. (23), lines 579–581 and 675–679)**:
   - **Note**: In `arXiv:2512.06028v1`, `Lemma 3` states that for every $\mathrm{Re}(x) > -\frac{1}{2}$,
     $$\Gamma\!\left(x + \frac{1}{2}\right) = \left(\frac{x}{e}\right)^{x}\sqrt{2\pi}\,\exp\!\left(-\sum_{n = 1}^{\infty}\frac{a_{n}}{(2n - 1)\left(x + \frac{1}{2}\right)^{2n - 1}}\right).$$
     Two issues prevent this identity from holding as an exact convergent equality on $\mathrm{Re}(x) > -\frac{1}{2}$:
     (i) substituting Eq. (26) ($U = \sum_{n=1}^{\infty} a_n p(n)$) into Eq. (1) yields the expansion for $\Gamma(x + 1)$ with leading factor $\left(\frac{x + 1/2}{e}\right)^{x + 1/2}\sqrt{2\pi}$, whereas Eq. (23) writes $\Gamma\!\left(x + \frac{1}{2}\right)$ and $\left(\frac{x}{e}\right)^x\sqrt{2\pi}$ while retaining $\left(x + \frac{1}{2}\right)^{2n-1}$ in the denominator; and
     (ii) because $a_n = \frac{B_{2n}}{2n}\!\left(1 - \frac{1}{2^{2n-1}}\right)$ grows factorially ($|a_n| \sim \frac{2(2n-1)!}{(2\pi)^{2n}}$), the infinite series $\sum_{n=1}^{\infty} \frac{a_n}{(2n - 1)\left(x + \frac{1}{2}\right)^{2n - 1}}$ diverges for every finite $x \in \mathbb{C}$, representing an asymptotic expansion as $\mathrm{Re}(x) \to +\infty$ rather than a convergent series.
   - **Counterexample**: At $x = 1$ (which satisfies $\mathrm{Re}(x) = 1 > -\frac{1}{2}$), the terms satisfy $\left|\frac{a_n}{(2n-1)(3/2)^{2n-1}}\right| \ge 1$ for all $n \ge 15$ (the bound fails for $n = 11, \dots, 14$, e.g. $\approx 0.0027$ at $n = 11$ and $\approx 0.636$ at $n = 14$, and is proved in Lean for all $n \ge 21$), so the series is not summable (diverges, and therefore evaluates to $0$ under Lean's `tsum` convention) and $\Gamma\!\left(\frac{3}{2}\right) = \frac{\sqrt{\pi}}{2} \ne e^{-1}\sqrt{2\pi}$. Formalized in `Papers.arxiv_2512_06028.lemma3_literal_false_at_one` (`Papers/arxiv_2512_06028/MainTheorems.lean`).
   - **Formalized statement**: The coefficients $a_n$ are rigorously defined by the finite convolution Eq. (24), $a_n = f(n) + \sum_{m_0=1}^{n-1} g(n, m_0) f(m_0)$ (`Papers.arxiv_2512_06028.gammaExpansionCoeff`), giving the exact formulas $a_n = -\frac{(2n-1)!}{2^{2n}} K_b(n) = \frac{B_{2n}}{2n}\!\left(1 - \frac{1}{2^{2n-1}}\right)$ (`Papers.arxiv_2512_06028.gammaExpansionCoeff_eq_bernoulliAuxCoeff` and `Papers.arxiv_2512_06028.gammaExpansionCoeff_eq_bernoulli`) and appearing in the asymptotic expansion of $\ln\Gamma(x + 1)$ as $\mathrm{Re}(x) \to +\infty$.

2. **Divergent analytic Hurwitz-zeta series in `Section 3.2` (`Result`, Eqs. (19)–(20))**:
   - **Note**: In `Section 3.2` (`Result`, Eqs. (19)–(20)), the source paper writes the infinite series identity
     $$\zeta(2m_0, x + 1) = \frac{1}{(2m_0 - 1)\left(x + \frac{1}{2}\right)^{2m_0 - 1}} + \sum_{z = 1}^{\infty} \frac{g(z + m_0, m_0)}{(2m_0 + 2z - 1)\left(x + \frac{1}{2}\right)^{2m_0 + 2z - 1}}.$$
     By `Lemma 2` (Eq. (22)) and `Lemma 4` (Eq. (27)), $g(z + m_0, m_0) = -\frac{a_z}{B(2z, 2m_0)}$, where $|a_z|$ grows factorially in $z$ and $1 / B(2z, 2m_0) = \frac{(2z + 2m_0 - 1)!}{(2z - 1)!(2m_0 - 1)!} \ge 1$ for $m_0 \ge 1$. Consequently, $g(z + m_0, m_0)$ grows factorially in $z$, and the analytic Hurwitz-zeta series in Eqs. (19)–(20) also diverges for every finite $x \in \mathbb{C}$ (representing an asymptotic expansion as $\mathrm{Re}(x) \to +\infty$ rather than a convergent series).
   - **Formalized statement**: The analytic infinite-series identity in Eqs. (19)–(20) is omitted; the combinatorial recurrence, two-step expansion, and closed-form factorial identities for $g(m_0 + n, m_0)$ are formalized in `Papers.arxiv_2512_06028.expansionCoeff_rec_step`, `Papers.arxiv_2512_06028.expansionCoeff_add_two`, and `Papers.arxiv_2512_06028.expansionCoeff_eq` (`Papers/arxiv_2512_06028/CompositionsAndLemmas.lean`).

3. **Unshifted Gamma derivative in `Section 2.6` (`Euler_Numbers_and_Bernoulli_Numbers.tex`, line 167)**:
   - **Note**: Directly following $\Gamma(x + 1) = \frac{\left(x + \frac{1}{2}\right)^{x + \frac{1}{2}}\sqrt{2}}{e^{x - A}}$ (Eq. (4)), `Section 2.6` differentiates the right-hand side with respect to $x$ but writes $\frac{d}{dx}\Gamma(x)$ instead of $\frac{d}{dx}\Gamma(x + 1)$ on the left-hand side:
     $$\frac{d}{dx}\Gamma(x) = \frac{\left(x + \frac{1}{2}\right)^{x + \frac{1}{2}}\sqrt{2}}{e^{x - A}}\left(\ln\!\left(x + \frac{1}{2}\right) + \frac{dA}{dx}\right) = \Gamma(x + 1)\psi(x + 1).$$
   - **Counterexample**: At $x = 1$, $\Gamma'(1) = -\gamma$ whereas $\Gamma(2)\psi(2) = 1 \cdot (1 - \gamma) = 1 - \gamma \ne -\gamma$. Formalized in `Papers.arxiv_2512_06028.sec2_6_gamma_deriv_discrepancy` (`Papers/arxiv_2512_06028/MainTheorems.lean`).
   - **Formalized statement**: Differentiating Eq. (4) gives $\frac{d}{dx}\Gamma(x + 1) = \Gamma(x + 1)\psi(x + 1)$ (as written in the following display in `Section 2.7`, line 177).

## Source & Attribution

- **Title**: *The Relationship Between Euler Numbers and Bernoulli Numbers with Ordered Partitions*
- **Author(s)**: Kamyar Sepehri Pirayvatloo, Kazem Haghnejad Azar
- **Copyright**: Copyright © 2025 Kamyar Sepehri Pirayvatloo, Kazem Haghnejad Azar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.06028 (`arXiv:2512.06028v1`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, classical background identities (Section 2), intermediate lemmas (`Lemma 1`–`Lemma 5`), main theorem (`Theorem 1`, Eqs. (9)–(14)), low-order evaluations, and Hessenberg determinant representations (Eqs. (31)–(37)) of `arXiv:2512.06028v1`. Every theorem is proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

See `## Formalization Notes` for discrepancies noted in `Lemma 3` (Eq. (23), lines 579–581 and 675–679) and `Section 2.6` (line 167) together with their compiling counterexamples, as well as the omission of the divergent analytic Hurwitz-zeta series in `Section 3.2` (`Result`, Eqs. (19)–(20)).

## Module Overview

- **[`Papers/arxiv_2512_06028.lean`](Papers/arxiv_2512_06028/)**: Top-level export module re-exporting all formalizations for `arXiv:2512.06028v1`.
- **[`Papers/arxiv_2512_06028/Defs.lean`](Papers/arxiv_2512_06028/Defs.lean)**:
  - **Core Definitions** (`Section 2.1`, `Section 2.8`, `Section 3.1`–`Section 3.4`): ordered-partition and recursive auxiliary sequences `K_b(n)` and `K_e(n)` (`bernoulliAuxCoeff`, `bernoulliAuxCoeffRec`, `eulerAuxCoeff`, `eulerAuxCoeffRec`), Gamma-series weight `f(n)` (`gammaSeriesWeight`), even-argument rational Beta function `B(2a, 2b)` (`natBeta`), transition kernel `j(a, b)` (`transitionKernel`), chain weight `T_λ(m₀)` (`compositionChainWeight`), Hurwitz-zeta expansion coefficient `g(n, m₀)` (`expansionCoeff`), logarithmic Gamma expansion coefficient `a_n` (`gammaExpansionCoeff`), and `(n + 1) × (n + 1)` Hessenberg determinant matrices (`bernoulliDetMatrix`, `eulerDetMatrix`).
- **[`Papers/arxiv_2512_06028/CompositionsAndLemmas.lean`](Papers/arxiv_2512_06028/CompositionsAndLemmas.lean)**:
  - **Section 2 Background**: Faulhaber's power-sum formula (`faulhaber_sum_pow`) and generalized harmonic sum representation via the Riemann zeta function (`generalizedHarmonic_eq_riemannZeta_sub`).
  - **Section 3.1–3.3 Recurrences & Lemmas 1–5**: equivalence of combinatorial and recursive definitions (`bernoulliAuxCoeff_eq_rec`, `bernoulliAuxCoeff_eq_bernoulliAuxCoeffRec`, `eulerAuxCoeff_eq_rec`, `eulerAuxCoeff_eq_eulerAuxCoeffRec`), triple-rule index correspondence (`SatisfiesTripleRules`, `triple_rules_prefix_and_sum`, `composition_satisfiesTripleRules`, `Lemma 1`), recursive expansion decomposition (`expansionCoeff_rec_step`, `expansionCoeff_add_two`), closed-form factorial evaluation of `j(a, b)`, `T_λ(m₀)`, `g(n + m₀, m₀)`, and `K_b(3) = -31/15120` (`transitionKernel_eq_factorial`, `compositionChainWeight_eq`, `expansionCoeff_eq`, `bernoulliAuxCoeff_three`, `Lemma 2`), Beta-function relation `a_n = -B(2n, 2m₀) g(n + m₀, m₀)` (`gammaExpansionCoeff_eq_neg_natBeta_mul`, `Lemma 4`), and the binomial recurrence and closed form `a_n = -((2n - 1)! / 2^(2n)) K_b(n)` (`gammaExpansionCoeff_rec`, `gammaExpansionCoeff_eq_bernoulliAuxCoeff`, `Lemma 5`).
- **[`Papers/arxiv_2512_06028/MainTheorems.lean`](Papers/arxiv_2512_06028/MainTheorems.lean)**:
  - **Section 3.1, 3.3, and 3.4 Main Results**: connections between `K_b(n)` and even Bernoulli numbers `B_{2n}` (`bernoulliAuxCoeff_eq_bernoulli_mul`, `bernoulli_two_mul_eq`, `gammaExpansionCoeff_eq_bernoulli`), exact table of `K_b(1)` through `K_b(6)` (`bernoulliAuxCoeff_table`), Hessenberg determinant representations (`det_eulerDetMatrix_eq`, `det_bernoulliDetMatrix_eq`), connections between `K_e(n)` and even Euler numbers `E_{2n}` (`eulerAuxCoeff_eq_eulerNumber_div`, `eulerNumber_two_mul_eq`), the combined statement of `Theorem 1` (`theorem_1`), and compiling counterexamples for `## Formalization Notes` (`lemma3_literal_false_at_one`, `sec2_6_gamma_deriv_discrepancy`).
- **Canonical shared carriers used**:
  - `Composition` (`Mathlib.Combinatorics.Enumerative.Composition`), `bernoulli` and `bernoulliPowerSeries` (`Mathlib.NumberTheory.Bernoulli`), `riemannZeta` (`Mathlib.NumberTheory.LSeries.RiemannZeta`), `Complex.Gamma` and `Complex.digamma` (`Mathlib.Analysis.SpecialFunctions.Gamma.Digamma`), `eulerNumber` (`PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial`), and `PowerSeries.cosh` / `PowerSeries.euler` (`PaperLib.NumberTheory.BernoulliPolynomial.HyperbolicGenerating`).
