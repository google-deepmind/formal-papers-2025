# A polynomial approach to Carlitz's $q$-Bernoulli numbers (`arXiv:2507.20384`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Lower Summation Index in the $q > 1$ Branch of the Jackson Integral

- **Source location**: `A-new-apprach-Carlitz-q-Bernoulli.tex`, Section 1 (line 135), `arXiv:2507.20384v1`.
- **Note**: For $q > 1$, the source writes the Jackson $q$-integral as
  $$\int_a^b f(t)\,d_q t := (q - 1) b \sum_{n=0}^{\infty} q^{-n} f(b q^{-n}) - (q - 1) a \sum_{n=0}^{\infty} q^{-n} f(a q^{-n}),$$
  starting the summation at $n = 0$ rather than $n = 1$ (cf. Kac and Cheung, *Quantum Calculus*, Ch. 19). Re-indexing $n \mapsto n - 1$ shows that this literal $n = 0$ expression equals $\int_{q a}^{q b} f(t)\,d_q t = F(q b) - F(q a)$ (where $D_q F = f$ and $F$ is continuous at $0$) rather than $F(b) - F(a)$ (`paperJacksonIntegralOn_eq_jacksonIntegralOn_mul`).
- **Counterexamples (Lean-verified under all standing assumptions)**:
  - `paperJacksonIntegralOn_const_one_counterexample` (`Papers/arxiv_2507_20384/QCalculus.lean`): taking $q = 2 > 0$ ($q \ne 1$), $f(t) = 1$, and $F(t) = t$ (which satisfies $D_2 F = 1$ everywhere and `ContinuousAt F 0`), the literal $n = 0$ formula evaluates to $2$ on $[0, 1]$, whereas $F(1) - F(0) = 1$, violating the Fundamental Theorem of $q$-Calculus stated immediately below it.
  - `paperJacksonIntegralOn_prop1_counterexample` (`Papers/arxiv_2507_20384/QCalculus.lean`): at $n = 0$ and $q = 2$ with $B_{0,2}(t) = 1$, the literal $n = 0$ integral over $[0, 1]$ evaluates to $2 \ne 1 = (2 - 1) \cdot 0^1 + 0^0$, violating Proposition 2.1 (Eq. (2.1)).
- **Formalization**: Start the $q > 1$ summation at $n = 1$ (`∑' n : ℕ, q ^ (-(n + 1 : ℤ)) * f (b * q ^ (-(n + 1 : ℤ)))`, equivalently `q * QCalculus.jacksonIntegral q⁻¹ f (b / q)`), formalized as `jacksonIntegralOn`. Under this standard Kac–Cheung convention, the Fundamental Theorem of $q$-Calculus (`jacksonIntegralOn_qDeriv`), Proposition 2.1 (`existsUnique_qBernoulliPoly`), Examples 2.4, Proposition 2.7, Theorem 2.8, Corollaries 2.9–2.10, Theorem 2.11, and Remark 2.12 all hold without modification for every $q > 0$ with $q \ne 1$.

## Source & Attribution

- **Title**: *A polynomial approach to Carlitz's $q$-Bernoulli numbers*
- **Author(s)**: Mohamed Mouzaia, Bakir Farhi
- **Copyright**: Copyright © 2025 Mohamed Mouzaia, Bakir Farhi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.20384v1 (`arXiv:2507.20384v1`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, propositions, theorems, corollaries, examples, and remarks in the compiled source `A-new-apprach-Carlitz-q-Bernoulli.tex` (`arXiv:2507.20384v1`, updated 2025-07-29), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside namespace `Papers.arxiv_2507_20384`.

One typographical discrepancy in the source's $q > 1$ branch of the Jackson integral definition (starting the sum at $n = 0$ instead of $n = 1$) is repaired using the standard Kac–Cheung $n = 1$ convention (`jacksonIntegralOn`); see `## Formalization Notes` for details and machine-checked counterexamples.

## Module Structure & Source Mapping

| Module | Source Sections & Labels | Key Declarations |
|:--- |:--- |:--- |
| [QCalculus.lean](Papers/arxiv_2507_20384/QCalculus.lean) | Section 1, Section 2 polynomial $q$-calculus | `jacksonIntegralOn`, `jacksonIntegralOn_of_one_lt`, `jacksonIntegralOn_qDeriv`, `qDeriv_jacksonIntegralOn`, `polyQDeriv`, `polyQAntideriv`, `eq_of_forall_natCast_qBracket_eval_eq`, `qExp_eval_eq_of_forall_natCast`, `paperJacksonIntegralOn` |
| [CarlitzPolynomials.lean](Papers/arxiv_2507_20384/CarlitzPolynomials.lean) | Section 1 (Eqs. (1.3)–(1.7)), Propositions 2.5–2.6, Carlitz $q \to 1$ limits | `etaQ`, `betaQ`, `etaQNum`, `betaQNum`, `etaQ_eq_sum`, `betaQ_eq_sum`, `betaQNum_zero`–`betaQNum_three`, `sum_qPow_mul_qInt_pow`, `hasDerivAt_etaQ`, `deriv_etaQ`, `tendsto_betaQNum_one`, `tendsto_betaQ_one` |
| [QBernoulli.lean](Papers/arxiv_2507_20384/QBernoulli.lean) | Section 1 (Eqs. (1.1)–(1.2)), Proposition 2.1 (Eq. (2.1)), Notation 2.3, Examples 2.4, Proposition 2.7, Theorem 2.8, Corollaries 2.9–2.10, Theorem 2.11, Remark 2.12 | `bernoulli_eq_sum_polynomial`, `intervalIntegral_bernoulliFun`, `eq_bernoulli_of_intervalIntegral`, `shiftRootSubspace`, `jacksonShiftEquiv`, `existsUnique_qBernoulliPoly`, `qBernoulliPoly`, `qBernoulliNum`, `qBernoulliAntideriv`, `qBernoulliPoly_zero`–`qBernoulliPoly_two`, `hasDerivAt_qBernoulliAntideriv_zero`, `qBernoulliAntideriv_eval_qBracket`, `deriv_qBernoulliAntideriv_eval_qBracket`, `qBernoulliNum_eq_betaQNum`, `qBernoulliPoly_eq_sum`, `tendsto_qBernoulliPoly_coeff`, `tendsto_qBernoulliPoly_eval`, `betaQ_eq_deriv_jacksonIntegralOn_qBernoulliPoly`, `betaQ_eq_deriv_jacksonIntegralOn_sub_one_div` |
