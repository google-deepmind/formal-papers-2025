# Integral Kannappan–Sine Subtraction and Addition Law on Semigroups

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ajebbar Omar, Elqorachi Elhoucien, and Jafar Ahmed, *Integral Kannappan-Sine subtraction and addition law on semigroups* (`arXiv:2504.21057v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) strictly inside `namespace Papers.arxiv_2504_21057`.

## Source & Attribution

- **Title**: *Integral Kannappan-Sine subtraction and addition law on semigroups*
- **Author(s)**: Ajebbar Omar, Elqorachi Elhoucien, Jafar Ahmed
- **Copyright**: Copyright © 2025 Ajebbar Omar, Elqorachi Elhoucien, Jafar Ahmed (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.21057 (`arXiv:2504.21057v1`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, notation, lemma, proposition, remark, and theorem in Sections 2–4 of `arXiv:2504.21057v1` (`integral_kannappan-sine.tex`), together with the cited semigroup classifications of Ebanks (2023) and Aserrar–Elqorachi (2023), is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2504_21057/Defs.lean` | Section 2 (Notations 2.1–2.2; Eqs. 1.1, 1.2, 1.7, 1.8, 1.12, 2.1) | `discreteIntegral`, `IsMultiplicative`, `IsExponential`, `IsSpecialSineAdd`, `IsSineSub`, `IsSineAdd`, `IsIntegralKannappanSineSub`, `IsIntegralKannappanSineAdd`, `IsSpecialIntegralKannappanSineAdd`, `linearIndependent_exponentials`, `continuous_exponentials_of_linearComb`, `linearIndependent_exp_specialSineAdd`, `continuous_exp_of_specialSineAdd` |
| `Papers/arxiv_2504_21057/KannappanMultiplicative.lean` | Section 3, Proposition 3.1 (Eq. 3.1) | `IsIntegralKannappanMul`, `proposition_3_1_a`, `proposition_3_1_b`, `proposition_3_1_b_ne_zero`, `proposition_3_1_converse`, `proposition_3_1` |
| `Papers/arxiv_2504_21057/SineAdditionLaw.lean` | Cited semigroup sine addition law (Aserrar–Elqorachi 2023, Lemma 4.1 & Theorem 4.3) | `isSineAdd_involutive_invariant`, `isSineAdd_classification` |
| `Papers/arxiv_2504_21057/SineSubtractionLaw.lean` | Cited semigroup sine subtraction law (Ebanks 2023, Theorem 4.2) | `isSineSub_classification` |
| `Papers/arxiv_2504_21057/IntegralKannappanSineSubLemmas.lean` | Section 3, Lemma 3.2, Remark 3.3, Lemma 3.4, Lemma 3.5 | `lemma_3_3`, `remark_3_2`, `lemma_3_4`, `lemma_3_5` |
| `Papers/arxiv_2504_21057/IntegralKannappanSineSub.lean` | Section 3, Theorem 3.6 | `IsIntegralKannappanSineSubClassification`, `theorem_3_6`, `theorem_3_6_continuous` |
| `Papers/arxiv_2504_21057/IntegralKannappanSineAddLemmas.lean` | Section 4, Lemma 4.1, Lemma 4.2, Lemma 4.3 | `lemma_4_1_i`, `lemma_4_1_ii`, `lemma_4_1`, `lemma_4_2`, `lemma_4_3` |
| `Papers/arxiv_2504_21057/IntegralKannappanSineAdd.lean` | Section 4, Theorem 4.4 | `IsIntegralKannappanSineAddClassification`, `theorem_4_4`, `theorem_4_4_continuous` |
| `Papers/arxiv_2504_21057/WitnessesAndCounterexamples.lean` | Sections 1, 3, 4 (infinite-measure counterexamples and non-vacuity witnesses) | `infinite_discreteMeasure_exp_not_summable`, `infinite_discreteMeasure_sol_not_integrable`, `infinite_discreteMeasure_not_continuous`, `witness_proposition_3_1`, `witness_theorem_3_6`, `witness_theorem_4_4` |

## Formalization Notes

- **Finite-support convention for discrete measures (`integral_kannappan-sine.tex:98`)**: The paper writes a discrete measure on $S$ as $\mu = \sum_{i \in I} \alpha_i \delta_{z_i}$ without explicitly restricting $I$ to be finite, yet integrates arbitrary complex-valued functions $f : S \to \mathbb{C}$ against $\mu$, freely interchanges iterated integrals (Fubini), and asserts continuity preservation on topological semigroups (`integral_kannappan-sine.tex:643`). Without finite support (or unstated integrability and uniform convergence hypotheses), these claims fail even for countable discrete probability measures $\sum_{n=0}^{\infty} 2^{-(n+1)} \delta_{z_n}$:
  - `infinite_discreteMeasure_exp_not_summable` exhibits a continuous exponential $\chi$ on $(\mathbb{R}, \cdot)$ with $\chi \circ \sigma = \chi$ whose $\mu$-integral diverges, showing that the representation $f = (\int_S \chi \, d\mu)\chi$ of Proposition 3.1(b) (`integral_kannappan-sine.tex:133`) is not unconditionally defined without finite support;
  - `infinite_discreteMeasure_sol_not_integrable` exhibits a non-zero solution $(f, 0)$ in family (2) of Theorems 3.6 and 4.4 (`integral_kannappan-sine.tex:299, 565`) on a semigroup without identity whose translates $f(x\sigma(y)t)$ are $\mu$-integrable everywhere while $f$ itself is not $\mu$-integrable;
  - `infinite_discreteMeasure_not_continuous` exhibits a continuous function $f$ on $(\mathbb{R}, +)$ whose translates are summable everywhere against $\sum_{n=0}^{\infty} 2^{-(n+1)} \delta_n$, yet $x \mapsto \int_S f(x+t)\,d\mu(t)$ is discontinuous at $0$ (refuting the continuity-preservation step at `integral_kannappan-sine.tex:643` for infinite discrete measures).
  In Lean, $\mu$ is modeled as a finitely supported complex measure `μ : S →₀ ℂ` (`discreteIntegral μ h = μ.sum fun t c ↦ c * h t`), making this implicit finite-support convention explicit so that unconditional integration, Fubini interchange, and continuity hold for all $f : S \to \mathbb{C}$.
- **Minor typographical clarifications**:
  - In Lemma 4.3(i) (`integral_kannappan-sine.tex:498`), the first integral in the source LaTeX omits a second integral sign before $f(ts)\,d\mu(s)\,d\mu(t)$; `lemma_4_3_i` formalizes the intended double integral $\int_S \int_S f(ts)\,d\mu(s)\,d\mu(t)$.
  - In the continuity statement of Theorem 4.4 (`integral_kannappan-sine.tex:579`), the source text prints $\chi_1, \chi_1$ in place of $\chi_1, \chi_2$ and omits $\phi_\chi$; `theorem_4_4_continuous` proves continuity for all functions occurring in the classification families, including $\chi_1, \chi_2$, and $\phi_\chi$. Moreover, both `theorem_3_6_continuous` and `theorem_4_4_continuous` require only `[ContinuousMul S]` and do not need `Continuous σ`.
  - `proposition_3_1_a` and `lemma_4_2_i` do not require `Function.Involutive σ`, slightly generalizing the stated hypotheses.
- **Declaration naming for Lemma 3.2 and Remark 3.3**: In `Papers/arxiv_2504_21057/IntegralKannappanSineSubLemmas.lean`, the declaration `lemma_3_3` formalizes compiled Lemma 3.2 (`integral_kannappan-sine.tex:194-197`) and `remark_3_2` formalizes compiled Remark 3.3 (`integral_kannappan-sine.tex:252-254`).
