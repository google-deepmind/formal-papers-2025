# Formalization of *The Challenge of Computing Geode Numbers* (`arXiv:2508.10245v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of the mathematical definitions, theorems, recurrences, and concrete evaluations in Tewodros Amdeberhan, Manuel Kauers, and Doron Zeilberger, *The Challenge of Computing Geode Numbers* (`arXiv:2508.10245v1`).

All declarations live inside `namespace Papers.arxiv_2508_10245` across the modules under `Papers/arxiv_2508_10245/`, and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Tewodros Amdeberhan, Manuel Kauers, and Doron Zeilberger, *The Challenge of Computing Geode Numbers* (`arXiv:2508.10245v1`, `Cgeode.tex`).

### 1. Misprinted denominator factor in Theorem 1 (`Cgeode.tex:108`)

- **Compiled statement** (`Cgeode.tex:106-109`, `arXiv:2508.10245v1`):
  $$G(m_1, m_2) = \frac{1}{(2m_1 + 2m_2 + 3)(m_2 + m_3 + 1)} \cdot \frac{(2m_1 + 3m_2 + 3)!}{(m_1 + 2m_2 + 2)!\, m_1!\, m_2!}.$$
- **Note**: The denominator factor $(m_2 + m_3 + 1)$ contains an unbound variable $m_3$ in place of $m_1$. Taking $(m_1, m_2) = (1, 1)$ and $m_3 = 0$, the actual Geode number is $G(1, 1) = 16$ (as also stated on `Cgeode.tex:135`), whereas the literal right-hand side evaluates to $24$. Moreover, the equivalent first-order recurrences immediately following Theorem 1 (`Cgeode.tex:122-132`) use the intended factor $(m_1 + m_2 + 1)$.
- **Formalization (under standard Lean axioms)**:
  - Counterexample to the literal formula: `Papers.arxiv_2508_10245.theorem1_literal_typo_counterexample` (`Papers/arxiv_2508_10245/TwoDim.lean`), proving `geode2 1 1 ≠ geode2LiteralTypoFormula 1 1 0`.
  - Exact characterization: `Papers.arxiv_2508_10245.theorem1_literal_typo_iff`, proving `geode2 m₁ m₂ = geode2LiteralTypoFormula m₁ m₂ m₃ ↔ m₃ = m₁`.
  - Amended statement: `Papers.arxiv_2508_10245.theorem1_closed_form`, replacing $(m_2 + m_3 + 1)$ with $(m_1 + m_2 + 1)$, from which the first-order recurrences `theorem1_recurrence_m1`, `theorem1_recurrence_m2`, and `geode2_one_one` are derived.

## Source & Attribution

- **Title**: *The Challenge of Computing Geode Numbers*
- **Author(s)**: Tewodros Amdeberhan, Manuel Kauers, Doron Zeilberger
- **Copyright**: Copyright © 2025 Tewodros Amdeberhan, Manuel Kauers, Doron Zeilberger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.10245 (`arXiv:2508.10245v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

Every compiled mathematical definition, theorem, recurrence, and concrete benchmark value in `Cgeode.tex` is formalized directly on Mathlib polynomials (`MvPolynomial` and `Polynomial` over `ℚ`) under standard Lean axioms:

| Paper Item | Source Reference | Lean Declaration(s) |
| --- | --- | --- |
| Hyper-Catalan numbers $C(m_1, \dots, m_k)$ | `Cgeode.tex:60-64` | `hyperCatalan`, `hyperCatalanNat`, `hyperCatalan_eq_natCast`, `hyperCatalan_pos` |
| Polynomial $P_{n,k}(t_1, \dots, t_k)$ | `Cgeode.tex:66-69` | `geodeNumPoly`, `coeff_geodeNumPoly` |
| The Geode Theorem ($t_1 + \dots + t_k \mid P_{n,k}$) | `Cgeode.tex:73-74` | `geode_theorem` |
| Geode polynomial $Q_{n,k} = P_{n+1,k}/(t_1 + \dots + t_k)$ | `Cgeode.tex:78-81` | `geodePoly`, `varSum_mul_geodePoly` |
| Geode numbers $G(m_1, \dots, m_k)$ & step-sum uniqueness | `Cgeode.tex:85-86`, `220-223` | `geodeNumber`, `geodeNumber_step_sum`, `geodeNumber_unique_of_step_sum` |
| Benchmark value $G(4, 7, 8) = 11258614474275030033600$ | `Cgeode.tex:91` | `geode3_four_seven_eight` |
| Theorem 1 (closed form for $G(m_1, m_2)$) | `Cgeode.tex:106-109` | `theorem1_closed_form`, `theorem1_literal_typo_counterexample`, `theorem1_literal_typo_iff` |
| 2D first-order recurrences & $G(1, 1) = 16$ | `Cgeode.tex:118-135` | `theorem1_recurrence_m1`, `theorem1_recurrence_m2`, `geode2_one_one` |
| 3D single-sum closed representation | `Cgeode.tex:220-237` | `geode3_eq_closedForm`, `geode3_eq_closed_sum` |
| Theorem 2 (3D second-order recurrences of degrees 11, 14, 17) | `Cgeode.tex:146-163` | `theorem2_recurrence_m1`, `theorem2_recurrence_m2`, `theorem2_recurrence_m3`, `theorem2` |
| Theorem 3 (diagonal $G(n, n, n)$ recurrence of degree 35) | `Cgeode.tex:176-188` | `theorem3_recurrence`, `theorem3`, `geode3Diag_one`, `geode3Diag_two`, `geode3Diag_unique_of_recurrence` |

Notes on non-theorem content:
- A typographical discrepancy in the denominator of Theorem 1 (`Cgeode.tex:108`, printing $(m_2 + m_3 + 1)$ instead of $(m_1 + m_2 + 1)$) is documented in `## Formalization Notes` with a formal counterexample and adjusted formulation.
- Companion Maple package timings, external output file links, and the closing informal discussion of four- and higher-dimensional computation challenges and OEIS prize offers (`Cgeode.tex:46-50, 89-97, 165-170, 190-194, 239-255`) are commentary rather than formal mathematical theorems.

## Module Structure

- `Papers/arxiv_2508_10245/Defs.lean`: Hyper-Catalan numbers, homogeneous polynomials $P_{n,k}$, generating-function proof of the Geode Theorem, Geode polynomials $Q_{n,k}$, Geode numbers $G(m_1, \dots, m_k)$, step-sum recurrence, and uniqueness.
- `Papers/arxiv_2508_10245/TwoDim.lean`: Two-dimensional Geode numbers $G(m_1, m_2)$, Theorem 1, literal-typo counterexample and characterization, first-order linear recurrences, and $G(1, 1) = 16$.
- `Papers/arxiv_2508_10245/ThreeDimBasis.lean`: Single-sum binomial representation of $G(m_1, m_2, m_3)$, four elementary shift identities for the auxiliary sum $S(A, B, C, m_3)$, composite $\Delta = (2, 2, 1, 0)$ step, positivity, and concrete values $G(1, 1, 1) = 319$, $G(2, 2, 2) = 669123$, $G(4, 7, 8) = 11258614474275030033600$.
- `Papers/arxiv_2508_10245/ThreeDimM1.lean`: Trivariate total-degree and diagonal-leading-coefficient machinery (`HasDegDiagLead`) and the coordinate-$m_1$ second-order recurrence of exact total degree 11.
- `Papers/arxiv_2508_10245/ThreeDim.lean`: Coordinate-$m_2$ (exact total degree 14) and coordinate-$m_3$ (exact total degree 17) second-order recurrences, denominator positivity, and the combined headline Theorem 2.
- `Papers/arxiv_2508_10245/Diagonal.lean`: Univariate degree machinery (`HasDegLead`), first-order inhomogeneous diagonal step, exact degree-35 second-order recurrence for $G(n, n, n)$, denominator positivity, combined headline Theorem 3, and uniqueness from $G(1, 1, 1) = 319$ and $G(2, 2, 2) = 669123$.
