# Formalization of *A Probability Puzzle* (`arXiv:2501.03238v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

**Source**: Daniel Otero, *A Probability Puzzle*, `arXiv:2501.03238v1` (`main.tex`).

None. All definitions, summation identities, conditional probability decompositions, and numerical evaluations in `arXiv:2501.03238v1` formalize directly without statement discrepancies.

## Source & Attribution

- **Title**: *A Probability Puzzle*
- **Author(s)**: Daniel Otero
- **Copyright**: Copyright © 2024 Daniel Otero (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.03238 (`arXiv:2501.03238v1`); arXiv math.HO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

This formalization covers the complete mathematical model and conditional-probability solution of Daniel Litt's urn puzzle presented in Section 2 of Daniel Otero, *A Probability Puzzle* (`arXiv:2501.03238v1`), proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

1. **Probability Space (`Papers/arxiv_2501_03238/Model.lean`)**:
   - Models an urn of `100` balls whose number of red balls `R` is uniformly distributed on `{0, 1, …, 100}`, followed by two sequential draws without replacement, via the joint sample space `UrnOutcome := Fin 101 × Fin 100 × Fin 100` and induced probability measure `urnMeasure : Measure UrnOutcome`.
   - Defines the events `eventReq r` (`R = r`), `eventR1` (`r₁`, first draw red), `eventR2` (`r₂`, second draw red), and `eventG2` (`g₂`, second draw green).
   - Proves `urnMeasure (eventReq r) = 1 / 101`, `urnMeasure[eventR1 | eventReq r] = r / 100`, and `urnMeasure[eventR1 ∩ eventR2 | eventReq r] = (r / 100) * ((r - 1) / 99)`, along with the vanishing edge cases at `r = 0` and `r ≤ 1` and the law of total probability decompositions over `r ∈ {2, …, 100}` and `r ∈ {1, …, 100}`.

2. **Summation Identities & Main Result (`Papers/arxiv_2501_03238/Solution.lean`)**:
   - Proves the triangular number identity `∑_{i=1}^n i = n (n + 1) / 2` (`sum_id_Icc`) and square pyramidal number identity `∑_{i=1}^n i² = n (n + 1) (2 n + 1) / 6` (`sum_sq_Icc`).
   - Evaluates the unconditional probabilities `urnMeasure (eventR1 ∩ eventR2) = 1 / 3` (`urnMeasure_eventR1_inter_eventR2`) and `urnMeasure eventR1 = 1 / 2` (`urnMeasure_eventR1`).
   - Proves the conditional probabilities `urnMeasure[eventR2 | eventR1] = 2 / 3` (`cond_eventR2_given_eventR1` and `cond_eventR2_given_eventR1_toReal`) and `urnMeasure[eventG2 | eventR1] = 1 / 3` (`cond_eventG2_given_eventR1` and `cond_eventG2_given_eventR1_toReal`), and establishes the strict inequality `urnMeasure[eventG2 | eventR1] < urnMeasure[eventR2 | eventR1]` (`cond_eventG2_lt_cond_eventR2` and `cond_eventG2_lt_cond_eventR2_toReal`).

## Source Correspondence

| Source Reference (`main.tex`) | Lean Declaration (`Papers.arxiv_2501_03238`) |
|:--- |:--- |
| Section 2, Eq. `prob` (lines 67–70) | `cond_eventR2_given_eventR1_eq_div` |
| Section 2, prior distribution of `R` (line 72) | `urnMeasure_eventReq` |
| Section 2, total probability for `P(r₁ ∩ r₂)` (lines 74–85) | `cond_eventR1_inter_eventR2_given_le_one`, `urnMeasure_eventR1_inter_eventR2_total` |
| Section 2, total probability for `P(r₁)` (lines 87–90) | `cond_eventR1_given_zero`, `urnMeasure_eventR1_total` |
| Section 2, conditional probabilities given `R = r` (line 101) | `cond_eventR1_given_eventReq`, `cond_eventR1_inter_eventR2_given_eventReq` |
| Section 2, rational simplification & `P(r₂ \mid r₁) = 2/3` (lines 102–106) | `cond_eventR2_given_eventR1_ratio`, `urnMeasure_eventR1_inter_eventR2`, `urnMeasure_eventR1`, `cond_eventR2_given_eventR1`, `cond_eventR2_given_eventR1_toReal` |
| Section 2, red vs. green comparison on the second draw (line 109) | `cond_eventG2_given_eventR1`, `cond_eventG2_given_eventR1_toReal`, `cond_eventG2_lt_cond_eventR2`, `cond_eventG2_lt_cond_eventR2_toReal` |
| Section 2, square pyramidal sum formula (lines 111–115) | `sum_sq_Icc`, `sum_sq_Icc_100`, `sum_sq_Icc_2_100` |
| Section 2, triangular sum formula (lines 117–121) | `sum_id_Icc`, `sum_id_Icc_100`, `sum_id_Icc_2_100` |

## Building

```bash
lake build
```
