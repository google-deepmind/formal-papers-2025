# Mathematical proof of errors in Capasso's excess noise factor formula for an $n$-step staircase multiplier (`arXiv:2506.09649v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ankitha E. Bangera's preprint analyzing Capasso's excess noise factor formula for $n$-step staircase avalanche photodiodes (APDs) and proving that for $n \ge 2$ steps and interior impact-ionization probability $0 < p < 1$, Capasso's formula disagrees strictly with Friis' cascade noise factor formula because stage-wise amplitude/particle gains $M_j = 1 + p$ were substituted in place of stage-wise power gains $G_j = M_j^2 = (1 + p)^2$.

## Source & Attribution

- **Title**: *Mathematical proof of errors in Capasso's excess noise factor formula for an n-step staircase multiplier*
- **Author(s)**: Ankitha E Bangera
- **Copyright**: Copyright © 2025 Ankitha E Bangera (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.09649 (`arXiv:2506.09649v1`); arXiv eess.SP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, moment identities, algebraic equivalences, cascade derivations, strict comparison inequalities, and numerical illustrations in `arXiv:2506.09649v1` are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In the source manuscript, minor typographical slips appear in intermediate display steps—specifically dummy summation index `x` instead of `i` in Equation (3), `+ 1` instead of `- 1` before immediate cancellation in Equations (10) and (12), and `(1+p)^n` instead of `(1+p)^{n-1}` at the end of the ellipsis before `(1+p)^{n+1}` in Equation (13). Each formalized statement and proof matches the author's intended expression established on the immediately following display line.

## Module Structure

| Module | Summary |
|:--- |:--- |
| `Papers/arxiv_2506_09649.lean` | Root umbrella importing all formalization modules. |
| `Papers/arxiv_2506_09649/Defs.lean` | Bernoulli single-step gain distribution (`ProbabilityTheory.bernoulliMeasure (2 : ℝ) (1 : ℝ) p`), expectation and variance lemmas, and definitions for Equations (1)–(8). |
| `Papers/arxiv_2506_09649/EquivalenceAndCascade.lean` | Equivalence of Equations (1)–(4), homogeneous reduction, and cascade derivations for Equations (7)–(13). |
| `Papers/arxiv_2506_09649/FriisComparisonAndIllustrations.lean` | Closed-form evaluation of Friis' cascade formula (Equation 6), strict inequality `Friis < Capasso` and `Capasso ≠ Friis` for $n \ge 2$ and $0 < p < 1$, and Appendix A Illustrations 1–3b. |

## Source-to-Lean Correspondence

| Preprint Reference | Lean Declaration(s) |
|:--- |:--- |
| Section 2, step gain distribution & moments | `stepGainMeasure`, `stepMeanGain_eq`, `stepMeanGain_eq_delta`, `stepGainVariance_eq`, `stepGainVariance_eq_delta`, `staircaseMeanGain_eq`, `staircaseMeanGain_eq_delta` |
| Section 2, Equation (1) | `capassoNoiseFactorDeltaSum_eq_capassoNoiseFactorDelta` |
| Section 2, Equations (1) & (2) | `capassoNoiseFactorDelta_eq_capassoNoiseFactorProb` |
| Section 2, Equation (3) | `capassoNoiseFactorInhom_eq_inhomProb`, `capassoNoiseFactorInhom_eq_probMeasure`, `capassoNoiseFactorInhomProb_eq_inhomDelta`, `capassoNoiseFactorInhomProb_const_eq_prob` |
| Section 2, Equation (4) | `capassoNoiseFactorMoment_eq_prob`, `capassoNoiseFactorMoment_probMeasure` |
| Section 2, Equations (5) & (6) | `cascadeGainNoiseFactor`, `friisCascadeNoiseFactor` |
| Subsection 2.1, Equations (7) & (8) | `stepExcessNoiseFactor`, `capassoNoiseFactorProb_one_eq_stepExcessNoiseFactor`, `cascadeGainNoiseFactor_one_eq_friis` |
| Subsection 2.1, Equations (9)–(13) | `cascadeGainNoiseFactor_two_eq_capassoNoiseFactorProb`, `cascadeGainNoiseFactor_three_eq_capassoNoiseFactorProb`, `cascadeGainNoiseFactor_eq_capassoNoiseFactorProb` |
| Subsection 2.1, main refutation theorem | `friisCascadeNoiseFactor_uniform_eq`, `friis_lt_capasso_of_two_le`, `capasso_ne_friis_of_two_le`, `capasso_ne_friis_probMeasure` |
| Appendix A, Illustration 1 | `illustration_1_exact`, `illustration_1_approx` |
| Appendix A, Illustrations 2a & 2b | `illustration_2a_exact`, `illustration_2a_approx`, `illustration_2a_ne`, `illustration_2b_exact` |
| Appendix A, Illustrations 3a & 3b | `illustration_3a_exact`, `illustration_3a_approx`, `illustration_3a_ne`, `illustration_3b_exact` |
