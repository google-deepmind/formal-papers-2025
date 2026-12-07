# Excess Noise Factor Expressions for Staircase Avalanche Photodiodes (`arXiv:2506.14722v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ankitha E. Bangera, *"A stochastic noise model based excess noise factor expressions for staircase avalanche photodiodes"* (`arXiv:2506.14722v1`).

## Source & Attribution

- **Title**: *A stochastic noise model based excess noise factor expressions for staircase avalanche photodiodes*
- **Author(s)**: Ankitha E Bangera
- **Copyright**: Copyright © 2025 Ankitha E Bangera (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.14722 (`arXiv:2506.14722v1`); arXiv eess.SP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate derivations, analytical properties, numerical illustrations, and equivalence theorems in Sections 2–3 and Appendices A–C of `arXiv:2506.14722v1` are formalized inside `namespace Papers.arxiv_2506_14722` on canonical `Mathlib` probability spaces (`Measure`, `IsProbabilityMeasure`, `ProbabilityTheory.iIndepFun`, `ProbabilityTheory.variance`, `PMF`, and `Measure.pi`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Experimental fabrication measurements cited from external literature in Section 3.1 are external physical data; the theoretical model evaluation at average staircase gain $7.24$ is verified formally.

## Module Structure

| Module | Source Coverage | Summary |
|:--- |:--- |:--- |
| `Papers/arxiv_2506_14722/Defs.lean` | Sections 2–3, Appendices A–C | Excess noise factor, noise current spectral intensity, discrete layer-wise and Bernoulli impact-ionization laws, canonical product probability measure (`PMF` + `Measure.pi`), closed-form multilayer/staircase formulas, and Bangera's cascade network definitions (`eqn_2`, `eqn_4`–`eqn_17`, `Appendix_A_eqn_1`, `Appendix_B_eqn_1`, `Appendix_C_eqn_1`–`Appendix_C_eqn_4`). |
| `Papers/arxiv_2506_14722/MultilayerAPD.lean` | Section 2.1, Appendix B | Variance identity for excess noise factor, absorption-gain scaling of noise current spectral intensity, single-layer moments, and generalized $n$-layer graded-bandgap APD mean gain and excess noise factor expressions (`eqn_1`–`eqn_8`, `Appendix_B_eqn_1`–`Appendix_B_eqn_8`), instantiated on the canonical product space. |
| `Papers/arxiv_2506_14722/StaircaseAPD.lean` | Section 2.2, Equation (14), Appendix A | Specialization to Bernoulli step ionization ($m = 1$), stepwise variance $p_x(1 - p_x)$, joint $2^n$-outcome cylinder probabilities, explicit 1-step, 2-step, and 3-step derivations, elementary symmetric polynomial expansions, and general/equal-probability $n$-step staircase formulas (`eqn_9`–`eqn_14`, `Appendix_A_eqn_1`–`Appendix_A_eqn_28`). |
| `Papers/arxiv_2506_14722/CascadeEquivalence.lean` | Section 3, Section 3.2, Appendix C | Boundary regimes ($p = 0, 1$), step-count monotonicity, unimodality and exact peak $9/8$ at $p = 1/3$, theoretical benchmark at gain $7.24$, Bangera's cascade network identities, product-of-independent-gains variance identity, equivalence $F_{\mathrm{T}_n}^{\mathrm{Bang}} = F(M_{\mathrm{S}})$, and Illustrations 1–3 (`eqn_15`–`eqn_19`, `Appendix_C_eqn_1`–`Appendix_C_eqn_6`). |
| `Papers/arxiv_2506_14722.lean` | All | Root module re-exporting all submodules. |
