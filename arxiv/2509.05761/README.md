# Spivey-Type Recurrence Relation for Fully Degenerate Bell Polynomials

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Spivey-type recurrence relation for fully degenerate Bell polynomials*
- **Author(s)**: Taekyun Kim, Dae San Kim
- **Copyright**: Copyright © 2025 Taekyun Kim, Dae San Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.05761 (`arXiv:2509.05761v1`, source file `TK_Kim_137.tex`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, generating-function identities, Spivey-type recurrence theorems, and classical $\lambda = 0$ / $\lambda \to 0$ limit corollaries in Sections 1 and 2 of Taekyun Kim and Dae San Kim, *Spivey-type recurrence relation for fully degenerate Bell polynomials* (`arXiv:2509.05761v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

General reusable theories of fully degenerate Bell polynomials/numbers (`PaperLib.Combinatorics.Enumerative.FullyDegenerateBell`) and two-variable higher-order Fubini and degenerate Fubini polynomials (`PaperLib.Combinatorics.Enumerative.TwoVarFubini`) are formalized in `PaperLib/` and recalled 1-to-1 inside `Papers.arxiv_2509_05761`. While Section 2 of the preprint carries out generating-function computations analytically over $\mathbb{R}$ for $\lambda \neq 0$ (and then lets $\lambda \to 0$), all formal generating-function factorizations are proved algebraically in `MvPowerSeries (Fin 2) R` over any commutative $\mathbb{Q}$-algebra $R$ using `PowerSeries.degExp` and `PowerSeries.degLog` without dividing by $\lambda$, and the resulting polynomial identities are lifted via multivariate polynomial evaluation in `MvPolynomial (Fin 2) ℤ` to arbitrary commutative rings $A$ (including $\lambda = 0$ and positive characteristic). Analytic convergent real exponential generating functions and continuous $\lambda \to 0$ limits are also established in `GeneratingFunctions.lean` and `Recurrence.lean`.

## Module Structure

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2509_05761.lean](Papers/arxiv_2509_05761/) | Top-level module re-exporting all formalization modules |
| [Definitions.lean](Papers/arxiv_2509_05761/Definitions.lean) | 1-to-1 recalls of classical Bell polynomials `bellPoly` (Eq. (8)), degenerate falling-factorial expansion (Eq. (6)), fully degenerate Bell polynomials/numbers `fullyDegenerateBellPoly`/`fullyDegenerateBellNum` (Eq. (9)), and two-variable higher-order Fubini polynomials `twoVarDegFubiniPoly`/`twoVarFubiniPoly` with boundary specializations (Eqs. (11)--(14)) |
| [GeneratingFunctions.lean](Papers/arxiv_2509_05761/GeneratingFunctions.lean) | Formal one-variable EGFs (Eqs. (8), (9), (11), (13)--(14)), derivative and reciprocal identities for `degLog` and `degExp`, bivariate addition laws `degLog_subst_add` and `degExp_subst_add`, convergent real EGFs (`Real.hasSum_degenerateExp_of_ne_zero`, `Real.hasSum_fullyDegenerateBellPoly`, `Real.hasSum_twoVarDegFubiniPoly`, `Real.hasSum_twoVarFubiniPoly`), and $\lambda \to 0$ real limits (Eq. (10)) |
| [BivariateEGF.lean](Papers/arxiv_2509_05761/BivariateEGF.lean) | Iterated formal derivative shift `PowerSeries.iterate_derivative_egf`, bivariate coefficient extraction in `MvPowerSeries (Fin 2) R`, and bivariate EGF factorizations (`MvPowerSeries.bivariate_egf_degenerateBellPoly`, `MvPowerSeries.bivariate_egf_fullyDegenerateBellNum`, `MvPowerSeries.bivariate_egf_fullyDegenerateBellPoly`, `MvPowerSeries.bivariate_egf_degenerateFubiniPoly`; Eqs. (15)--(20)) |
| [Recurrence.lean](Papers/arxiv_2509_05761/Recurrence.lean) | Kim--Kim Eq. (2) (`spivey_degenerateBellPoly`), Theorem 2.1 (`spivey_fullyDegenerateBellNum`), Theorem 2.2 / Eq. (4) (`spivey_fullyDegenerateBellPoly`), Theorem 2.3 (`spivey_degenerateFubiniPoly`), classical $\lambda = 0$ identities (Eq. (1), Eq. (3), $F_{n+m}(t)$), continuous $\lambda \to 0$ right-hand-side limits, and concrete witnesses on $\mathbb{Q}$ and $\mathbb{R}$ |

## Section-to-Declaration Mapping

| Source Location | Lean Declaration(s) (`Papers.arxiv_2509_05761`) |
| :--- | :--- |
| Section 1, Eq. (1) | `spivey_bellNum` |
| Section 1, Eq. (2) | `MvPowerSeries.bivariate_egf_degenerateBellPoly`, `spivey_degenerateBellPoly`, `tendsto_spivey_degenerateBellPoly_rhs_zero` |
| Section 1, Eq. (3) | `spivey_bellPoly` |
| Section 1, Eq. (4) & Section 2, Theorem 2.2 | `spivey_fullyDegenerateBellPoly` |
| Section 1, Eq. (5) | `PowerSeries.degExp`, `Real.degenerateExp` (via `PaperLib`), `Real.hasSum_degenerateExp_of_ne_zero` |
| Section 1, Eq. (6) | `degenerateDescFactorial_eq_sum_degStirlingSecond`, `Real.hasSum_degStirlingSecond_add_div_factorial`, `Real.tendsto_degenerateStirlingSecond_zero` |
| Section 1, Eq. (7) | `degenerateBellPoly`, `Real.hasSum_degenerateBellPoly`, `Real.tsum_degenerateBellPoly`, `Real.tendsto_degenerateBellPoly_zero` |
| Section 1, Eq. (8) | `bellPoly`, `bellPoly_def`, `bellPoly_one_right`, `PowerSeries.exp_subst_bellPoly`, `Real.hasSum_touchardBellPoly` |
| Section 1, Eq. (9) | `fullyDegenerateBellPoly`, `fullyDegenerateBellNum`, `PowerSeries.degExp_subst_fullyDegenerateBellPoly`, `PowerSeries.degExp_subst_fullyDegenerateBellNum`, `Real.hasSum_fullyDegenerateBellPoly` |
| Section 1, Eq. (10) | `Real.tendsto_fullyDegenerateBellPoly_zero`, `Real.tendsto_fullyDegenerateBellNum_zero` |
| Section 1, Eq. (11) | `twoVarDegFubiniPoly`, `twoVarFubiniPoly`, `PowerSeries.twoVarDegFubiniPoly_egf`, `PowerSeries.twoVarFubiniPoly_egf`, `Real.hasSum_twoVarDegFubiniPoly`, `Real.hasSum_twoVarFubiniPoly` |
| Section 1, Eq. (12) & $y = 0$ | `twoVarDegFubiniPoly_zero_fst`, `twoVarDegFubiniPoly_zero_snd`, `Real.tendsto_twoVarDegFubiniPoly_one_zero_snd_zero` |
| Section 1, Eqs. (13)--(14) | `twoVarFubiniPoly_one_zero_snd`, `twoVarDegFubiniPoly_one_zero_snd`, `PowerSeries.invOneSubPow_one_subst_exp`, `PowerSeries.invOneSubPow_one_subst_degExp`, `Real.hasSum_fubiniPoly`, `Real.hasSum_degenerateFubiniPoly`, `Real.tendsto_degenerateFubiniPoly_zero` |
| Section 2, Eqs. (15)--(16) & Theorem 2.1 | `PowerSeries.iterate_derivative_egf`, `MvPowerSeries.bivariate_egf_fullyDegenerateBellNum`, `spivey_fullyDegenerateBellNum`, `tendsto_spivey_fullyDegenerateBellNum_rhs_zero` |
| Section 2, Eqs. (17)--(18) & Theorem 2.2 | `MvPowerSeries.bivariate_egf_fullyDegenerateBellPoly`, `spivey_fullyDegenerateBellPoly`, `tendsto_spivey_fullyDegenerateBellPoly_rhs_zero` |
| Section 2, Eqs. (19)--(20) & Theorem 2.3 | `MvPowerSeries.bivariate_egf_degenerateFubiniPoly`, `spivey_degenerateFubiniPoly`, `spivey_fubiniPoly`, `tendsto_spivey_degenerateFubiniPoly_rhs_zero` |

## Formalization Notes

None.
