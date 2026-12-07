# A Novel Approach to find Exact Solutions of Nonlinear ODE Systems: Applications to Coupled Non-Integrable and Integrable mKdV Equations (`arXiv:2508.16542v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Prakash Kumar Das**, *"A Novel Approach to find Exact Solutions of Nonlinear ODE Systems: Applications to Coupled Non-Integrable and Integrable mKdV Equations"* (`arXiv:2508.16542v1`), inside `namespace Papers.arxiv_2508_16542`.

## Source & Attribution

- **Title**: *A Novel Approach to find Exact Solutions of Nonlinear ODE Systems: Applications to Coupled Non-Integrable and Integrable mKdV Equations*
- **Author(s)**: Prakash Kumar Das
- **Copyright**: Copyright © 2025 Prakash Kumar Das (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.16542 (`arXiv:2508.16542v1`); arXiv nlin.SI (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, constructions, intermediate lemmas, and main theorems in this formalization are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no conditional conjecture hypotheses.

Matrix-coefficient differential operators, Adomian polynomials, block Wronskians, formal power series multiplicative inverses, and localized traveling-wave solutions are represented directly on canonical Mathlib carriers (`Matrix (Fin m) (Fin m) ℝ`, `Fin m → ℝ`, `iteratedDeriv`, `Matrix.adjugate`, `PowerSeries R`, `PowerSeries.invOfUnit`, `HasSum`, `Filter.Tendsto`).

## Module Map

| Module | Contents & Source Correspondence (`arXiv:2508.16542v1`) |
|:--- |:--- |
| `Papers/arxiv_2508_16542/Defs.lean` | Core definitions (`linearMatrixODE`, `matIteratedDeriv`, `linearMatrixODEMat`, `adomianPoly`, `blockWronskian`, `multInvRec`, `geomTailSum`) and evaluation APIs (Secs. 2–3). |
| `Papers/arxiv_2508_16542/MMVPTheory.lean` | Section 2: linearity of `linearMatrixODE`, truncation invariance of `adomianPoly`, power-series reductions `\eqref{eq1p7}` ($p = 1/2$) and `\eqref{eq1p8}` ($p = 1$), variation of parameters ansatz `vpAnsatz`, block Wronskian modified Cramer's rule `mmvpParamDeriv` (`\eqref{eq2p10}`–`\eqref{eq2p12}`), and inductive soundness of the recursive MMVP schemes `\eqref{eq2p13}` and `\eqref{eq2p15}`. |
| `Papers/arxiv_2508_16542/PowerSeriesInverse.lean` | Section 3: existence, uniqueness, and recurrence equivalence (`multInvRec`, `\eqref{mi1}`) for multiplicative inverses of formal power series, shift-by-$X$ factorization, finite truncation (`eq_sum_range_of_coeff_eq_zero_gt`, `hasSum_eq_inv_sum_range`), and formal/analytic geometric-tail summation (`one_sub_C_mul_X_mul_mk_eq_of_geomTail`, `hasSum_geomTail`, `hasSum_eq_inv_geomTailSum_of_cauchy`). |
| `Papers/arxiv_2508_16542/NonIntegrableMKdV.lean` | Section 4.1 (`Example 1`, `\eqref{ex2eq1}`–`\eqref{mip2}`): coupled non-integrable mKdV PDE, diagonal scalar mKdV reduction, traveling-wave ODE reduction, fundamental matrix solutions, nonsingular $9 \times 9$ block Wronskian determinant ($\det \mathcal{W}(\xi) = -8\sigma_1^9$), MMVP iterates $\mathbf{y}_0, \dots, \mathbf{y}_3$, multiplicative inverse coefficients `\eqref{mip1}`, impossibility of $\zeta^2$-truncation, and exact parameter sets `\eqref{mip2}`. |
| `Papers/arxiv_2508_16542/NonIntegrableMKdVSolutions.lean` | Section 4.1 (`\eqref{mip3}`–`\eqref{mip6}` and Case 2): finite truncation summation for `Set-1`, `Set-2`, and `Set-3`, smoothness (`ContDiff ℝ ⊤`), strict denominator positivity, exact ODE and PDE verification for `Solution-1`, `Solution-2`, and `Solution-3`, Case 1 localized decay ($\xi \to -\infty$), and Case 2 reflection invariance ($\xi \mapsto -\xi$). |
| `Papers/arxiv_2508_16542/IntegrableMKdVMiura.lean` | Section 4.2 (`Example 2`, `\eqref{ex2ex1}`–`\eqref{ex2ex8}`): integrable coupled KdV PDE, Miura transformation (`miuraTransform`), differential-algebraic proof that `miuraTransform` maps solutions of the integrable coupled mKdV PDE to solutions of the integrable coupled KdV PDE, traveling-wave ODE reduction, fundamental matrix solutions, and nonsingular $9 \times 9$ block Wronskian determinant ($\det \mathcal{W}(\xi) = -8\lambda^9$). |
| `Papers/arxiv_2508_16542/IntegrableMKdVSolutions.lean` | Section 4.2 (`\eqref{ex2ex10}`–`\eqref{mip9}` and Case 2): MMVP iterates $\mathbf{y}_0, \dots, \mathbf{y}_3$, multiplicative inverse coefficients `\eqref{mip0}` with geometric tail ratios $\pm \frac{\zeta^2(c_1^2 - c_2 c_3)}{4k^2\lambda^2}$, closed-form generating functions `\eqref{mip6a}`, exact coupled mKdV and Miura-KdV solutions `\eqref{mip7}`–`\eqref{mip9}`, and Case 1 / Case 2 localized decay ($\xi \to \mp\infty$). |
| `Papers/arxiv_2508_16542.lean` | Top-level public umbrella re-exporting all modules of the formalization. |
