# Partitions with Durfee Triangles of Fixed Size (`arXiv:2507.19047`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of N. Guru Sharan and Armin Straub, *"Partitions with Durfee triangles of fixed size"* (`arXiv:2507.19047`), located strictly inside `namespace Papers.arxiv_2507_19047`.

## Source & Attribution

- **Title**: *Partitions with Durfee triangles of fixed size*
- **Author(s)**: N. Guru Sharan, Armin Straub
- **Copyright**: Copyright © 2025 N. Guru Sharan, Armin Straub (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.19047v1 (`arXiv:2507.19047v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source**: `partitions-rook-decomposition.tex` (`arXiv:2507.19047`, July 23, 2025).
- **Open questions in Section 6**: The conditional evaluation of $\varphi_k(-1)$ assuming $\alpha_d(-1) = (-1)^{\lfloor d/2 \rfloor}$ is formalized as `phiPoly_eval_neg_one_of_alphaPoly_parity`, and the general modular congruence criterion and Example 6.1 ($k = 3, 4, 5, 6$) are proved unconditionally. Conjectured properties explicitly framed as open/numerical problems in the paper (denominator minimality for general $k$, irreducibility of $\alpha_d$ and $\varphi_k$, the exact formula for $\alpha_d(-1)$, and whether $R_{2k}(n)$ and $R_{2k+1}(n)$ always share eventual period modulo $2$) are not claimed as proved theorems.

## Module Overview

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2507_19047.Defs` | `triangularNumber`, `durfeeTriangleYD`, `durfeeTriangle`, $R_k(n)$, $f_k(n)$, $a_d(n)$, univariate series $\mathcal{F}_k, F_k, A_d$, and bivariate series $\mathbf{A}, \mathbf{F}$. |
| `Papers.arxiv_2507_19047.Decomposition` | Bijective Durfee-triangle decomposition, Lemma 2.1, partition characterizations of $a_d(n)$ (Remark 3.2), Example 3.1 ($a_3(5) = 9$), and bivariate identity. |
| `Papers.arxiv_2507_19047.MultivariateRational` | Multivariate series $A_d(x_1, \dots, x_d)$, diagonal specialization, and Lemma 3.4. |
| `Papers.arxiv_2507_19047.Asymptotics` | Bounded-part partition GF, cyclotomic partial-fraction asymptotic for $\gamma_d(q)/(q; q)_d$, comparison bounds, and Lemma 3.6. |
| `Papers.arxiv_2507_19047.StepRationality` | Multivariate denominator Lemma 3.5, Theorem 3.3, $\alpha_4(q)$ factorization, and $A_1, \dots, A_4$. |
| `Papers.arxiv_2507_19047.NormDurfeeRationality` | Figure 1, Corollary 3.7, Theorem 4.1, Lemma 4.2, Theorem 1.1, $\varphi_k(1) = 2^k$, Example 4.3 ($\varphi_6$), and $F_1, \dots, F_4$. |
| `Papers.arxiv_2507_19047.RecurrenceQuasiPoly` | Shifted C-finite GF, Lemma 5.1, Examples 5.2–5.3, Theorem 5.4 / Theorem 1.2, Remark 5.5, Example 5.6, Andrews floor formula, and Corollary 5.7. |
| `Papers.arxiv_2507_19047.ModularCongruences` | Conditional $\varphi_k(-1)$ formula, general congruence criterion, and Example 6.1 ($k = 3, 4, 5, 6$). |

## Result Correspondence

| Paper Reference | Main Lean Declaration(s) |
| :--- | :--- |
| Theorem 1.1 (`thm:Rk:gf:rat:intro`) | `polyQPochhammer_mul_durfeeTriangleSeries`, `constantCoeff_phiPoly`, `natDegree_phiPoly`, `coeff_top_phiPoly`, `phiPoly_eval_neg_one_of_odd` |
| Theorem 1.2 (`thm:Rk:asy:intro`) | `durfeeTriangleCount_isBigO` |
| Figure 1 (`fig:durfee`) | `fig1Partition`, `durfeeTriangle_fig1`, `durfeeSquare_fig1` |
| Lemma 2.1 (`lem:F:gf`) | `durfeeTriangleDecompEquiv`, `durfeeTriangleCount_eq_sum`, `durfeeTriangleSeries_eq_sum` |
| Section 3, Example 3.1, Remark 3.2 | `stepCount_eq_card_partition_durfeeTriangle`, `stepCount_eq_card_partition_shifted`, `stepCount_eq_card_partition_smallest_part`, `stepCount_three_five`, `stepSeries_one..four` |
| Theorem 3.3 (`thm:Aq:denom`) | `alphaPoly`, `polyQPochhammer_mul_stepSeries`, `constantCoeff_alphaPoly`, `natDegree_alphaPoly`, `coeff_top_alphaPoly`, `leadingCoeff_alphaPoly_eq` |
| Lemma 3.4 (`lem:Ax:rec`) | `mvStepSeries`, `mvDiagEval_mvStepSeries`, `mvStepSeries_rec` |
| Lemma 3.5 (`lem:Ax:denom`) | `mvAlphaPoly`, `mvPrefixProd_mul_mvStepSeries`, `constantCoeff_mvAlphaPoly`, `degreeOf_mvAlphaPoly`, `coeff_top_mvAlphaPoly` |
| Lemma 3.6 (`eq:ad:asy:first`) | `polyQPochhammer_mul_partBoundedSeries`, `qPochhammer_rational_coeff_isBigO`, `partBoundedCount_isBigO`, `partBoundedCount_le_stepCount`, `stepCount_le_partBoundedCount_add`, `stepCount_isBigO` |
| Corollary 3.7 (`cor:alphad:1`) | `alphaPoly_eval_one` |
| Theorem 4.1 (`thm:Fk:denom`) | `phiPoly`, `polyQPochhammer_mul_normDurfeeTriangleSeries`, `constantCoeff_phiPoly`, `natDegree_phiPoly`, `coeff_top_phiPoly`, `leadingCoeff_phiPoly_eq`, `normDurfeeTriangleSeries_one..four` |
| Lemma 4.2 (`lem:Fk:denom:odd`) | `phiPoly_eval_neg_one_of_odd`, `one_add_X_dvd_phiPoly_of_odd` |
| Example 4.3 | `phiPoly_six` |
| Lemma 5.1 (`lem:Rk:cfinite`) | `isSolution_shift_iff_exists_degree_lt_denomPoly_mul_mk`, `durfeeTriangleRecurrence`, `durfeeTriangleRecurrence_order`, `durfeeTriangleRecurrence_isSolution`, `durfeeTriangleCount_recurrence_of_gt`, `durfeeTriangleCount_isCFinite` |
| Example 5.2 (`eg:F3:rat`) | `durfeeTriangleSeries_three_reduced`, `durfeeTriangleCount_three_recurrence` |
| Example 5.3 | `stepCount_cfinite_threshold_iff`, `stepCountRecurrence`, `stepCountRecurrence_isSolution`, `stepCount_isCFinite` |
| Theorem 5.4 (`thm:Rk:asy`), Remark 5.5 | `phiPoly_eval_one`, `durfeeTriangleCount_isBigO`, `normDurfeeTriangleCount_isBigO` |
| Example 5.6 (`eg:R3:qp`), Andrews floor | `durfeeTriangleCount_three_mod_zero..two`, `durfeeTriangleCount_three_cos`, `durfeeTriangleCount_three_floor`, `durfeeTriangleCount_three_isBigO`, `durfeeTriangleCount_four_isBigO` |
| Corollary 5.7 (`cor:Rk:qp`, `eq:Rk:exact`) | `durfeeTriangleCount_eq_sum_rootsOfUnity`, `durfeeTriangleCount_quasiPolynomial`, `durfeeTriangleCount_eventuallyIsQuasiPolynomialOfPeriod`, `durfeeTriangleCount_three_quasiPolynomial_period_three` |
| Section 6 & Example 6.1 | `alphaPoly_four_factor`, `bivariateDurfeeSeries_eq_mul`, `phiPoly_eval_neg_one_of_alphaPoly_parity`, `durfeeTriangleCount_modEq_of_residue_polys`, `durfeeTriangleCount_three..six_modEq` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2507_19047'
lake exe axioms --module 'Papers.arxiv_2507_19047'
```

## Formalization Notes

Compiled source: `partitions-rook-decomposition.tex` (*Partitions with Durfee triangles of fixed size*, N. Guru Sharan and Armin Straub, `arXiv:2507.19047`).
