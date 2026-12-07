# Formalization of *The Algebraic Cost of a Boolean Sum* (`arXiv:2502.02442`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The Algebraic Cost of a Boolean Sum*
- **Author(s)**: Ian Orzel, Srikanth Srinivasan, Sébastien Tavenas, Amir Yehudayoff
- **Copyright**: Copyright © 2025 Ian Orzel, Srikanth Srinivasan, Sébastien Tavenas, Amir Yehudayoff (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.02442 (`arXiv:2502.02442v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all definitions, observations, claims, lemmas, and theorems of *The Algebraic Cost of a Boolean Sum* (`arXiv:2502.02442`) in Lean 4 (`v4.36.0`) under `namespace Papers.arxiv_2502_02442`, reusing canonical polynomial-family, arithmetic-formula, `VNP`, matrix-permanent, and multi-tape polynomial-time Turing-machine definitions from `Mathlib`, `Cslib`, and `CslibFrontier`. Every result is proved with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module & Theorem Map

| Source item (`boolean_sum.tex`) | Module | Lean declaration(s) |
| :--- | :--- | :--- |
| Definition of $\alpha_f(k)$, simple scaled projections, iterated Boolean sums, border cost (`boolean_sum.tex:267-293, 330-405`) | `Defs` | `IsSimpleMap`, `IsScaledProjection`, `IsSimpleScaledProjection`, `boolSumOn`, `iterBoolSum`, `boolSumCost`, `scaledDetComplexity`, `IsVNPHard`, `IsBorderApprox`, `borderDetComplexity`, `borderBoolSumCost`, `borderBoolSumCostLiteral` |
| **Theorem 1** (`boolean_sum.tex:295-306`) — `VNP`-hardness part | `VNPCompleteness` | `isVNPHard_of_three_properties`, `permFamily_rat_satisfies_three_properties` |
| **Theorem 1** (`boolean_sum.tex:295-306`) — `#P`-hardness part | `SharpPHardness`, `PermPolyTimeWitness` | `PolyTimeThreeProperties`, `sharpPMetricHard_of_polyTime_three_properties`, `permFamily_rat_polyTimeThreeProperties`, `permFamily_rat_sharpPMetricHard` |
| **Lemma 2** (Valiant's formula simulation, `boolean_sum.tex:308-311`) | `VNPCompleteness`, `PermPolyTimeSim` | `simulatesFormulas_detFamily`, `simulatesFormulas_permFamily`, `permSimFormula`, `permSimFormula_spec`, `computableInPolyTime_permSimFormula` |
| **Lemma 3** (`boolean_sum.tex:313-316`) | `TwoVarReduction`, `PermPolyTimeReduce` | `sufficientBoolSumVars_two_detFamily`, `sufficientBoolSumVars_two_permFamily`, `permReduceSum`, `permReduceSum_spec`, `computableInPolyTime_permReduceSum` |
| **Theorem 4** (`boolean_sum.tex:318-323`) — exact & border $\alpha_{\mathrm{det}}(2) = \infty$, $\alpha_{\mathrm{perm}}(2) \le 3$ | `DetLowerBound`, `BorderDetLowerBound`, `PermUpperBound` | `boolSumCost_det_two_eq_top`, `borderBoolSumCost_det_two_eq_top`, `boolSumCost_perm_two_le_three`, `theorem_alpha_two` |
| **Claim 5** (`boolean_sum.tex:414-420`) | `DetLowerBound`, `BorderDetLowerBound` | `scaledDetComplexity_boolSumDiagDet_ge`, `determinantalComplexity_boolSumDiagDet_ge`, `boolSumCost_det_two_eq_top`, `borderDetComplexity_boolSumDiagDet_ge`, `borderBoolSumCost_det_two_eq_top` |
| **Claim 6** (`boolean_sum.tex:422-429`) | `PermGadget`, `PermUpperBound`, `PermPolyTimeWitness` | `permanent_permTwoEntryGadgetBlock`, `boolSumSameRowPerm_eq_permanent`, `boolSumSameColPerm_eq_permanent`, `boolSumTwoIndepPerm_isSimpleScaledProjection`, `permElimStep`, `permElimStep_spec`, `computableInPolyTime_permElimStep` |
| **Lemma 7** (Mignon–Ressayre Hessian rank bound, `boolean_sum.tex:439-442`) | `DetLowerBound` | `rank_hessian_le_two_mul_of_isScaledProjection_det`, `rank_hessian_le_two_mul_scaledDetComplexity` |
| **Claim 8** (`boolean_sum.tex:458-488`) | `DetLowerBound` | `eval_boolSumDiagDet_detZeroPoint`, `pderiv_01_boolSumDiagDet_detZeroPoint` |
| **Claim 9** (`boolean_sum.tex:490-588`) | `DetLowerBound` | `isUnit_submatrix_hessian_boolSumDiagDet`, `rank_hessian_boolSumDiagDet_ge` |
| **Observation 10** (border Hessian rank bound, `boolean_sum.tex:590-597`) | `BorderDetLowerBound` | `card_le_two_mul_borderDetComplexity_of_smooth_zero` |
| **Claim 11** ($\alpha_{\mathrm{det}}(1) = \alpha_{\mathrm{perm}}(1) = 0$, `boolean_sum.tex:846-899`) | `PermUpperBound` | `boolSumOn_singleton_det`, `boolSumOn_singleton_perm`, `boolSumCost_det_one`, `boolSumCost_perm_one` |
| **Observation 12** (filtering $2^m$ assignments via $g(y)$, `boolean_sum.tex:911-920`) | `TwoVarReduction` | `eqSumFilterPoly`, `iterBoolSum_pair_mul_eqSumFilter` |
| **Observation 13** ($2m \times 2m$ determinant matrix for $g(y)$, `boolean_sum.tex:926-993`) | `TwoVarReduction` | `eqIndicatorMatrixDet`, `det_eqIndicatorMatrixDet` |
| **Section 4 Remark** ($2m \times 2m$ permanent matrix for $g(y)$, `boolean_sum.tex:995-1004`) | `TwoVarReduction` | `eqIndicatorMatrixPerm`, `perm_eqIndicatorMatrixPerm` |
| Section 5: `VNP = VNP_VF` and `VNP`-completeness of `perm` (`boolean_sum.tex:1022-1045`) | `VNPFormulaComb`, `VNPFormulaSlice`, `VNPFormula`, `VNPCompleteness` | `exists_formula_booleanSum_of_circuit`, `exists_formula_booleanSum_of_mem_VNP`, `permFamily_isVNPHard`, `permFamily_isVNPComplete` |
| **Observation 14** (`#3SAT` indicator arithmetic formula, `boolean_sum.tex:1047-1073`) | `ThreeSATIndicator` | `threeSATIndicatorFormula`, `size_threeSATIndicatorFormula`, `eval_booleanSum_threeSATIndicatorFormula`, `computableInPolyTime_encodeThreeCNFBits`, `computableInPolyTime_threeSATIndicatorFormula_toRPN` |

*(Note: In `boolean_sum.tex`, `theorem`, `lemma`, `claim`, and `obs` share the single counter `theorem`, so the compiled labels run Theorem 1, Lemma 2, Lemma 3, Theorem 4, Claim 5, Claim 6, Lemma 7, Claim 8, Claim 9, Observation 10, Claim 11, Observation 12, Observation 13, Observation 14.)*

## Formalization Notes

1. **Border Boolean-sum cost definition for the determinant (`boolean_sum.tex:285-290, 318-323, 524-597`, `arXiv:2502.02442`)**:
   In `boolean_sum.tex:285-290`, the border Boolean-sum cost of a family $f = (f_i)$ is introduced literally as the minimum $k$ for which there exists a family $F = (F_i)$ over $\mathbb{K}(\varepsilon)$ approximating $f_i$ componentwise (`IsBorderApprox (F i) (f.poly i)`) with $\alpha_F(s) \le k$ (`borderBoolSumCostLiteral`). Under this literal sequence-perturbation formulation, however, one can define $F_n$ recursively by adding an $\varepsilon$-multiple Lagrange-interpolated combination of all size-$\le 2$ Boolean sums of $F_{n-1}$ controlled by a single extra variable in the $(n+1)\times(n+1)$ matrix, obtaining $\underline{\alpha}_{\mathrm{det}}^{\mathrm{lit}}(2) \le 1$ over every field $\mathbb{K}$. This counterexample is formalized in `BorderDetLowerBound.lean` as `Papers.arxiv_2502_02442.borderBoolSumCostLiteral_det_two_le_one` and `Papers.arxiv_2502_02442.borderBoolSumCostLiteral_det_two_ne_top` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

   The proof in Section 3.1 (`boolean_sum.tex:524-597`) establishes the intended border lower bound (`borderBoolSumCost`): for every $n$ and $S$ with $|S| \le s$, the Boolean sum $\Sigma_S f_n$ must admit a border approximation $F \in \mathbb{K}(\varepsilon)[X]$ that is a simple scaled projection of the unperturbed lifted polynomial $f_{n+k}$ (rather than of a perturbed $F_{n+k}$). Under `borderBoolSumCost`, `Papers.arxiv_2502_02442.borderDetComplexity_boolSumDiagDet_ge` establishes the border determinantal complexity lower bound $\underline{\mathrm{dc}}(\Sigma_{\{x_{1,1}, x_{2,2}\}} \det_n) \ge 2(n - 2)$, and `Papers.arxiv_2502_02442.borderBoolSumCost_det_two_eq_top` proves `borderBoolSumCost (detFamily K) 2 = ⊤` over any field `K` with `char K ≠ 2` (matching Theorem 4 / Claim 5).
