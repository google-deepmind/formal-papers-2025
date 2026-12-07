# An Inertial Iteratively Regularized Extragradient Method for Bilevel Variational Inequality Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, propositions, theorems, corollaries,
and problem formulations in M. Marques Alves, Kangming Chen, and Ellen H. Fukuda, *"An inertial
iteratively regularized extragradient method for bilevel variational inequality problems"*
(`arXiv:2507.16640v1`).

## Formalization Notes

1. **Section 5.2 — Upper-level matrix $Q = \frac{1}{2}(Q_0 + Q_0^\top) + \tilde{m} I$ (`Bilevel2025.tex`, lines 1782 and 1797, `arXiv:2507.16640v1`)**:
   - **Note**: In Example 2, the upper-level operator $H(x) = Q x + p$ on $\mathbb{R}^m$ is formed with $Q = \frac{1}{2}(Q_0 + Q_0^\top) + \tilde{m} I$, where $m = 100$, $\tilde{m} = m = 100$, and $Q_0$ has entries in $[-2, 2]$; the text states that this construction ensures $Q$ is symmetric positive definite and $H$ is strongly monotone. When $Q_0$ is an arbitrary matrix with entries in $[-2, 2]$ and $\tilde{m} = m = 100$, the diagonal shift $\tilde{m} I$ need not dominate the negative spectrum of $\frac{1}{2}(Q_0 + Q_0^\top)$ (whose entries lie in $[-2, 2]$, allowing eigenvalues as small as $-2m$).
   - **Counterexample (`Papers/arxiv_2507_16640/Applications.lean`)**: For $m = 100$, $\tilde{m} = 100$, and $Q_0 = (-2)_{i,j}$ (all entries in $[-2, 2]$), the vector $v = (1, \dots, 1)^\top$ satisfies $v^\top Q v = -10000 < 0$. Hence $Q$ is not positive definite (`not_posDef_symmShiftMatrix_example2_const`) and $H(x) = Q x + p$ is not monotone on $\mathbb{R}^{100}$ (`not_isMonotoneOperatorOn_symmShiftMatrix_example2_const`).
   - **Amended statement (`Papers/arxiv_2507_16640/Applications.lean`)**: Symmetry holds unconditionally (`isSymm_symmShiftMatrix`). Positive definiteness (`posDef_symmShiftMatrix`), $(c + \tilde{m})$-strong monotonicity (`isStronglyMonotoneOperatorOn_symmShiftMatrix`), and strict monotonicity (`isStrictlyMonotoneOperatorOn_symmShiftMatrix`) hold under the sharp spectral lower-shift condition $\frac{1}{2} v^\top (Q_0 + Q_0^\top) v \ge c \Vert v \Vert^2$ with $c + \tilde{m} > 0$, and under the entrywise sufficient condition $|(Q_0)_{i,j}| \le M$ with $\tilde{m} > m M$ (`posDef_and_stronglyMonotone_symmShiftMatrix_of_abs_le`, e.g., $\tilde{m} > 2m$ when $M = 2$).

## Source & Attribution

- **Title**: *An inertial iteratively regularized extragradient method for bilevel variational
  inequality problems*
- **Author(s)**: M. Marques Alves, Kangming Chen, Ellen H. Fukuda
- **Copyright**: Copyright © 2025 M. Marques Alves, Kangming Chen, Ellen H. Fukuda (retained under
  CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.16640 (`arXiv:2507.16640v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All formalized results are proved under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`), with zero `sorry`s and no custom or external axioms.
- Sections 1–4 and Appendices A–B are formalized in full over complete real inner product spaces
  (`InnerProductSpace ℝ E`, `[CompleteSpace E]`).
- Section 5 is formalized mathematically for all three benchmark problems: Example 1 (including
  Nash-to-VI equivalence, the non-singleton lower-level solution set, unique minimum-norm selection,
  weak sharpness, and end-to-end instantiations of all monotone and strongly monotone complexity
  theorems with nonzero inertia), Example 2 (monotonicity, sharp spectral lower-shift and
  entrywise conditions for positive definiteness and strong monotonicity together with the
  $m = \tilde{m} = 100$ counterexample recorded in `## Formalization Notes`, polyhedral feasibility, and exact
  zero characterization of the NCP infeasibility merit), and Example 3 (monotonicity of the BPR
  traffic equilibrium operator and convexity of total travel cost). The Python/Google Colab
  empirical trajectory plots reported in Section 5 are experimental computations outside formal
  theorem scope.

## Section-to-Module Mapping

| Paper Section / Result | Module | Key Declarations |
|:--- |:--- |:--- |
| §1 Dual gap, weak sharpness, Prop. 1.2; App. A Thm. A.1, Lem. A.2 | `Defs.lean` | `opNormSup`, `dualGapEReal`, `dualGap`, `dualGap_eq_zero_iff_isVariationalInequalitySol`, `IsWeaklySharpVISolSet`, `neg_opNormSup_mul_infDist_le_dualGap`, `infDist_nonneg_and_le_dualGap_div_rpow_of_isWeaklySharpVISolSet`, `existsUnique_mem_and_norm_sub_le`, `eq_nearestPointProj_iff_inner_le_zero`, `isLeast_quad_add_of_sum_ge` |
| §2 Bilevel VIP, Assump. 2.1, Alg. 1 (`IneIREG`), Prop. 2.2 (App. B), Lem. 2.3 | `Algorithm.lean` | `lowerLevelSolSet`, `IsBilevelVISol`, `IsBilevelVIP`, `ineIregPair`, `ineIregX`, `ineIregW`, `ineIregWProj`, `ineIregY`, `ineIregPhi`, `ineIregDelta`, `ineIreg_norm_sub_sq_sub_ge`, `norm_ineIregW_sub_sq` |
| §3 Monotone schedules, Rem. 3.2 (adaptive & shifted rules), Props. 3.3 & 3.5, Rem. 3.6 | `MonotoneComplexity.lean` | `IsMonotoneStepsize`, `IsMonotoneSchedule`, `ineIregAdaptiveAlpha`, `ineIregAdaptiveAlpha_schedule_props`, `tsum_ineIregDelta_div_eta_ineIregAdaptiveAlpha_zero_le`, `ineIregShiftedAlpha`, `ineIregErgodicY`, `dualGap_ergodicY_optimality`, `dualGap_ergodicY_feasibility` |
| §3.1–3.2 Diminishing & constant regularization, Assumps. 3.7 & 3.10, Thms. 3.8, 3.12, 3.13 | `MonotoneRegimes.lean` | `diminishingReg`, `IsDiminishingReg`, `diminishingReg_optimality`, `diminishingReg_feasibility`, `diminishingReg_lowerBound_of_weaklySharp`, `IsConstantReg`, `constantReg_optimality`, `constantReg_feasibility`, `constantReg_eps_complexity` |
| §4 Strong monotonicity, Assumps. 4.1 & 4.3, Prop. 4.2, Cor. 4.5, Props. 4.6 & 4.7 | `StrongMonotone.lean` | `ineIreg_norm_sub_sq_sub_ge_of_stronglyMonotone`, `ineIregBeta`, `IsStrongMonotoneSchedule`, `ineIreg_one_sub_beta_mul_norm_sub_sq_sub_ge`, `ineIregP`, `ineIregStrongErgodicY`, `ineIregStrong_optimality_bounds`, `ineIregStrong_feasibility_bounds` |
| §4.1 Constant regularization under strong monotonicity, Lemmas 4.9 & 4.13, Props. 4.10 & 4.17, Cors. 4.11, 4.14, 4.16, 4.18, 4.19, Thm. 4.20 | `StrongConstantReg.lean` | `IsStrongConstantReg`, `ineIregConstBeta`, `ineIregStrongLambdaSum_bounds_of_constantReg`, `ineIregStrong_optimality_bounds_of_constantReg`, `ineIregStrong_optimality_bounds_of_constantReg_of_alpha_eq_zero`, `sum_ineIregPPrev_mul_delta_le`, `ineIregStrong_optimality_rate_of_constantReg`, `ineIregStrong_optimality_complexity_of_constantReg`, `ineIregStrong_feasibility_rate_of_constantReg`, `ineIregStrong_feasibility_complexity_of_constantReg`, `ineIregStrong_optimality_and_feasibility_complexity_of_constantReg`, `ineIregStrong_weakSharp_lower_bound_complexity_of_constantReg` |
| §5 Ex. 1 & end-to-end instantiations with nonzero inertia | `Examples.lean` | `example1Box`, `example1LowerOp`, `example1UpperOp`, `example1_nash_iff_isVariationalInequalitySol`, `mem_lowerLevelSolSet_example1_iff`, `isBilevelVISol_example1_iff`, `example1_isBilevelVIP`, `example1_isWeaklySharp`, `example1_diminishingReg_optimality`, `example1_constantReg_eps_complexity`, `example1_strong_optimality_and_feasibility_complexity`, `example1_exists_strong_eps_complexity_iter` |
| §5 Ex. 2 (Gram/SPD, counterexample & NCP merit) & Ex. 3 (BPR traffic equilibrium) | `Applications.lean` | `gramAffineOp`, `symmShiftMatrix`, `posDef_symmShiftMatrix`, `posDef_and_stronglyMonotone_symmShiftMatrix_of_abs_le`, `not_posDef_symmShiftMatrix_example2_const`, `polyhedralOrthant`, `ncpInfeasibilityMerit`, `ncpInfeasibilityMerit_eq_zero_iff`, `bprArcTime`, `trafficEquilibriumOp`, `isMonotoneOperatorOn_trafficEquilibriumOp_bpr`, `isNCPSolution_nguyenDupuis_iff_mem_lowerLevelSolSet`, `trafficTotalCost`, `convexOn_trafficTotalCost_bpr` |
