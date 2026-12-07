# Formalization of `arXiv:2510.00437`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A primal-dual splitting algorithm with convex combination and larger step sizes for composite monotone inclusion problems*
- **Author(s)**: Xiaokai Chang, Junfeng Yang, Jianchao Bai, Jianxiong Cao
- **Copyright**: Copyright © 2025 Xiaokai Chang, Junfeng Yang, Jianchao Bai, Jianxiong Cao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.00437 (`arXiv:2510.00437v1`); published in *SIAM Journal on Imaging Sciences*, 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Scope

This folder contains a Lean 4 formalization of the mathematical theory in Chang, Yang, Bai, and Cao (`arXiv:2510.00437`, compiled LaTeX source `Operator_splitting_SC_accepted.tex`).

All definitions, lemmas, propositions, theorems, corollaries, and remarks in Sections 2–5 and Appendix A, together with the sharpness and ergodic analyses of He and Yuan's example in Section 6.1, are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). All declarations live strictly inside `namespace Papers.arxiv_2510_00437` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`WithLp 2 (H × G)`, `ContinuousLinearMap.blockOp`, `MonotoneOperator.IsMaximalMonotone`, `MonotoneOperator.IsMetricOperator`, `MonotoneOperator.metricInv`, `MonotoneOperator.IsMetricCocoercive`, `MonotoneOperator.IsMetricAveragedIoc`, `MonotoneOperator.IsWeaklyDemiclosedAtZero`, `VariationalAnalysis.{IsIncreasingModulus,IsMonotoneWithModulus,proximalOp}`, `TauCeti.subdifferential`, `krasnoselskiiMann`, and `toWeakSpace ℝ`).

Empirical experiments, tables, plots, and MATLAB/CVX benchmarks in Sections 6.2–6.4 (TV image denoising, TV image inpainting, minimax matrix games, and random LASSO) and the concluding open-question remarks in Section 7 are non-theorem numerical/discussion sections and are not formalized.

## Module Structure

- `Papers/arxiv_2510_00437.lean`: Top-level umbrella re-exporting all nine submodules.
- `Papers/arxiv_2510_00437/Defs.lean`: Weighted inner products and quadratic forms, primal-dual inclusion sets ($\mathcal{P}$, $\mathcal{D}$, $\Omega$), block operators (`diagP`, `phiK`, `nondiagP`, `qOp`), parameter sets $\Theta$ and $\widehat{\Theta}$, the fixed-point operator $T_P$, the basic PDSA scheme, Algorithms 3.1 and 5.1, and composite convex optimization objects ($\Phi$, $\mathcal{L}$, $\widetilde{\Omega}$, $J$, ergodic averages).
- `Papers/arxiv_2510_00437/Preliminaries.lean`: Algebraic inner-product identities (Equations `id`, `id2`), metric-operator inverses and congruences, extended averaged operators (Definition 2.1, Lemma 2.1, Remark 2.1), Davis–Yin convergence rate lemma (Lemma 2.2), and coercivity/PSD characterizations for `diagP`, `phiK`, and `nondiagP`.
- `Papers/arxiv_2510_00437/AlgorithmProperties.lean`: Basic PDSA reductions (CP-PDHG, PDAc, Algorithm 3.1), Moreau dual update and auxiliary linear relations (Remark 3.1), fixed-point reformulation of Algorithm 3.1 (Lemma 3.1), and extended firm nonexpansiveness of $T_P$ (Proposition 3.1) plus uniform-monotonicity refinement.
- `Papers/arxiv_2510_00437/ErgodicKM.lean`: Remark 3.2(ii)–(iii) — Baillon's nonlinear mean ergodic theorem in weighted $M$-norms (`tendsto_toWeakSpace_cesaro_of_isMetricNonexpansive`, `theorem_pdsaOp_baillon_ergodic`), Browder demiclosedness (`isWeaklyDemiclosedAtZero_pdsaOp`), $M$-cocoercivity and $M$-averagedness of $T_P$, and Krasnosel'skii–Mann weak convergence (`theorem_pdsaOp_km_weak_convergence`).
- `Papers/arxiv_2510_00437/OperatorRemarks.lean`: Remark 3.2(i) ($Q \succ 0 \iff P \prec \Phi_K$ and $Q \succeq \kappa M$) and Remark 3.3(i)–(iii) (explicit $2 \times 2$ block formula for $Q$, $M$-firm nonexpansiveness under $P \preceq \frac{1}{2}\Phi_K$, and $P$-averagedness when $\Phi_K \succeq I$).
- `Papers/arxiv_2510_00437/Convergence.lean`: Fixed-point characterization (Lemma 4.1), weak convergence of $T_P$ (Theorem 4.1) and Algorithm 3.1 (Corollary 4.1), and $\mathcal{O}(1/N)$ / $o(1/N)$ residual convergence rates for $0 \prec P \preceq \frac{1}{2}\Phi_K$ (Theorem 4.2).
- `Papers/arxiv_2510_00437/ConvexOptimization.lean`: Proximal variational inequality (Equation `property-p`), equivalence between $\widetilde{\Omega}$ and Lagrangian saddle points, existence of saddle points under Fenchel–Rockafellar qualification, one-step gap descent (Lemma 4.2 / Appendix A), and $\mathcal{O}(1/N)$ ergodic convergence rates for objective gap and constraint violation (Theorem 4.3).
- `Papers/arxiv_2510_00437/LimitingCase.lean`: Limiting-case strong and weak convergence under uniform monotonicity of $A$ with an increasing modulus (Theorem 5.1, Section 5.1).
- `Papers/arxiv_2510_00437/FurtherDiscussions.lean`: Convergence of Algorithm 5.1 with nondiagonal $P$ (Section 5.2), adaptive $(\theta, \eta)$ parameter-set invariance (Section 5.3), He–Yuan one-step convergence, exact linear matrix representation (`heYuanMatrix`, `heYuanMatrix_charpoly`), unit-modulus eigenvalues with genuine complex eigenvectors, non-convergence, and Cesàro ergodic convergence for $P = \Phi_K$ (Section 6.1), and a joint non-vacuity witness on $\ell^2(\mathbb{N})$.

## Correspondence with Source Paper

| Source Paper Item | Lean Declaration (`Papers.arxiv_2510_00437.*`) | Module |
|---|---|---|
| Eq. `id`, `id2` | `two_mul_innerWeighted_sub_eq`, `norm_map_add_sub_map_sq` | `Preliminaries.lean` |
| Eq. `Moreau` | `MonotoneOperator.IsMaximalMonotone.resolvent_opInv_eq`, `pdsaAlgIter_y_succ_moreau` | `AlgorithmProperties.lean` (`PaperLib`) |
| Definition 2.1 | `IsExtendedAveraged` | `Preliminaries.lean` |
| Lemma 2.1 (`lem-ne`) | `isExtendedAveraged_iff_nonexpansive`, `isExtendedAveraged_iff_quadForm_le` | `Preliminaries.lean` |
| Remark 2.1 | `metricNonexpansive_of_isExtendedAveraged_of_le_id`, `exists_isExtendedAveraged_not_metricNonexpansive` | `Preliminaries.lean` |
| Lemma 2.2 (`lem-con-rate`) | `tendsto_natCast_mul_zero_of_antitone_summable`, `tendsto_natCast_mul_pred_zero_of_antitone_summable` | `Preliminaries.lean` |
| Basic scheme `bs` & reductions | `basicPdsaStep`, `basicPdsaStep_eq_cpPdHG`, `basicPdsaStep_eq_pdac`, `basicPdsaStep_eq_pdsaAlgStep` | `Defs.lean`, `AlgorithmProperties.lean` |
| Algorithm 3.1 (`alg-os`) & $\Theta$ | `pdsaAlgStep`, `pdsaAlgIter`, `paramSet` | `Defs.lean` |
| Remark 3.1 & Eq. `os-y1` | `pdsaAlgIter_y_succ_moreau`, `pdsaAlgIter_K_v_succ`, `pdsaAlgIter_K_z_succ` | `AlgorithmProperties.lean` |
| Operator $T_P$ (`def:T`) & Lemma 3.1 (`lem-a`) | `pdsaOp`, `pdsaAlgIter_x_eq_pdsaX`, `pdsaW_pdsaAlgZ_eq`, `pdsaAlgZ_succ_eq_pdsaOp` | `Defs.lean`, `AlgorithmProperties.lean` |
| Proposition 3.1 (`l:T_A ne`) | `prop_pdsaOp_extended_firmly_nonexpansive`, `pdsaOp_quadForm_le_of_monotone`, `metricNorm_pdsaOp_sub_le` | `AlgorithmProperties.lean` |
| Remark 3.2 (`rem-tight`) (i)–(iii) | `exists_isMetricOperator_qOp_iff`, `theorem_pdsaOp_baillon_ergodic`, `isWeaklyDemiclosedAtZero_pdsaOp`, `theorem_pdsaOp_km_weak_convergence` | `ErgodicKM.lean`, `OperatorRemarks.lean` |
| Remark 3.3 (`rem-P`) (i)–(iii) | `diagP_bounds_of_mem_paramSet`, `qOp_diagP_eq`, `pdsaOp_firmly_nonexpansive_of_le_half_phiK`, `isExtendedAveraged_pdsaOp_of_id_le_phiK`, `id_le_phiK_iff`, `exists_pos_sq_mul_opNorm_le_iff` | `OperatorRemarks.lean` |
| Lemma 4.1 (`l:fixed points`) | `mem_primalDualSolutions_of_mem_fixedPoints_pdsaOp`, `mem_fixedPoints_pdsaOp_of_mem_primalDualSolutions`, `fixedPoints_pdsaOp_nonempty_iff`, `primalSolutions_nonempty_of_fixedPoints_pdsaOp_nonempty` | `Convergence.lean` |
| Theorem 4.1 (`th:main`) | `theorem_pdsaOp_weak_convergence` | `Convergence.lean` |
| Corollary 4.1 | `corollary_pdsaAlg_weak_convergence` | `Convergence.lean` |
| Theorem 4.2 (`th:rate`) | `theorem_pdsaOp_residual_rate` | `Convergence.lean` |
| Eq. `property-p` & $\widetilde{\Omega}$ | `proximalOp_eq_iff_subdifferential_ineq`, `proximalOp_ineq_toReal`, `mem_saddleSet_iff_isLagrangianSaddle`, `exists_saddleSet_of_isMinOn_fenchelRockafellar` | `ConvexOptimization.lean` |
| Lemma 4.2 (`lem-opt`, Appendix A) | `lemma_opt_gap_descent` | `ConvexOptimization.lean` |
| Theorem 4.3 (`thm22`) | `theorem_convex_ergodic_rate` | `ConvexOptimization.lean` |
| Theorem 5.1 (`th:limit-case`) | `theorem_limit_case_convergence` | `LimitingCase.lean` |
| Section 5.2 & Algorithm 5.1 (`alg-os-imp`) | `nondiagP`, `paramSetHat`, `modPdsaStep`, `modPdsaIter`, `modPdsaStep_eq_pdsaOp`, `modPdsaIter_eq_iterate_pdsaOp`, `theorem_modPdsa_weak_convergence` | `Defs.lean`, `FurtherDiscussions.lean` |
| Section 5.3 adaptive heuristic | `adaptiveResidualRatio`, `adaptiveThetaEta`, `adaptiveThetaEta_mem_paramSet` | `FurtherDiscussions.lean` |
| Section 6.1 (He–Yuan sharpness & ergodic) | `heYuan_alg31_first_step`, `heYuan_pdsaOp_eq`, `heYuanMatrix`, `heYuan_pdsaOp_mulVec`, `heYuanMatrix_charpoly`, `heYuan_isMetricOperator_phiK`, `heYuan_eigenvalues_norm_one`, `heYuan_pdsaOp_nonconvergence`, `heYuan_baillon_ergodic` | `FurtherDiscussions.lean` |
| Joint non-vacuity witness ($\ell^2(\mathbb{N})$) | `nonvacuity_pdsa_hypotheses` | `FurtherDiscussions.lean` |
