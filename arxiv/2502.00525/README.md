# Formalization of `arXiv:2502.00525`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of the mathematical definitions, algorithms, lemmas, propositions, theorems, and applications in:

> Sergio López-Rivera, Pedro Pérez-Aros, and Emilio Vilches,
> *A Projected Variable Smoothing for Weakly Convex Optimization and Supremum Functions*,
> `arXiv:2502.00525` (2025).

All declarations live in `namespace Papers.arxiv_2502_00525`, are exported by `Papers/arxiv_2502_00525.lean`, and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Formalization Notes

Source file inspected: `A_variable_smoothing_method_for_weakly_convex.tex` (`arXiv:2502.00525`, submitted 2025-02-01).

### 1. Unprojected gradient norm in the stopping test of Algorithm 2

- **Location**: Algorithm 2 (`\label{alg_epoch}`, `A_variable_smoothing_method_for_weakly_convex.tex:284-288`) and Theorem 4.1 (`A_variable_smoothing_method_for_weakly_convex.tex:295-324`).
- **Issue**: Lines 284–286 of Algorithm 2 compare the full unprojected gradient norm $\|\nabla F_{k+1}(x_{k+1})\|$ against $S_l$ and stop when $S_l \le \varepsilon$ and $\|Ax_{k+1} - \operatorname{prox}_{\mu_{k+1} g}(Ax_{k+1})\| \le \varepsilon^{\frac{2\alpha}{1-\alpha}}$. However, when $V \subsetneq \mathcal{H}$ is a proper closed vector subspace, the proof of Theorem 4.1 (line 311) bounds only the projected gradient norm $\min_{2^l \le j \le 2^{l+1}-1} \|P_V \nabla F_j(x_j)\|$, and the normal component $(I - P_V)\nabla F_k(x_k) \in V^\perp$ need not vanish even at exact constrained stationary points $x_k = x^* \in V$.
- **Formal counterexample**: `Papers.arxiv_2502_00525.epoch_literal_stop_counterexample` (in `Papers/arxiv_2502_00525/Convergence.lean`) proves under standard Lean axioms that on $\mathcal{H} = \mathcal{G} = \mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`) with proper closed subspace $V = \ker(\mathrm{proj}_1) = \{(x_0, 0) : x_0 \in \mathbb{R}\}$, $A = \mathrm{Id}$, $h(x) = x_1$ ($L_{\nabla h} = 0$), $g \equiv 0$ ($\rho = 0$, $L_g = 0$), $x_1 = 0 \in V$, $\alpha = 1/3$, $C = 1$, $F^* = 0$, and $\varepsilon = 1/2$, every standing and local hypothesis of Theorem 4.1 holds, yet $\|\nabla F_{k+1}(x_{k+1})\| = 1 > 1/2$ for every $k \ge 1$, so the literal stopping criterion `Papers.arxiv_2502_00525.epochLiteralStop` never triggers.
- **Formalization**: Replace $\|\nabla F_{k+1}(x_{k+1})\|$ in lines 284–285 of Algorithm 2 with the projected gradient norm $\|P_V \nabla F_{k+1}(x_{k+1})\|$ (matching line 311 of the proof). Under this projected stopping test (`Papers.arxiv_2502_00525.epochProjStop`), Theorem 4.1 holds in full generality and is proved in `Papers.arxiv_2502_00525.pvs_epoch_termination` and `Papers.arxiv_2502_00525.pvs_epoch_complexity_bigO`.

### Minor constant note in the proof of Theorem 4.1

- **Location**: `A_variable_smoothing_method_for_weakly_convex.tex:323`.
- **Observation**: Theorem 4.1 itself states $j = O(\varepsilon^{-\frac{2}{1-\alpha}})$, which is accurate under the projected-gradient repair. In the concluding sentence of the proof (line 323), letting $l$ be the first nonnegative integer with $M := \max\{\widetilde{C}^{\frac{2}{1-\alpha}}, (C L_g)^{1/\alpha}\}\varepsilon^{-\frac{2}{1-\alpha}} \le 2^l$ gives $2^{l-1} < M$ when $M > 1$, hence $2^{l+1} = 4 \cdot 2^{l-1} < 4M$ (rather than $2M$), and when $M \le 2$ choosing $l = 1$ gives $j < 2^2 = 4$. The formalized explicit bound `Papers.arxiv_2502_00525.pvs_epoch_termination` records the sharp bound $j \le \max(4, 4M)$, yielding the claimed $O(\varepsilon^{-\frac{2}{1-\alpha}})$ iteration complexity (`Papers.arxiv_2502_00525.pvs_epoch_complexity_bigO`).

## Source & Attribution

- **Title**: *A Projected Variable Smoothing for Weakly Convex Optimization and Supremum Functions*
- **Author(s)**: Sergio López-Rivera, Pedro Pérez-Aros, Emilio Vilches
- **Copyright**: Copyright © 2025 Sergio López-Rivera, Pedro Pérez-Aros, Emilio Vilches (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.00525 (`arXiv:2502.00525v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Notes

- **Complete mathematical coverage**: Every compiled definition, algorithm, lemma, proposition, theorem, remark, and analytical application claim across Sections 2–7 and Appendix A.1–A.3 is formalized on canonical Hilbert-space, `EuclideanSpace`, `PiLp 2`, Moreau-envelope, weak-convexity, subdifferential, convex-projection, and Moore–Penrose carriers.
- **Formalization note and repair (Algorithm 2 / Theorem 4.1)**: The literal stopping test in Algorithm 2 (`\label{alg_epoch}`, lines 284–286) checks the unprojected gradient norm `‖∇F_{k+1}(x_{k+1})‖ ≤ ε` instead of the projected gradient norm `‖P_V ∇F_{k+1}(x_{k+1})‖ ≤ ε`. We formally disprove termination under the literal test (`Papers.arxiv_2502_00525.epoch_literal_stop_counterexample`) and prove Theorem 4.1 in full generality under the repaired projected-gradient criterion (`Papers.arxiv_2502_00525.pvs_epoch_termination`, `Papers.arxiv_2502_00525.pvs_epoch_complexity_bigO`); see `## Formalization Notes`.
- **Section 7 numerical plots**: Algorithms 3 and 4, their equivalence with Algorithm 1, the gradient/Lipschitz properties of `H`, and the closed-ball objective formula `F_λ` are all formalized in `Applications.lean`. Empirical runtime plots and floating-point benchmark values in Figure 1 are experimental illustrations and carry no separate theorem obligations.

## Module Structure & Paper Correspondence

| Module | Paper Sections / Labels | Key Declarations (`Papers.arxiv_2502_00525.*`) |
| --- | --- | --- |
| `Defs.lean` | §2 (`prob_w_conv`, `prob_w_conv_reg`, `cons_L_k`), §3 (`alg_w_convex_sev`, `des_Fk`, `des_gammak`, `des_cono_proj`) | `weakSubdiff`, `weakSubdiff_eq_innerLimitingSubdiff`, `mem_normalCone_submodule_iff`, `normalCone_submodule_of_mem`, `IsCriticalPoint`, `criticalityDist`, `pvsMu`, `pvsLipConst`, `pvsGamma`, `regObj`, `regGrad`, `pvsSeq`, `hasLipschitzGrad_regObj`, `regObj_succ_le`, `regObj_shift_le`, `regObj_shift_le_of_lipschitz` |
| `KeyInequalities.lean` | Appendix A.2 (`claim_des`, `claim_N`, `prop_1.1`, `prop_prox_w_convex`) | `rpow_sub_one_ge`, `rpow_sub_rpow_ge`, `sum_rpow_neg_ge_sub_rpow`, `sum_rpow_neg_Ico_dyadic_ge`, `exists_prox_norm_sq_bound`, `exists_moreauGrad_norm_bound_on_bounded` |
| `Convergence.lean` | §2 critical-point equivalence, §3 (`teo_conv_weak_sev`, Remark 3.1, Theorem 3.2), §4 (`alg_epoch`, Theorem 4.1) | `zero_mem_regGrad_add_normalCone_iff_eq_starProjection`, `criticalityDist_le_norm_starProjection_regGrad`, `pvs_convergence_lipschitz`, `proximalMap_comp_add_right`, `pvs_convergence_bounded`, `epoch_literal_stop_counterexample`, `pvs_epoch_termination`, `pvs_epoch_complexity_bigO` |
| `SupremumEnvelope.lean` | §5 (`fun_sup`, `sup_weakconv`, `teo_sup`, `prop_dif_env_sup`) | `familySup`, `activeEnvSet`, `isErealWeaklyConvex_familySup`, `moreauEnvelope_familySup_eq_iSup`, `exists_mem_activeEnvSet`, `proximalMap_familySup_eq`, `gradient_moreauEnvelope_familySup_eq`, `exists_mem_activeEnvSet_proximalMap_eq` |
| `SupremumProximal.lean` | §5.1 (`sup_w_1`, `p_prox_sup_w_quad`, `prob_aux_w`, `prop_prob_aux_w`), §5.2 (`fun_sup_weak`, `p_prox_sup_w_aff`), Appendix A.3 (`Annex-C`) | `quadSupFun`, `quadAuxObj`, `isWeaklyConvex_quadSupFun`, `proximalMap_quadSupFun_eq`, `strictConcaveOn_quadAuxObj`, `quadAuxThreshold`, `quadAuxSol`, `quadAuxSol_isUniqueMaxOn_quadAuxObj`, `affQuadSupFun`, `mem_activeEnvSet_affQuad_iff_fixedPoint`, `tendsto_affQuadProxYSeq_proximalMap` |
| `PenaltyAndRegularizers.lean` | Appendix A.1 (`lema_penalty`, `lema_penalty_2`, Theorem A.1), §6.1/§6.3 squared-distance penalty, §6.2 (LASSO, MCP, SCAD, Tukey) | `penaltyObj`, `exists_isMinOn_constProb`, `penalty_monotone`, `penalty_le_opt`, `penalty_clusterPt_isMinOn`, `distSqPenalty`, `hasGradientAt_distSqPenalty`, `hasLipschitzGrad_distSqPenalty`, `hasLipschitzGrad_lassoSmoothObj`, `convexOn_l1Norm`, `isWeaklyConvex_l1Norm`, `isWeaklyConvex_mcpFun`, `proximalMap_mcpFun`, `isWeaklyConvex_scadFun`, `isWeaklyConvex_tukeyFun` |
| `Applications.lean` | §6.1 (DRO), §6.3 (Max Dispersion, Moore–Penrose & product/diagonal projections), §7 (`alg_max_disp_1`, `alg_max_disp_2`, ball objective) | `integral_dro_eq_sum`, `exists_isMinOn_dro_affQuad`, `isCompact_productSet`, `exists_isMinOn_riskAverse_quad`, `exists_isMaxOn_maxDispObj`, `maxDispNegObj_eq_affQuadSupFun`, `exists_isMinOn_maxDisp_penalized1`, `starProjection_ker_eq_sub_moorePenroseInverse`, `isMinOn_maxDisp2_iff_isMinOn_maxDisp1`, `exists_isMinOn_maxDisp_penalized2`, `starProjection_prodSubspace`, `starProjection_diagSubspace`, `algMaxDisp1Seq_eq_pvsSeq`, `algMaxDisp2Seq_eq_pvsSeq`, `maxDisp_closedBall_obj_eq` |
