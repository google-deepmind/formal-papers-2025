# Formalization of `arXiv:2510.14916v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **Filip Bělík, Jesse Chan, and Akil Narayan**, *"Efficient and Robust Carathéodory-Steinitz Pruning of Positive Discrete Measures"* (`arXiv:2510.14916v3`).

Every declaration lives inside `namespace Papers.arxiv_2510_14916` and is proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axioms, and zero conjecture axioms.

## Source & Attribution

- **Title**: *Efficient and Robust Carathéodory-Steinitz Pruning of Positive Discrete Measures*
- **Author(s)**: Filip Bělík, Jesse Chan, Akil Narayan
- **Copyright**: Copyright © 2026 Filip Bělík, Jesse Chan, Akil Narayan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.14916 (`arXiv:2510.14916v3`); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Scope & Implementation Notes

- **Covered formal results**: All mathematical definitions, algorithms, theorems, propositions, lemmas, remarks, asymptotic table bounds (`tab:asymptotics`), Fast-Carathéodory cluster-pruning complexity bounds (`ssec:alternatives`), and algebraic/analytic examples across `contents.tex`, `appendix.tex`, and `supp_content.tex` (Sections 2–4, multi-index and DG mass-matrix theory in Section 5, Appendix A, and Appendices B–E / Supplementary Sections S1–S4) are formalized under standard Lean axioms across 16 leaf modules.
- **v3 revision alignment**: In `arXiv:2510.14916v3`, `scspV3Algorithm` and `gscspV3Algorithm` prove exact equivalence of the pure `\While{$|S| > N$}` loop guard (`alg:scsp`, `contents.tex:209`) with `scspAlgorithm` and `gscspAlgorithm`; `FastCaratheodory.lean` formalizes the Fast-Carathéodory-set cluster reduction (`contents.tex:179–184`); `ScspStabilityConstants.lean` and `ScspPhase2Bounds.lean` directly match the v3 Appendix A parameters $\kappa$ (`\eqref{eq:kappa-def}`), $\delta_3 = \underline{u} / (12 \kappa |\mu_M|)$ (`appendix.tex:52`), and terminal lower bound $\underline{u}/4$ (`\eqref{eq:inductive}`); and `SimplifiedNNLS.lean` / `SimplifiedNNLSStability.lean` formalize the simplified Lawson–Hanson NNLS algorithm (`alg:nnls`, `assum:nnls`, `thm:muM-perturbation-nnls`) alongside the full Lawson–Hanson extension (`supp_content.tex:171`) in `NNLSStability.lean` / `NNLSMeasureStability.lean`.
- **Empirical experiments & external software (non-theorem material)**: Section 5 numerical timing plots (`fig:timings`), $M = 10^9$ Monte Carlo domain visualizations (`fig:2dpruning`, `fig:3dpruning`), random-perturbation quantile plots (`fig:prune_many`–`fig:prunetest`), advection-diffusion PDE solver snapshots (`fig:cut_domain_nodes`–`fig:cut_solution`), and Section 6 future-work/software notes (`CaratheodoryPruning.jl`, `CSPy`, `CaratheodoryFigures`) are empirical simulations and external code with no mathematical theorem claims.

## Module Map

Root entry point: [Papers/arxiv_2510_14916.lean](Papers/arxiv_2510_14916/)

| Module | Paper sections | Key declarations |
| :--- | :--- | :--- |
| [DiscreteMeasures.lean](Papers/arxiv_2510_14916/DiscreteMeasures.lean) | Sec. 2.1–2.2, 4 (`\eqref{eq:dTV}`, `\eqref{eq:wtilde-1}`) | `discreteMeasure`, `IsFinitelySupportedMeasure`, `tvNorm`, `tvDiffNorm`, `dTV`, `dTV_eq_half_tvDist`, `half_hellingerSq_le_dTV`, `ofReal_two_mul_dTV_sq_le_klDiv`, `dTV_discreteMeasure_le_lpow`, `tvDiffNorm_le_three_mul`, `IsPositiveQuadrature`, `vandermondeMatrix`, `momentVec` |
| [CaratheodorySteinitz.lean](Papers/arxiv_2510_14916/CaratheodorySteinitz.lean) | Sec. 2 (`thm:cara-conic`, `thm:finite-tchakaloff`, `alg:csp`, `eq:lp`) | `caratheodory_conic`, `caratheodory_convex`, `finite_tchakaloff`, `cspAlgorithm`, `cspAlgorithm_spec`, `exists_csp_terminates_gt_minimal_quadrature`, `momentWeightPolyhedron`, `card_support_le_of_unique_lp_minimizer` |
| [GivensUpDowndate.lean](Papers/arxiv_2510_14916/GivensUpDowndate.lean) | Sec. 3.2 & Supp. Sec. S3 (`alg:gud`, `eq:qr-downdate`, `eq:qr-update`) | `IsFullQRFactorization`, `qrCokernelVec`, `zeroExtendSubvec`, `givensRowDowndate_spec`, `givensRowReplaceQR_spec`, `givensRowUpDowndate`, `givensRowUpDowndate_spec` |
| [NNLSStability.lean](Papers/arxiv_2510_14916/NNLSStability.lean) | Sec. 2.3, Table 1 & Supp. Sec. S4 (`supp_content.tex:171`) | `nnlsObjective`, `nnlsDualVec`, `nnlsSubproblemVec`, `lawsonHansonNNLS`, `lawsonHansonOuterIters_le_two_pow`, `lawsonHansonNNLS_isGlobalMin` |
| [NNLSMeasureStability.lean](Papers/arxiv_2510_14916/NNLSMeasureStability.lean) | Sec. 4 & Supp. Sec. S4 (`supp_content.tex:171`) | `nnlsPrune`, `nnlsPerturbations`, `NNLSAssumptions`, `nnlsPrune_perm`, `lawsonHansonNNLS_activeSet_stable`, `nnls_tv_stability`, `nnlsAssumptions_witness` |
| [SimplifiedNNLS.lean](Papers/arxiv_2510_14916/SimplifiedNNLS.lean) | Supp. Sec. S4 (`alg:nnls`, `assum:nnls`) | `isNNLSKKT`, `isNNLSMinimizer_of_isNNLSKKT`, `simplifiedNNLSInnerLoop`, `simplifiedNNLS`, `simplifiedNNLS_kkt_of_terminates`, `simplifiedNNLS_minimizer_of_terminates`, `SimplifiedNNLSAssumptions`, `simplifiedNNLSPrune_perm` |
| [SimplifiedNNLSStability.lean](Papers/arxiv_2510_14916/SimplifiedNNLSStability.lean) | Supp. Sec. S4 (`thm:muM-perturbation-nnls`) | `nnlsWeightInfOp`, `simplifiedNNLSEps0`–`simplifiedNNLSEps4`, `simplifiedNNLSEps`, `simplifiedNNLS_activeSet_stable`, `simplifiedNNLS_tv_stability`, `simplifiedNNLSAssumptions_witness`, `simplifiedNNLS_stability_joint_witness` |
| [StreamingPruning.lean](Papers/arxiv_2510_14916/StreamingPruning.lean) | Sec. 3.1 & 4 (`alg:scsp`) | `IsChebyshevSystem`, `selectPruneStep_minNormSigSelect_perm_scale_invariant`, `scspAlgorithm`, `scspAlgorithm_spec`, `scspV3Algorithm`, `scspV3Algorithm_eq_scspAlgorithm`, `scspAlgorithm_exact_steps_of_unique` |
| [GivensStreamingPruning.lean](Papers/arxiv_2510_14916/GivensStreamingPruning.lean) | Sec. 3.2 & Table 1 (`tab:asymptotics`) | `gscspAlgorithm`, `gscspAlgorithm_spec`, `gscspAlgorithm_eq_scspAlgorithm`, `gscsp_storage_entries_le`, `gscsp_givensRotations_exact_of_unique`, `csp_total_qr_work_le`, `scsp_total_qr_work_le` |
| [FastCaratheodory.lean](Papers/arxiv_2510_14916/FastCaratheodory.lean) | Sec. 2.3 (`ssec:alternatives`) & Sec. 3 (`alg:scsp`) | `clusterWeightMatrix`, `fastCaratheodoryRound_spec`, `fastCaratheodoryCompress_spec`, `fastCaratheodorySteps_le_log`, `fastCaratheodory_csp_euler_work_le`, `fastCaratheodory_gscsp_euler_work_le`, `fastCaratheodory_non_vacuity_witness`, `gscspV3Algorithm`, `gscspV3Algorithm_eq_gscspAlgorithm` |
| [ScspStabilitySetup.lean](Papers/arxiv_2510_14916/ScspStabilitySetup.lean) | Sec. 4 & App. A (`assum:scsp`, `def:muM-perturbations`) | `xTau`, `exists_tau_pos_xTau_eq_univ`, `scspMeasure`, `scspMeasure_comp_perm`, `SCSPAssumptions`, `IsAdmissibleScspPerturbation`, `admissible_perturbation_weights_bound`, `phase2_cokernel_entry_ratio_le` |
| [ScspStabilityConstants.lean](Papers/arxiv_2510_14916/ScspStabilityConstants.lean) | Sec. 3.2, 4 & App. A (`eq:Cj`, `eq:nu-def`, `eq:UD-def`, `eq:kappa-def`) | `gscspMeasure`, `gscspMeasure_eq_scspMeasure`, `gscspMeasure_comp_perm`, `scspStepCokernelPair`, `scspGapEps`, `scspRatioN`, `scspGeomConst`, `scspMinOutputWeight`, `scspKappa`, `scspStabilityRadius`, `scspStabilityLipConst` |
| [ScspPhase1Bounds.lean](Papers/arxiv_2510_14916/ScspPhase1Bounds.lean) | App. A (`\eqref{eq:inductive-hypothesis}`, `\eqref{eq:C-bound-1}`) | `phase1_trace_and_bound` |
| [ScspPhase2Bounds.lean](Papers/arxiv_2510_14916/ScspPhase2Bounds.lean) | App. A (`\eqref{eq:inductive}`, `\eqref{eq:C-bound-2}`) | `scsp_stability_phase2`, `scsp_stability_phase2_weight_lower_bound` |
| [Stability.lean](Papers/arxiv_2510_14916/Stability.lean) | Sec. 4 & App. A (`thm:muM-perturbation`) | `scsp_tv_stability_with_const`, `scsp_tv_stability`, `gscsp_tv_stability`, `scsp_and_gscsp_tv_stability_perm`, `scspAssumptions_witness`, `scsp_stability_joint_witness` |
| [QuadratureExamples.lean](Papers/arxiv_2510_14916/QuadratureExamples.lean) | Sec. 4.1, 5.2, 5.4 & Supp. Sec. S2 (`sec:gq-highd`) | `hyperbolicCrossIndices`, `lpBallIndices`, `totalDegreeIndices`, `totalDegreeFinset`, `table2_lpOneThird_d2_r25_card`, `table2_hyperbolicCross_d3_r11_card`, `ae_vandermonde_det_ne_zero_of_linearIndependent_mvPolynomial`, `tensorGaussHermite_exact_of_totalDegree_le`, `tensorGaussQuad_lt_totalDegree_of_k_two`, `dgMassMatrix_posDef` |
