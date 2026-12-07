# A Low-rank Augmented Lagrangian Method for Polyhedral-SDP and Moment-SOS Relaxations of Polynomial Optimization (`arXiv:2512.06359v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Di Hou, Tianyun Tang, and Kim-Chuan Toh, *"A Low-rank Augmented Lagrangian Method for Polyhedral-SDP and Moment-SOS Relaxations of Polynomial Optimization"* (`arXiv:2512.06359v1`), constructed inside `namespace Papers.arxiv_2512_06359` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Low-rank Augmented Lagrangian Method for Polyhedral-SDP and Moment-SOS Relaxations of Polynomial Optimization*
- **Author(s)**: Di Hou, Tianyun Tang, Kim-Chuan Toh
- **Copyright**: Copyright © 2025 Di Hou, Tianyun Tang, Kim-Chuan Toh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.06359 (`arXiv:2512.06359v1`); DOI: https://doi.org/10.1007/s10107-026-02395-5; Mathematical Programming
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` and `formalization.yaml` files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: All mathematical definitions, constructions, lemmas, propositions, theorems, remarks, figures (Figures 1, 2a–d, and 3), and mathematical examples from Sections 1–4 and Appendix A of `arXiv:2512.06359v1` are formalized without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Note on Section 5 (Numerical experiments)**: Section 5 (*Numerical experiments*, including MATLAB R2023b runtime benchmarks against SDPNAL+, ManiSDP, and GloptiPoly, heuristic penalty/rank parameters, random/synthetic test generators, stopping tolerances, Tables 1–9, and the empirical runtime plot `pics/stqp_timing_plot.eps`) reports empirical solver benchmarks rather than mathematical theorems.

## Formalization Notes

Two minor sign/indexing conventions in `arXiv:2512.06359v1` (`main.tex`) are documented alongside compiling finite-dimensional counterexamples and aligned repairs under standard Lean axioms:

1. **Normal-cone sign convention in Eq. (14) (Section 3, `main.tex:1236-1250`, `arXiv:2512.06359v1`)**:
   - Eq. (14) (`main.tex:1242, 1248`) pairs the stationarity relation $C - W - A^\top U - U^\top A - \mathcal{Q}^*(y) = S$ with $W \in N_{\mathcal{P}}(Y)$, whereas the augmented Lagrangian $L_\sigma(X, Y; y, W)$ (`main.tex:1270`) has coupling $-\langle W, X - Y \rangle = -\langle W, X \rangle + \langle W, Y \rangle$ (whose $Y$-subdifferential gives $0 \in W + N_{\mathcal{P}}(Y)$, i.e., $-W \in N_{\mathcal{P}}(Y)$) and the multiplier update (`main.tex:1277, 1313-1315, 1765`) sets $Y^{k+1} = \Pi_{\mathcal{P}}(X^{k+1} - \sigma_k^{-1} W^k)$ and $W^{k+1} = W^k - \sigma_k (X^{k+1} - Y^{k+1})$, yielding $-W^{k+1} \in N_{\mathcal{P}}(Y^{k+1})$.
   - `Papers.arxiv_2512_06359.literal_kkt_sign_counterexample` (`Papers/arxiv_2512_06359/AugmentedLagrangian.lean`) exhibits a concrete instance on $\mathbb{S}^2$ with full-row-rank $A = [1, 0]$, $C = I_2$, $\mathcal{Q} = 0$, $b = 0$, and compact polyhedral $\mathcal{P} = \{Y \in \mathbb{S}^2 \mid 1 \le Y_{22} \le 2\}$ satisfying Assumption 1 (`Papers.arxiv_2512_06359.MildSdpAssumption`, `Papers.arxiv_2512_06359.mildSdpAssumption_kktInstance`) where the literal predicate `Papers.arxiv_2512_06359.IsLiteralGeneralSdpKKT` holds at the maximizer $X_{\max} = \mathrm{diag}(0, 2)$ and fails at the unique global minimizer $X^* = \mathrm{diag}(0, 1)$.
   - `Papers.arxiv_2512_06359.IsGeneralSdpKKT` uses `-W ∈ Optimization.normalCone P Y`, matching `Papers.arxiv_2512_06359.alm_update_mem_normalCone` and certifying global optimality in `Papers.arxiv_2512_06359.isMinOn_of_isGeneralSdpKKT`.

2. **Inner-loop iterate indexing in Theorem 3 (Section 3.4, `main.tex:1503-1524`, `arXiv:2512.06359v1`)**:
   - Algorithm 1 (Section 3.1, `main.tex:1305-1310`) indexes the projected-gradient step from $\widehat{X}^{i+1}$ as $X^{i+1}$, whereas the convex-lifting projected-gradient update in Eq. (20) (Section 3.3, `main.tex:1380`) writes $X^{i+1}$ from $\widehat{X}^i$. Theorem 3 (Section 3.4, `main.tex:1510-1522`) combines $X^{i_t} \to X^*$ in part (i) with $\mathrm{rank}(X^{i_t+1}) = \mathrm{rank}(X^*)$ in part (ii) along a single subsequence $\widehat{X}^{i_t} \to X^*$, even though an intermediate low-rank step between iterations $i_t$ and $i_t+1$ only enforces the non-increasing objective condition of the low-rank phase (Section 3.2).
   - `Papers.arxiv_2512_06359.thm_identify_index_shift_counterexample` (`Papers/arxiv_2512_06359/RankIdentification.lean`) constructs a concrete $\mathbb{S}^3$ augmented Lagrangian subproblem `almSubObj` instance satisfying full-row-rank $A$, nondegeneracy $0 \in \mathrm{relint}(\partial F(X^*))$, unit stepsize $t_i = 1$, $A R^i = 0$, the low-rank phase non-increasing objective condition, and the convex-lifting projected-gradient update Eq. (20), where mixing same-index (i) and shifted (ii) fails under a single indexing convention.
   - `Papers.arxiv_2512_06359.thm_identify` and `Papers.arxiv_2512_06359.thm_identify_almSubObj` align both (i) ($X^{i_t} \to X^*$) and (ii) ($\mathrm{rank}(X^{i_t}) = \mathrm{rank}(X^*)$ eventually) for the projected-gradient iterate $X^i = \Pi_{\mathcal{F} \cap \mathbb{S}^n_+}(\widehat{X}^i - t_i \nabla \phi(\widehat{X}^i))$ under uniformly positive bounded stepsizes $0 < t_{\min} \le t_i \le t_{\max}$ (`main.tex:1382-1384`), witnessed on a genuine rank-drop trajectory in `Papers.arxiv_2512_06359.thm_identify_fin3_rank_drop_witness`.

## Module Map

### Paper Modules (`Papers.arxiv_2512_06359`)

| Module | Source Coverage | Main Contents |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2512_06359/Defs.lean) | Sec. 1 & 3 | `IsCone`, `homogenizePoly`, `HomogExp`, `consistencySubspace`, `nonnegSymmCone`, `cppCone`, `polySdpFeasibleSet`, `facialSubspace`, `nullProjMatrix`, `generalSdpFeasibleSet`, `almLagrange`, `almSubObj`, `bmOuter`, `bmSubObj` |
| [`ConicReformulation.lean`](Papers/arxiv_2512_06359/ConicReformulation.lean) | Sec. 1.2–1.3, App. A | `homogPopOptVal_eq_popOptVal`, `thm_cop_equiv`, order-one PSD/CPP hulls, `polySdpOptVal_le_popOptVal`, `exampleDnnOptVal_bounds` |
| [`SlackReformulation.lean`](Papers/arxiv_2512_06359/SlackReformulation.lean) | Sec. 2.1, Fig. 1 | `stdSlackPopOptVal_eq_ineqPopOptVal`, `sqSlackPopOptVal_eq_ineqPopOptVal`, `slackSymmEquiv`, `polySdpOptVal_stdSlack_eq_sqSlack` |
| [`MomentSOS.lean`](Papers/arxiv_2512_06359/MomentSOS.lean) | Sec. 2.2.1–2.2.2, Fig. 2a–c | `rieszMapOfConsistent`, `homogMomentSymm`, `momentLocalizingSymm`, `sosEqOptVal_eq_polySdpOptVal`, `sosEqOptVal_le_popOptVal`, `polySdpOptVal_doubleHomogExpSet_le_popOptVal`, `sosNonnegOptVal_one_le_sdpNonnegOptVal_one`, `exists_sosNonnegOptVal_one_lt_sdpNonnegOptVal_one` |
| [`SquaredSlackSDP.lean`](Papers/arxiv_2512_06359/SquaredSlackSDP.lean) | Sec. 2.2.3, Thm. 2, Fig. 2d | `sosIneqOptVal`, `SqSlackMomIndex`, `sqSlackLinOp`, `sqSlackBlkDiag`, `thm_sdp_sq_slack_equiv_part1`, `thm_sdp_sq_slack_equiv_part2`, `thm_sdp_sq_slack_equiv`, `nonvacuity_sosIneq_and_sdpSqSlack` |
| [`FacialStructure.lean`](Papers/arxiv_2512_06359/FacialStructure.lean) | Sec. 2.3, Fig. 3, Ex. 1 | `facial_psd_tfae`, `IsKernelBasisMatrix`, `orthonormalKernelBasisMatrix`, `facialLiftMap`, `bouligandTangentCone_facial_inter_psdCone`, `normalCone_facial_inter_psdCone_eq_*`, `rlt_constraints_tfae`, `momentSosCoeffMatrix`, `nnqp_relaxation_le_infObjVal` |
| [`DualRecoveryAndProjection.lean`](Papers/arxiv_2512_06359/DualRecoveryAndProjection.lean) | Sec. 3.3, 3.5–3.6, Thm. 4, Lem. 2 | `metricProj_facialSubspace_inter_psdCone`, `almSubGrad`, `hasGradientAt_almSubObj`, `thm_recovery`, `almSubObj_minimizer_tfae`, `exists_isSubproblemKKT_not_strictComplementarity`, `lemma_proj_decomp` |
| [`AugmentedLagrangian.lean`](Papers/arxiv_2512_06359/AugmentedLagrangian.lean) | Sec. 3.0–3.3, Sec. 4 | `IsGeneralSdpKKT`, `isMinOn_of_isGeneralSdpKKT`, `alm_update_mem_normalCone`, `literal_kkt_sign_counterexample`, `MildSdpAssumption`, `almLagrange_min_Y_eq_almSubObj`, `bmOuter_facial_reduction_tfae`, `bmSubObj_inf_eq_almSubObj_inf`, `almSubObj_pg_step_cvx_stop`, `momAlmLagrange_min_Y_eq_momAlmSubObj`, `momAlmSubObj_pg_step_cvx_stop` |
| [`RankIdentification.lean`](Papers/arxiv_2512_06359/RankIdentification.lean) | Sec. 3.4, Def. 1, Lem. 1, Thm. 3 | `lem_partly_smooth_face_psd`, `thm_identify_part1`, `thm_identify_part2`, `thm_identify`, `thm_identify_almSubObj`, `thm_identify_index_shift_counterexample`, `thm_identify_fin3_rank_drop_witness` |

### Reusable `PaperLib` Modules Added

- [`../../PaperLib/Optimization/VariationalAnalysis/ConvexPartlySmooth.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/VariationalAnalysis/ConvexPartlySmooth.lean): Lewis's convex partial smoothness (`Optimization.IsPartlySmoothAt`), set continuity (`Optimization.IsSetContinuousWithinAt`), and transport across injective linear embeddings onto embedded submanifolds (`Optimization.IsPartlySmoothAt.erealIndicator_image_linearMap`).
- [`../../PaperLib/Optimization/Conic/FixedRankManifold.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/Conic/FixedRankManifold.lean): Fixed-rank symmetric positive semidefinite embedded submanifold (`ProperCone.fixedRankPsdSet`), explicit tangent/normal characterizations, relative interior of the PSD normal cone, and partial smoothness of `δ_{\mathbb{S}_+^\iota}` (`ProperCone.isPartlySmoothAt_erealIndicator_psdCone`).

## Key Results Verified

| Paper Item | Lean Declaration | Summary |
| :--- | :--- | :--- |
| Theorem 1 (Section 1.2) | `thm_cop_equiv`, `thm_cop_equiv_pop` | Exact conic reformulation when `co(K ∩ J) = J` |
| Remarks 1–2 (Section 1.2) | `convexHull_inter_conicSliceSet_eq_of_isExtreme`, `convexHull_liftedConeSet_univ_eq_psdCone`, `convexHull_liftedConeSet_nonnegOrthant_eq_cppCone` | Extreme-subset hull criterion and order-one PSD/CPP specializations |
| Section 2.1 | `stdSlackPopOptVal_eq_sqSlackPopOptVal`, `polySdpOptVal_stdSlack_eq_sqSlack` | Standard-slack and squared-slack POP and polyhedral-SDP equivalence |
| Sections 2.2.1–2.2.2 | `sosEqOptVal_eq_polySdpOptVal`, `polySdpOptVal_doubleHomogExpSet_le_popOptVal`, `sosNonnegOptVal_one_le_sdpNonnegOptVal_one`, `exists_sosNonnegOptVal_one_lt_sdpNonnegOptVal_one` | Equality `(SOS_e) = (SDP_e^R)`, squared-variable `(SDP_n^R)` bridge, and strict order-one tightening |
| Theorem 2 (Section 2.2.3) | `thm_sdp_sq_slack_equiv` | Three-way equivalence `(SOS_i) = (SDP_i^{sq}) =` reduced block SDP (Eq. (9)) |
| Section 2.3, Example 1 | `facial_psd_tfae`, `facial_reduce_tfae`, `normalCone_facial_inter_psdCone_eq_mul`, `rlt_constraints_tfae`, `nnqp_relaxation_le_infObjVal` | Exposed-face geometry, tangent/normal cones, RLT, moment-SOS stacking, NNQP relaxation |
| Sections 3.0–3.3, Assumption 1 | `isMinOn_of_isGeneralSdpKKT`, `almLagrange_min_Y_eq_almSubObj`, `bmSubObj_inf_eq_almSubObj_inf`, `almSubObj_pg_step_cvx_stop` | KKT optimality (Eq. (14)), Moreau reduction, BM equivalence, and PG sufficient decrease |
| Definition 1, Lemma 1 (Section 3.4) | `lem_partly_smooth_face_psd` | Partial smoothness of `δ_{F ∩ S_+^ι}` at every point along its fixed-rank face |
| Theorem 3 (Section 3.4) | `thm_identify`, `thm_identify_almSubObj` | Convergent projected-gradient steps identify optimal rank in finitely many iterations |
| Theorem 4, Remark 5 (Section 3.5) | `thm_recovery`, `exists_isSubproblemKKT_not_strictComplementarity` | Null-projector dual recovery and strict complementarity failure under facial structure |
| Lemma 2 (Section 3.6) | `lemma_proj_decomp` | Block-averaging decomposition `Π_P = Π_{N^A} ∘ Π_{L̃^A}` |
| Section 4 | `momAlmLagrange_min_Y_eq_momAlmSubObj`, `momAlmSubObj_pg_step_cvx_stop` | ALM splitting, Moreau reduction, and PG descent with localizing PSD cones |
| Example 2 (Appendix A) | `exampleDnnOptVal_bounds` | Explicit 3-variable quadratic POP and finite $4 \times 4$ DNN relaxation bounds |

## Verification

```bash
lake build PaperLib.Optimization.Conic.FixedRankManifold PaperLib.Optimization.VariationalAnalysis.ConvexPartlySmooth
lake exe runLinter --no-build PaperLib.Optimization.Conic.FixedRankManifold PaperLib.Optimization.VariationalAnalysis.ConvexPartlySmooth
lake env .lake/build/bin/module-system Papers.arxiv_2512_06359 PaperLib.Optimization.Conic.FixedRankManifold PaperLib.Optimization.VariationalAnalysis.ConvexPartlySmooth
```
