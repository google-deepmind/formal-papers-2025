# Formalization of `arXiv:2510.11514v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Title**: *Toward Efficient and Privacy-Aware eHealth Systems: An Integrated Sensing, Computing, and Semantic Communication Approach*
- **Authors**: Yinchao Yang, Yahao Ding, Zhaohui Yang, Chongwen Huang, Zhaoyang Zhang, Dusit Niyato, Mohammad Shikh-Bahaei
- **Source**: `arXiv:2510.11514v2` (`main.tex`, 1,137 compiled lines)
- **Scope & Axioms**: All formalizable sound definitions, constructions, lemmas, repairs, refutation proofs, and joint non-vacuity witnesses are formalized in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero imported megatheorems. As detailed in [Formalization Notes](#formalization-notes), `Proposition 1` (`main.tex:810-812`) and Appendix A (Lagrangian and stationarity equations, `main.tex:1114-1133`) are formally refuted under all standing and local assumptions of the paper, and step 10 of `Algorithm 1` (`main.tex:844-846`), which depends on `Proposition 1`, is accordingly omitted; all local statement discrepancies and repairs are also documented there.

## Source & Attribution

- **Title**: *Toward Efficient and Privacy-Aware eHealth Systems: An Integrated Sensing, Computing, and Semantic Communication Approach*
- **Author(s)**: Yinchao Yang, Yahao Ding, Zhaohui Yang, Chongwen Huang, Zhaoyang Zhang, Dusit Niyato, Mohammad Shikh-Bahaei
- **Copyright**: Copyright © 2025 Yinchao Yang, Yahao Ding, Zhaohui Yang, Chongwen Huang, Zhaoyang Zhang, Dusit Niyato, Mohammad Shikh-Bahaei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.11514 (`arXiv:2510.11514v2`); arXiv eess.SP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- [`Papers/arxiv_2510_11514.lean`](Papers/arxiv_2510_11514/): Umbrella export module re-exporting all five paper modules.
- [`SystemModel.lean`](Papers/arxiv_2510_11514/SystemModel.lean) (Section II, `main.tex:194-363` & `624-635`):
  - Rank-one outer product `rankOneMatrix`, transmit covariance `transmitCovariance`, exact stochastic expectation proof of Eq. (2) (`expectation_outer_transmittedSignal_eq`), and concrete proper complex Gaussian witness on `TauCeti.Probability.properComplexGaussianMeasure` (`exists_isUncorrelatedUnitSignal`).
  - Uncorrelated vs. coherent-sum SINR (`sinrDevUncorr`, `sinrDevCoherent`, `sinrPatUncorr`, `sinrPatCoherent`, separation witness `exists_sinrDevCoherent_ne_sinrDevUncorr`), ULA steering vectors (`steeringVec`, `star_dotProduct_steeringVec`), sinusoidal chest motion (`chestMotion`), echo signal phase averaging (`avgEchoPhase_eq_of_uniform_phase`), and RMSE (`rmse_eq_abs`).
- [`IMMFilter.lean`](Papers/arxiv_2510_11514/IMMFilter.lean) (Section III, `main.tex:364-504`):
  - Patient motion models (`MotionMode`, `stateTransitionLeftRight`, `stateTransitionUpDown`, `stateTransitionStationary`, trigonometric equivalence `stateTransitionUpDown_eq_cos_neg_sin`) and process/measurement noise covariances (`stateProcessCov`, `measNoiseCov`).
  - IMM mixing weights and mixed covariances (`immNormConst`, `immMixingWeight`, `sum_immMixingWeight_eq_one`, `posSemidef_immMixedCov`), EKF recursions delegated to `PaperLib.Probability.Filtering.KalmanRecursion` (`posSemidef_ekfPredCov`, `posDef_ekfInnovCov`, `posSemidef_ekfUpdateCov`), positive Gaussian innovation likelihoods (`immLikelihood_pos`), updated model probabilities (`sum_immModelProbUpdate_eq_one`), and combined MSE covariance (`posSemidef_immCombinedCov`).
- [`Indicators.lean`](Papers/arxiv_2510_11514/Indicators.lean) (Section IV & Eq. (58), `main.tex:507-639, 730-738`):
  - Semantic transmission rates and worst-case SSR (`semanticRate`, `semanticRate_strictAnti_rho`, `bleuLowerBound_pos_and_le_one`, `eavesdropperSemanticRate`, `worstCaseSSR`, `le_worstCaseSSR_iff_of_pos`, `worstCaseSSR_eq_min_of_nonneg`).
  - Computing power (`computingPower`, `computingPower_one`, `computingPower_strictAnti`, `convexOn_computingPower`, comparison with power-law `computingPowerPowerLaw_one_pos`) and transmit power budget (`txPower_eq_sum_sq`, `powerBudgetSatisfied`).
  - Exact angular derivative `hasDerivAt_steeringMat_apply`, Fisher information blocks `fimThetaTheta`, `fimBetaBeta`, counterexample to Eq. (47) (`exists_fimThetaBetaLiteral_nonreal`) and repaired `fimThetaBeta`, and exact CRB Schur LMI equivalence `crbLMI_iff_le_crbDenom` via `PaperLib.Analysis.Matrix.SchurLoewner`.
- [`RobustBeamforming.lean`](Papers/arxiv_2510_11514/RobustBeamforming.lean) (Section V.A–V.B.1, `main.tex:647-796`):
  - Matrix-variable SINRs (`sinrDevMat`, `sinrPatMat`, `rank_rankOneMatrix_eq_one`), Eq. (51) vs. Eq. (52) (`eq41Obj_le_eq40Obj`, `eq40_eq_eq41_of_nonneg`, counterexample `exists_eq41_lt_eq40`).
  - Spherical channel uncertainty ball (`l2Norm`, `channelUncertaintyBall`), unconditional lower bound `quadFormRe_lower_of_channelUncertaintyBall`, counterexample to the literal upper bound in Eq. (54) (`exists_eq43_literal_upper_counterexample`), and sharp repaired PSD upper bound `quadFormRe_upper_repaired_of_channelUncertaintyBall` (`exists_quadFormRe_upper_repaired_eq`).
  - Repaired robust secrecy reformulation (`term2Repaired`, `term3Repaired`, `eq41b_of_eq46_repaired`), first-order exponential Taylor linearization (`taylor_exp_le`, `bHatUpdate`, `cHatUpdate`, `eq_taylor_at_bHatUpdate`, `eq_taylor_at_cHatUpdate`), objective concavity (`concaveOn_subproblem1Obj`), and Sub-problem 1 feasibility convexity (`convex_subproblem1FeasibleLiteral`, `convex_subproblem1Feasible`).
- [`Proposition1Refutation.lean`](Papers/arxiv_2510_11514/Proposition1Refutation.lean) (Section V.B.2 & Appendix A, `main.tex:800-818, 1114-1133`):
  - Sub-problem 2 (`subproblem2Feasible`, `subproblem2SumObj`, `subproblem2TermObj`), `prop1Candidate`, Appendix A Lagrangian analysis (`appendixALagrangian`, `hasDerivAt_appendixALagrangianCoord`, `hasDerivAt_deriv_appendixALagrangianCoord`, `secondDeriv_appendixALagrangianCoord_pos`, `prop1Candidate_minimizes_appendixALagrangian`).
  - Formal refutation `proposition1_refuted`, sharp `K = 1` solution `subproblem2_fin1_optimal`, general-`K` extreme-point condition `subproblem2_at_most_one_interior_of_isMax`, and joint `N = 4, K = 2, L = 2` non-vacuity witness `exists_joint_system_witness`.

## Non-Theorem Source Sections

- Remarks 1–3 (`main.tex:305-307, 402-404, 619-621`) are informal modeling and forward-reference remarks (`semanticRate_strictAnti_rho` and `semanticRate_one` reflect Remark 3 mathematically); Section II.D (`main.tex:310-363`) describes standard signal-processing blocks (matched filtering, VMD/IMF separation, bandpass filtering, Fourier peak/amplitude estimation, and MUSIC/ESPRIT AoA estimation) alongside the formalized phase-averaging estimator `avgEchoPhase`; Sections VI–VII (`main.tex:859-1111`) report simulation plots and concluding commentary; all 13 figures in the source (`Pareto.eps` through `bar_plot.eps`) are conceptual illustrations or empirical plots.

## Formalization Notes

This document records mathematical discrepancies found during the Lean 4 formalization of Yinchao Yang, Yahao Ding, Zhaohui Yang, Chongwen Huang, Zhaoyang Zhang, Dusit Niyato, and Mohammad Shikh-Bahaei, *"Toward Efficient and Privacy-Aware eHealth Systems: An Integrated Sensing, Computing, and Semantic Communication Approach"* (`arXiv:2510.11514v2`, `main.tex`), together with formal counterexamples, refutations, and sharp repairs verified under standard Lean axioms.

### 1. `Proposition 1` and Appendix A (`main.tex:810-815, 1114-1133`)

- **Source claim (`main.tex:810-812`, `main.tex:1114-1133`, `arXiv:2510.11514v2`)**:
  `Proposition 1` asserts that for Sub-problem 2 (Eq. (65), `main.tex:802-807`), the optimal semantic extraction ratio is given by the clamped stationary formula
  $$\rho_k^*(\eta^*) = \min\!\left(\max\!\left(\frac{\iota D_k}{\eta^* F},\, \rho_{LB,k}\right),\, \rho_{UB,k}\right),$$
  derived in Appendix A (Lagrangian and stationarity equations, `main.tex:1118-1133`) by setting the first partial derivative of the Lagrangian
  $$L(\rho, \eta) = \sum_{k=1}^K \frac{\iota D_k}{\rho_k} + \eta\!\left(F \sum_{k=1}^K \ln \rho_k - P_{c\&s} + P_t\right)$$
  over the box `ρ_{LB,k} ≤ ρ_k ≤ ρ_{UB,k}` equal to zero and solving for `η*` by bisection.
- **Discrepancy**:
  1. Each coordinate summand `f_k(\rho_k) = (\iota D_k)/\rho_k + \eta F \ln \rho_k` has second derivative `(2 \iota D_k - \eta F \rho_k) / \rho_k^3`. Whenever `\iota, F, D_k, \eta > 0`, the second derivative at the stationary point `\rho_k = \iota D_k / (\eta F)` equals `(\eta F)^3 / (\iota D_k)^2 > 0` (`Papers.arxiv_2510_11514.secondDeriv_appendixALagrangianCoord_pos`). More globally, `\eta F \ln \rho_k` is concave while `(\iota D_k)/\rho_k` is convex, and `f_k` decreases strictly on `(0, \iota D_k / (\eta F))` and increases strictly on `(\iota D_k / (\eta F), \infty)`. Thus `prop1Candidate · \eta` **globally minimizes** (rather than maximizes) `appendixALagrangian` on `[ρ_{LB,k}, ρ_{UB,k}]` (`Papers.arxiv_2510_11514.prop1Candidate_minimizes_appendixALagrangian`).
  2. When symmetric parameters `(D_1 = D_2, \rho_{LB,1} = \rho_{LB,2}, \rho_{UB,1} = \rho_{UB,2})` admit an asymmetric power-budget allocation, the uniform vector `prop1Candidate · \eta` is strictly suboptimal in both the Appendix A summed objective and every per-device objective Eq. (65a) (Eq. (65) itself also omits index `l` on `D_k = \log_2 e^{a_k - b_k + d_{l|k} - c_{l|k}}` and switches between per-device maximization in Eq. (65a) and summed maximization in Appendix A).
- **Formal refutation & non-vacuity**:
  - `Papers.arxiv_2510_11514.proposition1_refuted` exhibits parameters with `K = 2`, `0 < ι, F, P_{c&s}, P_t, λ`, `∀ k, 0 < D k`, and `∀ k, 0 < ρLB k < ρUB k < 1` together with `subproblem2Feasible` allocations strictly outperforming every feasible `prop1Candidate · η` (`∀ η : ℝ`) in both `subproblem2SumObj` and every coordinate `subproblem2TermObj · k₀`.
  - `Papers.arxiv_2510_11514.exists_joint_system_witness` verifies that all standing hypotheses of the paper across `IsUncorrelatedUnitSignal`, `eq40Feasible`, `eq41Feasible`, positive-definite `fimBetaBeta`, `crbLMI`, `subproblem1Feasible`, IMM covariances/probabilities, and `subproblem2Feasible` are jointly inhabited on a non-degenerate `N = 4, K = 2, L = 2` system alongside the refutation.
- **Sharp characterization formalized in its place**:
  - `Papers.arxiv_2510_11514.subproblem2_fin1_optimal` gives the exact `K = 1` closed-form maximizer `max (ρLB 0) (exp (-(Pt - Pcs) / F))` without bisection.
  - `Papers.arxiv_2510_11514.subproblem2_at_most_one_interior_of_isMax` proves that for arbitrary `K`, any global maximizer of `subproblem2SumObj` over `subproblem2Feasible` has **at most one** coordinate strictly interior to the box and rate constraints.
- **Omitted dependent downstream step**:
  - `Algorithm 1` step 10 (`main.tex:844-846`), which iteratively updates `\rho_k` by solving Eq. (65) via `Proposition 1`, is omitted as strictly dependent on `Proposition 1`. (All sound components of `Algorithm 1`—IMM mixing/EKF prediction, Sub-problem 1 convex SCA updates, rank-one beamforming covariance, and EKF/IMM probability updates—are formalized in `IMMFilter.lean` and `RobustBeamforming.lean`.)

### 2. Local Statement Discrepancies and Sharp Repairs

### 2.1 Channel Uncertainty Upper Bound (Eq. (54)) and `Term 2` / `Term 3` (`main.tex:682-708, 758-778`)

- **Discrepancy**: In the proof of Eq. (54) (`main.tex:695`), expanding `(\hat{\mathbf{h}}_i + \mathbf{u}_i) M (\hat{\mathbf{h}}_i + \mathbf{u}_i)^H` discards the second-order error term `\mathbf{u}_i M \mathbf{u}_i^H`. Because `M \succeq 0`, discarding `\mathbf{u}_i M \mathbf{u}_i^H \ge 0` preserves the lower bound (Eq. (54) line 2, proved in `Papers.arxiv_2510_11514.quadFormRe_lower_of_channelUncertaintyBall`), but invalidates the literal upper bound (`main.tex:684`) and the resulting conservative bounds `Term 2` and `Term 3` in Eq. (55), Eqs. (60)–(61), and Eqs. (62)–(63).
- **Counterexample**: `Papers.arxiv_2510_11514.exists_eq43_literal_upper_counterexample` exhibits `N = 1, K = 1`, `ĥ = 0`, `u = 1`, `ε = 1`, `w_0 = 1`, where the literal RHS of Eq. (54) is `0 < 1 = |(ĥ + u)ᴴ w_0|²`.
- **Sharp repair**: `Papers.arxiv_2510_11514.quadFormRe_upper_repaired_of_channelUncertaintyBall` adds `+ ε² Re(Tr(M))` (proved via `quadFormRe_le_l2Norm_sq_mul_trace`), shown sharp in `Papers.arxiv_2510_11514.exists_quadFormRe_upper_repaired_eq`. `term2Repaired`, `term3Repaired`, `one_add_sinrDevMat_ge_of_channelUncertaintyBall`, `one_add_sinrPatMat_le_of_channelUncertaintyBall`, and `eq41b_of_eq46_repaired` prove the complete end-to-end robust secrecy implication using the repaired bounds.

### 2.2 Cross-FIM Real-Part Bracket in Eq. (47) (`main.tex:608`)

- **Discrepancy**: Eq. (47) (`main.tex:608`) writes `\mathbf{J}_{\theta_l \beta_l} = \frac{2T\beta_l^*}{\sigma_e^2} \Re\{\Tr(\mathbf{B}_l \mathbf{R}_x \dot{\mathbf{B}}_{\theta_l}^H)\}[1,\, j]`, placing `\Re{\cdot}` inside `\beta_l^* ... [1, j]`. This produces non-real entries (specifically a nonzero imaginary part in the second coordinate whenever `\Tr(\mathbf{B}_l \mathbf{R}_x \dot{\mathbf{B}}_{\theta_l}^H)` has nonzero real part, and in the first when `\beta_l \notin \mathbb{R}`), whereas `\mathbf{J}_l` in Eq. (44) and Eq. (58) is a real symmetric `3 × 3` matrix for `[\theta_l, \Re \beta_l, \Im \beta_l]`.
- **Counterexample & repair**: `Papers.arxiv_2510_11514.exists_fimThetaBetaLiteral_nonreal` witnesses the non-real second coordinate on `N = 1, \beta = 1, T = 1, \sigma_e^2 = 1`, and `Papers.arxiv_2510_11514.fimThetaBeta` gives the repaired real `1 × 2` block `(2 T / \sigma_e²) [\Re(\beta_l^* \Tr(B_l R_x \dot{B}_lᴴ)), -\Im(\beta_l^* \Tr(B_l R_x \dot{B}_lᴴ))]`.

### 2.3 Coherent vs. Uncorrelated Interference Sums in Eqs. (5) and (6) vs. Eq. (55) (`main.tex:274, 279, 707-708`)

- **Discrepancy**: Under uncorrelated unit-variance symbols `IsUncorrelatedUnitSignal`, interference power equals `\sum_{k' \neq k} |\mathbf{h}^H \mathbf{w}_{k'}|^2 + \sum_l |\mathbf{h}^H \mathbf{r}_l|^2 = \mathbf{h}^H (\sum_{k' \neq k} \mathbf{W}_{k'}) \mathbf{h} + \mathbf{h}^H (\sum_l \mathbf{R}_l) \mathbf{h}`, which is what Eq. (55) (`main.tex:707-708`) uses; however Eqs. (5) and (6) (`main.tex:274, 279`) place the sum inside the squared modulus as `|\mathbf{h}^H \sum \mathbf{w}|^2`.
- **Formalization**: Both formulas (`sinrDevUncorr`/`sinrPatUncorr` and `sinrDevCoherent`/`sinrPatCoherent`) are formalized, `sinrDevUncorr_eq_quadForm` / `sinrDevMat_rankOne_eq` / `sinrPatMat_rankOne_eq` connect the uncorrelated formulas to the matrix formulation in Eq. (55), and `Papers.arxiv_2510_11514.exists_sinrDevCoherent_ne_sinrDevUncorr` witnesses their strict inequality for `K = 3`.

### 2.4 Epigraph Reformulation: Eq. (51) vs. Eq. (52) (`main.tex:653-675`)

- **Discrepancy**: In Eq. (40), `SSR_k = \max(\min_l (S_k - S_{l|k}), 0) \ge 0`, whereas the epigraph problem Eq. (52) imposes `S_k - S_{l|k} \ge \lambda` without `\lambda \ge 0`. Whenever some `S_k - S_{l|k} < 0`, Eq. (52) forces `\lambda < 0`, making `eq41Obj < eq40Obj` strictly.
- **Witness & conditional equivalence**: `Papers.arxiv_2510_11514.exists_eq41_lt_eq40` exhibits the strict gap (`\lambda < 0` vs. `SSR_0 = 0`), and `Papers.arxiv_2510_11514.eq40_eq_eq41_of_nonneg` (with `le_worstCaseSSR_iff_of_pos`) proves exact equivalence whenever all secrecy differences `S_k - S_{l|k}` are nonnegative.

### 2.5 Formalization Notes on Sub-problem 1 (Eq. (64)), `U_l`, and IMM Indexing (`main.tex:432, 737, 792`)

- **Fixed-`ρ` power constraint in Eq. (64) (`main.tex:792`)**: The explicit constraint list in Eq. (64) omits Eq. (51c) (`P_{comp} + P_{c&s} \le P_t`). Both the literal (`subproblem1FeasibleLiteral`) and power-budgeted (`subproblem1Feasible`) feasible sets are formalized and proved convex (`convex_subproblem1FeasibleLiteral`, `convex_subproblem1Feasible`).
- **Positivity of `U_l` (`main.tex:737`)**: Where `U_l^{-1}` appears in Eq. (59a)/Eq. (64a), `U_l \ge 0` requires strict positivity `0 < U_l` (`crbTheta_le_inv_of_crbLMI`, `concaveOn_subproblem1Obj`).
- **IMM normalization dummy index (`main.tex:432`)**: The denominator sum `\sum_{j=1}^M \pi_{j,i} p_{t-1}^{(j)}` reuses the outer numerator index `j`; `immNormConst` formalizes it with a bound source-mode summation index (`sum_immMixingWeight_eq_one`).
