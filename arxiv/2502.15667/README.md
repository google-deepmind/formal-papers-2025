# Probabilistic Formulations for System Identification of Linear Dynamics with Bilinear Observation Models (`arXiv:2502.15667v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Probabilistic Formulations for System Identification of Linear Dynamics with Bilinear Observation Models*
- **Author(s)**: Diyou Liu, Mohammad Khosravi
- **Copyright**: Copyright © 2025 Diyou Liu, Mohammad Khosravi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.15667 (`arXiv:2502.15667v1`); arXiv eess.SY (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized Scope**: All mathematical formulations, lemmas, propositions, corollaries, derivative formulas, Kalman/RTS smoothing recursions, EM monotonicity and invexity results, coercivity bounds, and non-convexity / `Fin 2` intended-domain witnesses across Sections 3, 4.1, 4.2, 5.1, 5.2 and Appendices A–F of `arXiv:2502.15667v1`.
- **Out-of-Scope Material**: Section 6 (and its companion complexity/runtime evaluations) reports empirical numerical simulations and algorithmic runtime comparisons rather than mathematical theorems and is not formalized.
- **Root Module**: [`Papers/arxiv-2502.15667.lean`](Papers/arxiv_2502_15667/).

## Module Map

| Source Section | Lean 4 Module | Key Formalized Contents |
| --- | --- | --- |
| Sec. 3, 4.1, 5.2 (setup) | [`Defs.lean`](Papers/arxiv_2502_15667/Defs.lean) | Parameter space `ParamSpace`, open convex feasible cone `FeasibleParams`, trajectory moments (`trajMeanX`, `trajCovX`, `trajMeanY`, `trajCovY`, `marginalCovY`), Gaussian laws and densities (`completeDataLaw`, `posteriorStateLaw`), `mlCost`, `InputExcitation`, `OutputExcitation`. |
| Appendix A | [`AuxiliaryLemmas.lean`](Papers/arxiv_2502_15667/AuxiliaryLemmas.lean) | Sherman–Morrison–Woodbury formula and SPD variants (`woodbury_matrix_inversion`, `woodbury_posDef_inv_transpose`), matrix chain rule, Gaussian integral, scalar/SPD invexity (`Optimization.FirstOrder.Invex` reuse), Joseph lower bound, excitation Gram matrices, and posterior Gram positive-definiteness (`posDef_posteriorPhi`, `posDef_posteriorPsi`). |
| Sec. 4.1 & Appendix B | [`MaximumLikelihood.lean`](Papers/arxiv_2502_15667/MaximumLikelihood.lean) | Proposition 1 exact marginalization (`marginalLikelihood_eq_exp_mlCost`), log-likelihood identity (`log_marginalLikelihood_eq`, `log_marginalLikelihood_appendix_sign_discrepancy`), ML minimization equivalence (`isMaxOn_marginalLikelihood_iff_isMinOn_mlCost`), and complete-data Bayes density factorization (`completeDataPDF_eq_posteriorStatePDF_mul`). |
| Sec. 4.2 | [`LikelihoodDerivatives.lean`](Papers/arxiv_2502_15667/LikelihoodDerivatives.lean) | Vector/matrix Fréchet derivatives (`vecGrad`, `matDeriv`), intermediate block derivatives (`mlBlockCost`), trajectory sensitivities (`powDerivMat`, `finStateMeanDerivA`, `stateCovBlockDerivA`), and parameter chain-rule formulas (`fderiv_mlCost_matA`–`fderiv_mlCost_symCovX0`). |
| Sec. 5.1 | [`Smoother.lean`](Papers/arxiv_2502_15667/Smoother.lean) | Forward Kalman filter (`kfPredMean`, `kfPredCov`, `kfFiltMean`, `kfFiltCov`) and backward RTS smoother (`rtsMean`, `rtsCov`, `rtsGain`), positive-definiteness propagation (`rtsCov_posDef`), exact agreement with `posteriorStateLaw`, and Bochner integral moment identities (`integral_vecMulVec_self_posteriorStateLaw`, `integral_vecMulVec_succ_posteriorStateLaw`). |
| Sec. 5.2 (Part I) & App. C | [`EMObjective.lean`](Papers/arxiv_2502_15667/EMObjective.lean) | Markov factorization of `completeDataPDF`, genuine Bochner expectations `emQ` and `emCrossEntropy`, log-likelihood decomposition, Gibbs inequality (`emCrossEntropy_self_le`, `emQ_sub_le_log_marginalLikelihood_sub`), residual Gram functionals `emFk`, `emGk`, `emHk`, surrogate `emJk`, and Proposition 2 (`emFk_posDef`, `emGk_posDef`, `emHk_posDef`). |
| Sec. 5.2 (Part II) & App. D | [`EMUpdates.lean`](Papers/arxiv_2502_15667/EMUpdates.lean) | Closed-form M-step updates (`emUpdateM`, `emUpdateN`, `emUpdateCovW`, `emUpdateCovV`, `emUpdateMeanX0`, `emUpdateCovX0`, `emNextParams`), Proposition 5 one-step feasibility (`emNextParams_mem_feasibleParams`), and Appendix D Fréchet and partial derivatives of `emJk` (`fderiv_emJk_apply`). |
| Sec. 5.2 (Part III) & App. E–F | [`ExpectationMaximization.lean`](Papers/arxiv_2502_15667/ExpectationMaximization.lean) | Missing output-excitation counterexample, Proposition 3 (`emJk_stationary_iff_eq_emNextParams`, `existsUnique_emJk_stationary`), Corollary 4 (`isInvexOn_emJk`, `emJk_isLocalMin_iff_eq_emNextParams`, `emJk_strict_global_min`), Appendix E boundary/radial coercivity, Proposition 5 trajectory `emSequence` feasibility and monotonicity (`mlCost_emSequence_antitone`), Remark 2 non-convexity (`not_convexOn_mlCost_witness`), and `joint_intended_domain_fin2_witness`. |

## Formalization Notes

Nine mathematical discrepancies and missing hypotheses identified while formalizing `arXiv:2502.15667v1` (with constructive counterexamples on `FeasibleParams` and sharp repaired statements) are documented in [Formalization Notes](#formalization-notes).

All entries below refer exclusively to compiled LaTeX source statements in Diyou Liu and Mohammad
Khosravi, *"Probabilistic Formulations for System Identification of Linear Dynamics with Bilinear
Observation Models"* (`arXiv:2502.15667v1`, 2025).

1. **Time index in the bilinear observation equation (`sec_03_problem.tex`, line 12,
   `eqn:dynamics2`, `arXiv:2502.15667v1`)**
   - **Discrepancy**: Equation (`eqn:dynamics2`) writes $y_{k+1} = (C_0 + \sum_{i=1}^{n_u} C_i u_{k,i}) x_k + D u_k + v_k$ for $k \in \mathbb{Z}_+$, whereas Sections 4 and 5 (`sec_04_ML.tex` `eq:mean y`, `sec_05_EM.tex` `eq:kalman filter`, `eq:G_k`, and data indices $\{(u_k, y_k) \mid k = 0, \dots, n_D - 1\}$) consistently use the time-aligned relation $y_t = \Xi_t(\theta) x_t + D u_t + v_t$ for $t = 0, \dots, n_D - 1$.
   - **Repair**: Formalized in [`Defs.lean`](Papers/arxiv_2502_15667/Defs.lean) (`obsStep`, `trajMeanY`) using the time-aligned convention $y_t = \Xi_t(\theta) x_t + D u_t + v_t$.

2. **Missing capacitance-matrix invertibility hypothesis in the Matrix Inversion Lemma
   (`sec_99_appendix.tex`, lines 30–38, `lem:matrix_inversion_lemma`, `arXiv:2502.15667v1`)**
   - **Discrepancy**: Lemma (`lem:matrix_inversion_lemma`) assumes only invertibility of $A$ and $C$ to conclude invertibility of $A + B C D$ and the Sherman–Morrison–Woodbury identity $(A + B C D)^{-1} = A^{-1} - A^{-1} B (C^{-1} + D A^{-1} B)^{-1} D A^{-1}$, omitting invertibility of the capacitance matrix $C^{-1} + D A^{-1} B$.
   - **Counterexample**: [`woodbury_missing_capacitance_counterexample`](Papers/arxiv_2502_15667/AuxiliaryLemmas.lean) on $1 \times 1$ real matrices $A = B = C = 1$ and $D = -1$, where $A$ and $C$ are invertible while $C^{-1} + D A^{-1} B = 0$ and $A + B C D = 0$ are singular.
   - **Repair**: [`woodbury_matrix_inversion`](Papers/arxiv_2502_15667/AuxiliaryLemmas.lean) (assuming `IsUnit (C⁻¹ + D * A⁻¹ * B)`) and [`woodbury_posDef_inv_transpose`](Papers/arxiv_2502_15667/AuxiliaryLemmas.lean) (proving automatic invertibility when $A, C \succ 0$ and $D = B^\top$).

3. **Missing inverse on $S^{(y)}$ in the final term of $\partial J / \partial \Xi$
   (`sec_04_ML.tex`, line 580, `eq:derivative to Xi`, `arXiv:2502.15667v1`)**
   - **Discrepancy**: The last term of (`eq:derivative to Xi`) is printed as $2 (S^{(y)})^{-1} \Xi (\Xi^\top S^{(y)} \Xi + (S^{(x)})^{-1})^{-1}$, omitting the inverse on $S^{(y)}$ inside the parenthesized matrix $(\Xi^\top (S^{(y)})^{-1} \Xi + (S^{(x)})^{-1})^{-1}$.
   - **Counterexample**: [`mlBlockCost_deriv_Xi_paper_discrepancy`](Papers/arxiv_2502_15667/LikelihoodDerivatives.lean) on `FeasibleParams (Fin 1) (Fin 1) (Fin 1)` with $n_D = 1$, $S_v = 4 \cdot I$, $u = 0$, $y = 0$.
   - **Repair**: [`matDeriv_mlBlockCost_Xi`](Papers/arxiv_2502_15667/LikelihoodDerivatives.lean) uses the true term $2 (S^{(y)})^{-1} \Xi (\Xi^\top (S^{(y)})^{-1} \Xi + (S^{(x)})^{-1})^{-1}$.

4. **Missing matrix-power decay exponent in $f_{i,j}^n(A)$ (`sec_04_ML.tex`, line 640,
   `arXiv:2502.15667v1`)**
   - **Discrepancy**: The helper matrix $f_{i,j}^n(A)$ is defined as $\sum_{r=0}^{n-1} A^r E_{i,j} A^{n-1}$ rather than $\sum_{r=0}^{n-1} A^r E_{i,j} A^{n-1-r}$, which disagrees with $\partial (A^n)/\partial A_{i,j}$ and with (`eq:J derivative A2`)–(`eq:J derivative A3`) for $n \ge 2$.
   - **Counterexample**: [`paperPowDerivMat_discrepancy`](Papers/arxiv_2502_15667/LikelihoodDerivatives.lean) on `FeasibleParams (Fin 1) (Fin 1) (Fin 1)` with $A = 3 \cdot I$ and $n_D = 3$.
   - **Repair**: [`powDerivMat`](Papers/arxiv_2502_15667/LikelihoodDerivatives.lean) and [`fderiv_matrix_pow_single`](Papers/arxiv_2502_15667/LikelihoodDerivatives.lean) formalize $\sum_{r=0}^{n-1} A^r E_{i,j} A^{n-1-r}$.

5. **Missing scalar input factor $u_{t,k}$ in the middle trace of $\partial J / \partial (C_k)_{l,j}$
   (`sec_04_ML.tex`, line 796, `eq:J derivative Ci`, `arXiv:2502.15667v1`)**
   - **Discrepancy**: The intermediate trace expression in (`eq:J derivative Ci`) writes $\mathrm{tr}\big((\partial J/\partial \Xi)^\top (I_{n_D} \otimes E_{l,j})\big)$ without the diagonal weight $\mathrm{diag}(u_{0,k}, \dots, u_{n_D-1,k})$ multiplying $E_{l,j}$, disagreeing with the right-hand sum $\sum_{t=0}^{n_D-1} u_{t,k} [\partial J / \partial \Xi]_{t l, t j}$ whenever $u_{t,k} \ne 1$.
   - **Counterexample**: [`mlCost_deriv_Ci_middle_trace_discrepancy`](Papers/arxiv_2502_15667/LikelihoodDerivatives.lean) on `FeasibleParams (Fin 1) (Fin 1) (Fin 1)` with $n_D = 1$ and $u_{0,0} = 2$.
   - **Repair**: [`fderiv_mlCost_matC`](Papers/arxiv_2502_15667/LikelihoodDerivatives.lean) proves the weighted trace identity with $\mathrm{diag}(t \mapsto u_{t,k}) \otimes_K E_{l,j}$.

6. **Kalman filter $t = 0$ prior initialization and missing feedthrough term $-D u_t$
   (`sec_05_EM.tex`, lines 119 and 123, `eq:kalman filter`, `arXiv:2502.15667v1`)**
   - **Discrepancy**: Line 119 states $\hat{x}_{0\mid 0} = \hat{\mu}_{x_0}$ and $P_{0\mid 0} = \hat{S}_{x_0}$ (skipping the $t = 0$ measurement update from $y_0$), and line 123 writes the state update innovation as $y_t - \hat{\Xi}_t \hat{x}_{t\mid t-1}$ without subtracting $\hat{D} u_t$.
   - **Counterexample**: [`kalman_literal_prior_and_feedthrough_counterexample`](Papers/arxiv_2502_15667/Smoother.lean) on `FeasibleParams (Fin 1) (Fin 1) (Fin 1)` with $A = C_0 = D = S_{x_0} = S_w = S_v = 1$, $B = C = \mu_{x_0} = 0$, $u_0 = 1$, and $y_0 = 3$, where the exact posterior has mean $1$ and variance $1/2$.
   - **Repair**: [`kfPredMean`](Papers/arxiv_2502_15667/Smoother.lean) and [`kfFiltMean`](Papers/arxiv_2502_15667/Smoother.lean) initialize $(\hat{x}_{0\mid -1}, P_{0\mid -1}) = (\hat{\mu}_{x_0}, \hat{S}_{x_0})$ and use innovation $y_t - \hat{\Xi}_t \hat{x}_{t\mid t-1} - \hat{D} u_t$, matching `posteriorStateMean` and `posteriorStateCov` exactly.

7. **Missing `OutputExcitation` assumption in Proposition 3 and Corollary 4
   (`sec_05_EM.tex`, lines 689–692 and 830–832, `pro:local minimum`, `cor: invex function`, `arXiv:2502.15667v1`)**
   - **Discrepancy**: Proposition 3 (`pro:local minimum`) and Corollary 4 (`cor: invex function`) state unique stationarity, invexity, and global optimality of $J_k$ on $\Theta$ assuming only Assumption 1 (`InputExcitation`), omitting Assumption 2 (`OutputExcitation`). When `OutputExcitation` fails, $\hat{S}_{v,k+1}$ can vanish, leaving $J_k$ without any stationary point in $\Theta$ and unbounded below on $\Theta$.
   - **Counterexample**: [`emJk_missing_outputExcitation_counterexample`](Papers/arxiv_2502_15667/ExpectationMaximization.lean) on `FeasibleParams (Fin 1) (Fin 1) (Fin 1)` with $n_D = 2$, $u = (0, 1)$, and $y = (0, 0)$, where `InputExcitation u` holds while `OutputExcitation u y` fails, `emUpdateCovV = 0`, `emNextParams ∉ FeasibleParams`, `fderiv ℝ (emJk θhat u y) θ ≠ 0` on all of `FeasibleParams`, and `emJk θhat u y` is unbounded below.
   - **Repair**: [`existsUnique_emJk_stationary`](Papers/arxiv_2502_15667/ExpectationMaximization.lean), [`emJk_invex_unique_local_and_strict_min`](Papers/arxiv_2502_15667/ExpectationMaximization.lean), [`emJk_isMinOn`](Papers/arxiv_2502_15667/ExpectationMaximization.lean), [`emJk_isLocalMin_iff_eq_emNextParams`](Papers/arxiv_2502_15667/ExpectationMaximization.lean), and [`emJk_strict_global_min`](Papers/arxiv_2502_15667/ExpectationMaximization.lean) assume both `InputExcitation u` and `OutputExcitation u y` (while [`emJk_stationary_iff_eq_emNextParams`](Papers/arxiv_2502_15667/ExpectationMaximization.lean) characterizes stationary points inside `FeasibleParams` under `InputExcitation u` alone).

8. **Notation typo $H_t^\top$ instead of RTS smoother gain $L_t^\top$ in the final factor of
   $\hat{S}_{w,k+1}$ (`sec_05_EM.tex`, line 764, `eq: closed form Sw`, `arXiv:2502.15667v1`)**
   - **Discrepancy**: The rightmost transposed cross-moment factor in (`eq: closed form Sw`) writes $P_{t+1\mid n_D} H_t^\top$ instead of $P_{t+1\mid n_D} L_t^\top$, matching the commented earlier notation from (`eq:correlation`) before $H_t$ was renamed to $L_t$ in (`eq:mean and covariance`).
   - **Repair**: [`emUpdateCovW`](Papers/arxiv_2502_15667/EMUpdates.lean) uses [`emCrossM`](Papers/arxiv_2502_15667/EMObjective.lean) with `rtsGain` $L_t^\top$ in both cross-moment factors, proved equal to $\frac{1}{n_D} H_k(\hat{M}_{k+1})$ in [`emUpdateCovW_eq_smul_emHk`](Papers/arxiv_2502_15667/EMUpdates.lean).

9. **Sign of the normalization constant in the Appendix B log-likelihood formula
   (`sec_99_appendix.tex`, line 709, `arXiv:2502.15667v1`)**
   - **Discrepancy**: Taking the logarithm of $p(\mathbf{y} \mid \theta, \mathbf{u})$ from (`eq:likelihood integrated`) yields $-\frac{n_D n_y}{2}\log(2\pi)$, whereas line 709 prints $+\frac{1}{2} n_y n_D \log(2\pi)$.
   - **Counterexample**: [`log_marginalLikelihood_appendix_sign_discrepancy`](Papers/arxiv_2502_15667/MaximumLikelihood.lean) proves strict inequality for every $n_D \ge 1$, nonempty output space `ny`, and $\theta \in \Theta$.
   - **Repair**: [`log_marginalLikelihood_eq`](Papers/arxiv_2502_15667/MaximumLikelihood.lean) establishes $\log p(\mathbf{y} \mid \theta, \mathbf{u}) = -\frac{1}{2} J(\theta) - \frac{n_D n_y}{2}\log(2\pi)$.
