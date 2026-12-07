# DAMA: Decentralized Accelerated Minimax Approach — Part I (`arXiv:2512.13920v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *DAMA: A Unified Accelerated Approach for Decentralized Nonconvex Minimax Optimization-Part I: Algorithm Development and Results*
- **Author(s)**: Haoyuan Cai, Sulaiman A. Alghunaim, Ali H. Sayed
- **Copyright**: Copyright © 2025 Haoyuan Cai, Sulaiman A. Alghunaim, Ali H. Sayed (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.13920 (`arXiv:2512.13920`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Verification Scope

This formalization covers all compiled mathematical definitions, algorithmic constructions, tables, assumptions, lemmas, theorems, and appendix derivations in `Part_I_Arxiv.tex` (`arXiv:2512.13920v1`, excluding commented-out draft passages) inside `namespace Papers.arxiv_2512_13920`, together with reusable Polyak–Łojasiewicz quadratic-growth and maximum-envelope results in `PaperLib/Optimization/Minimax/PLEnvelope.lean`.

All declarations compile with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Notice the following scope details:

1. **Statement repairs ([Formalization Notes](#formalization-notes))**: Three statement discrepancies in the source preprint—the $(L_f + \kappa L_f / 2)$ envelope smoothness modulus (lines 1127–1128), real upper-triangularity and unrestricted negative eigenvalues in Lemma 1, and the $(b K \bar{\beta})^{-1}$ scaling / missing $\mu_y^2$ factor in Theorem 1—have formally verified counterexamples and sharp repaired theorems under standard Lean axioms.
2. **Part II forward summaries and empirical sections**: Table 1 and the Section 3.3 performance-bound and transient-time comparison tables summarize asymptotic rate corollaries proved in the separate Part II companion paper (Cai, Alghunaim, and Sayed, 2025, Part II, outside the Part I source), while Section 4 describes synthetic and FashionMNIST experiments and Section 5 provides prose conclusions.

## Module Architecture

### Reusable Library Addition (`PaperLib/`)

- `PaperLib/Optimization/Minimax/PLEnvelope.lean` (`Optimization` namespace): Karimi–Nutini–Schmidt discrete PL gradient-descent minimizer existence, quadratic growth, and `infDist` error bounds on complete real inner product spaces; pointwise supremum envelope `Optimization.plMaxEnvelope`, asymmetric quadratic sandwich inequalities, Fréchet differentiability, sharp `(L_f + (L_f / ν) * L_f)`- and `L_f * √(1 + (L_f / ν)²)`-smoothness, and scalar quadratic witness/counterexample to `L_f + κ L_f / 2`.

### Paper Modules (`Papers/arxiv_2512_13920/` & `Papers/arxiv_2512_13920.lean`)

- `Papers/arxiv_2512_13920.lean`: Root export re-exporting all 18 modules of `Papers.arxiv_2512_13920`.
- `Defs.lean`: Euclidean block carriers (`LocalVec`, `BlockVec`, `BlockMat`, `matAct`), consensus decomposition (`centroid`, `consensusVec`, `consensusMat`, `IsInConsensus`), global/online/offline/network minimax costs (Eqs. (1a)–(3)), augmented Lagrangians (Eq. (8)), and primal-dual recursion (`damaDetPenaltyStep`, `damaDetStep`, `damaPrimalDualStep`, `damaTrajectory`).
- `SpecialStrategies.lean`: Kronecker-lifted mixing (`augMixMat`), Table 2 matrix constructors (`edMatrices`, `extraMatrices`, `atcGtMatrices`, `semiAtcGtMatrices`, `nonAtcGtMatrices`), second-order dual-eliminated updates for `ED`/`EXTRA`, and exact all-time equivalences with gradient-tracking recursions (Algorithms 1–3, Appendix A.1).
- `GraceEstimator.lean`: Gradient increment `gradDiff`, second-order Hessian correction `hessianCorr`, Taylor remainder bound, **GRACE** (`graceStep`, `damaGraceStep`), exact Table 3 reductions (`GDA`, `Stochastic-GDA`, `HB Momentum`, `STORM`, `HC-Momentum`, `Loopless SARAH`, `PAGE`), and one-step Euclidean Bochner variance bounds.
- `AssumptionsAndSpectral.lean`: Assumptions 1–3 (`CostFunctionAssumption`, `ExpectedSmoothnessAssumption`, `GradientNoiseAssumption`), Jensen smoothness bridge, repaired PL envelope smoothness `hasLipschitzGrad_maxEnvelope`, and `danskin_half_kappa_counterexample`.
- `NetworkSpectrum.lean`: Perron–Frobenius spectral theory for `IsValidMixingMatrix`, Assumption 4 (`CombinationMatrixAssumption`), simultaneous spectral decompositions (`spectral_decomp_x`, `spectral_decomp_y`), spectral constants (`lamMaxA`, `invLamMinBSq`), and Table 2 verification theorems.
- `TransitionJordan.lean`: Mode-level and full transition matrices `modeTransitionMat`, `transitionMat`, permutation block-diagonalization, complex Case 1 / real Case 2 Jordan similarity, real conformal Jury contraction (`exists_transitionSimilarity_of_jury`), strategy bounds (`exists_transitionSimilarity_gt`, `exists_transitionSimilarity_ed_extra`), and boundary counterexamples (`ed_not_similar_real_upperTriangular_counterexample`, `ed_extra_norm_gt_one_of_neg_eig_counterexample`).
- `PrimalDualDescent.lean`: Envelope and dual gaps (`envelopeGap`, `dualSuboptGap`), centroid drift bounds, one-step primal descent, one-step dual PL contraction, deterministic two-time-scale potential telescoping, and geometric/GRACE sum lemmas.
- `TransformedRecursion.lean`: Auxiliary variables (`auxZx`, `auxZy`), **Lemma 2** (`transformed_error_recursion`), consensus/estimator deviation bounds (`norm_scaled_coupledError_sq`, `norm_UHatBlock_transpose_xy_sq`, `norm_invModeDiagB_auxZ_sq_le`), and Appendix A.2 coupled-error telescoping.
- `StochasticTrajectory.lean`: Measurability API for `PrimalDualState`, coupled stochastic Algorithm 4 trajectory `damaStochasticRun`, `LocalOracleAssumption`, and multi-batch shared-coin sampling specification `DamaStochasticSampling`.
- `OracleMoments.lean` & `BatchMoments.lean`: Fubini product-measure bridges, `L²` trajectory preservation (`memLp_damaStochasticRun`), and multi-batch orthogonality/variance bounds.
- `GraceTrajectoryMoments.lean`, `GraceAgentMoments.lean`, & `GraceIncrementMoments.lean`: Initial `b₀`-batch variance bounds and one-step centroid, per-agent, and increment **GRACE** moment contractions along `damaStochasticRun`.
- `TrajectoryPotentials.lean` & `TrajectoryBounds.lean`: `ν ≤ L_f` bound (`nu_le_Lf_of_exists_lt`), continuity/integrability of gaps, and expectation-domain potential and coupled-error telescoping (`sum_grad_sq_damaRun_le`, `sum_coupledError_damaRun_le`).
- `MainTheorem.lean`: Finite-horizon **GRACE** sum bounds (`sum_grace_centroid_damaRun_le`, `sum_grace_increment_damaRun_le`), literal (`paperA'`–`paperF'`) and repaired (`repairedA'`–`repairedF'`) coefficients, and **Theorem 1** (`dama_convergence_explicit`, `main_theorem_dama`, `main_theorem_dama_of_exists_lt`, `main_theorem_dama_paper_regime`).
- `Theorem1Witnesses.lean`: Non-degenerate 2-agent `ED` witness proving `main_theorem_dama_unscaled_counterexample` and joint hypothesis non-vacuity `dama_main_theorem_nonvacuity`.

## Building

```bash
lake build PaperLib.Optimization.Minimax.PLEnvelope
```

## Formalization Notes

This note records mathematical statement discrepancies and typographical notes identified while formalizing Haoyuan Cai, Sulaiman A. Alghunaim, and Ali H. Sayed, *"DAMA: A Unified Accelerated Approach for Decentralized Nonconvex Minimax Optimization—Part I: Algorithm Development and Results"* (`arXiv:2512.13920v1`, `Part_I_Arxiv.tex`). All counterexamples and repaired statements below are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `Papers/arxiv_2512_13920/` and `PaperLib/Optimization/Minimax/PLEnvelope.lean`.

### 1. PL Maximum-Envelope Smoothness Modulus (`Part_I_Arxiv.tex:1127–1128`)

- **Compiled statement**: Under Assumption 1 (`Part_I_Arxiv.tex:1103–1117`) and Assumption 2 (`Part_I_Arxiv.tex:1119–1126`), the paper states that the maximum envelope $P(x) = \max_y J(x, y)$ is $(L_f + \kappa L_f / 2)$-smooth, where $\kappa = L_f / \nu$.
- **Statement discrepancy**: The factor $1/2$ on $\kappa L_f$ is insufficient in general. On $K = d_1 = d_2 = 1$ with deterministic $J(x, y) = 10 x_0 y_0 - \tfrac{1}{2} y_0^2$, $\nu = 1$, $L_f = \sqrt{101}$, and $\kappa = \sqrt{101}$, Assumptions 1 and 2 hold with unique maximizer $y^o(x) = 10 x$ and envelope $P(x) = 50 x_0^2$, whose gradient $P'(x) = 100 x_0$ has Lipschitz constant $100 > \sqrt{101} + 101/2$.
- **Lean counterexample**: `Papers.arxiv_2512_13920.danskin_half_kappa_counterexample` (`AssumptionsAndSpectral.lean`) and `Optimization.not_hasLipschitzGrad_plMaxEnvelope_half_kappa_witness` (`PaperLib/Optimization/Minimax/PLEnvelope.lean`).
- **Sharp repair**: Under Assumptions 1 and 2, `Papers.arxiv_2512_13920.hasLipschitzGrad_maxEnvelope` (via `Optimization.hasLipschitzGrad_plMaxEnvelope` and `Optimization.hasLipschitzGrad_plMaxEnvelope_sqrt`) proves that $P$ has Lipschitz gradient with sharp modulus $L_f + \kappa L_f$ (and $L_f \sqrt{1 + \kappa^2}$).

### 2. Transition Matrix Similarity and Contraction (Lemma 1, `Part_I_Arxiv.tex:1421–1487`)

- **Compiled statement**: Lemma 1 (`Part_I_Arxiv.tex:1444–1486`) constructs $\mathcal{P}_x = \widehat{\mathcal{Q}}_x \mathcal{T}_x \widehat{\mathcal{Q}}_x^{-1}$ (and similarly for $y$) exclusively from diagonal $2 \times 2$ blocks (Case 1) or real upper-triangular Jordan blocks (Case 2) and states $\|\mathcal{T}_x\| < 1, \|\mathcal{T}_y\| < 1$ for any symmetric, doubly stochastic, primitive $W$ using the Table 2 matrix choices.
- **Statement discrepancies**:
  1. **Complex conjugate eigenvalues ($\Delta_i < 0$)**: When $W = \begin{bmatrix} 3/4 & 1/4 \\ 1/4 & 3/4 \end{bmatrix}$ ($\lambda_2 = 1/2 > 0$, positive definite) under `ED` or `EXTRA`, the $2 \times 2$ mode block $G_2 = \begin{bmatrix} 0 & -\sqrt{1/2} \\ \sqrt{1/2} & 1 \end{bmatrix}$ has discriminant $\Delta = -1 < 0$ and is not similar over $\mathbb{R}$ to any real upper-triangular $2 \times 2$ matrix (neither real diagonal nor a real Jordan block).
     - **Lean counterexample**: `Papers.arxiv_2512_13920.ed_not_similar_real_upperTriangular_counterexample` (`TransitionJordan.lean`).
  2. **Negative eigenvalues $\lambda_i \le -1/3$ under `ED` / `EXTRA`**: When $W = \begin{bmatrix} 1/4 & 3/4 \\ 3/4 & 1/4 \end{bmatrix}$ ($\lambda_2 = -1/2 < -1/3$, symmetric, strictly positive, doubly stochastic, and primitive) under `ED` or `EXTRA`, $G_2$ has spectral radius $> 1$, so $1 < \|Q^{-1} G_2 Q\|$ for every invertible real $2 \times 2$ matrix $Q$.
     - **Lean counterexample**: `Papers.arxiv_2512_13920.ed_extra_norm_gt_one_of_neg_eig_counterexample` (`TransitionJordan.lean`).
- **Sharp repair**:
  - Over $\mathbb{C}$, `Papers.arxiv_2512_13920.modeTransitionMat_case1_complex` and `Papers.arxiv_2512_13920.transitionMat_case1_similarity_complex` formalize the complex Case 1 diagonal similarity, while `transitionMat_case2_similarity` formalizes Case 2.
  - Over $\mathbb{R}$, `Papers.arxiv_2512_13920.exists_transitionSimilarity_of_jury` uses real $2 \times 2$ conformal rotation-scaling blocks $\begin{bmatrix} \alpha & \omega \\ -\omega & \alpha \end{bmatrix}$ when $\Delta_i < 0$ to prove $\|\mathcal{T}\| < 1$ under the modewise Jury stability condition $|\lambda_{a,i}\lambda_{c,i}| < 1 \land \lambda_{b,i} \ne 0 \land 0 < 2 + 2\lambda_{a,i}\lambda_{c,i} - \lambda_{b,i}^2$. This yields unconditional contraction for `ATC-GT`, `semi-ATC-GT`, and `non-ATC-GT` (`exists_transitionSimilarity_gt`) and the sharp eigenvalue condition $-1/3 < \lambda_i < 1$ for `ED` and `EXTRA` (`exists_transitionSimilarity_ed_extra`, `exists_transitionSimilarity_ed_extra_of_nonneg`).

### 3. Theorem 1 Auxiliary Parameter Scaling (Theorem 1, `Part_I_Arxiv.tex:1623–1663`)

- **Compiled statement**: Theorem 1 (`Part_I_Arxiv.tex:1633–1660`) defines $a', b', c', d', f'$ on lines 1651–1659 with an overall $(b K \bar{\beta})^{-1}$ factor, writes the noisy term as $\kappa^2(d' + e')\sigma^2$ without $\mu_y^2$ multiplying $d'$, and prints $\lambda_a \triangleq \max\{\lambda_{a_x}, \lambda_{b_x}\}$ on line 1648.
- **Statement discrepancies**:
  1. **Unbounded mini-batch scaling ($b \to \infty$)**: With $(b K \bar{\beta})^{-1}$ in $a', c', f'$, the initial-disagreement term $(a' + c' \mu_y^2 + f') \mu_y^2 \zeta_0^2 / T$ decays as $O(1 / b) \to 0$ as $b \to \infty$, whereas in the noiseless regime ($\sigma = 0$, $p = 0$) all iterates are deterministic and independent of $b$. On a concrete 2-agent `ED` instance with $W = \begin{bmatrix} 3/4 & 1/4 \\ 1/4 & 3/4 \end{bmatrix}$, $d_1 = d_2 = 1$, $L_f = 2$, $\nu = 1$, $\sigma = 0$, $p = 0$, $\beta = 1/2$, $b_0 = B = 1$, $T = 3$, and $J_0(x, y) = x_0^2 + x_0 - y_0^2 / 2$, $J_1(x, y) = -x_0 - y_0^2 / 2$, every standing and stepsize hypothesis holds for all $b \ge 1$ with $\zeta_0^2 = 1/4 > 0$ and trajectory LHS $\ge \mu_x^4 / 12 > 0$, while for any fixed $C \in \mathbb{R}$, $C$ times the literal RHS is strictly smaller than the LHS for sufficiently large $b$.
     - **Lean counterexample**: `Papers.arxiv_2512_13920.main_theorem_dama_unscaled_counterexample` (`Theorem1Witnesses.lean`).
  2. **Missing $\mu_y^2$ on $d'$ and line-1648 subscript typo**: The coupled-error consensus variance contribution in Theorem 1 scales with $\mu_y^2$ alongside $b'$ (line 1652), requiring $\mu_y^2 d'$ inside $\kappa^2(\mu_y^2 d' + e')\sigma^2$; on line 1648, $\lambda_{b_x}$ in $\lambda_a \triangleq \max\{\lambda_{a_x}, \lambda_{b_x}\}$ is a typographical slip for $\lambda_{a_y}$.
- **Sharp repair**:
  - `Papers.arxiv_2512_13920.dama_convergence_explicit` and `Papers.arxiv_2512_13920.main_theorem_dama` (`MainTheorem.lean`) prove Theorem 1 with `repairedA'`–`repairedF'` (restoring the factor $(1 + b K \bar{\beta})$ in $a', b', c', d', f'$, restoring $\mu_y^2$ in `repairedD'`, and using `lamMaxA` $= \max\{\lambda_{a_x}, \lambda_{a_y}\}$).
  - `Papers.arxiv_2512_13920.main_theorem_dama_paper_regime` recovers the literal parameters `paperA'`–`paperF'` in the small-batch regime $b K \bar{\beta} \le 1$ and $\mu_y \le 1$.
  - `Papers.arxiv_2512_13920.dama_main_theorem_nonvacuity` (`Theorem1Witnesses.lean`) certifies simultaneous satisfiability of all hypotheses on the non-degenerate 2-agent `ED` witness at $b = 1$.

### 4. Minor Typographical Notes (Formalized Consistently)

- **Algorithms 1–3 (`Part_I_Arxiv.tex:683–747`)**: Inside $\sum_{\ell \in \mathcal{N}_k} w_{k\ell}(\cdots)$, the summands print agent index $k$ rather than neighbor index $\ell$; `SpecialStrategies.lean` formalizes the neighbor-indexed updates consistent with the ED, EXTRA, and ATC-GT derivations in Appendix A.1.
- **Appendix A.1 (`Part_I_Arxiv.tex:2469, 2512`)**: The unnumbered $\mathcal{G}_{y, i+1}$ display equations for `semi-ATC-GT` and `non-ATC-GT` print $\mathcal{M}_{x, i+1} - \mathcal{M}_{x, i}$ instead of $\mathcal{M}_{y, i+1} - \mathcal{M}_{y, i}$, resolved consistently with the corresponding difference equations for `semi-ATC-GT` and `non-ATC-GT` in Appendix A.1. For `semi-ATC-GT`, both $\mathcal{G}_0 = (\mathcal{M}_{x,0}, \mathcal{M}_{y,0})$ (`semiAtcGtTrajectory_eq_damaTrajectory`, matching initial dual state $(\mu_x \mathcal{M}_{x,0}, -\mu_y \mathcal{M}_{y,0})$) and pre-mixed $\mathcal{G}_0 = (\mathcal{W}_x \mathcal{M}_{x,0}, \mathcal{W}_y \mathcal{M}_{y,0})$ (`semiAtcGtMixedTrajectory_eq_damaTrajectory`, matching zero initial dual state) are formally proved equivalent to `damaTrajectory`.
- **Section 2.2 (`Part_I_Arxiv.tex:960`)**: Prints "$\gamma_1 = 1$ or $\gamma_1 = 1$" for "$\gamma_1 = 1$ or $\gamma_2 = 1$".
