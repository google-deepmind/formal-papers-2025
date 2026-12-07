# Stochastic Subspace Descent Accelerated via Bi-fidelity Line Search

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, surrogate line-search algorithms, stochastic
subspace descent convergence analysis, low-fidelity constructions, and analytical benchmark
problems from `arXiv:2505.00162v2`.

## Formalization Notes

The following minor notation, algebra, and pseudocode discrepancies were noted while formalizing
`arXiv:2505.00162v2`:

1. **Normalization exponent in the sample-count lower bound (Assumption 2.3, Eq. (2.4); Lemma 2.7, Eq. (2.8); Appendix A)**
   - **Source statement vs. proof**: Assumption 2.3 (Eq. (2.4)) displays the high-fidelity
     sample-count lower bound as $n_k \ge \frac{W L (1 + c)\alpha_{\max}}{c \beta \|v_k\|^2}$,
     while the proof of Lemma 2.7 in Appendix A invokes unit search-direction normalization
     $\|v_k\| = 1$ (matching Algorithm 3) so that the 1D residual slice
     $\alpha \mapsto d(x_k - \alpha v_k)$ has Lipschitz constant $W$ rather than $W \|v_k\|$. When
     Lemma 2.7 (Eq. (2.8)) is invoked in Theorem 2.4 along the unnormalized gradient
     $v_k = \nabla f^{\mathrm{HF}}(x_k)$, the piecewise-linear interpolation error bound is
     $\frac{W \|v_k\| \alpha_{\max}}{2 n_k}$; bounding this by
     $\frac{c \beta \|v_k\|^2}{2(1 + c)L}$ for $\|v_k\| > 1$ requires first-power scaling
     $n_k \ge \frac{W L (1 + c)\alpha_{\max}}{c \beta \|v_k\|}$ (whereas for $\|v_k\| \le 1$, the
     displayed $\|v_k\|^2$ denominator is at least as large and already suffices).
   - **Counterexample**: `Papers.arxiv_2505_00162.exists_counterexample_surrogate_bound_paper_of_norm_gt_one`
     (`Papers/arxiv_2505_00162/Surrogate.lean`) constructs $C^\infty$ objectives
     $f^{\mathrm{HF}}(y) = \frac{1}{2}\|y\|^2$ and
     $f^{\mathrm{LF}}(y) = \frac{1}{2}\|y\|^2 - \frac{4}{3\pi}\sin(\frac{\pi}{2} y_0)$ on
     `EuclideanSpace ℝ (Fin 1)` satisfying all standing assumptions ($L = 1$, $W = 2/3$, $\rho = 1$,
     $c = \beta = 1/2$, $\alpha_{\max} = 1$, $x = 2$, $v_k = \nabla f^{\mathrm{HF}}(x) = 2$,
     $n_k = 1$) for which the literal bound holds yet the surrogate error at $\alpha = 1/2$ is
     $\frac{4}{3\pi} > \frac{1}{3}$.
   - **Formalized statements**: `Papers.arxiv_2505_00162.abs_bfSurrogate_sub_hfLineObj_le_of_biFidelitySampleBound`
     proves Lemma 2.7 (and `thm_convergence` proves Theorem 2.4) for general unnormalized $v_k$
     under `BiFidelitySampleBound` ($n_k \ge \frac{W L (1 + c)\alpha_{\max}}{c \beta \|v_k\|}$), and
     `Papers.arxiv_2505_00162.abs_bfSurrogate_sub_hfLineObj_le_of_biFidelitySampleBoundPaper_of_norm_le_one`
     (together with `abs_bfSurrogate_sub_hfLineObj_normalizeSearchDir_le` in `LowFidelityModels.lean`)
     proves Lemma 2.7 under the literal `BiFidelitySampleBoundPaper` whenever $\|v_k\| \le 1$.
     As a direct consequence in Remark 2.5 (Eq. (2.6)), while
     $\|\nabla f^{\mathrm{HF}}(x_k)\|^2 \ge \varepsilon$ the amended bound gives
     $n_k = O(W L / \sqrt{\varepsilon})$, improving the cumulative HF evaluation complexity from
     $O(W L^2 / \varepsilon^2 + D L / \varepsilon)$ to
     $O(W L^2 / \varepsilon^{3/2} + D L / \varepsilon)$ (proved end-to-end in
     `exists_eps_stationary_and_totalHFEvaluations_le`, with the sharpened Remark 2.6 comparison
     $W L \le \sqrt{\varepsilon}\log L$ in `bf_eval_bound_repaired_le_gd_eval_bound` and
     $\varepsilon \le 1$ domination over the displayed $\varepsilon^{-2}$ bound in
     `bf_eval_bound_repaired_le_paper`).

2. **Sign of the constant shift in Nesterov's benchmark function (Section 4.1, Eq. (4.1))**
   - **Source statement**: Eq. (4.1) writes the additive constant as
     $-\frac{L r}{8(r + 1)}$ while stating in the following sentence that the function is convex
     with global minimum value $0$ (and reporting positive initial values
     $f(0) \approx 2.48 \approx +\frac{20 \cdot 100}{8 \cdot 101}$ in Table 1).
     At the unique active-block minimizer $x_i^* = 1 - \frac{i}{r + 1}$ ($1 \le i \le r$), the
     quadratic-linear part evaluates to $-\frac{L r}{8(r + 1)}$, so the standard Nesterov shift
     yielding global minimum value $0$ is $+\frac{L r}{8(r + 1)}$.
   - **Counterexample**: `Papers.arxiv_2505_00162.nesterovWorstFunPaper_minimizer_lt_zero`
     (`Papers/arxiv_2505_00162/Benchmarks.lean`) shows that for all $L > 0$ and $1 \le r \le D$,
     the literal expression (`nesterovWorstFunPaper`) satisfies $f(0) = -\frac{L r}{8(r + 1)} < 0$
     and attains global minimum $-\frac{L r}{4(r + 1)} < 0$.
   - **Formalized statements**: `Papers.arxiv_2505_00162.nesterovWorstFun_minimizer` and
     `Papers.arxiv_2505_00162.isMinOn_nesterovWorstFun_minimizer` prove global minimum value $0$
     for the $+\frac{L r}{8(r + 1)}$ formulation (`nesterovWorstFun`).

3. **Reciprocal increment factor in intermediate display (Appendix B.2, Eq. (B.20))**
   - **Source display**: In the proof of Theorem B.4, dividing
     $\mathbb{E}[f_e(x_{k+1})] - \mathbb{E}[f_e(x_k)] \le -\min\{\beta\alpha_{\max},
     \frac{\ell c \beta}{D L}\}\frac{\mathbb{E}[f_e(x_{k+1})]\mathbb{E}[f_e(x_k)]}{2 R^2}$
     by $\mathbb{E}[f_e(x_{k+1})]\mathbb{E}[f_e(x_k)]$ yields reciprocal
     increment $\frac{1}{2 R^2}\min\{\beta\alpha_{\max}, \frac{\ell c \beta}{D L}\}$; Eq. (B.20)
     prints $2 R^2$ in the numerator rather than the denominator, whereas the
     next line and Theorem B.4 use the intended $2 R^2$ numerator in the final suboptimality bound.
   - **Counterexample**: `Papers.arxiv_2505_00162.exists_counterexample_reciprocal_step_typo`
     (`Papers/arxiv_2505_00162/SingleFidelitySSD.lean`) provides an i.i.d. single-fidelity SSD
     instance on `EuclideanSpace ℝ (Fin 2)` ($D = 2, \ell = 1, R = 10$) satisfying all standing
     assumptions of Theorem B.4 where the literal reciprocal inequality in Eq. (B.20) fails.
   - **Formalized statements**: `Papers.arxiv_2505_00162.ssd_convex_reciprocal_step_le` proves
     the reciprocal step with $\frac{1}{2 R^2}$, and `Papers.arxiv_2505_00162.thm_sf_c_backtracking`
     proves the unmodified statement of Theorem B.4.

4. **Sign, interpolation-shift, and indexing conventions in Section 3 pseudocode (Section 3, Eqs. (3.2)–(3.3), Algorithms 1–3)**
   - **Source display**: While Section 1 (Eqs. (1.2)–(1.3)), Section 2 (Eq. (2.1)), and Algorithm 3
     (line 9) step along the descent ray $x_k - \alpha v_k$, Eq. (3.2) and Algorithm 1 (lines 1 and
     3) write $x_k + \alpha v_k$ (with Algorithm 1 line 3 indexing $j = 1, \dots, n_k$, omitting the
     $j = 0$ endpoint where $\psi(\tilde{\alpha}_0) = 0$ under
     $\rho_k = f^{\mathrm{HF}}(x_k) / f^{\mathrm{LF}}(x_k)$). In addition, Eq. (3.3) writes the
     piecewise-linear weights on $[\tilde{\alpha}_{j-1}, \tilde{\alpha}_j]$ as $\frac{h-\alpha}{h}$
     and $\frac{\alpha}{h}$ (omitting the interval offset $\tilde{\alpha}_{j-1}$ for $j > 1$) and
     omits the factor $\rho$ in $\psi(\alpha) = \varphi(\alpha) - \rho f^{\mathrm{LF}}(x_k - \alpha v_k)$;
     Algorithm 2 (line 3) writes $\tilde{v}_k$ in place of its input $v_k$; and Algorithm 3 (line 2)
     prints lowercase $d$ for the ambient dimension $D$.
   - **Formalized statements**: `Papers.arxiv_2505_00162.bfSurrogate` and
     `Papers.arxiv_2505_00162.pwlInterpolant` (`Papers/arxiv_2505_00162/Surrogate.lean`) together
     with `Papers.arxiv_2505_00162.algBoundedBacktrackingStep_eq_bfBacktrackingStep` and
     `Papers.arxiv_2505_00162.algBFSSDTrajectory` (`Papers/arxiv_2505_00162/LowFidelityModels.lean`)
     use the consistent descent ray $x_k - \alpha v_k$, shifted local interpolation weights on
     $[\tilde{\alpha}_{j-1}, \tilde{\alpha}_j]$, $\rho$-scaled residuals including the $j = 0$ node,
     and consistent $v_k$ and $D$ notation throughout.

## Source & Attribution

- **Title**: *Stochastic Subspace Descent Accelerated via Bi-fidelity Line Search*
- **Author(s)**: Nuojin Cheng, Alireza Doostan, Stephen Becker
- **Copyright**: Copyright © 2025 Nuojin Cheng, Alireza Doostan, Stephen Becker (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.00162 (`arXiv:2505.00162v2`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2505_00162` and verify under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or external
megatheorems.

- **Formalized**: Sections 1–3, Section 4.1, Section 4.2.1, Appendix A, and Appendix B of
  `arXiv:2505.00162v2` — including 1D equispaced piecewise-linear bi-fidelity surrogate
  interpolation, Lemma 2.7 and Theorem 2.4 (together with the descent, convex, Polyak–Łojasiewicz,
  trajectory-coupled Remark 2.5 cumulative HF evaluation bound, and Remark 2.6 single-fidelity
  backtracking complexity comparison), Section 2.4's affine, spectral low-rank quadratic,
  full-batch/mini-batch, and generic Lipschitz low-fidelity bounds, Section 3's finite-difference
  subspace gradient estimator (bridged to `ssdProjOp`) and Algorithms 1–3, Appendix B's
  measure-theoretic single-fidelity SSD convergence theorems under strong convexity (Theorem B.2:
  strict contraction rate $\omega \in (0, 1)$, geometric expectation decay, $L^1$ convergence, and
  almost sure convergence under exact and backtracking line search), convexity (Theorem B.4:
  $O(1/k)$ rate and $L^1$ convergence), and nonconvexity (Theorem 3.1 / Theorem B.6), Nesterov's
  "worst function in the world" benchmark (Section 4.1, including `(r_H, r_L)` closed-ball residual
  Lipschitz bounds), and dual kernel ridge regression with Nyström low-rank kernel approximations
  (Section 4.2.1, bridged to canonical `Matrix.nystromApprox`).
- **Empirical-only subsections**: Sections 4.2.2 (black-box CNN adversarial attacks on MNIST) and
  4.2.3 (soft prompting of `DistilBERT` on `aclImdb`, whose full-batch/mini-batch bi-fidelity loss
  structure is formalized via `fullBatchObj` and `miniBatchObj` in `LowFidelityModels.lean`) report
  numerical experiments without standalone mathematical theorems.
- **Formalization notes**: Four statement/display and pseudocode discrepancies in
  `arXiv:2505.00162v2` (accompanied by counterexamples and amended statements where applicable) are
  documented in `## Formalization Notes`.

## Section-to-Module Mapping

| Source section (`arXiv:2505.00162v2`) | Lean module | Main results formalized |
|:--- |:--- |:--- |
| Sec. 1, Sec. 2.1–2.2, Lemma 2.7, App. A | [`Surrogate.lean`](Papers/arxiv_2505_00162/Surrogate.lean) | `pwlInterpolant`, `abs_pwlInterpolant_sub_le`, `bfSurrogate`, `HasBiFidelityLipschitz`, `BiFidelitySampleBound`, `abs_bfSurrogate_sub_hfLineObj_le_of_biFidelitySampleBound`, `exists_counterexample_surrogate_bound_paper_of_norm_gt_one` |
| Sec. 2.1–2.3, Thm. 2.4, Remarks 2.5–2.6 & 2.8–2.9 | [`BiFidelityConvergence.lean`](Papers/arxiv_2505_00162/BiFidelityConvergence.lean) | `BiFidelityArmijo`, `bfBacktrackingStep`, `bfBacktrackingExp_le_log_add_one`, `singleFidelity_backtrackingExp_le_log_add_one`, `bfLineSearchTrajectory`, `thm_convergence`, `exists_norm_grad_sq_le_eps_of_iter_bound`, `fHF_bfLineSearchTrajectory_antitone`, `tendsto_bfLineSearchTrajectory_of_convexOn`, `fHF_sub_fStar_le_of_isPolyakLojasiewicz`, `totalHFEvaluations_canonicalSampleCount_le`, `exists_eps_stationary_and_totalHFEvaluations_le`, `bf_eval_bound_repaired_le_gd_eval_bound`, `bf_eval_bound_repaired_le_paper`, `bf_eval_bound_le_gd_eval_bound` |
| Sec. 2.4, Sec. 3 (Algos. 1–3) | [`LowFidelityModels.lean`](Papers/arxiv_2505_00162/LowFidelityModels.lean) | `hasBiFidelityLipschitz_of_affine`, `spectralLowRankApprox`, `opNorm_euclideanLin_sub_spectralLowRankApprox`, `abs_quadBiFidelityObj_sub_spectralLowRankApprox_on_closedBall_le`, `hasBiFidelityLipschitz_fullBatch_miniBatch`, `hasBiFidelityLipschitz_of_lipschitz`, `norm_fdSubspaceEstimator_sub_le`, `norm_fdSubspaceEstimator_matrix_sub_ssdProjOp_le`, `algBoundedBacktrackingStep_eq_bfBacktrackingStep`, `algBFSSDTrajectory` |
| Sec. 3, App. B (projection & deterministic line search) | [`SubspaceProjection.lean`](Papers/arxiv_2505_00162/SubspaceProjection.lean) | `IsScaledOrthogonalProjMatrix`, `ssdProjMatrix`, `ssdProjOp`, `ssdExactStep`, `measurable_ssdExactStep`, `ssdBacktrackingStep`, `measurable_ssdBacktrackingStep`, `cyclicCoordProjMatrix`, `avg_ssdProjMatrix_cyclicCoordProjMatrix` |
| Sec. 3 (Thm. 3.1), App. B (Thms. B.2, B.4, B.6) | [`SingleFidelitySSD.lean`](Papers/arxiv_2505_00162/SingleFidelitySSD.lean) | `IsSSDRandomEnsemble`, `integral_inner_ssdProjOp_eq_integral_norm_sq`, `ssdExactTrajectory`, `ssdBacktrackingTrajectory`, `thm_sf_sc_exact`, `thm_sf_sc_backtracking`, `thm_sf_c_backtracking`, `thm_sf_c_backtracking_l1`, `thm_sf_nc_backtracking`, `thm_sf_nc_iter_complexity`, `isSSDRandomEnsemble_infinitePi_cyclicCoordProjMatrix`, `exists_singleFidelitySSD_intended_domain_witness` |
| Sec. 4.1, Sec. 4.2.1 | [`Benchmarks.lean`](Papers/arxiv_2505_00162/Benchmarks.lean) | `nesterovWorstFun`, `isMinOn_nesterovWorstFun_minimizer`, `nesterovWorstFunPaper_minimizer_lt_zero`, `convexOn_nesterovWorstFun`, `hasLipschitzGrad_nesterovWorstFun`, `abs_nesterovWorstFun_sub_on_closedBall_le`, `exists_biFidelity_nesterov_convergence_witness`, `kernelRidgeDualObj`, `isMinOn_kernelRidgeDualObj_minimizer`, `nystromKernelSurrogate`, `nystromKernelSurrogate_eq_nystromApprox`, `nystromKernelSurrogate_eq_self_of_rank_eq`, `rank_nystromKernelSurrogate_le` |
