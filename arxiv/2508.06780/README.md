# Modified Cubic B-spline Based Differential Quadrature Methods for Time-fractional Black-Scholes Equation (`arXiv:2508.06780`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source checked: `maindraft.tex` (`arXiv:2508.06780v1`, submitted 9 August 2025, updated 12 August 2025).

Five mathematical discrepancies appear in the compiled discretization, B-spline, and stability statements of the preprint under its standing assumptions:

1. **Omitted $\delta_k$ weight on $\mathbf{U}^0$ in equations (2.7) and (3.2)** (`maindraft.tex:218,363`, labels `eq2.7` and `theorem1,eq3.2`):
   Rearranging the $L1$ finite-difference discretization $\sum_{p=0}^k \delta_p(\mathbf{U}^{k+1-p} - \mathbf{U}^{k-p})$ (`maindraft.tex:189,193`, equations (2.4)–(2.5)) yields
   $$\mathbf{L}\mathbf{U}^{k+1} = \sum_{p=0}^{k-1} (\delta_p - \delta_{p+1})\mathbf{U}^{k-p} + \delta_k \mathbf{U}^0 + d\,\mathbf{F}^{k+1}$$
   for all $k \ge 1$, whereas equations (2.7) and (3.2) omit the weight $\delta_k = (k+1)^{1-\alpha} - k^{1-\alpha} \in (0, 1)$ and print $+\,\mathbf{U}^0$.
   - **Formal counterexample**: `Papers.arxiv_2508_06780.exactHistoryRHS_sub_paperStepRHS` proves the exact difference $(\delta_k - 1)\mathbf{U}^0$, `Papers.arxiv_2508_06780.exactHistoryRHS_ne_paperStepRHS` proves strict inequality for every $0 < \alpha < 1$, $k \ge 1$, and $\mathbf{U}^0 \ne 0$, and `Papers.arxiv_2508_06780.rawScheme_counterexample_paperStepRHS_seven_half` exhibits an explicit solution at $M = 7$, $\alpha = 1/2$, $k = 1$, $\Delta\eta = 1$, $h = 1$ satisfying equation (2.4) while violating the printed equation with $+\,\mathbf{U}^0$.
   - **Formal repair**: `Papers.arxiv_2508_06780.rawScheme_iff_matrixStep` proves the exact equivalence for all $k \in \mathbb{N}$ using `exactHistoryRHS`, recovering $+\,\mathbf{U}^0$ specifically at $k = 0$ via `exactHistoryRHS_zero` (since $\delta_0 = 1$).

2. **Sign of the reaction term in equations (2.4)–(2.5)** (`maindraft.tex:189,193`, labels `eq2.4` and `eq2.5`):
   In the forward PDE (1.5) (`maindraft.tex:134`) the reaction term is $-c\,u(s, \eta)$ with $c = r > 0$, and the matrix $\mathbf{L} = (1 + c d)\mathbf{I} - \frac{a d}{h^2}\mathbf{Y} - \frac{b d}{h}\mathbf{X}$ (`maindraft.tex:222`) reflects moving $-c u_i^{k+1}$ to the left-hand side. Equations (2.4) and (2.5) instead print $+c u_i^{k+1}$ and $+c d u_i^{k+1}$ on the right-hand side, which would yield $(1 - c d)\mathbf{I} - d\mathbf{P}$.
   - **Formal counterexample**: `Papers.arxiv_2508_06780.rawScheme_reaction_sign_mismatch` proves that for $M \ge 7$, $h > 0$, $c \ne 0$, and $d \ne 0$, $((1 - c d)\mathbf{I} - d\mathbf{P})\mathbf{1} \ne \mathbf{L}\mathbf{1}$.
   - **Formal repair**: `Papers.arxiv_2508_06780.rawScheme_iff_matrixStep` uses the consistent $-c\mathbf{U}^{k+1}$ reaction sign matching equation (1.5) and $\mathbf{L}$.

3. **Middle-branch shift misprint in equation (2.8)** (`maindraft.tex:241`):
   On the subinterval $s \in [s_{j-1}, s_j)$, equation (2.8) prints
   $$C_j(s) = \frac{1}{h^3}\bigl((s - s_{j-2})^3 - 4(s - s_j)^3\bigr)$$
   instead of $\frac{1}{h^3}\bigl((s - s_{j-2})^3 - 4(s - s_{j-1})^3\bigr)$. At $s = s_{j-1}$, the printed expression evaluates to $5$, violating continuity with the branch $[s_{j-2}, s_{j-1})$ and contradicting Table 1 ($C_j(s_{j-1}) = 1$).
   - **Formal counterexample**: `Papers.arxiv_2508_06780.eq2_8_printed_counterexample` proves that for all $a \in \mathbb{R}$, $h > 0$, and $j \in \mathbb{Z}$, evaluating the printed middle branch at $s = s_{j-1}$ gives $5 \ne 1 = \mathrm{BSpline.cardinalCubic}\,a\,h\,j\,s_{j-1}$.
   - **Formal repair**: `BSpline.cardinalCubic_eq_piecewise` (in `PaperLib.NumericalAnalysis.Approximation.CubicBSpline`) derives the exact branch $(u + 2)^3 - 4(u + 1)^3 = h^{-3}\bigl((s - s_{j-2})^3 - 4(s - s_{j-1})^3\bigr)$ on $[s_{j-1}, s_j)$ directly from Schoenberg's truncated-power formula, matching $C^2(\mathbb{R})$ regularity and Table 1.

4. **Index misprint in the boundary-modified spline $\tilde{C}_2$** (`maindraft.tex:269`):
   The defining formula for $\tilde{C}_2$ prints
   $$\tilde{C}_2 \coloneqq C_2 + \frac{88}{37}C_1 - \frac{21}{37}C_0 - \frac{4}{37}C_1$$
   with $C_1$ instead of $C_{-1}$ in the second term, inconsistent with the symmetric right-boundary formula $\tilde{C}_{M-2} \coloneqq C_{M-2} + \frac{88}{37}C_{M+1} - \frac{21}{37}C_M - \frac{4}{37}C_{M-1}$ (`maindraft.tex:277`) and with the $(2, 1)$ entry $(\mathbf{A}_M)_{2, 1} = 0$ of the collocation matrix $\mathbf{A}$ (`maindraft.tex:286`).
   - **Formal counterexample**: `Papers.arxiv_2508_06780.tildeC2_printed_counterexample` proves that for every $M \ge 7$, $a \in \mathbb{R}$, and $h > 0$, the printed formula evaluates at node $s_1 = a + h$ to $352 / 37$, whereas $\tilde{C}_2(a, h, s_1) = (\mathbf{A}_M)_{2, 1} = 0$.
   - **Formal repair**: `BSpline.modifiedCubic` and `BSpline.modifiedCubic_two` (in `PaperLib.NumericalAnalysis.Approximation.ModifiedBSpline`) use $\frac{88}{37}C_{-1}$, matching $(\mathbf{A}_M)_{2, 1} = 0$, centrosymmetry $J\mathbf{A}_M J = \mathbf{A}_M$, and cubic polynomial reproduction.

5. **Unconditioned mesh-independence claim and small-$h$ remark in Theorem 3.1** (`maindraft.tex:360–405`, label `theorem1,eq3.2`):
   The statement of Theorem 1 asserts $\|\mathbf{L}^{-1}\|_\infty \le \mathcal{C}$ for a constant $\mathcal{C} > 0$ independent of $h$ without including a mesh-coupling hypothesis, and the remark immediately following the proof (`maindraft.tex:404`) states that the estimate holds *"for sufficiently smaller mesh parameters $h$"*. Inside the proof (`maindraft.tex:385`), the Neumann series step uses $d\|\mathbf{P}\|_\infty < 1 + c d$, which does not yield an $h$-independent constant unless $d\|\mathbf{P}\|_\infty / (1 + c d)$ is uniformly bounded below $1$, and holding $\Delta\eta > 0$ fixed while sending $h \to 0^+$ violates both $d\|\mathbf{P}\|_\infty < 1 + c d$ and any $h$-independent bound on $\|\mathbf{L}^{-1}\|_\infty$ whenever $b \ne 0$ (which holds in both Example 4.1, $b = 3/160$, and Example 4.2, $b = -1/2$).
   - **Formal counterexample**: `Papers.arxiv_2508_06780.schemeMatrix_inv_norm_lower_bound_linear` establishes $|b d| / (M h (1 + c d)^2) \le \|\mathbf{L}^{-1}\|_\infty$, and `Papers.arxiv_2508_06780.exists_small_h_refuting_uniform_inv_bound` (specialized to Example 4.1 parameters in `ex1Params_small_h_refutes_uniform_inv_bound`) proves unconditionally that for every $C \in \mathbb{R}$ there exists $h > 0$ for which $\mathbf{L}$ is invertible, $d\|\mathbf{P}\|_\infty < 1 + c d$ fails, and $C < \|\mathbf{L}^{-1}\|_\infty$.
   - **Formal repair**: `Papers.arxiv_2508_06780.schemeMatrix_uniform_inv_bound` and `scheme_multi_step_stability_uniform` prove the mesh-independent estimate $\|\mathbf{L}^{-1}\|_\infty \le (1 - \theta)^{-1}$ (and multi-step stability) under the explicit coupled mesh condition $d\bigl(\frac{|a|}{h^2} R_Y + \frac{|b|}{h} R_X\bigr) \le \theta(1 + c d)$ for a fixed contraction factor $\theta \in [0, 1)$, i.e., $\Delta\eta^\alpha = \mathcal{O}(h^2)$ as $h \to 0^+$.

### Formalization Notes (Notation and Parameter Conventions)

- **Dimensionless vs. mesh-scaled matrices ($\mathbf{X}, \mathbf{Y}$)**: `maindraft.tex:281,298` writes $\mathbf{A}\mathbf{X}^\top = \mathbf{B}$ with $h^{-1}$ absorbed into $\mathbf{X} = (p_{ij}^{(1)})$, while `maindraft.tex:222,355` writes $\mathbf{L} = (1 + c d)\mathbf{I} - \frac{a d}{h^2}\mathbf{Y} - \frac{b d}{h}\mathbf{X}$ and $\|\mathbf{P}\|_\infty$ with $h^{-1}, h^{-2}$ factored out. The formalization separates dimensionless matrices `BSpline.modifiedCubicDQM1` ($\mathbf{X}_M = (\mathbf{A}_M^{-1}\mathbf{B}_M)^\top$) and `BSpline.modifiedCubicDQM2` ($\mathbf{Y}_M = \mathbf{X}_M^2$) from the mesh-scaled operators `spatialWeight1 h M = (1/h) • X_M` and `spatialWeight2 h M = (1/h^2) • Y_M`.
- **Minimum grid index ($M \ge 7$ vs. $M \ge 8$)**: Disjointness of the left and right modified spline blocks $\{0, 1, 2, 3\}$ and $\{M - 3, M - 2, M - 1, M\}$ already holds for $M \ge 7$ (with unmodified interior splines appearing at $M \ge 8$); all matrix, dominance, norm, and nodal-differentiation theorems hold uniformly for $M \ge 7$.
- **Bound direction in Lemma 3.1 (eq. (3.1))**: `maindraft.tex:355` prints `$=$` in the display of equation (3.1) before applying the triangle inequality (`maindraft.tex:357`); `spatialStiffOp_norm_le` formalizes the valid upper bound `≤`.

## Source & Attribution

- **Title**: *Modified Cubic B-spline Based Differential Quadrature Methods for Time-fractional Black-Scholes Equation*
- **Author(s)**: Nizamudheen V, Riyasudheen TK, Noufal Asharaf, Shefeeq T
- **Copyright**: Copyright © 2025 Nizamudheen V, Riyasudheen TK, Noufal Asharaf, Shefeeq T (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.06780 (`arXiv:2508.06780`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization verifies all continuous PDE transformations, Caputo $L1$ and boundary-modified cubic B-spline DQM discretizations, operator-norm and stability theorems (Lemmas 3.1–3.2 and Theorem 3.1), discrete error norms and convergence-order identities, and the analytical test PDE verifications (Examples 4.1 and 4.2) of `arXiv:2508.06780v1` (`maindraft.tex`, submitted 9 August 2025, updated 12 August 2025) **strictly under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

Five mathematical discrepancies in the preprint's printed discretization, B-spline, and unconditioned stability statements are documented with compiling formal counterexamples and amended statements in `## Formalization Notes`. The floating-point benchmark error tables (Tables 2–5) and surface/line plots (Figures 1–4) in Section 4 record empirical solver runs rather than mathematical theorems; the underlying error norms, order-of-convergence formulas, and manufactured PDE solutions are formalized in `NumericalExamples.lean`.

## Module Map

### Paper Modules (`Papers.arxiv_2508_06780`)

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv-2508.06780.lean`](Papers/arxiv_2508_06780/) | Public umbrella exporting all four paper modules |
| [`ContinuousModel.lean`](Papers/arxiv_2508_06780/ContinuousModel.lean) | Section 1 & Section 2.1 (continuum): modified RL fractional derivatives (1.2), (1.4), log-price/reverse-time transform, Caputo equivalence for $C^1$ profiles, backward-to-forward TFBSE equivalence (1.1), (1.3), (1.5), and nonzero exact solution witnesses |
| [`Discretization.lean`](Papers/arxiv_2508_06780/Discretization.lean) | Section 2: uniform temporal/spatial grids, Caputo $L1$ weights and $\mathcal{O}(\Delta\eta^{2-\alpha})$ error bound (2.1), DQM weight matrices (2.2)–(2.3), $\mathbf{A}_M \mathbf{X}_M^\top = \mathbf{B}_M$, exact cubic polynomial differentiation, implicit scheme equivalence (2.4)–(2.7), and discrepancy counterexamples |
| [`Stability.lean`](Papers/arxiv_2508_06780/Stability.lean) | Section 3: spatial stiffness operator bound (Lemma 3.1, eq. (3.1)), Neumann series theorem on real Banach spaces and finite matrices (Lemma 3.2), uniform resolvent bound $\|\mathbf{L}^{-1}\|_\infty \le (1-\theta)^{-1}$ and multi-step stability (Theorem 3.1, eq. (3.2)), and unconditional small-$h$ counterexample |
| [`NumericalExamples.lean`](Papers/arxiv_2508_06780/NumericalExamples.lean) | Section 4: discrete $L_2$/$L_\infty$ error norms (4.1)–(4.2), empirical orders $OC_s$/$OC_\eta$ (4.3)–(4.4), closed-form Caputo derivative of $(\eta + 1)^2$, and analytical verification of Examples 4.1 (4.5) and 4.2 (4.6) |

### Reusable Numerical Analysis Modules (`PaperLib.NumericalAnalysis`)

| Module | Contents |
|:--- |:--- |
| `TimeIntegration.CaputoL1` | Uniform Caputo $L1$ weights $\delta_p$, strict monotonicity, history rearrangement, and Lin–Xu $\mathcal{O}(\Delta\eta^{2-\alpha})$ truncation error bounds with quadratic sharpness witness |
| `Approximation.CubicBSpline` | Cardinal cubic B-splines on uniform grids via `BSpline.cardinalBasis 3`, Cox–de Boor bridge, $C^2(\mathbb{R})$ regularity, nodal values/derivatives (Table 1), and cubic polynomial reproduction |
| `Approximation.ModifiedBSpline` | Babu–Han–Asharaf boundary-modified cubic B-splines $\tilde{C}_j$ ($M \ge 7$), collocation/derivative matrices $\mathbf{A}_M, \mathbf{B}_M$, centrosymmetry via `Matrix.IsCentrosymmetric` and `Matrix.reversal`, and $\mathcal{P}_3$ reproduction |
| `Approximation.SplineQuadrature` | Strict row/column diagonal dominance margins of $\mathbf{A}_M$ via `Matrix.DiagDominant`, $\|\mathbf{A}_M^{-1}\|_\infty \le 1/2$, $\|(\mathbf{A}_M^\top)^{-1}\|_\infty \le 4/7$, $\|\mathbf{B}_M^\top\|_\infty = 2661/74$, DQM matrices $\mathbf{X}_M, \mathbf{Y}_M$ with mesh-independent bounds $5322/259$ and $(5322/259)^2$, exact nodal differentiation on $\mathcal{P}_3$, and quartic sharpness at $M = 7$ |

## Key Formalized Results

- **Continuous PDE equivalence**: `tfbse_backward_iff_forward`, `rightModifiedRLDeriv_eq_neg_caputoDeriv`, `leftModifiedRLDeriv_eq_caputoDeriv`, `spatial_first_deriv_toLogTime`, `spatial_second_deriv_toLogTime`, `satisfiesBackwardTFBSE_linear_asset`, `satisfiesForwardTFBSE_exp_log`.
- **Discretization & accuracy**: `l1_truncation_error_le`, `leftModifiedRLDeriv_l1_truncation_error_le`, `collocMatrix_mul_dqm1_transpose`, `dqmFirstDeriv_poly_eq`, `dqmSecondDeriv_poly_eq`, `rawScheme_iff_matrixStep`, `exactHistoryRHS_sub_paperStepRHS`, `eq2_8_printed_counterexample`, `tildeC2_printed_counterexample`.
- **Stability**: `spatialStiffOp_norm_le`, `exists_spatialStiffOp_norm_bounds` (Lemma 3.1); `neumann_isUnit`, `neumann_inv_eq_tsum`, `neumann_inv_norm_le`, `neumann_bijective_and_bound`, `matrix_one_sub_isUnit_and_norm_le` (Lemma 3.2); `schemeMatrix_isUnit_and_inv_norm_le`, `schemeMatrix_uniform_inv_bound`, `scheme_step_stability`, `scheme_multi_step_stability`, `scheme_multi_step_stability_uniform`, `exists_small_h_refuting_uniform_inv_bound` (Theorem 3.1).
- **Numerical test problems**: `discreteL2Error_eq_zero_iff`, `discreteLInfError_eq_sup'`, `spatialOrderOfConvergence_pow`, `temporalOrderOfConvergence_pow`, `caputoDeriv_add_one_sq`, `ex1Exact_satisfies_forwardTFBSE`, `ex1Params_satisfies_forwardTFBSE`, `ex2Exact_satisfies_forwardTFBSE`, `ex2Params_satisfies_forwardTFBSE`.
