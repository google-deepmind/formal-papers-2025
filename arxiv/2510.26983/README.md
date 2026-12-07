# Limited-Memory LRSGA: An Iterative Method for Computing Nash Equilibria in Competitive Optimization Problems

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Limited-Memory LRSGA: An Iterative Method for Computing Nash Equilibria in Competitive Optimization Problems*
- **Author(s)**: Katherine Rossella Foglia, Francesco Sergio Pisani, Vittorio Colao
- **Copyright**: Copyright © 2026 Katherine Rossella Foglia, Francesco Sergio Pisani, Vittorio Colao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.26983 (`arXiv:2510.26983v2`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Formalization Scope

This formalization covers all theoretical sections (Sections 2–5) of Foglia, Pisani, and Colao (`arXiv:2510.26983v2`) in Lean 4 (`v4.36.0`, using the Lean `module` system) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Competitive Optimization & LRSGA Framework (Section 2)**:
   - Joint Euclidean strategy space $\mathbb{R}^{m+n} \cong \mathbb{R}^m \times \mathbb{R}^n$, competitive Nash equilibria (`IsCompetitiveNashEq`), game gradient $F(w) = (\partial_x f(w), \partial_y g(w))^\top$, game Hessian $H(w) = S(w) + A(w)$, first- and second-order necessary optimality conditions at interior Nash equilibria ($F(w^*) = 0$, $\partial_{xx}^2 f(w^*) \succeq 0$, $\partial_{yy}^2 g(w^*) \succeq 0$), and the block-skew representation of $A(w)$.
   - Symplectic Gradient Adjustment (`sgaStep`), full Broyden rank-one Jacobian updates $\mu_k \approx D(\partial_x f(w_k))$ and $\nu_k \approx D(\partial_y g(w_k))$, and the Low-Rank Symplectic Gradient Adjustment (`lrsgaStep`) preconditioned by $(I - \tau \alpha_k)$.

2. **Spectral Stability Analysis of LRSGA & SGA (Section 3)**:
   - Skew-preconditioned symmetric-part identity (`Lemma 3.1`): $\operatorname{sym}((I - \tau K) H^*) = S^* + \frac{\tau}{2}(S^* K - K S^*) - \frac{\tau}{2}(K A^* + A^* K)$.
   - Per-iteration spectral contraction (`Proposition 3.2`): when $S^* \succ 0$ and $\tau > 0$ lies strictly below $2\lambda_{\min}(S^*) / (\|S^* A^* - A^* S^*\|_2 + \|S^* \Delta_k - \Delta_k S^*\|_2 + \|\Delta_k A^* + A^* \Delta_k\|_2)$, there exists $\bar{\eta}_k > 0$ such that $\rho(DT_k^{\mathrm{LRSGA}}(w^*)) < 1$ for every $0 < \eta < \bar{\eta}_k$ (formalized in both cleared-denominator and explicit quotient forms).
   - Global mixed-block perturbation bound (`Corollary 3.3`) and exact SGA specialization ($\Delta_k = 0$), together with a concrete $2 \times 2$ non-commuting quadratic game witness (`exists_finTwo_spectralStability_witness`).

3. **Regularized Mixed Blocks & Limited-Memory Two-Loop Recursions (Section 4)**:
   - Exact algebraic equivalence between extracting mixed blocks from full Broyden updates and updating mixed blocks directly, plus the $(\varepsilon_x, \varepsilon_y)$-regularized mixed-block LRSGA iteration (`lrsgaRegStep`, `lrsgaRegSeq`), equilibrium preservation $(I - \tau \alpha_k)F(w_k) = 0 \iff F(w_k) = 0$ (`Remark 4.1`), and `Algorithm 1`.
   - Curvature pairs $(s_k^x, s_k^y, y_k^f, y_k^g)$, inverse squared step norms $p_k = 1 / \|s_k^w\|_2^2$, non-expansive rank-one projectors $\widetilde{V}_k$ and $V_k$ ($\|\widetilde{V}_k\|_2 \le 1$, $\|V_k\|_2 \le 1$), oldest-pair rank-one base initializations $H_0^k$, unrolled sum expansions for $M_k^{(\ell)}$, $N_k^{(\ell)}$, and their transposes, and base-substitution / preceding-pair telescoping error identities (`Remark 4.2`).
   - Adapted rectangular direct and transpose two-loop recursions (`twoLoopDirectK` / `Algorithm 2` and `twoLoopTransposeK` / `Algorithm 3`), exact equivalence of the matrix-free four-call step (`lmLrsgaTwoLoopStep`) with the matrix-form update (`lmLrsgaMatrixStep`), convex-combination norm bounds for the exponential moving average variant `LM-LRSGAEma` (`emaStep`), and a non-square $\mathbb{R}^2 \times \mathbb{R}^3$ witness (`exists_finTwoThree_lmLrsga_witness`).

4. **Local Linear Convergence of LM-LRSGA (Section 5)**:
   - Full state-trajectory model (`lmLrsgaSeq`, `lmLrsgaHistory`) with bounded history length $\le \ell$ and step-by-step equivalence with the matrix-free two-loop recursion (`lmLrsgaSeq_succ_eq_twoLoopStep`).
   - Uniform $\ell^2$ operator-norm bounds $\|M_k^{(\ell)}\|_2 \le (\ell + 1)(L_x + |\varepsilon_x|)$ and $\|N_k^{(\ell)}\|_2 \le (\ell + 1)(L_y + |\varepsilon_y|)$ (`Lemma 5.1`), uniform skew-approximation error bound $\|\alpha_k^{(\ell)} - A^*\|_2 \le \delta^{(\ell)}$ (`Corollary 5.2`), and local R-linear convergence (`Theorem 5.3`) around any stable Nash equilibrium $w^* \in \Omega$ (`lmLrsga_local_linear_convergence` and `lmLrsga_local_linear_convergence_of_interior_nash`), instantiated on a concrete non-commuting quadratic game (`exists_noncommuting_quadratic_game_convergence_witness`).

Sections 6–7 of the paper report empirical GAN training evaluations and numerical Jacobian/Welch-PSD diagnostics on MNIST and Fashion-MNIST; they contain no formal mathematical theorems and are not formalized.

## Module Architecture

| Module | Paper Section | Summary of Formalized Content |
|:--- |:--- |:--- |
| `Papers.arxiv_2510_26983` | Sections 2–5 | Umbrella re-export of all paper modules |
| `Papers.arxiv_2510_26983.GameSetup` | Section 2 & Section 4.0 | Game calculus, interior NE conditions, SGA, Broyden & $\varepsilon$-regularized LRSGA |
| `Papers.arxiv_2510_26983.SpectralStability` | Section 3 | Lemma 3.1, Proposition 3.2, Corollary 3.3, SGA specialization, `Fin 2` witness |
| `Papers.arxiv_2510_26983.LimitedMemory` | Section 4.1–4.2 | Curvature pairs, unrolled blocks, Remark 4.2, two-loop recursions, `LM-LRSGAEma` |
| `Papers.arxiv_2510_26983.LocalConvergence` | Section 5 | LM-LRSGA trajectory, Lemma 5.1, Corollary 5.2, Theorem 5.3, quadratic game witness |
| `PaperLib.Optimization.FirstOrder.BroydenTwoLoop` | Section 4 (reusable) | Rectangular Broyden projectors, two-loop direct & transpose equivalence, norm bounds |
| `PaperLib.Optimization.GameTheory.SymplecticGradient` | Section 3 (reusable) | Block-skew matrices, skew-preconditioned contraction, Rayleigh eigenvalue bounds |

## Source-to-Lean Correspondence

| Paper Reference | Formalized Lean Declarations |
|:--- |:--- |
| Eq. `(2)` | `IsCompetitiveNashEq`, `IsCompetitiveNashEq_def`, `IsCompetitiveNashEq_iff` |
| Eq. `(3)` | `gameGrad_eq_zero_of_interior_nash`, `posSemidef_hessianXX_of_interior_nash`, `posSemidef_hessianYY_of_interior_nash` |
| Eq. `(4)` | `sgaStep`, `gameSkewPart_eq_blockSkewFin` |
| Eqs. `(5)–(8)` | `broydenMuStep`, `broydenNuStep`, `lrsgaSkewMatrix`, `lrsgaStep` |
| Lemma 3.1, Eq. `(9)` | `symPart_one_sub_smul_skew_mul_hessian`, `symPart_one_sub_smul_lrsgaSkewMatrix_mul_gameHessian` |
| Proposition 3.2, Eq. `(10)` | `lrsgaFrozenMap`, `lrsgaFrozenJac`, `toMatrix_fderiv_lrsgaFrozenMap`, `spectralRadius_fderiv_lrsgaFrozenMap_lt_one`, `spectralRadius_fderiv_lrsgaFrozenMap_lt_one_div` |
| Corollary 3.3 & SGA specialization | `gradXJacobian`, `gradYJacobian`, `l2_opNorm_lrsgaSkewMatrix_sub_gameSkewPart_le`, `spectralRadius_fderiv_lrsgaFrozenMap_lt_one_of_block_bound`, `sgaFrozenMap`, `spectralRadius_fderiv_sgaFrozenMap_lt_one`, `spectralRadius_fderiv_sgaFrozenMap_lt_one_div` |
| Eqs. `(11)–(12)` | `blockRight_broydenMuStep_eq`, `blockLeft_broydenNuStep_eq` |
| Eq. `(13)`, Remark 4.1, Eq. `(14)`, Algorithm 1 | `regBlockMStep`, `regBlockNStep`, `blockRight_broydenMuStep_eq_regBlockMStep`, `blockLeft_broydenNuStep_eq_regBlockNStep`, `lrsgaPrecond_mulVec_gameGrad_eq_zero_iff`, `lrsgaStep_eq_self_iff`, `lrsgaRegStep`, `lrsgaRegSeq` |
| Projectors $\widetilde{V}_k, V_k$, scaling $p_k$, base $H_0^k$ (Eq. `(17)`), blocks $M_k^{(\ell)}, N_k^{(\ell)}$ (Eqs. `(18)–(19)`), Remark 4.2 | `CurvaturePair`, `CurvaturePair.scaling`, `CurvaturePair.projY`, `CurvaturePair.projX`, `CurvaturePair.l2_opNorm_projY_le_one`, `CurvaturePair.l2_opNorm_projX_le_one`, `lmBaseM`, `lmBaseN`, `lmBlockM`, `lmBlockN`, `lmBlockM_eq_sum`, `lmBlockN_eq_sum`, `transpose_lmBlockM_eq_sum`, `transpose_lmBlockN_eq_sum`, `hatBaseM`, `hatBaseN`, `lmBlockM_append_sub_hatBaseM`, `lmBlockN_append_sub_hatBaseN`, `l2_opNorm_lmBlockM_append_sub_hatBaseM_le`, `l2_opNorm_lmBlockN_append_sub_hatBaseN_le` |
| Algorithm 2, Algorithm 3, `LM-LRSGAEma` | `twoLoopDirectK`, `twoLoopTransposeK`, `twoLoopDirectK_M_eq`, `twoLoopDirectK_N_eq`, `twoLoopTransposeK_M_eq`, `twoLoopTransposeK_N_eq`, `lmLrsgaTwoLoopStep`, `lmLrsgaTwoLoopStep_eq_lmLrsgaMatrixStep`, `emaStep`, `norm_emaStep_le` |
| Eqs. `(20)–(21)` | `lmSkewMatrix`, `lmLrsgaMatrixStep`, `lmLrsgaSeq`, `lmLrsgaHistory`, `lmLrsgaSeq_succ_eq_twoLoopStep` |
| Lemma 5.1 | `boundMx`, `boundMy`, `partialX_lipschitzOn_of_norm_fderiv_le`, `partialY_lipschitzOn_of_norm_fderiv_le`, `norm_lmBlockM_le_of_lipschitz`, `norm_lmBlockN_le_of_lipschitz` |
| Corollary 5.2 | `boundAlpha`, `deltaBound`, `norm_lmSkewMatrix_le_of_lipschitz`, `norm_lmSkewMatrix_sub_gameSkewPart_le` |
| Theorem 5.3 | `lmLrsga_local_linear_convergence`, `lmLrsga_local_linear_convergence_of_interior_nash`, `exists_noncommuting_quadratic_game_convergence_witness` |

## Formalization Notes

- **Explicit trajectory-containment hypothesis in Lemma 5.1 and Corollary 5.2**: Because $\partial_x f$ and $\partial_y g$ are assumed Lipschitz on a general open convex domain $\Omega \subset \mathbb{R}^{m+n}$, the formalized statements `norm_lmBlockM_le_of_lipschitz`, `norm_lmBlockN_le_of_lipschitz`, `norm_lmSkewMatrix_le_of_lipschitz`, and `norm_lmSkewMatrix_sub_gameSkewPart_le` include the explicit hypothesis `hΩ` asserting that the iterates up to step $k$ remain in $\Omega$. This condition is implicit in the paper's Section 5 setup (and noted in a commented clause of the source TeX), and is automatically discharged in Theorem 5.3 (`lmLrsga_local_linear_convergence`), which proves forward invariance inside a ball $B_{r(\ell)}(w^*) \subseteq \Omega$.
- **Non-stagnation and total division**: `CurvaturePair.scaling` defines $p_k = (\|s_k^w\|_2^2)^{-1}$ using Lean's standard total division (`1 / 0 = 0`). Along any non-trivial trajectory initialized at $w_0 \neq w^*$ in Theorem 5.3, `lmLrsga_local_linear_convergence` explicitly establishes non-stagnation ($w_{k+1} \neq w_k$ for all $k$), ensuring $s_k^w \neq 0$ at every step.
