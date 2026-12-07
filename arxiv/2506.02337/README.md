# Discovery of Probabilistic Dirichlet-to-Neumann Maps on Graphs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Adrienne M. Propp, Jonas A. Actor, Elise Walker, Houman Owhadi, Nathaniel Trask, and Daniel M. Tartakovsky**, *Discovery of Probabilistic Dirichlet-to-Neumann Maps on Graphs* (`arXiv:2506.02337v2`).

## Formalization Notes

1. **Equation (32) (`computation.tex:74-79`) — extraneous summation over `e ∈ E_un` and incorrect precision matrix in the `e ∈ E_obs` term**:
   - **Location**: Section 3.2, `computation.tex:74-79`, Equation (32).
   - **Published statement**: After solving the constrained quadratic subproblem for the unobserved edge fluxes `F* = K̂⁻¹ D̂₀ (D̂₀ᵀ K̂⁻¹ D̂₀)⁻¹ b`, Equation (32) displays the reduced objective as
     ```latex
     \min_{\theta, \mathbf{u}_{\mathrm{un}}} \sum_{e \in E_{\mathrm{un}}} b_e^\top (\hat{D}_0^\top \hat{K}^{-1} \hat{D}_0)^{-1} b_e + \sum_{e \in E_{\mathrm{obs}}} F_e^\top (\hat{D}_0^\top \hat{K}^{-1} \hat{D}_0)^{-1} F_e + \sum_{e \in E} \log \det (K_e(u_e, u_e) + \sigma_\epsilon^2 I).
     ```
   - **Mathematical issue**:
     1. In Equation (22) (`computation.tex:44-47`), the unobserved-edge quadratic term is `∑_{e ∈ E_un} F_eᵀ (K_e(u_e, u_e) + σ_ε² I)⁻¹ F_e = Fᵀ K̂ F`. At the minimizer `F* = K̂⁻¹ D̂₀ (D̂₀ᵀ K̂⁻¹ D̂₀)⁻¹ b`, this equals the single global quadratic form `bᵀ (D̂₀ᵀ K̂⁻¹ D̂₀)⁻¹ b`, where `b = -vec(D_{obs,un}ᵀ F_obs) ∈ ℝ^{|V_un| · N_data}` is indexed by unobserved vertices rather than unobserved edges. Summing `b_eᵀ (D̂₀ᵀ K̂⁻¹ D̂₀)⁻¹ b_e` over `e ∈ E_un` multiplies the true value by `|E_un|` (and mismatches dimensions whenever `|E_un| ≠ |V_un|`).
     2. The observed-edge sum `∑_{e ∈ E_obs} F_eᵀ (K_e(u_e, u_e) + σ_ε² I)⁻¹ F_e` in Equation (22) is independent of the unobserved edge fluxes and retains each edge's own `N_data × N_data` precision matrix `(K_e(u_e, u_e) + σ_ε² I)⁻¹` rather than `(D̂₀ᵀ K̂⁻¹ D̂₀)⁻¹` (which has dimension `(|V_un| · N_data) × (|V_un| · N_data)`).
   - **Counterexample & formal repair**:
     - Counterexample: `errata_eq_optimization_final_counterexample` in `Papers/arxiv_2506_02337/CoupledSaddlePoint.lean` constructs a 3-edge Y-junction (`yJunctionErrataGraph`, `|V_un| = 1`, `|E_un| = 2`, `N_data = 1`) with unit kernel blocks `K_e = I₁` and unit observed flux `F_obs = 1`, where the true quadratic form is `bᵀ (D̂₀ᵀ K̂⁻¹ D̂₀)⁻¹ b = 1 / 2`, while summing over `e ∈ E_un` yields `2 * (1 / 2) = 1 ≠ 1 / 2`.
     - Corrected objective: `reducedCoupledObj`, `reducedCoupledObj_le`, and `reducedCoupledObj_attained` in `Papers/arxiv_2506_02337/CoupledSaddlePoint.lean` formalize the exact reduced objective `bᵀ (D̂₀ᵀ K̂⁻¹ D̂₀)⁻¹ b + ∑_{e ∈ E_obs} F_eᵀ K_e⁻¹ F_e + ∑_{e ∈ E} log det K_e`.

## Source & Attribution

- **Title**: *Discovery of Probabilistic Dirichlet-to-Neumann Maps on Graphs*
- **Author(s)**: Adrienne M. Propp, Jonas A. Actor, Elise Walker, Houman Owhadi, Nathaniel Trask, Daniel M. Tartakovsky
- **Copyright**: Copyright © 2025 Adrienne M. Propp, Jonas A. Actor, Elise Walker, Houman Owhadi, Nathaniel Trask, Daniel M. Tartakovsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.02337 (`arXiv:2506.02337v2`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

All declarations live in `namespace Papers.arxiv_2506_02337` and are exported by `Papers/arxiv_2506_02337.lean`:

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2506_02337/DiscreteExteriorCalculus.lean` | Section 2, Appendix B | Directed graph incidence matrix `D`, graph gradient `δ₀`, graph divergence `-δ₀ᵀ`, discrete integration by parts, and block decomposition of interior divergence-free flow conservation `D₀ᵀ F_un = -D_{obs,un}ᵀ F_obs`. |
| `Papers/arxiv_2506_02337/OptimalRecovery.lean` | Section 3.1, Appendix A | RBF kernel `K(x, y) = exp(-‖x - y‖² / ℓ)`, RKHS representer theorem (`representer_gpRecovery`), closed-form regularized kernel ridge minimizer (`thm_inner_min`), and RKHS norm bound for posterior kernel sections (`lem_reproducing_property_example`). |
| `Papers/arxiv_2506_02337/CoupledSaddlePoint.lean` | Section 3.2, Section 4.1, Appendix B | Row-major vectorization, Kronecker identities `(D ⊗ₖ I) *ᵥ vec(X) = vec(D * X)`, block-diagonal precision/covariance `K̂` and `K̂⁻¹`, KKT saddle-point system and Schur complement solution (`kktMatrix_mulVec_kktSol`, `kktMatrix_uniqueness`), constrained quadratic optimality (`lcqp_quadForm_ge`), reduced outer objective (`reducedCoupledObj_le`, `reducedCoupledObj_attained`), 3-edge series circuit non-vacuity (`threeEdgeSeriesGraph_fullRank`), and counterexample to the typo in Equation (32) (`errata_eq_optimization_final_counterexample`). |
| `Papers/arxiv_2506_02337/ErrorEstimates.lean` | Section 3.5 | Deterministic RKHS error bound `|e_det(x)| ≤ σ(x) ‖f‖_{H_K}` (`abs_gpDetError_le`), mean-squared error bound (`lem_error_mse`), and high-probability pointwise error bound (`lem_error_high_prob`). |

## Source Correspondence

| Paper Item | Source Location | Lean Declaration |
|:--- |:--- |:--- |
| Definition 1 (Graph incidence matrix `D`) | `DEC.tex:10-20` | `DirectedGraph.incidenceMatrix` |
| Definition 2 (Graph gradient `δ₀`) | `DEC.tex:23-28` | `DirectedGraph.graphGrad`, `graphGrad_eq_incidenceMatrix_mulVec` |
| Definition 3 (Graph divergence `-δ₀ᵀ`) | `DEC.tex:32-37` | `DirectedGraph.graphDiv`, `graphDiv_eq_neg_transpose_mulVec` |
| Equation (8) (RBF kernel) | `optimal_recovery.tex:48-50` | `rbfKernel`, `rbfKernel_pos` |
| Representer step for noisy GP recovery | `optimal_recovery.tex:64`, `appendix.tex:5-12` | `representer_gpRecovery` |
| Theorem 1 (optimal GP recovery) | `optimal_recovery.tex:68-78`, `appendix.tex:3-46` | `thm_inner_min`, `gpRecoveryObj_ge_closedForm`, `gpRecoveryObj_minimizer` |
| Lemma 1 (posterior kernel section norm bound) | `appendix.tex:49-71` | `lem_reproducing_property_example`, `norm_posteriorKernelSection_sq_eq` |
| Equations (23)–(29) (LCQP & Kronecker block system) | `computation.tex:49-60`, `appendix.tex:74-134` | `rowMajorVec`, `kronecker_one_transpose_mulVec_rowMajorVec`, `blockDiagPrecision`, `quadForm_blockDiagPrecision` |
| Equations (30)–(31) (KKT saddle-point & Schur complement) | `computation.tex:65-72` | `kktMatrix`, `schurComplementMat`, `kktMatrix_mulVec_kktSol`, `kktMatrix_uniqueness`, `lcqp_quadForm_ge` |
| Equations (22) & (32) (Reduced outer GP objective) | `computation.tex:44-47`, `computation.tex:74-79` | `coupledRepresenterObj`, `reducedCoupledObj`, `reducedCoupledObj_le`, `reducedCoupledObj_attained` |
| Theorem 2, Equations (35)–(36) (MSE & high-probability bounds) | `computation.tex:110-214` | `lem_error_mse`, `lem_error_high_prob` |

## Scope and Verification

All mathematical definitions, lemmas, propositions, and theorems in Sections 2 and 3 and Appendices A–B of `arXiv:2506.02337v2` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 4 presents numerical experiments on a 3-edge series electrical circuit, a 107-vertex / 130-edge subsurface discrete fracture network, and a 271-vertex / 270-edge arterial blood flow graph rather than formal mathematical theorems; the 3-edge series circuit topology is instantiated in `threeEdgeSeriesGraph` to verify non-vacuity of the full-rank Schur complement hypotheses. See `## Formalization Notes` for a minor index/dimension typo noted in Equation (32).
