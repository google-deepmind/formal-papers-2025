# A Cubic Regularization Method for Multiobjective Optimization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2506.08181v1` proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

**Numbering convention**: Throughout this README, theorem, lemma, corollary, definition, and remark
numbers follow the compiled SIAM article (`siamart250211`) numbering in `arXiv:2506.08181v1`, where
remarks share the `[theorem]` counter within each section. In Section 3 this gives Remark 3.1,
Lemma 3.2, Theorem 3.3, Corollary 3.4, Remark 3.5, Theorem 3.6 (local contraction and convergence to
local Pareto efficiency), Theorem 3.7 (local superlinear convergence), Theorem 3.8 (local quadratic
convergence), Lemmas 3.9–3.10, Remark 3.11, Lemma 3.12, Remark 3.13, Lemma 3.14, and Remark 3.15.

The notes below record three minor statement discrepancies observed in the compiled LaTeX source
`manuscript_mcrm.tex` of *A Cubic Regularization Method for Multiobjective Optimization* by
Douglas S. Gonçalves, Max L. N. Gonçalves, and Jefferson G. Melo (`arXiv:2506.08181v1`). Each item
is accompanied in `Papers/arxiv_2506_08181/SourceErrata.lean` by a compiling Lean 4 counterexample
on `EuclideanSpace ℝ (Fin n)` satisfying all standing and local assumptions of the paper under
standard Lean axioms, together with the corresponding sharp amended statement proved in
`Papers/arxiv_2506_08181/LocalContraction.lean` and
`Papers/arxiv_2506_08181/HessianFiniteDifferences.lean`.

---

### 1. Subsection 3.2 — Telescoping Boundary Term in Assumption **(A3)** for `t₀ > 1`

- **Compiled source location (`arXiv:2506.08181v1`)**: Subsection 3.2 (Local convergence rates),
  Assumption **(A3)** (`manuscript_mcrm.tex`, lines 737–741) and the telescoping derivation of
  equation (3.12) (`∇² F_j(x_t) ⪰ μ I` for `t ≥ t₀`; `manuscript_mcrm.tex`, lines 744–755), used in
  Theorem 3.6 (local contraction and convergence to local Pareto efficiency, lines 806–809).
- **Statement in `arXiv:2506.08181v1`**: Assumption **(A3)** postulates the existence of `μ > 0`
  and an index `t₀` such that `∇² F_j(x) ⪰ μ I` whenever
  `F_j(x) ≤ F_j(x_{t₀}) + (σ₁ / 12) ‖x₁ - x₀‖^3`. Lines 746–750 then telescope
  `F_j(x_t) - F_j(x_{t₀}) = ∑_{i = t₀}^{t - 1} (F_j(x_{i+1}) - F_j(x_i))` for `t > t₀` and write
  `(σ₁ / 12) ‖x₁ - x₀‖^3` as the leading positive boundary term of the sum to deduce
  `∇² F_j(x_t) ⪰ μ I` for all `t ≥ t₀`.
- **Mathematical note**: Summing the nonmonotone acceptance inequality
  `F_j(x_{i+1}) - F_j(x_i) ≤ (σ_i / 12) ‖x_i - x_{i-1}‖^3 - (α^{i_i} σ_i / 12) ‖x_{i+1} - x_i‖^3`
  from `i = t₀` to `t - 1` yields the initial boundary term `(σ_{t₀} / 12) ‖x_{t₀} - x_{t₀-1}‖^3`
  rather than `(σ₁ / 12) ‖x₁ - x₀‖^3`. When `t₀ = 1` the two expressions coincide
  (`HasPaperA3.to_hasLevelSetStrongHessian_of_t0_eq_one`); when `t₀ > 1`, the nonmonotonicity of
  Algorithm 1 permits `(σ_{t₀} / 12) ‖x_{t₀} - x_{t₀-1}‖^3 > (σ₁ / 12) ‖x₁ - x₀‖^3` and
  `F_j(x_{t₀+1}) > F_j(x_{t₀}) + (σ₁ / 12) ‖x₁ - x₀‖^3`, allowing `x_{t₀+1}` to leave the level
  set of literal **(A3)**.
- **Lean counterexample**:
  `Papers.arxiv_2506_08181.erratum_paperA3_not_implies_hessianOp_ge_of_t0_gt_one`
  (`Papers/arxiv_2506_08181/SourceErrata.lean`) constructs
  `F(x) = (1 / 20) x_0^2 + x_0^2 / (1 + x_0^2)` on `EuclideanSpace ℝ (Fin 1)` (`n = 1, m = 1`) and
  a valid Algorithm 1 trace (`cfg.x₀ ≠ cfg.x₁`) satisfying **(A1)** (`HasLipschitzHessian`),
  **(A2)** (`HasLowerBound`), literal **(A3)** (`HasPaperA3`) at `t₀ = 2` with `μ = 1`, and
  **(A4)** (`HasLocalInexactCondition`), for which
  `⟪hessianOp (fun z ↦ F z 0) (tr.x 3) e_0, e_0⟫_ℝ = -19 / 250 < 0 < 1`.
- **Formalized statement**: `Papers.arxiv_2506_08181.HasLevelSetStrongHessian`
  (`Papers/arxiv_2506_08181/LocalContraction.lean`) replaces the level-set margin with
  `(σ_{t₀} / 12) ‖x_{t₀} - x_{t₀-1}‖^3`, under which the telescoping bound `apply_le_of_ge_t0`,
  uniform strong convexity `hessianOp_ge_mu_of_ge_t0`, and Theorems 3.6–3.8
  (`exists_limit_isLocallyEfficient_of_local`, `local_superlinear_rate`,
  `local_quadratic_convergence`) hold for every `t₀ ≥ 1` (and specialize directly to literal
  `HasPaperA3` at `t₀ = 1` via `exists_limit_isLocallyEfficient_of_hasPaperA3_one`).

---

### 2. Subsection 3.3.2 — Constant Factor for the Forward Four-Point Hessian Stencil in Lemma 3.14

- **Compiled source location (`arXiv:2506.08181v1`)**: Subsection 3.3.2, Lemma 3.14
  (the forward four-point stencil formula and its Hessian residual bound,
  `manuscript_mcrm.tex`, lines 1180–1204) and Appendix D (`manuscript_mcrm.tex`, lines 1602–1612).
- **Statement in `arXiv:2506.08181v1`**: Lemma 3.14 states that both the symmetric four-point
  stencil and the forward four-point stencil
  `(A_j)_{il} = (F_j(x + h(e_i + e_l)) - F_j(x + h e_i) - F_j(x + h e_l) + F_j(x)) / h^2`
  satisfy `‖E^H_j(x)‖ ≤ (2 n L_j / 3) h`.
- **Mathematical note**: For the symmetric four-point stencil, dividing the cubic
  remainder bound `(8 / 3) L_j h^3` by `4 h^2` gives `(2 / 3) L_j h` per entry and hence
  `‖E^H_j(x)‖ ≤ (2 n L_j / 3) h` (`norm_hessResidual_symFourPtFD_le`). For the forward four-point
  stencil, the denominator is `h^2` rather than `4 h^2`: on the diagonal `i = l`,
  the integral remainder of `F_j(x + 2 h e_i) - 2 F_j(x + h e_i) + F_j(x) - h^2 (∇² F_j(x))_{ii}`
  has sharp constant `L_j h^3` (`1` rather than `2 / 3`).
- **Lean counterexample**:
  `Papers.arxiv_2506_08181.erratum_fwdFourPtFD_exceeds_two_thirds_bound`
  (`Papers/arxiv_2506_08181/SourceErrata.lean`) shows that for `F(x) = (1 / 6) x_0^2 |x_0|` on
  `EuclideanSpace ℝ (Fin 1)` (`n = 1, m = 1`), both **(A1)** (`L_1 = 1`, since `F''(x) = |x|` is
  `1`-Lipschitz) and **(A2)** (`F ≥ 0`) hold, while at `x = 0, h = 1` the symmetrized forward
  stencil has `‖E^H_1(0)‖ ≥ 1 > 2 / 3`.
- **Formalized statement**: `Papers.arxiv_2506_08181.norm_hessResidual_fwdFourPtFD_le` and
  `Papers.arxiv_2506_08181.norm_hessResidual_fwdFourPtFD_step`
  (`Papers/arxiv_2506_08181/HessianFiniteDifferences.lean`) establish the sharp bound
  `‖E^H_j(x)‖ ≤ n L_j h` and the corresponding step-size rule
  `h = ‖x_t - x_{t-1}‖ / (n^β α^{i-1})` yielding `κHBar = L n^{1 - β}`. (Algorithm 2 is unaffected
  when instantiated with the symmetric four-point stencil, as proved in
  `alg2_step_valid_residuals`.)

---

### 3. Subsection 3.3.2 — Final-Column Basis Vector Index in the Central Gradient-Difference Display of Lemma 3.12

- **Compiled source location (`arXiv:2506.08181v1`)**: Subsection 3.3.2, Lemma 3.12
  (displayed central gradient-difference matrix formula, `manuscript_mcrm.tex`, line 1153).
- **Statement in `arXiv:2506.08181v1`**: The displayed central gradient-difference formula in
  Lemma 3.12 writes the `n`-th column of the
  central gradient-difference matrix as `(∇ F_j(x + h e_n) - ∇ F_j(x - h e_1)) / (2 h)` (with
  `e_1` in place of `e_n` in the subtracted term), whereas the proof in Appendix C
  (`manuscript_mcrm.tex`, line 1565) uses `(∇ F_j(x + h e_i) - ∇ F_j(x - h e_i)) / (2 h)` for all
  `i = 1, ..., n`.
- **Mathematical note**: When `n ≥ 2`, subtracting `∇ F_j(x - h e_1)` in the `n`-th column creates
  an `O(1)` bias `(∇² F_j(x) (e_n + e_1)) / 2` that does not vanish as `L_j → 0` or `h → 0`.
- **Lean counterexample**:
  `Papers.arxiv_2506_08181.erratum_literal_centralGradFD_col_typo`
  (`Papers/arxiv_2506_08181/SourceErrata.lean`) shows on `F(x) = (1 / 2) ‖x‖^2` over
  `EuclideanSpace ℝ (Fin 2)` (`L_1 = 0`, bounded below by `0`) that the matrix
  `literalPaperCentralGradFDMatrix` at `x = 0, h = 1` has `‖E^H_1(0)‖ ≥ 1 / 4 > 0`.
- **Formalized statement**: `Papers.arxiv_2506_08181.centralGradFDMatrix` and
  `Papers.arxiv_2506_08181.norm_hessResidual_centralGradFD_le`
  (`Papers/arxiv_2506_08181/HessianFiniteDifferences.lean`) use `x - h e_k` in column `k` (matching
  Appendix C) and prove `‖E^H_j(x)‖ ≤ (√n L_j / 2) h`.

## Source & Attribution

- **Title**: *A Cubic Regularization Method for Multiobjective Optimization*
- **Author(s)**: Douglas S. Gonçalves, Max L. N. Gonçalves, Jefferson G. Melo
- **Copyright**: Copyright © 2025 Douglas S. Gonçalves, Max L. N. Gonçalves, Jefferson G. Melo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.08181 (`arXiv:2506.08181v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers **Sections 1–3, the positive objective scaling invariance in Section 4
(lines 1292–1294), and Appendices A–D** of `manuscript_mcrm.tex` (`arXiv:2506.08181v1`) over
`EuclideanSpace ℝ (Fin n)` with `m` real-valued criteria (`F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ`)
and canonical `PaperLib` multiobjective and nonlinear-programming carriers, proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 2 (Preliminary material)**: standing assumptions **(A1)** (`HasLipschitzHessian`) and
  **(A2)** (`HasLowerBound`), Pareto criticality and steepest-descent characterizations,
  `ε`-approximate Pareto criticality (Definition 2.1), equivalence of the pointwise-maximum and
  epigraph cubic regularized subproblems, Mangasarian–Fromovitz constraint qualification and KKT
  solvability of the cubic subproblem, and Taylor residual, objective decrease, and post-step
  weighted-gradient bounds under inexact derivatives (Lemma 2.2, Corollary 2.3, Lemma 2.4).
- **Section 3 & Subsection 3.1 (Algorithm 1, iteration complexity, and global convergence)**:
  specification of the Multiobjective Cubic Regularization Method with inexact first- and
  second-order derivatives and nonmonotone cubic line search (`MCRMConfig`, `MCRMTrace`),
  Remark 3.1, finite inner-loop termination, outer-loop well-definedness, regularization bounds,
  and logarithmic inner-evaluation bounds (Lemma 3.2), worst-case `O(ε^{-3/2})` outer-iteration
  complexity (Theorem 3.3), global convergence of step norms, weighted gradients, and cluster
  points to Pareto critical points (Corollary 3.4), and single-objective `m = 1` specialization
  (Remark 3.5).
- **Subsection 3.2 (Local convergence rates)**: level-set uniform positive definiteness of
  component Hessians (**A3**), local exact-gradient and Hessian-residual conditions (**A4**),
  Q-quadratic contraction of weighted gradient norms and convergence of `{x_t}` to a locally
  Pareto efficient limit `Multiobjective.IsLocallyEfficient Set.univ F xStar` (Theorem 3.6), local
  Q-superlinear convergence (Theorem 3.7), and local Q-quadratic convergence under exact
  derivatives (Theorem 3.8), accompanied by both quadratic and genuinely non-quadratic (`L_vec > 0`)
  bi-objective instances.
- **Subsection 3.3 & Appendices A–D (Finite-difference approximations and Algorithm 2)**:
  central, forward, and backward finite-difference gradient approximations and `β`-monotonicity
  (Lemmas 3.9 and 3.10, Remark 3.11, Appendices A–B), symmetrized gradient-difference Hessian
  approximations and explicit `O(n^{3(1-2β)/4} ε^{-3/2})` iteration and
  `O(m n^{(7-6β)/4} ε^{-3/2})` evaluation complexity (Lemma 3.12, Remark 3.13, Appendix C),
  symmetric and forward four-point function-value Hessian stencils (Lemma 3.14, Appendix D), and
  the derivative-free variant Algorithm 2 together with its unified step-size rule, explicit
  `O(n^{3(1-β)/2} ε^{-3/2})` iteration and `O(m n^{(7-3β)/2} ε^{-3/2})` evaluation complexity, and
  stopping-criterion termination and approximate criticality guarantees (Remark 3.15).
- **Section 4 (Numerical experiments)**: invariance of Pareto critical points under positive
  componentwise scaling `γ_j = 1 / max(1, ‖∇ F_j(x_0)‖_∞)` (`manuscript_mcrm.tex`, lines
  1292–1294) is formalized in `Defs.lean`. The remaining Fortran 90 / Algencan computational
  benchmarks and performance-profile / Pareto-front plots report empirical experiments rather than
  mathematical theorems and are outside the scope of formal proof.

## Section-to-Module Mapping

| Paper Section / Appendix | Lean Module | Principal Declarations |
|:--- |:--- |:--- |
| Sections 1, 2, & 4 (Def. 2.1, scaling remark) | `Papers/arxiv_2506_08181/Defs.lean` | `hessianOp`, `toEuclideanCLM`, `HasLipschitzHessian`, `HasLowerBound`, `isParetoCritical_iff_max_inner_nonneg`, `isParetoCritical_inv_max_one_infNorm_iff`, `IsApproxParetoCritical` |
| Section 2 (Cubic subproblem & KKT) | `Papers/arxiv_2506_08181/CubicSubproblem.lean` | `cubicModelComp`, `cubicModel`, `cubicEpigraphNLP`, `hasMFCQ_cubicEpigraphNLP`, `exists_exactKKT_cubicSubproblem`, `IsApproxKKTPair`, `exists_isApproxKKTPair` |
| Section 2 (Lemma 2.2, Cor. 2.3, Lemma 2.4) | `Papers/arxiv_2506_08181/TaylorResiduals.lean` | `gradResidual`, `hessResidual`, `norm_grad_sub_hessianOp_le`, `abs_sub_quadApprox_le`, `apply_le_of_cubicModel_nonpos`, `sub_apply_le_of_sigma_ge_threshold`, `norm_weightedGrad_le_of_isApproxKKTPair_max` |
| Section 3 (Alg. 1, Rem. 3.1, Lemma 3.2) | `Papers/arxiv_2506_08181/Algorithm1.lean` | `MCRMConfig`, `MCRMTrace`, `isLineSearchAccepted_of_gt_threshold`, `exists_innerStep_acceptance`, `exists_mcrmTrace_of_step11`, `sigma_le_sigmaMax`, `evalCount_le_logb` |
| Subsection 3.1 (Thm. 3.3, Cor. 3.4, Rem. 3.5) | `Papers/arxiv_2506_08181/GlobalConvergence.lean` | `deltaZero`, `deltaOne`, `sum_max_norm_step_cubed_le`, `min_norm_weightedGrad_le`, `exists_approxParetoCritical_of_MCRMTrace`, `tendsto_norm_step_zero`, `tendsto_norm_weightedGrad_zero`, `isParetoCritical_of_clusterPt`, `tendsto_norm_grad_zero_of_single_objective`, `exactQuadraticMCRMTrace` |
| Subsection 3.2 (Assumptions A3–A4, Thm. 3.6) | `Papers/arxiv_2506_08181/LocalContraction.lean` | `isLocallyEfficient_of_scalar_strictLocalMin`, `HasLevelSetStrongHessian`, `HasPaperA3`, `HasLocalInexactCondition`, `HasExactDerivatives`, `apply_le_of_ge_t0`, `local_step_and_quad_decrease`, `exists_limit_isLocallyEfficient_of_local` |
| Subsection 3.2 (Thms. 3.7 & 3.8) | `Papers/arxiv_2506_08181/LocalRates.lean` | `local_superlinear_bounds`, `local_superlinear_rate`, `tendsto_div_norm_sub_limit_zero`, `local_quadratic_convergence`, `exists_nonquadratic_multiobjective_local_witness` |
| Subsection 3.3.1 & Appendices A–B (Lemmas 3.9–3.10, Rem. 3.11) | `Papers/arxiv_2506_08181/GradientFiniteDifferences.lean` | `centralFDGrad`, `forwardFDGrad`, `backwardFDGrad`, `norm_gradResidual_centralFDGrad_le`, `HasQuadGradBound`, `norm_gradResidual_step_of_quadBound`, `centralFDStep_antitone_beta` |
| Subsection 3.3.2 & Appendices C–D (Lemma 3.12, Rem. 3.13, Lemma 3.14) | `Papers/arxiv_2506_08181/HessianFiniteDifferences.lean` | `symmetrizeFDMatrix`, `forwardGradFDMatrix`, `backwardGradFDMatrix`, `centralGradFDMatrix`, `norm_hessResidual_centralGradFD_le`, `gradFD_MCRM_complexity`, `symFourPtFDMatrix`, `fwdFourPtFDMatrix`, `norm_hessResidual_symFourPtFD_le`, `norm_hessResidual_fwdFourPtFD_le` |
| Subsection 3.3 (Alg. 2 & Rem. 3.15) | `Papers/arxiv_2506_08181/Algorithm2.lean` | `alg2StepSize`, `alg2Config`, `alg2_step_valid_residuals`, `IsAlg2Trace`, `exists_isAlg2Trace`, `alg2_MCRM_complexity`, `eventually_alg2_stopping_criterion`, `isApproxParetoCritical_of_alg2_stopping` |
| Source Statement Notes & Counterexamples | `Papers/arxiv_2506_08181/SourceErrata.lean` | `erratum_paperA3_not_implies_hessianOp_ge_of_t0_gt_one`, `erratum_fwdFourPtFD_exceeds_two_thirds_bound`, `literalPaperCentralGradFDMatrix`, `erratum_literal_centralGradFD_col_typo` |
| Top-Level Export | `Papers/arxiv_2506_08181.lean` | Re-exports all eleven paper modules |

## Source Statement Notes

See `## Formalization Notes` for three minor statement discrepancies noted in `arXiv:2506.08181v1`
(Assumption **(A3)** telescoping boundary term when `t₀ > 1`, the sharp constant `n L_j h` vs.
`(2 n L_j / 3) h` for the forward four-point Hessian stencil in Lemma 3.14, and a final-column
index typo `e_1` vs. `e_n` in the displayed central gradient-difference formula of Lemma 3.12),
each paired with a compiling counterexample in `SourceErrata.lean` and a sharp amended theorem.
