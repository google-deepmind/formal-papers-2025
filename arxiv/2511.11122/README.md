# Non-Convex Global Optimization as an Optimal Stabilization Problem: Convergence Rates (`arXiv:2511.11122`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yuyang Huang, Dante Kalise, and Hicham Kouhkouh, *Non-Convex Global Optimization as an Optimal Stabilization Problem: Convergence Rates* (`arXiv:2511.11122`, dated 2026-03-29), compiled under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and all project declarations placed strictly inside `namespace Papers.arxiv_2511_11122`.

## Source & Attribution

- **Title**: *Non-Convex Global Optimization as an Optimal Stabilization Problem: Convergence Rates*
- **Author(s)**: Yuyang Huang, Dante Kalise, Hicham Kouhkouh
- **Copyright**: Copyright © 2026 Yuyang Huang, Dante Kalise, Hicham Kouhkouh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.11122 (`arXiv:2511.11122v2`); arXiv math.OC (2025; revised 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`/`formalization.yaml` files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All formalizable definitions, assumptions, propositions, lemmas, theorems, corollaries, remarks, and benchmark optimization examples from `main.tex` (Sections 1–5 and Appendices A–C) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Section 6 (`Navigating non-convex landscapes: numerical experiments`) and Appendix D (`Algorithms in practice`: Value Iteration, Policy Iteration, and Accelerated Policy Iteration) describe semi-Lagrangian PDE discretizations, grid algorithms, and computational plots rather than mathematical theorems; their underlying objective landscapes (including the hyperbola symmetry loss `f_2` and closed-form Riccati distance-to-set models) are formalized analytically in Sections 4.2 and 5.4.

On differentiability and `t = 0` variants: the closed-loop verification converse holds wherever `valueFun lam M f` is differentiable a.e. along the trajectory (`isOptimalCtrl_of_ae_eq_neg_gradient` in `FeedbackAndLyapunov.lean`), with non-differentiable counterexample `exists_neg_gradient_flow_not_isOptimalCtrl`; likewise, `VariationalConvergence.lean` provides both the unconditional `1 + ‖η‖_{L^∞}` prefactor bound (`shiftedValueFun_le_exp_add_of_isQuasiOptCtrl`) and the `(1 + η 0)` refinement when `(C)` holds at `t = 0` (`shiftedValueFun_le_exp_add_of_isQuasiOptCtrl_of_cost_zero`).

## Formalization Notes

Verified discrepancies in `main.tex` (`arXiv:2511.11122`, dated 2026-03-29), each paired with a compiling counterexample on canonical carriers satisfying the stated standing assumptions and a sharp repaired formal statement:

- **Grönwall residual factor `K` (Corollary 3.3 and Corollary 3.7(i)–(ii) in `VariationalConvergence.lean`, and Theorem 4.7 in `TrajectoriesAndTurnpike.lean`)**: Integrating `dJ̃/dt ≤ -(K - λ) J̃ + K ε(t)` yields a Grönwall residual with factor `K` (`trajectory_conv_of_isQuasiOptCtrl`), recovering the simplified printed residual when `‖η‖_∞ K + λ ≤ 1` (`trajectory_conv_of_isQuasiOptCtrl_paper_residual`), and initial-state distance replacement holds whenever `r ≤ Metric.infDist x (globalMinimizers f)` (`trajectory_conv_of_isQuasiOptCtrl_init_dist`).
1. **Shifted Assumption `(B)` requires `0 ≤ globalMinVal f` (`main.tex:465-467`)**:
   Section 3 states that `K u_λ(x) ≤ f(x)` for all `x ∈ ℝⁿ` implies `K ũ_λ(x) ≤ f̃(x)`, where `f̃(x) = f(x) - fLow` and `ũ_λ(x) = u_λ(x) - fLow / λ`. When `fLow < 0`, the unshifted inequality can hold trivially while `K ũ_λ(x) ≤ f̃(x)` fails (`exists_hasValuePL_not_hasShiftedValuePL` in `BellmanProps.lean`). When `0 ≤ fLow`, the implication holds (`HasValuePL.to_shifted`).
2. **Section 3.1 Lyapunov proposition requires an additional growth/PL hypothesis (`main.tex:493-508`)**:
   Under Assumption `(A1)` alone, `shiftedValueFun` is a non-increasing Lyapunov function (`isLyapunovFun_shiftedValueFun`) and `globalMinimizers f` is Lyapunov stable under `(A1)`–`(A3)` (`metric_lyapunov_stability_of_hasEnergyGap`), but the proof at `main.tex:507` reverses `-|Du_λ(z)|² < 0 ⇒ z ∉ M` into strict decrease outside `M`. Without an additional growth or PL assumption such as `(B)`, `ũ_λ` can be locally constant outside `M` with stationary optimal trajectories bounded away from `M` (`exists_isNiceObj_not_strict_lyapunov_outside_minimizers` in `FeedbackAndLyapunov.lean`), whereas under `(B)` strict decrease and exponential decay hold (`shiftedValueFun_strict_lyapunov_of_hasShiftedValuePL`).
3. **Discrete sampled quasi-optimality `(C_Δ)` alone does not imply exponential decay (`main.tex:940-1024`, Theorem 3.8)**:
   Theorem 3.8 states quasi-optimality `(C_Δ)` only at discrete sampling times `τ_i`, yet its proof (`main.tex:954-960`) applies the quasi-optimality differential inequality on every inter-sample interval `[τ_i, τ_{i+1})`. Discrete `(C_Δ)` at `τ_i` alone does not prevent inter-sample drift away from minimizers even with `θ > 0` (`exists_isSampledQuasiOptCtrl_not_exp_decay` in `VariationalConvergence.lean`). Adding inter-sample a.e. quasi-optimality restores the exponential bound (`shiftedValueFun_le_exp_of_isSampledQuasiOptCtrl_and_ae_quasiOpt`).
4. **Practical stability fails for fixed-`ε` initial-time optimal trajectories (`main.tex:1067-1074`, Theorem 4.1)**:
   For any fixed `λ > 0`, `M > 0`, and `ε > 0`, Definition 2.6 (`IsEpsOptimalTrajectory`, bounding only the `t = 0` cost gap `J(x, α) ≤ u_λ(x) + ε`) permits an `ε`-optimal trajectory starting at a minimizer to wait until a large time `T` and then escape past distance `1` (`exists_isEpsOptimalTrajectory_not_eventually_near_min` in `RiccatiBounds.lean`). Uniform-in-time quasi-optimality `(C)` (`IsQuasiOptCtrl`) gives the repaired practical stability guarantee (`practical_stability_of_isQuasiOptCtrl`).
5. **Closed-form Riccati value expression (Lemma 4.2) requires `riccatiRate lam c * infDist x O ≤ M` or unbounded controls (`main.tex:1090, 1099-1105`)**:
   Under control bound `|α(s)| ≤ M` in `(4.2)`, the identity `R_c(x, O) = C dist(x, O)^2` fails when `‖x‖` is large relative to `M` (`exists_riccatiValueFun_ne_riccatiCoeff_mul_infDist_sq` in `RiccatiBounds.lean`). It holds unconditionally for unbounded controls (`unboundedRiccatiValueFun_eq`) and for bounded controls on the region `riccatiRate lam c * infDist x O ≤ M` (`riccatiValueFun_eq_of_rate_mul_infDist_le`).
6. **Controllability `(E)` and linear growth `(F)` implications (`main.tex:1544-1610`, Propositions 4.12, 4.13, and 4.15)**:
   - Proposition 4.12 yields shifted Assumption `(B)` (`hasShiftedValuePL_of_isMinControllable` in `ControllabilityAndGrowth.lean`) rather than unshifted `(B)` when `0 < globalMinVal f` (`exists_isNiceObj_isMinControllable_not_hasValuePL`), and requires upper boundedness from `(A1)` (`exists_unbounded_isMinControllable_not_valuePL`).
   - Propositions 4.13 and 4.15 require global linear growth `(F)` (`HasGlobalLinearGrowth`, `isMinControllable_iff_hasGlobalLinearGrowth`); local linear growth on `infDist x M ≤ r` together with `(A1)`–`(A3)` does not imply controllability or `(B)` (`exists_isNiceObj_hasEnergyGap_hasLinearGrowth_not_controllable_not_valuePL`).
7. **Section 5.4 Example 1 missing exponent (`main.tex:1716`)**:
   The upper inequality prints `(L / 2) |x - x*|` without the square on `|x - x*|`, which fails for `Q = 1, b = 0, c = 0, x = 2 e_0` (`exists_quadForm_upper_linear_fails` in `OptimizationExamples.lean`). With the squared norm `(L / 2) ‖x - x*‖²`, the two-sided bound holds (`quadFormObj_properties`).
8. **Section 5.4 Example 2 factor `1/2` vs `1` (`main.tex:1730-1732`)**:
   For `f(x₁, x₂) = (1 / 2) (x₁ - x₂)²`, `dist(x, {x₁ = x₂})² = (x₁ - x₂)² / 2`, so `f(x) = dist(x, M)²` rather than `(1 / 2) dist(x, M)²` (`exists_flatDiag_half_infDistSq_fails` in `OptimizationExamples.lean`), giving `(D)` with `c₁ = c₂ = 2` (`flatDiagObj_eq_infDist_sq`, `flatDiagObj_hasQuadGrowth`) rather than `c₁ = c₂ = 1`.
9. **Section 5.4 Example 4 radius `δ = 0.4` (`main.tex:1751`)**:
   For `f(x) = (x² - 1)²`, `f(1.4) = 0.9216 > 0.8 = 5 * (0.4)²`, so the upper bound `5 dist(x, M)²` fails at `δ = 0.4` (`exists_doubleWell_radius_pointFour_fails` in `OptimizationExamples.lean`), while `(D)` holds with `c₁ = 4, c₂ = 10` on radius `r = 1 / 5` (`doubleWellObj_hasQuadGrowth`).
10. **Section 5.4 Example 8 cluster separation exponent and non-empty clusters (`main.tex:1790-1793`)**:
    The margin inequality at `main.tex:1791` omits the square on `|a_i - x_j*|`, which both admits non-separated configurations and fails on separated large points (`exists_kmeans_missing_sq_counterexample` in `ClusteringExamples.lean`). Furthermore, without requiring non-empty clusters (`Surjective p`), an empty component leaves `globalMinimizers` unbounded (`exists_kmeans_empty_cluster_not_orbit`). With squared margin separation and non-empty separated clusters, `globalMinimizers` equals the centroid permutation orbit and satisfies local `(D)` (`kmeansObj_globalMinimizers_eq_orbit_of_separated_clusters`, `kmeansObj_local_quadGrowth`).
11. **Section 5.4 Example 9 soft `k`-means minimizers shift at finite `β` (`main.tex:1809-1810`)**:
    At any finite `β > 0`, the hard `k`-means centroid tuple `x*` is generally not a minimizer of `softKmeansObj a β` (`exists_softKmeans_hard_centers_not_minimizer` in `ClusteringExamples.lean`); rather, for sufficiently large `β`, `softKmeansObj a β` admits shifted unique-orbit global minimizers `x*_β → x*` with two-sided quadratic growth (`softKmeansObj_large_beta_quadGrowth`).
12. **Section 5.4 Example 10 finite-sample Gaussian mixture MLE shift (`main.tex:1831-1834`)**:
    For finite sample datasets `a`, the global minimizers of the empirical negative log-likelihood `gmmNllObj` are empirical maximum-likelihood parameters rather than the data-generating component means (`exists_gmmTwoMeanNllObj_true_param_not_minimizer` in `GaussianMixtureExamples.lean`). Around the non-degenerate empirical MLE orbit with positive-definite Hessian (and on bounded valid parameter regions avoiding covariance collapse `exists_gmmNllObj_unbounded_below`), local quadratic growth holds (`gmmNllObj_local_quadGrowth_of_posDef_hessian`, `gmmTwoMeanNllObj_four_quadGrowth`).

## Module Map

- [`Papers/arxiv_2511_11122.lean`](Papers/arxiv_2511_11122/) — Top-level umbrella re-exporting all 20 leaf modules.
- **Analytic & Variational Toolkit (Appendices A–C)**:
  - `ViscositySubdiff.lean` — Viscosity super/subdifferentials, contingent Dini derivatives, and Dini–viscosity duality (Appendix A §§1–3).
  - `ClarkeSquaredDist.lean` — Clarke generalized gradients, squared-distance subdifferential (Lemma A.7), and `Fin 1` witness (Appendix A §§4–6).
  - `Gronwall.lean` — Differential and exponential Grönwall inequalities.
  - `DecayExtraction.lean` — Sliding-window integral and Hölder pointwise exponential decay extraction.
  - `TailExpIntegral.lean` — Infinite-horizon discounted tail-integral absolute continuity and a.e. differentiation.
- **Control Formulation & Value Function Properties (Section 2 & Appendix B)**:
  - `Defs.lean` — Admissible controls, trajectories, discounted/shifted cost and value functionals, and structural assumptions `(A1)`–`(G2)`.
  - `CostAndLipschitz.lean` — Cost splitting, bounded Hamiltonian formula, Lipschitz continuity of `valueFun` and `unboundedValueFun`.
  - `BellmanProps.lean` — Minimal-value characterization (Proposition 2.2), Dynamic Programming Principle (Proposition 2.3), Bellman monotone functional (Proposition 2.4), shifted Assumption `(B)` transfer, and Remark 3.4.
  - `OptimalFeedback.lean` — Existence of optimal controls, HJB viscosity sub/supersolution properties, gradient norm bound, and bounded/unbounded value equivalence (Remark 2.1).
  - `FeedbackAndLyapunov.lean` — Closed-loop optimal feedback characterization (Theorem 2.5) and Section 3.1 value-function Lyapunov stability analysis.
- **Convergence Rates & Stabilization (Sections 3–4)**:
  - `VariationalConvergence.lean` — Variational and objective exponential convergence for optimal, quasi-optimal, and sampled quasi-optimal trajectories (Theorem 3.2, Corollary 3.3, Theorem 3.6, Theorem 3.8).
  - `RiccatiBounds.lean` — Compact-minimizer energy-gap equivalence, practical stability (Theorem 4.1), Riccati distance-to-set value bounds (Lemma 4.2), and quadratic sandwich/PL bounds (Proposition 4.4, Proposition 4.6).
  - `TrajectoriesAndTurnpike.lean` — LQR algebraic Riccati matrix equation, exponential trajectory convergence (Theorem 4.7, Corollary 4.8).
  - `SemiconcavityAndTurnpike.lean` — Semiconcavity preservation, everywhere differentiability along optimal trajectories, and `L²`/`L¹` turnpike rates (Theorem 4.10).
  - `ControllabilityAndGrowth.lean` — Small-time controllability, equivalence of `(E)` and global linear growth `(F)`, implications for `(B)`, and incompatibility of `(D)` and `(F)` (Section 4.4).
- **Connections to Optimization Theory & Examples (Section 5)**:
  - `OptimizationConnections.lean` — Equivalence between `(B)` and the Polyak–Łojasiewicz inequality, smoothness + local strong convexity `(G1)+(G2)` implying `(D)`, and metric regularity (`Sections 5.1–5.3`).
  - `OptimizationExamples.lean` — Bounded-level truncation (`truncObj`) and Section 5.4 Examples 1–4 and 7 (strongly convex quadratic, flat diagonal quadratic, regularized least squares, double-well potential, periodic cosine).
  - `LandscapeFactorizationExamples.lean` — Section 5.4 Examples 5 and 6 (rank-1 matrix factorization and hyperbola symmetry loss, bounded-ball quadratic growth, and unbounded/degenerate failure witnesses).
  - `ClusteringExamples.lean` — Section 5.4 Examples 8 and 9 (`k`-means and smooth soft `k`-means clustering, well-separated cluster orbits, large-`β` shifted minimizers, and discrepancy witnesses).
  - `GaussianMixtureExamples.lean` — Section 5.4 Example 10 (Gaussian mixture negative log-likelihood, covariance-collapse singularity, local quadratic growth under positive-definite Hessian, and 1D two-mean MLE witness).
