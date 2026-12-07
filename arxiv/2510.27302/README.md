# High-Precision Newton–Kantorovich Method for Nonlinear Integral Equations (`arXiv:2510.27302v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, Banach-space and Volterra operator theory, Newton–Kantorovich quadratic convergence theorem, piecewise-linear discretization analysis, and Bratu integral-equation application from `arXiv:2510.27302v1`.

## Source & Attribution

- **Title**: *High-Precision Newton-Kantorovich Method for Nonlinear Integral Equations* (`SOURCE_LICENSE.txt` metadata casing: *High-precision newton-kantorovich method for nonlinear integral equations*)
- **Author(s)**: Kirill A. Chertoganov, Valery I. Shipalov
- **Copyright**: Copyright © 2025 Kirill A. Chertoganov, Valery I. Shipalov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.27302 (`arXiv:2510.27302v1`; arXiv `math.NA`, 2025-10-31; formalized from `template.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Scope & Verification Status

All formalized theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external `megatheorem` axioms, and zero open-conjecture hypotheses.

### Formalized Mathematical Content

1. **Volterra Operator & Fréchet Calculus on $C([0, T], \mathbb{R})$ (`VolterraOperator.lean`, `VolterraCalculus.lean`)**:
   - Attainment of the supremum norm $\|u\|_\infty = \max_{t \in [0, T]} |u(t)|$ (`exists_max_abs_eq_norm`).
   - Nonlinear Volterra integral map and residual operator $F(u)(t) = u(t) - b - \int_0^t K(t, s, u(s))\,ds$ (`volterraIntegralMap`, `volterraResidual`, `volterraResidual_eq_zero_iff`).
   - Exact Fréchet derivative $(F'(u)v)(t) = v(t) - \int_0^t \frac{\partial K}{\partial u}(t, s, u(s))\,v(s)\,ds$ (`volterraLinearDerivCLM`, `hasFDerivAt_volterraResidual`, `fderiv_volterraResidual`, `differentiable_volterraResidual`).
   - Unconditional global invertibility of $F'(u)$ as a continuous linear equivalence `C(Set.Icc (0 : ℝ) T, ℝ) ≃L[ℝ] C(Set.Icc (0 : ℝ) T, ℝ)` (`volterraLinearDerivCLE`, `isInvertible_volterraLinearDerivCLM`) via the Volterra Neumann-resolvent series, with explicit exponential norm bound $\|[F'(u)]^{-1}\| \le \exp(B T)$ (`norm_inverse_volterraLinearDerivCLM_le`).
   - Operator-norm Lipschitz continuity of $F'$ (`norm_volterraLinearDerivCLM_sub_le`, `norm_volterraLinearDerivCLM_sub_le_of_closedBall`) and global uniqueness of continuous Volterra solutions under local Lipschitz continuity in $u$ via Grönwall's inequality (`eq_of_volterraResidual_eq_zero_of_locallyLipschitz`).

2. **Newton–Kantorovich Quadratic Convergence & Neighborhood Analysis (`Convergence.lean`, `NeighborhoodCounterexample.lean`)**:
   - Steps 1–3 of Theorem 3.1 on general real Banach spaces: integral Fréchet mean-value linearization (`fderiv_integral_mean_value`), exact Newton error identity (`newtonStep_sub_eq_neg_inverse_integral`), segment Lipschitz bound (`norm_fderiv_lineMap_sub_le`), and one-step quadratic estimate $\|u_{n+1} - u^\ast\| \le \frac{1}{2} L \|[F'(u_n)]^{-1}\| \|u_n - u^\ast\|^2$ (`norm_newtonStep_sub_le_of_convex`).
   - Step 4 & sharpened Theorem 3.1 (`IsNewtonQuadraticConvergenceAt`, `newtonIter_quadratic_convergence_of_sSup`, `newtonIter_quadratic_convergence_of_ball_bound`, and their $C([0, T], \mathbb{R})$ specializations `continuousMap_newtonIter_quadratic_convergence_of_sSup` and `continuousMap_newtonIter_quadratic_convergence_of_ball_bound`), adding explicit initial-iterate containment `u₀ ∈ Metric.closedBall uStar r`; see `## Formalization Notes` below and the standing-assumption-compliant Volterra counterexample `exists_volterra_counterexample_without_init_mem_neighborhood` (`NeighborhoodCounterexample.lean`).
   - Supporting Banach-space properties: perturbation invertibility (`isInvertible_and_norm_inverse_le_closedBall`), bridge to Kantorovich's root condition (`hasKantorovichConditionOn_of_closedBall`), and local uniqueness of zeros (`eq_of_apply_eq_zero_of_closedBall`) with sharpness witness at threshold $2$ (`exists_local_uniqueness_sharpness_witness`).

3. **Grid Discretization, Piecewise-Linear Interpolation & Bratu Equation (`DiscretizationAndBratu.lean`, `BratuEquation.lean`)**:
   - Nodal supremum norm/distance (`gridSupNorm`, `gridSupDist`, `gridSupNorm_eq_norm`, `gridSupDist_eq_dist`), cell-wise secant representation (`polygonalInterp_eq_cell_formula`), nodal exactness, boundary clamping without extrapolation (`polygonalInterp_clamped_left`, `polygonalInterp_clamped_right`), $\ell_\infty$ stability with Lebesgue constant $1$ (`abs_polygonalInterp_le_gridSupNorm`, `abs_polygonalInterp_sub_le_gridSupDist`), and second-order $O(h^2)$ uniform interpolation accuracy $\|f - \tilde{f}\|_\infty \le \frac{1}{8} M_2 h^2$ for $C^2$ functions (`abs_sub_polygonalInterp_le_of_contDiffOn`).
   - Exact quadrature over interpolated iterates (`discreteIntegral`), positivity for positive kernels (`discreteIntegral_pos`, `unitTestGrid_discreteIntegral_pos` on the $21$-node $[0, 2]$ test grid `unitTestGrid`), Lipschitz contraction of the grid update (`gridSupDist_picardGridStep_le`), and finite-step tolerance termination of the bounded iterative grid loop (`picardGridStep`, `picardGridRun`, `exists_picardGridRun_stop_of_contraction`, `exists_picardGridRun_stop_of_lipschitz`, `unitTestGrid_picardGridRun_stop_witness`).
   - Equivalence between the classical Bratu initial-value ODE $u''(x) + \lambda e^{u(x)} = 0$, $u(0) = u_0$, $u'(0) = v_0$ and the second-kind Volterra integral equation $u(x) = u_0 + v_0 x - \lambda \int_0^x (x - s) e^{u(s)}\,ds$ on $[0, T]$ (`isBratuODESolutionOn_iff_isBratuVolterraSolutionOn`), reduction to autonomous-initial-value Volterra kernels (`bratuKernel`, `shiftedBratuKernel`), and verification of the non-constant analytical solution $u(x) = -2\log(\cosh x)$ for $\lambda = 2$ (`bratuExactWitness_ode`, `bratuExactWitness_volterra`, `bratuExactWitness_nonconstant`).

4. **End-to-End Volterra Convergence & Intended-Domain Bratu Witness (`MainResults.lean`)**:
   - Direct specialization of Theorem 3.1 to `volterraResidual` (`volterra_newtonIter_quadratic_convergence_of_sSup` and `volterra_newtonIter_quadratic_convergence_of_kernel_bounds`), automatically discharging Fréchet differentiability, global invertibility of $F'(u)$, and global uniqueness of the continuous Volterra solution from continuity of $K$ and $\partial K / \partial u$.
   - Quadratic decay and tolerance convergence of successive Newton iterate differences $\|u_{n+1} - u_n\|_\infty$ (`norm_newtonIter_succ_sub_le`, `norm_newtonIter_succ_sub_le_pow`, `eventually_norm_newtonIter_succ_sub_lt`).
   - Joint intended-domain non-vacuity and quadratic convergence for the $\lambda = 2$ Bratu Volterra equation on $[0, 1]$ around `bratuExactContinuousMap` from a distinct initial approximation `bratuInitContinuousMap` (`bratu_volterra_newtonKantorovich_convergence`).

### Empirical Software & Unbundled Plot Scope

- Section 4 describes a Python/`mpmath` (`mp.dps = 50`) implementation and `unittest` suite (`test_manual_interp`, `test_compute_integral`, `test_boundary_conditions`, and named consistency checks for Burgers, Lotka–Volterra, and Navier–Stokes test cases) whose Python source code is not included in the arXiv archive. Rather than modeling floating-point Python execution, `DiscretizationAndBratu.lean` formalizes the exact mathematical properties stated in Section 4 and Algorithm 1 (nodal linear interpolation stability, boundary clamping, integral positivity at $t = 2$ on the $0.1$-step grid, and contraction-based stopping of the iterative loop).
- Note that Algorithm 1 (`template.tex:287–316`) writes the Picard/quadrature fixed-point update $u_{\mathrm{new}}[i] = b + \int_0^{t_i} K(t_i, s, \tilde{u}(s))\,ds$ (corresponding to lines 167–170 of Section 2), whereas lines 150–152, line 171, and Section 3 study the strict linearized Newton–Kantorovich iteration $u_{n+1} = u_n - [F'(u_n)]^{-1} F(u_n)$. Both schemes are formalized (`picardGridStep`/`picardGridRun` and `TauCeti.newtonIter` on `volterraResidual`).
- Figure 1 in Section 5 (`template.tex:331`) references `convergence_errors.png` (an empirical plot of successive-difference norms $\|u^{(k+1)} - u^{(k)}\|$ across values of $\lambda$), which is not present in the arXiv source archive; `MainResults.lean` proves the analytical quadratic decay and convergence to zero of $\|u_{n+1} - u_n\|_\infty$ and instantiates it on the $\lambda = 2$ Bratu equation.

---

## Formalization Notes

### Initial-Iterate Neighborhood Containment in Theorem 3.1 (`template.tex:196–214`, Step 3 `template.tex:245`, `arXiv:2510.27302v1`)

In Section 3, Theorem 3.1 assumes that the Volterra residual operator $F(u)(t) = u(t) - b - \int_0^t K(t, s, u(s))\,ds$ on $(C[0, T], \|\cdot\|_\infty)$ has an invertible Fréchet derivative $F'(u)$ in a neighborhood $U$ of the exact solution $u^\ast$, that $F'$ is $L$-Lipschitz on $U$, and that with $M = \sup_n \|[F'(u_n)]^{-1}\|$ the initial error $e_0 = u_0 - u^\ast$ satisfies $L M \|e_0\|_\infty < 1$. Step 3 of the proof (`template.tex:241–246`) applies the local $L$-Lipschitz bound along the line segment $[u^\ast, u_n]$.

Because $L$ is only a *local* Lipschitz constant on $U$, the inequality $L M \|u_0 - u^\ast\|_\infty < 1$ does not by itself force $u_0 \in U$: when $L$ is small on a small ball $U$ around $u^\ast$ (for instance when $F''(u^\ast) = 0$), $L M \|u_0 - u^\ast\|_\infty < 1$ can hold for an initial guess $u_0 \notin U$ where the nonlinear growth of $K$ violates the local constant $L$.

- **Counterexample under all standing and local hypotheses (`NeighborhoodCounterexample.lean`)**: `Papers.arxiv_2510_27302.exists_volterra_counterexample_without_init_mem_neighborhood` (proved under standard Lean axioms alone) constructs a smooth nonlinear Volterra equation of the exact form `(1)` (`volterraResidual` on $[0, 1]$ with $b = 0$) and autonomous kernel $K(t, s, w) = w^3 / (1 + w^2)$ (`counterexampleResidual_eq_volterraResidual`):
  1. $K$ and $\partial K / \partial w = w^2(3 + w^2)/(1 + w^2)^2$ are $C^\infty$ on $[0, 1]^2 \times \mathbb{R}$, with $K$ globally $(9/8)$-Lipschitz in $w$.
  2. $u^\ast \equiv 0$ is the globally unique solution of $F(u) = 0$ in $C([0, 1], \mathbb{R})$ (`counterexampleResidual_eq_zero_iff`).
  3. $F$ is Fréchet differentiable everywhere on $C([0, 1], \mathbb{R})$ with globally invertible derivative satisfying $\|[F'(u)]^{-1}\| \le e^{9/8} < 9$ (`isInvertible_fderiv_counterexampleResidual`, `norm_inverse_fderiv_counterexampleResidual_le`).
  4. On $U = \overline{B}(0, 1/100)$, $F'$ is Lipschitz with constant $L = 3/50$ (`norm_fderiv_counterexampleResidual_sub_le_on_ball`).
  5. For $u_0 \equiv 1$ ($\|u_0 - u^\ast\|_\infty = 1$), $M = \sup_n \|[F'(u_n)]^{-1}\| < 9$ is finite and $L M \|u_0 - u^\ast\|_\infty < 27/50 < 1$, yet $u_0 \notin U$ and the first Newton iterate $u_1(t) = (1 - e^t)/2$ (`counterexampleResidual_newtonIter_one`) satisfies $\|u_1 - u^\ast\|_\infty \ge (e - 1)/2 > 1/2 > 27/100 > \frac{1}{2} L M \|u_0 - u^\ast\|_\infty^2$.
- **Sharpened repair**: Modeling the neighborhood as a closed ball $\overline{B}(u^\ast, r)$ and requiring `u₀ ∈ Metric.closedBall uStar r` alongside $L M \|u_0 - u^\ast\|_\infty < 1$ guarantees by induction that all iterates $u_n$ stay in $\overline{B}(u^\ast, r)$ (since $\frac{1}{2} L M \|u_0 - u^\ast\|_\infty < \frac{1}{2} < 1$), so every segment $[u^\ast, u_n]$ lies in the convex ball $\overline{B}(u^\ast, r)$ and every conclusion of Theorem 3.1 holds verbatim (`newtonIter_quadratic_convergence_of_sSup`, `continuousMap_newtonIter_quadratic_convergence_of_sSup`, `volterra_newtonIter_quadratic_convergence_of_sSup`, and `volterra_newtonIter_quadratic_convergence_of_kernel_bounds`).

---

## Section-to-Module Mapping

| Source Section (`template.tex`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| §2 Methods: Eq. `(1)`, residual $F$, linearized step | `Papers/arxiv_2510_27302/VolterraOperator.lean` | `volterraResidual`, `volterraResidual_eq_zero_iff`, `volterraLinearDerivCLM`, `volterraLinearDerivCLE` |
| §2 Methods & §4 Results (Algorithm 1): grid interpolation, quadrature, iterative update, unit-test properties | `Papers/arxiv_2510_27302/DiscretizationAndBratu.lean` | `gridSupNorm_eq_norm`, `gridSupDist_eq_dist`, `polygonalInterp_eq_cell_formula`, `abs_polygonalInterp_sub_le_gridSupDist`, `polygonalInterp_clamped_left`, `polygonalInterp_clamped_right`, `abs_sub_polygonalInterp_le_of_contDiffOn`, `discreteIntegral_pos`, `picardGridStep`, `gridSupDist_picardGridStep_le`, `picardGridRun`, `exists_picardGridRun_stop_of_contraction`, `exists_picardGridRun_stop_of_lipschitz`, `unitTestGrid_discreteIntegral_pos`, `unitTestGrid_picardGridRun_stop_witness` |
| §3 Theoretical Justification: $C[0, T]$ norm, Fréchet differentiability of $F$, global invertibility of $F'(u)$, uniqueness | `Papers/arxiv_2510_27302/VolterraOperator.lean`, `Papers/arxiv_2510_27302/VolterraCalculus.lean` | `exists_max_abs_eq_norm`, `hasFDerivAt_volterraResidual`, `isInvertible_volterraLinearDerivCLM`, `norm_inverse_volterraLinearDerivCLM_le`, `norm_volterraLinearDerivCLM_sub_le_of_closedBall`, `eq_of_volterraResidual_eq_zero_of_locallyLipschitz` |
| §3 Theorem 3.1 & Proof Steps 1–4 + neighborhood counterexample | `Papers/arxiv_2510_27302/Convergence.lean`, `Papers/arxiv_2510_27302/NeighborhoodCounterexample.lean` | `fderiv_integral_mean_value`, `newtonStep_sub_eq_neg_inverse_integral`, `norm_newtonStep_sub_le_of_convex`, `newtonIter_quadratic_convergence_of_sSup`, `continuousMap_newtonIter_quadratic_convergence_of_sSup`, `counterexampleResidual_eq_volterraResidual`, `exists_volterra_counterexample_without_init_mem_neighborhood` |
| §3 & §5 End-to-end Volterra Theorem 3.1, successive differences $\|u_{n+1} - u_n\|_\infty$, and Bratu (`λ = 2`) convergence | `Papers/arxiv_2510_27302/BratuEquation.lean`, `Papers/arxiv_2510_27302/MainResults.lean` | `volterra_newtonIter_quadratic_convergence_of_sSup`, `volterra_newtonIter_quadratic_convergence_of_kernel_bounds`, `norm_newtonIter_succ_sub_le_pow`, `isBratuODESolutionOn_iff_isBratuVolterraSolutionOn`, `bratu_volterra_newtonKantorovich_convergence` |
| Paper Umbrella | `Papers/arxiv_2510_27302.lean` | Public re-export of all seven modules |
