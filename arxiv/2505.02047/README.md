# High-Order Well-Balanced Methods for Systems of Balance Laws: A Control-Based Approach

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Authors**: Irene Gómez-Bueno, Manuel Jesús Castro Díaz, and Carlos Parés  
**Source**: `arXiv:2505.02047v1` (DOI: `10.1016/j.amc.2020.125820`, compiled LaTeX source `2019_wbcontrol.tex`)  
**Umbrella module**: [`Papers/arxiv_2505_02047.lean`](Papers/arxiv_2505_02047/)

## Formalization Notes

The notes below record four minor mathematical formula discrepancies identified in the compiled LaTeX source `2019_wbcontrol.tex` (`lines 1–3573`, strictly before `\end{document}` and excluding `%`-commented passages and `\begin{comment}` blocks) of I. Gómez-Bueno, M. J. Castro Díaz, and C. Parés, *High-order well-balanced methods for systems of balance laws: a control-based approach* (`arXiv:2505.02047`).

Every discrepancy below has a machine-checked counterexample on genuine mathematical carriers satisfying the paper's standing hypotheses in [`Errata.lean`](Papers/arxiv_2505_02047/Errata.lean), paired with the amended theorem proved in the main formalization modules.

### Scope Note

Routine standing and domain hypotheses that are tacit in the source exposition—such as nonzero denominators, positivity of water height $h > 0$, density $\rho > 0$, pressure $p > 0$, adiabatic index $\gamma > 1$, subcritical/supersonic non-resonance ($Fr \neq 1$, $u^2 \neq c^2$), positive mesh width $\Delta x > 0$, and nonsingularity of the adjoint Jacobian $\Lambda(0)$ at Newton steps—are made explicit as theorem hypotheses without being listed below. Uncompiled draft material inside `%`-comments or `\begin{comment}` environments is excluded.

---

### 1. Section 5.1 (Step-1 formula `expresionpaso1`, `line 1229`): Omitted Quadrature Weights in Discrete Step-1 Formula

- **Compiled source**: For the scalar Burgers problem $u_t + (u^2/2)_x = u^2$ with stationary solutions $u(x) = C e^x$, the discrete Step-1 condition $\sum_{l=0}^M \alpha_l^i u_i^*(x_l^i) = u_i$ (`line 1225`) is solved in the Step-1 display (Section 5.1, label `expresionpaso1`, `line 1229`) as
  $$u_i^*(x) = \frac{u_i}{\sum_{l=0}^M e^{x_l^i}} e^x.$$
- **Note**: The denominator omits the quadrature weights $\alpha_l^i$. Whenever $\sum_{l=0}^M \alpha_l^i = 1$ (as required for any rule exact on constants) and $M \ge 1$ with unequal or non-unit weights—in particular for the two-point Gauss–Legendre rule ($\alpha_0 = \alpha_1 = 1/2$) used in third-order schemes (`line 1082`)—the printed formula yields $\sum_{l=0}^1 \alpha_l^i u_i^*(x_l^i) = \frac{1}{2} u_i \neq u_i$ whenever $u_i \neq 0$.
- **Counterexample (`Errata.lean`)**: `burgers1Step1Printed` formalizes the printed formula; `burgers1Step1Printed_gaussLegendreOne_quadAvg` and `burgers1Step1Printed_counterexample` prove failure for `Quadrature.gaussLegendreUnitRule 1` with `dx = 1`, `i = 0`, and `Ubar _ = 1` in the non-resonant domain $\{u \in \mathbb{R} \mid u \neq 0\}$.
- **Amended formalization (`BurgersProblems.lean`)**: `burgers1Step1Quad` restores the weighted denominator $\sum_{l=0}^M \alpha_l^i e^{x_l^i}$, and `burgers1Step1Quad_quadAvg` (with positivity from `burgers1Step1Quad_denom_pos_gaussLegendre`) proves exact recovery of `Ubar i`.

---

### 2. Section 5.3 (Step-1 formula `step1cB`, `line 1911`): Swapped Component Indices in $b_i$

- **Compiled source**: For the coupled Burgers system (`lines 1831–1913`) with prescribed cell average $U_i = (u_i^1, u_i^2)^T$, the closed-form Step-1 coefficient $b_i$ (`line 1911`) is printed as
  $$b_i = \frac{\Delta x}{3} \frac{3(2 u_i^1 + u_i^2)\bigl[e^{5\Delta x/2}\sin(\frac{\sqrt{3}}{2}x_{i+1/2}) - \sin(\frac{\sqrt{3}}{2}x_{i-1/2})\bigr] + \sqrt{3}(5 u_i^1 - 4 u_i^2)\bigl[e^{5\Delta x/2}\cos(\frac{\sqrt{3}}{2}x_{i+1/2}) - \cos(\frac{\sqrt{3}}{2}x_{i-1/2})\bigr]}{e^{\frac{5}{2}x_{i-1/2}}\bigl[e^{5\Delta x} + 1 - 2e^{5\Delta x/2}\cos(\frac{\sqrt{3}}{2}\Delta x)\bigr]}.$$
- **Note**: The second numerator term prints $(5 u_i^1 - 4 u_i^2)$ with swapped component indices in place of $(5 u_i^2 - 4 u_i^1)$. Subtracting the exact solution shows that the resulting stationary profile differs by `coupledBurgersStationary 0 δb` with $\delta b = 3\sqrt{3}\Delta x (u_i^1 - u_i^2) d_{\cos} / \mathrm{denom}$, so its cell average disagrees with $U_i$ whenever $u_i^1 \neq u_i^2$ and $d_{\cos} \neq 0$.
- **Counterexample (`Errata.lean`)**: `coupledBurgersStep1Printed` formalizes the printed formula; `coupledBurgersStep1Printed_sub_exact`, `coupledBurgersStep1Printed_cellAverageInt_ne`, and `coupledBurgersStep1Printed_counterexample` prove that for `dx = 1`, `i = 0`, and non-resonant state `Ubar 0 = (2, 1)`, `cellAverageInt 1 (coupledBurgersStep1Printed 1 Ubar 0) 0 ≠ Ubar 0`.
- **Amended formalization (`BurgersProblems.lean`)**: `coupledBurgersStep1Exact` uses $(5 u_i^2 - 4 u_i^1)$, and `coupledBurgersStep1Exact_cellAverageInt` proves exact recovery of `Ubar i` for every `dx > 0` and every `Ubar`.

---

### 3. Section 5.4 (`line 2089`): Square Root Applied to Wave Speed $c$ in Eigenvalues

- **Compiled source**: With depth-averaged velocity $u = q/h$ and wave speed $c = \sqrt{gh}$ (`line 2086`), `line 2089` prints the eigenvalues of the shallow water flux Jacobian $D_f(U)$ as
  $$r_1 = u - \sqrt{c}, \quad r_2 = u + \sqrt{c}.$$
- **Note**: The eigenvalues of $D_f(U) = \begin{pmatrix} 0 & 1 \\ -u^2 + gh & 2u \end{pmatrix}$ are $u - c$ and $u + c$, not $u \pm \sqrt{c}$. Because $c > 0$, the printed formulas match actual eigenvalues only along the locus $c = 1$ ($gh = 1$).
- **Counterexample (`Errata.lean`)**: `swEigenvaluePrintedSub` and `swEigenvaluePrintedAdd` formalize $u \mp \sqrt{c}$; `not_hasEigenvalue_swEigenvaluePrinted_of_ne_one` proves failure whenever $g > 0$, $h > 0$, and $gh \neq 1$, and `swEigenvaluePrinted_counterexample` exhibits explicit failures at both `(g = 1, U = (4, 0))` and the paper's `Test 4.1` datum `(g = 9.81, U = (2, 3.5))` in `swSubcriticalDomain`.
- **Amended formalization (`ShallowWater.lean`)**: `hasEigenvector_fderiv_swFlux_sub`, `hasEigenvector_fderiv_swFlux_add`, and `hasEigenvalue_fderiv_swFlux_iff` establish that the exact eigenvalues are precisely `swVelocity U ± swSoundSpeed g U`.

---

### 4. Section 5.5 (reduced Jacobian `nablaGeuler`, `lines 2767–2774`): Reduced Euler ODE Jacobian Factors

- **Compiled source**: For the ideal-gas Euler system with gravitational potential ($\gamma > 1$, `line 2720` fixes $\gamma = 1.5$), the Jacobian $\nabla_{\hat{U}} G$ of the reduced field $G(x, \hat{U})$ in Section 5.5 (label `nablaGeuler`, `lines 2767–2774`) prints:
  $$-\begin{bmatrix}
  \dfrac{c^2 - u^2 + (\gamma - 1)\frac{\gamma E}{\rho} - (\gamma(\gamma - 1) + 2)u^2}{(c^2 - u^2)^2} & -\dfrac{\gamma}{(c^2 - u^2)^2} \\[1em]
  \dfrac{1}{\gamma - 1}\left[1 + \dfrac{(\gamma - 3)u^2}{2(c^2 - u^2)} + \dfrac{u^2(\gamma - 3)}{(c^2 - u^2)^2}\left(\dfrac{(\gamma(\gamma - 1) + 2)u^2}{2(\gamma - 1)} - \dfrac{\gamma E}{2\rho}\right)\right] & \dfrac{\gamma(\gamma - 3)u^2}{(c^2 - u^2)^2}
  \end{bmatrix} H_x.$$
- **Note**: Direct differentiation of the reduced stationary Euler ODE (Section 5.5, label `u'=Geuler`) with $p = (\gamma - 1)(E - q^2 / (2\rho))$ and $c^2 = \gamma p / \rho$ reveals three factor differences whenever $\gamma \neq 1$ (and $\gamma \neq 3, u \neq 0$ for row 2):
  1. Entry $(1, 2)$ (including the outer minus sign) omits a factor $(\gamma - 1)$: the exact entry is $\frac{\gamma(\gamma - 1)}{(c^2 - u^2)^2} H_x$.
  2. Entry $(2, 1)$ includes an extraneous $(\gamma - 1)^{-1}$ inside the innermost parentheses: the inner difference should be $\frac{(\gamma(\gamma - 1) + 2)u^2}{2} - \frac{\gamma(\gamma - 1)E}{2\rho}$.
  3. Entry $(2, 2)$ omits a factor $1/2$: the exact entry is $-\frac{\gamma(\gamma - 3)u^2}{2(c^2 - u^2)^2} H_x$.
- **Counterexample (`Errata.lean`)**: `eulerReducedJacobianPrinted` formalizes lines `2767–2774`; `eulerReducedJacobianPrinted_counterexample_at_test51` proves at the paper's `Test 5.1` configuration ($\gamma = 3/2$, $H'(x) = 1$, $U(-1) = (1, 10, 52)$ in `eulerOpenDomain (3/2)`) that entries $(0, 1)$, $(1, 0)$, and $(1, 1)$ all disagree with the exact derivative and that `eulerReducedJacobianPrinted` does not represent `fderiv ℝ (eulerReducedField (3/2) 10 (fun _ ↦ 1) x) (eulerDropMom test51Init)`.
- **Amended formalization (`EulerGravity.lean`)**: `eulerReducedJacobian` implements the corrected $2 \times 2$ Jacobian, verified against `eulerReducedField` via Fréchet differentiation in `hasFDerivAt_eulerReducedField` and tested on `Test 5.1` in `test51ReducedInit_hasFDerivAt`.

## Source & Attribution

- **Title**: *High-order well-balanced methods for systems of balance laws: a control-based approach*
- **Author(s)**: Irene Gómez-Bueno, Manuel Jesús Castro Díaz, Carlos Parés
- **Copyright**: Copyright © 2025 Irene Gómez-Bueno, Manuel Jesús Castro Díaz, Carlos Parés (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.02047 (`arXiv:2505.02047v1`); DOI: https://doi.org/10.1016/j.amc.2020.125820
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Mathematical Standing

This formalization covers the mathematical theory, algorithms, analytical model properties, and exact equilibrium theorems of `arXiv:2505.02047v1` in Lean 4:

- **Formalized theory and models**: covers all theoretical definitions, variational and adjoint proofs, Newton/modified-Newton and quadrature formulations, Theorem 1 (discrete well-balancedness), first- and second-order midpoint/MUSCL reductions, and all five Section 5 PDE model setups (Burgers I, Burgers II via `Real.sinc`, coupled Burgers, Shallow Water with $1 \times 1$ reduction, and Euler with gravity with $3 \times 3 \to 2 \times 2$ reduction) together with concrete non-vacuous witnesses. The abstract Cauchy/adjoint theorems in [`ControlAdjoint.lean`](Papers/arxiv_2505_02047/ControlAdjoint.lean) assume global Lipschitz continuity on $[0, \Delta x] \times \mathbb{R}^N$; [`LocalControl.lean`](Papers/arxiv_2505_02047/LocalControl.lean) extends them to fields $C^1$ only on open sets $\Omega \subset \mathbb{R}^N$ via smooth bump cutoffs (`smoothCutoffField`) and small-cell flow invariance inside $\Omega$, instantiated directly on `swODEField` around `Test 4.1` and `eulerODEField` around `Test 5.1`.
- **Out of scope**: empirical floating-point PDE simulations, $L^1$ error tables, CPU timing comparisons, and figures in Section 5 (`Tests 1.1`–`5.2`), as well as draft material commented out (`%`-lines and `\begin{comment}` blocks) in `2019_wbcontrol.tex`.
- **Axioms**: every declaration is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.
- **Compiled-source discrepancies**: four minor formula typos in the compiled LaTeX source (corrected in the corresponding model theorems) are documented with formal Lean counterexamples in [`Errata.lean`](Papers/arxiv_2505_02047/Errata.lean) and `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section | Topic | Lean Module |
|:--- |:--- |:--- |
| Section 1 | Balance laws, hyperbolicity, semidiscrete FV schemes, 3-step well-balanced reconstruction | [`BalanceLaw.lean`](Papers/arxiv_2505_02047/BalanceLaw.lean) |
| Sections 2, 3.1, 3.2 | Globally Lipschitz control functional $\mathcal{F}$, backward adjoint system $\Lambda$, exact gradient $D\mathcal{F}(U_0) = \frac{1}{\Delta x}\Lambda(0)^T$, Newton/modified Newton iterations, quadrature error bound | [`ControlAdjoint.lean`](Papers/arxiv_2505_02047/ControlAdjoint.lean) |
| Sections 2, 3.1, 5.4, 5.5 | Smooth bump localization on open domains $\Omega \subset \mathbb{R}^N$, flow invariance inside $\Omega$, and small-cell adjoint matrix nonsingularity | [`LocalControl.lean`](Papers/arxiv_2505_02047/LocalControl.lean) |
| Section 4 & Section 5 (ingredients) | Cell quadrature & subgrid meshes, 4-step discrete reconstruction, Theorem 1, midpoint & MUSCL reductions, CWENO, RK4, TVD-RK3 | [`DiscreteWellBalanced.lean`](Papers/arxiv_2505_02047/DiscreteWellBalanced.lean) |
| Sections 5.1–5.3 | Scalar quadratic Burgers (`Test 1.1`), scalar sine Burgers (`Test 2.1`), coupled $2 \times 2$ Burgers (`Test 3.1`), exact Step-1 formulas | [`BurgersProblems.lean`](Papers/arxiv_2505_02047/BurgersProblems.lean) |
| Section 5.4 | Shallow water equations, eigenvalues $u \pm c$, Bernoulli invariant, $1 \times 1$ adjoint/Newton reduction, `Test 4.1` and `Test 4.2` profiles, localized `Test 4.1` Newton witness | [`ShallowWater.lean`](Papers/arxiv_2505_02047/ShallowWater.lean) |
| Section 5.5 | Ideal-gas Euler equations with gravity, reduced $(\rho, E)$ field & Jacobian, $3 \times 3 \to 2 \times 2$ reduction, `Test 5.1` datum, localized `Test 5.1` Newton witness | [`EulerGravity.lean`](Papers/arxiv_2505_02047/EulerGravity.lean) |
| Formalization notes | Formal counterexamples to four printed formulas in `2019_wbcontrol.tex` | [`Errata.lean`](Papers/arxiv_2505_02047/Errata.lean) (`## Formalization Notes`) |

## Key Formalized Results

- **Balance laws and semidiscrete well-balancedness** (`BalanceLaw.lean`):
  - `IsStrictlyHyperbolicOn`, `IsNonResonantHyperbolicOn`, and Jacobian invertibility (`bijective_fderiv_of_nonResonant`, `isInvertible_fderiv_of_nonResonant`).
  - Pointwise and global ODE equivalence `isBalanceStationaryOn_iff_ode` for $f(U)_x = S(U) H_x$.
  - Fundamental Theorem of Calculus equivalence `semidiscreteFVRHS_eq_semidiscreteBalancedFVRHS`, soundness of well-balanced reconstruction (`isWellBalancedSemidiscreteFor_of_recon`, `isWellBalancedSemidiscreteBalancedFor_of_recon`), and exact equilibrium + conservation of `wbReconstruct` (`wbReconstruct_wellBalanced`, `wbReconstruct_conservative`).
- **Control problem, adjoint calculus, and Newton method** (`ControlAdjoint.lean`, `LocalControl.lean`):
  - `controlFlow`, `controlFunctional`, and Fréchet differentiability (`differentiable_controlFunctional`) via the variational tangent ODE (`variationalFlow_hasDerivWithinAt`).
  - Backward Duhamel representation `adjointVar`, existence/uniqueness (`eqOn_adjointVar_of_hasDerivWithinAt`), and the main gradient theorem `hasFDerivAt_controlFunctional`.
  - Exact and modified Newton step equations (`newtonControlStep_linearSystem`, `newtonControlIterate_eq_modified_one`, `modifiedNewtonControlIterate_linearSystem`) and discrete quadrature bound `norm_controlFunctional_sub_discreteControlFunctional_le`.
  - Smooth bump localization (`smoothCutoffField`, `exists_bound_smoothCutoffField_and_fderiv`), trajectory invariance inside open $\Omega$ (`controlFlow_smoothCutoffField_mem_ball`, `hasDerivWithinAt_controlFlow_smoothCutoffField`), and small-cell nonsingularity of `adjointMatrix` (`adjointMatrix_det_ne_zero_of_bound`, `exists_localControlModel_of_open`).
- **Discrete reconstruction and Theorem 1** (`DiscreteWellBalanced.lean`):
  - 4-step reconstruction (`discreteStep1Fluct`, `discreteWBLeftInterface`, `discreteWBRightInterface`, `discreteWBQuadValue`) with quadrature-average conservation (`discreteWBQuadValue_quadAvg`) and zero-fallback reduction.
  - Theorem 1 (`isWellBalancedDiscreteFor_of_stationaryApprox` and `isWellBalancedDiscreteFor_of_cocycle`), first- and second-order midpoint/MUSCL reductions (`discreteBalancedFVRHS_firstOrder_eq`, `discreteBalancedFVRHS_muscl_midpoint_eq`), third-order CWENO exact conservation (`cwenoCellRecon_quadAvg`), RK4 subgrid rollouts (`rk4CellQuadValues`), and TVD-RK3 equilibrium preservation (`discreteTVDRK3Step_eq_self_of_isWellBalancedDiscreteFor`), instantiated on a non-constant 2D exponential balance law (`witness2D_isWellBalancedDiscrete`).
- **Concrete PDE models and reductions** (`BurgersProblems.lean`, `ShallowWater.lean`, `EulerGravity.lean`):
  - Complete hyperbolicity, stationary ODE fields, exact Jacobians (`hasFDerivAt_swFlux`, `hasFDerivAt_swODEField`, `hasFDerivAt_eulerFlux`, `hasFDerivAt_eulerReducedField`), exact 1-step linear Newton convergence (`newtonControlIterate_burgers1_one`, `newtonControlIterate_coupledBurgers_one`), the shallow water $1 \times 1$ Newton reduction (`adjointVar_sw_one`, `newtonControlStep_sw_zero`, `newtonControlIterate_sw_succ_zero`) instantiated on localized `swODEField` around `test41Init` (`sw_test41_controlNewton_witness`), and the Euler $3 \times 3 \to 2 \times 2$ adjoint and Newton reduction (`eulerDropMom_controlFlow`, `det_adjointMatrix_eulerReduction`, `newtonControlIterate_eulerReduction`) instantiated on localized `eulerODEField` around `test51Init` (`euler_test51_controlNewton_witness`).

## Build Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2505_02047
```
