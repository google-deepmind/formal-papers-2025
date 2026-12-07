# Couette–Poiseuille Flow of Variable Viscosity in a Composite Channel with an Anisotropic Porous Layer (`arXiv:2510.08745v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record three mathematical discrepancies verified in the compiled LaTeX source (`elsarticle-template-num.tex`, version `arXiv:2510.08745v1`) of Timir Karmakar and Amrita Mandal, *"Intelligent backpropagated neural networks application on Couette-Poiseuille flow of variable viscosity in a composite porous channel filled with an anisotropic porous layer"*, together with compiling Lean 4 counterexamples on genuine problem carriers and the corresponding amended statements.

---

### 1. Non-Dimensional Interface Stress-Jump Coefficient (`Section 3`, `Eq. (22)`)

#### Source Location (`arXiv:2510.08745v1`)
- **Section 3** (*Non-dimensionalization of governing equations and boundary conditions*), `Eq. (22)` (`elsarticle-template-num.tex`, line 353):
  $$M \frac{du_p}{dy} - \bigl[1 + f(y - \lambda)\bigr]\frac{du_f}{dy} = \frac{\beta d}{\sqrt{Da}}\,u_p \quad \text{at } y = \lambda.$$

#### Note
In **Section 2.1**, `Eq. (9)` (`elsarticle-template-num.tex`, line 284), the dimensional Ochoa–Tapia stress-jump condition at the liquid–porous interface $\hat{y} = \lambda H$ is
$$\mu_{\mathrm{eff}} \frac{d\hat{u}_p}{d\hat{y}} - \mu_f(\hat{y}) \frac{d\hat{u}_f}{d\hat{y}} = \mu \beta \frac{\hat{u}_p b}{\sqrt{K_1}},$$
where $b = \sin^2\phi + \sqrt{K}\cos^2\phi$ is the longitudinal $(\overline{\mathbf{K}}^{-1/2})_{xx}$ anisotropy factor and $d = (\sqrt{K} - 1)\sin\phi\cos\phi$ is the off-diagonal $(\overline{\mathbf{K}}^{-1/2})_{xy}$ factor (`Eqs. (14)–(15)`, lines 305–312). Substituting the non-dimensional variables `Eq. (18)` ($\hat{y} = H y$, $(\hat{u}_f, \hat{u}_p) = (G H^2 / \mu)(u_f, u_p)$, $M = \mu_{\mathrm{eff}}/\mu$, $Da = K_1 / H^2$) yields
$$M \frac{du_p}{dy} - \bigl[1 + f(y - \lambda)\bigr]\frac{du_f}{dy} = \frac{\beta b}{\sqrt{Da}}\,u_p \quad \text{at } y = \lambda,$$
with coefficient $b$ rather than $d$. In particular, whenever the principal axes of the porous medium align with the channel walls ($\phi = 0$) or the medium is isotropic ($K = 1$), $d = 0$ even though $b > 0$ and the dimensional stress jump is nonzero for $\beta \neq 0$, $u_p(\lambda) \neq 0$.

#### Counterexample and Formalization
- **Module**: [`Papers/arxiv_2510_08745/GoverningEquations.lean`](Papers/arxiv_2510_08745/GoverningEquations.lean)
- **Counterexample**: [`erratum_nondim_stressJump_counterexample`](Papers/arxiv_2510_08745/GoverningEquations.lean) constructs a valid `CompositePorousChannel` (`mkUnitChannel` with $Da = 0.01$, $K = 1$, $\phi = 0$, $\lambda = 1/2$, $\beta = 1/2$) and smooth velocity profiles $u_f(y) = 1$, $u_p(y) = 6y^2 - y$ ($u_p(0) = 0$, $u_f(1/2) = u_p(1/2) = 1$, $u_f(1) = 1$, $u_p'(1/2) = 5$), proving that both the dimensional boundary conditions (`dimBoundaryConds`) and the repaired non-dimensional boundary conditions (`nondimBoundaryConds`, $5 = 5$) hold, whereas the printed condition (`nondimBoundaryCondsPrinted`, $5 = 0$) is false.
- **Formalized statement**: [`nondimBoundaryConds`](Papers/arxiv_2510_08745/GoverningEquations.lean), [`dimBoundaryConds_iff_nondimBoundaryConds`](Papers/arxiv_2510_08745/GoverningEquations.lean), and [`channel_governing_system_iff_nondim`](Papers/arxiv_2510_08745/GoverningEquations.lean).

---

### 2. Leading-Order Source Term in the Small-Darcy Inner ODE (`Section 4.2`, `Eq. (44)`)

#### Source Location (`arXiv:2510.08745v1`)
- **Section 4.2** (*Solution for small Darcy number*), `Eq. (44)` (`elsarticle-template-num.tex`, line 430):
  $$\frac{d^2 u_p^{\mathrm{in}}}{d\xi^2} - \frac{a}{M} u_p^{\mathrm{in}} = 0.$$

#### Note
In the boundary layer near $y = 0$, introducing the stretched coordinate $\xi = \varepsilon y$ gives $\frac{d^2}{dy^2} = \varepsilon^2 \frac{d^2}{d\xi^2}$, so `Eq. (42)` becomes
$$M \frac{d^2 u_p^{\mathrm{in}}}{d\xi^2} - a u_p^{\mathrm{in}} - \frac{F b}{\varepsilon}(u_p^{\mathrm{in}})^2 + \frac{1}{\varepsilon^2} = 0.$$
Retaining the $O(\varepsilon^{-2})$ pressure-gradient source term (or equivalently substituting $1/\varepsilon^2 = a u_p^{\mathrm{out}} + O(\varepsilon^{-1})$ at leading order) yields the inhomogeneous linear boundary-layer equation
$$\frac{d^2 u_p^{\mathrm{in}}}{d\xi^2} - \frac{a}{M} u_p^{\mathrm{in}} + \frac{a}{M} u_p^{\mathrm{out}} = 0,$$
whose unique bounded solution satisfying $u_p^{\mathrm{in}}(0) = 0$ is $u_p^{\mathrm{in}}(\xi) = u_p^{\mathrm{out}}\bigl(1 - e^{-\sqrt{a/M}\,\xi}\bigr)$, matching `Eq. (46)`. By contrast, any $C^2$ solution $w(\xi)$ of the printed homogeneous equation $w'' - (a/M)w = 0$ with $w(0) = 0$ and a finite far-field limit $\lim_{\xi \to +\infty} w(\xi) = L$ satisfies $L = 0$ and $w \equiv 0$, so it cannot match $u_p^{\mathrm{out}} > 0$ as $\xi \to +\infty$.

#### Counterexample and Formalization
- **Module**: [`Papers/arxiv_2510_08745/SmallDarcyAsymptotics.lean`](Papers/arxiv_2510_08745/SmallDarcyAsymptotics.lean)
- **Counterexample**: [`homog_inner_solution_eq_zero`](Papers/arxiv_2510_08745/SmallDarcyAsymptotics.lean) and [`erratum_smallDa_inner_homog_obstruction`](Papers/arxiv_2510_08745/SmallDarcyAsymptotics.lean) prove that for any $M, a, F, b, \varepsilon > 0$ and any $C^2$ solution $w$ of $w'' - (a/M)w = 0$ with $w(0) = 0$ and $w(\xi) \to L$, necessarily $L = 0$, $w = 0$, $L \neq \mathrm{smallDaOuter}\ a\ F\ b\ \varepsilon$, and `smallDaInner` has nonzero homogeneous residual $-(a/M)\,u_p^{\mathrm{out}} \neq 0$.
- **Formalized statement**: [`smallDaInner_repaired_ode`](Papers/arxiv_2510_08745/SmallDarcyAsymptotics.lean).

---

### 3. Exponential Argument Parenthesization in Small-Darcy Fluid Constants (`Section 4.2`, `Eqs. (48)–(49)`)

#### Source Location (`arXiv:2510.08745v1`)
- **Section 4.2** (*Solution for small Darcy number*), `Eqs. (48) and (49)` (`elsarticle-template-num.tex`, lines 448 and 451):
  $$T_1 = \frac{e^{-\sqrt{\frac{a}{M}}} \epsilon \lambda f^2 u^{\mathrm{out}} + Q(f\lambda - 1)\ln(-f\lambda + f + 1) - f((-U + u^{\mathrm{out}})f + Q(\lambda - 1))}{\ln(-f\lambda + f + 1) f},$$
  $$T_2 = -\frac{(u^{\mathrm{out}} e^{-\sqrt{\frac{a}{M}}} \epsilon \lambda f - Q\lambda - u^{\mathrm{out}} f)}{f}.$$

#### Note
Evaluating the composite porous profile `Eq. (46)`, $u^{\mathrm{comp}}(y) = u_p^{\mathrm{out}}\bigl(1 - e^{-\sqrt{a/M}\,\varepsilon y}\bigr)$, at the interface $y = \lambda$ produces the factor $e^{-\sqrt{a/M}\,\varepsilon\lambda}$, with $\varepsilon\lambda$ inside the exponent. In `Eqs. (48)–(49)`, $\epsilon \lambda$ is placed outside the exponent of $e^{-\sqrt{a/M}}$, multiplying $e^{-\sqrt{a/M}}$ by $\varepsilon\lambda$ instead. As a result, evaluating `Eq. (47)` at $y = \lambda$ with the printed $T_2$ gives $u_f(\lambda) = u^{\mathrm{out}}(1 - \varepsilon\lambda e^{-\sqrt{a/M}}) \neq u^{\mathrm{comp}}(\lambda)$.

#### Counterexample and Formalization
- **Module**: [`Papers/arxiv_2510_08745/SmallDarcyAsymptotics.lean`](Papers/arxiv_2510_08745/SmallDarcyAsymptotics.lean)
- **Counterexample**: [`erratum_smallDa_constants_counterexample`](Papers/arxiv_2510_08745/SmallDarcyAsymptotics.lean) evaluates `smallDaFluid` with the literal printed expressions [`smallDaT1Printed`](Papers/arxiv_2510_08745/SmallDarcyAsymptotics.lean) and [`smallDaT2Printed`](Papers/arxiv_2510_08745/SmallDarcyAsymptotics.lean) on the small-Darcy benchmark parameters ($M = 1, a = 1, F = 1, b = 1, \varepsilon = 10, \lambda = 1/2, Q = 1, f = 1, U = 1$), proving $u_f^{\mathrm{printed}}(\lambda) = u^{\mathrm{out}}(1 - 5e^{-1}) < 0 < u^{\mathrm{out}}(1 - e^{-5}) = u^{\mathrm{comp}}(\lambda)$.
- **Formalized statement**: [`smallDaT1`](Papers/arxiv_2510_08745/SmallDarcyAsymptotics.lean), [`smallDaT2`](Papers/arxiv_2510_08745/SmallDarcyAsymptotics.lean), [`smallDaFluid_interface_eq`](Papers/arxiv_2510_08745/SmallDarcyAsymptotics.lean), [`smallDaFluid_upper_eq`](Papers/arxiv_2510_08745/SmallDarcyAsymptotics.lean), and [`existsUnique_smallDa_fluid_constants`](Papers/arxiv_2510_08745/SmallDarcyAsymptotics.lean).

## Source & Attribution

- **Title**: *Intelligent backpropagated neural networks application on Couette-Poiseuille flow of variable viscosity in a composite porous channel filled with an anisotropic porous layer*
- **Author(s)**: Timir Karmakar, Amrita Mandal
- **Copyright**: Copyright © 2025 Timir Karmakar, Amrita Mandal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.08745 (`arXiv:2510.08745v1`); arXiv physics.flu-dyn (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Overview & Truthful Scope

This Lean 4 formalization proves the analytical, asymptotic, iterative, comparative-static, and neural-network guarantees of Karmakar and Mandal (`arXiv:2510.08745v1`) **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

### Mathematical Coverage
1. **Analytical, Perturbation, Iterative, and Neural-Network Theorems**: All governing equations, tensor diagonalizations and `[RCLike 𝕜]` Hermitian positive-definite matrix $m$-th roots (`Theorem 1`), 2D-to-1D reductions, strip-restricted pressure-gradient constancy (`ℝ × [λH, H]` and `ℝ × [0, λH]`), non-dimensional scaling equivalences, 3-term large-Darcy regular perturbations, small-Darcy matched asymptotics, frozen-velocity linearizing iterations with formally verified Figure 1 `[0, 1]` self-mapping and `q = 1 / 2` Banach contraction convergence, universal wall shear stress monotonicities (including all `f > 0` in `Eq. (34)` / Fig. 13(b)), and `1–10–1` logistic-sigmoid Levenberg–Marquardt (`ALMM-BNN`) calculus, descent, correlation, and universal approximation results are formalized and proved on canonical real, complex/real matrix, calculus, measure/probability, and Euclidean parameter carriers.
2. **Supporting Analytical Guarantees for Figures 2–14**: For the empirical MATLAB plots (`bvp5c` multipoint BVP runs and `nftool` training trajectories in Figures 2–14), the formalization proves all underlying analytical formulas, uniform $O(\varepsilon^3)$ and exponential boundary-layer PDE residuals, Banach contraction convergence (`< 10^{-5}` stopping bound) on the concrete Figure 1 maps, comparative-static orderings across Table 2, and non-vanishing Levenberg–Marquardt MSE descent steps.
3. **Source Statement Discrepancies**: Three minor typographical/derivation discrepancies in `arXiv:2510.08745v1` (`Eq. (22)`, `Eq. (44)`, and `Eqs. (48)–(49)`) are amended in the main theorems and accompanied by explicit, compiling Lean counterexamples in `## Formalization Notes`.

---

## Module Architecture & Section Mapping

### Reusable Mathematical Infrastructure (`PaperLib`)
- [`PaperLib.Analysis.Matrix.NthRoot`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Matrix/NthRoot.lean): Principal $m$-th roots of positive semidefinite and positive definite Hermitian matrices via unitary spectral diagonalization (Horn & Johnson, Theorem 7.2.6, cited as `Theorem 1`).
- [`PaperLib.NumericalAnalysis.NeuralNetwork.ParametricSigmoid`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/NeuralNetwork/ParametricSigmoid.lean): Single-hidden-layer $1\text{–}N\text{–}1$ logistic-sigmoid neural networks parameterized on $\mathbb{R}^{3N+1}$, $C^\infty$ smoothness in weights/biases, explicit Jacobian and gradient formulas, strict Levenberg–Marquardt MSE descent, sample Pearson correlation bounds ($|R| \le 1$, $R(y, y) = 1$), and universal MSE approximation on compact intervals.

### Paper Formalization (`Papers/arxiv_2510_08745/`)
7 standalone modules (no umbrella export):

| Paper Section / Equations | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Section 2 (`Eq. (5)`, `Theorem 1`, `Eqs. (14)–(15)`), Fig. 1, Tables 1–2 | [`Permeability.lean`](Papers/arxiv_2510_08745/Permeability.lean) | `permeabilityTensor`, `permeabilityTensor_eq_rot_mul_diagonal`, `horn_johnson_nthRoot`, `horn_johnson_nthRoot_posDef`, `invPermeabilityTensor_mulVec_horiz`, `invSqrtPermeabilityTensor_mulVec_horiz`, `CompositePorousChannel`, `InBenchmarkRegime`, `table2Case` |
| Sections 2–3 (`Eqs. (1)–(23)`) | [`GoverningEquations.lean`](Papers/arxiv_2510_08745/GoverningEquations.lean) | `fluidContinuity2D_unidirectional`, `fluidMomentum2D_unidirectional`, `porousMomentum2D_unidirectional`, `fluid_axial_pressure_grad_const`, `porous_axial_pressure_grad_const`, `channel_governing_system_iff_nondim`, `erratum_nondim_stressJump_counterexample` |
| Section 4.1 (`Eqs. (24)–(37)`) | [`LargeDarcyAsymptotics.lean`](Papers/arxiv_2510_08745/LargeDarcyAsymptotics.lean) | `pertSeries`, `largeDaFluid0`–`largeDaFluid2`, `largeDaPorous0`–`largeDaPorous2`, `existsUnique_largeDa_constants`, `porousOp_pertSeries_uniform_bound`, `fluidOp_pertSeries_uniform_zero`, `fig2b_nonvacuity_witness` |
| Section 4.2 (`Eqs. (42)–(49)`) | [`SmallDarcyAsymptotics.lean`](Papers/arxiv_2510_08745/SmallDarcyAsymptotics.lean) | `smallDaOuter`, `smallDaInner`, `smallDaComp`, `prandtl_matching_identity`, `smallDaInner_repaired_ode`, `erratum_smallDa_inner_homog_obstruction`, `abs_smallDaPorousOp_smallDaComp_le`, `existsUnique_smallDa_fluid_constants`, `erratum_smallDa_constants_counterexample`, `fig2a_smallDa_nonvacuity_witness` |
| Section 5 (`Eqs. (50)–(55)`), frozen-`u` profiles | [`IterativeSchemeProfiles.lean`](Papers/arxiv_2510_08745/IterativeSchemeProfiles.lean) | `iterLinearPorousOp`, `iterFluidProfile`, `iterPorousProfile`, `existsUnique_iter_coefficients`, `iterDet_pos`, `iterPorousMap`, `iterFluidMap`, `contDiffAt_iterPorousMap`, `contDiffAt_iterFluidMap` |
| Section 5 (`Eq. (53)`), Fig. 1 contraction & witness | [`IterativeScheme.lean`](Papers/arxiv_2510_08745/IterativeScheme.lean) | `iterIterate`, `iter_contraction_convergence`, `fig1_iterPorousMap_contraction`, `fig1_iterFluidMap_contraction`, `fig1_contraction_convergence`, `fig1_iterative_nonvacuity_witness` |
| Section 6 (`\tau_{gw}`, Figs. 6–14, Table 2, `ALMM-BNN`) | [`ShearStressAndNeuralNet.lean`](Papers/arxiv_2510_08745/ShearStressAndNeuralNet.lean) | `wallShearStress`, `smallDaWallShear`, `largeDaWallShear`, `iterWallShear`, `smallDaWallShear_strictAnti_K`, `smallDaWallShear_strictAntiOn_phi_of_lt_one`, `smallDaWallShear_strictMonoOn_phi_of_one_lt`, `smallDaWallShear_strictAnti_F`, `channelSmallDaWallShear_eq_of_same_porous_params`, `asymptoticWallShearRef_indep_f_of_smallDa`, `largeDaLeadingWallShear_strictMonoOn`, `largeDaLeadingWallShear_strictMono_hemaRatio`, `fig13b_hemaRatio_benchmark_ordering`, `smallDaWallShear_strictMono_Da`, `almmBnnNetwork`, `IsTrainValTestSplit`, `table2_almmBnn_universal_approx`, `almmBnn_lm_descent_of_pos_targets`, `almmBnn_pearsonR_bounds`, `almmBnn_benchmark_scenarios_witness` |
