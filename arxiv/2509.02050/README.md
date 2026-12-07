# Cancer Detection via Electrical Impedance Tomography and Optimal Control of Elliptic PDEs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, variational formulations, Fréchet
differentiability, gradient projection operators, and finite element Galerkin discretization in
Ugur G. Abdulla and Jose H. Rodrigues, *"Cancer Detection via Electrical Impedance Tomography and
Optimal Control of Elliptic PDEs"*, `arXiv:2509.02050`.

## Formalization Notes

The notes below record statement discrepancies identified in the compiled LaTeX source
`main.tex` (`arXiv:2509.02050`) during formalization, together with
their repaired Lean 4 definitions and compiling counterexamples in
[`Errata.lean`](Papers/arxiv_2509_02050/Errata.lean).

### 1. Omitted Conductivity Factor $\sigma(x)$ in Boundary Current Flux `\eqref{bc_3}`

- **Source location**: `main.tex`, Section 1, line 87 (`\eqref{bc_3}`).
- **Note**: The Robin boundary condition `\eqref{bc_2}` (line 86) states
  $$u + Z_l \sigma(x)\frac{\partial u}{\partial \nu} = U_l \quad \text{on } E_l,$$
  so the physical electrode current flux is $\int_{E_l} \sigma(x)\frac{\partial u}{\partial \nu}\,ds = \int_{E_l} \frac{U_l - u}{Z_l}\,ds = I_l$ (as used in `\eqref{cost_j}`, `\eqref{eq:cost_functional1}`, and the cost functional $\mathcal{K}$ on lines 133, 151, and 169). However, `\eqref{bc_3}` (line 87) omits $\sigma(x)$ inside the integral and writes
  $$\int_{E_l} \frac{\partial u}{\partial \nu}\,ds = I_l.$$
  Whenever $\sigma$ is a non-unit constant (for instance $\sigma \equiv 2$, or the healthy and tumor conductivities $0.2$ and $0.4$ used in Section 3) and $I_l \ne 0$, the unscaled normal derivative integral $\int_{E_l} \frac{\partial u}{\partial \nu}\,ds = \frac{1}{\sigma} I_l$ differs from $I_l$.
- **Formalization & Counterexample**:
  - Repaired electrode current-flux operator: `Papers.arxiv_2509_02050.elecCurrentFlux` in [`ForwardAndAdjoint.lean`](Papers/arxiv_2509_02050/ForwardAndAdjoint.lean).
  - Compiling counterexamples: `Papers.arxiv_2509_02050.errata_missing_conductivity_in_bc3` and `Papers.arxiv_2509_02050.exists_errata_missing_conductivity_in_bc3` in [`Errata.lean`](Papers/arxiv_2509_02050/Errata.lean), proving that on any 2-electrode Complete Electrode Model domain with constant conductivity $\sigma \equiv 2$ and grounded boundary voltage $U = (1, -1)$, the unscaled flux $\frac{1}{2} I_l(U, u)$ differs from $I_l(U, u)$ on at least one electrode.

### 2. Step 6 Electrode-Voltage Gradient Update Formula

- **Source location**: `main.tex`, Section 2.3, lines 236–239.
- **Note**: In Step 6 of the Gradient Projection Method, the unprojected voltage update is written as
  $$\tilde{U}^{N+1}_k = U^{N+1}_k - \gamma^N \left[ \sum_{j,l=1}^m 2\left(\int_{E_l} \frac{U^{N,j}_l - u^{N,j}}{Z_l}\,dS\right) \int_{E_l} \frac{\delta_{l,\theta_{kj}} - w^{\theta_{kj}}}{Z_l}\,dS + 2\beta(U^N_k - U^*_k) \right].$$
  Compared with the Fréchet partial derivative `\eqref{grad_U}` (lines 184–186), this formula (a) writes $U^{N+1}_k$ instead of $U^N_k$ as the base iterate on the right-hand side, and (b) omits the target current term $-I^j_l$ inside the first factor $\left[\int_{E_l} \frac{U^{N,j}_l - u^{N,j}}{Z_l}\,dS - I^j_l\right]$. Consequently, at an exact optimal control $(\sigma, U^*)$ attaining $I_l(U^j, u^j) = I^j_l$ for all $j, l$, the true Fréchet gradient `\eqref{grad_U}` vanishes whereas the bracket in line 238 evaluates to $\sum_{j,l=1}^m 2 I^j_l \int_{E_l} \frac{\delta_{l,\theta_{kj}} - w^{\theta_{kj}}}{Z_l}\,dS$, which is generically nonzero.
- **Formalization & Counterexample**:
  - Repaired Fréchet gradient and Step 6 update: `Papers.arxiv_2509_02050.frechetGradU` in [`FrechetDifferentiability.lean`](Papers/arxiv_2509_02050/FrechetDifferentiability.lean), and `Papers.arxiv_2509_02050.gpmStepGradU` and `Papers.arxiv_2509_02050.gpmRawUpdateU` in [`GradientProjection.lean`](Papers/arxiv_2509_02050/GradientProjection.lean).
  - Compiling counterexamples: `Papers.arxiv_2509_02050.errata_step6_voltage_gradient_discrepancy` and `Papers.arxiv_2509_02050.exists_pos_step6UpdateBracket_of_two_electrodes` in [`Errata.lean`](Papers/arxiv_2509_02050/Errata.lean), proving that on any 2-electrode Complete Electrode Model domain with $\sigma \ge \mu > 0$ a.e. and exact optimal voltage $U = U^* = (1, -1) \in W$, `frechetGradU` vanishes while `step6UpdateBracket ... 0 > 0`.

## Source & Attribution

- **Title**: *Cancer Detection via Electrical Impedance Tomography and Optimal Control of Elliptic PDEs*
- **Author(s)**: Ugur G. Abdulla, Jose H. Rodrigues
- **Copyright**: Copyright © 2025 Ugur G. Abdulla, Jose H. Rodrigues (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.02050 (`arXiv:2509.02050v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions and theorems are proved **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) inside the isolated namespace `Papers.arxiv_2509_02050`,
using canonical Sobolev, trace, bilinear-form, and Lax–Milgram carriers.

- **Formalized mathematical content**:
  - Complete Electrode Model (CEM) domain geometry `ElectrodeDomain n m` on bounded preconnected
    Lipschitz domains $Q \subset \mathbb{R}^n$, boundary trace and surface integral functionals,
    symmetric Robin variational form $B_\sigma$, and uniform Lax–Milgram coercivity via Peetre's
    compact-error estimate for $\sigma \in L^\infty(Q)$ with $\sigma \ge \mu > 0$ a.e.
  - Unique weak forward state $u(\cdot; \sigma, U) \in W^{1,2}(Q)$, continuous linear dependence on
    $U$, uniform stability in $U$ and $\sigma$, electrode current-flux operator
    $I_l(U, u) = \int_{E_l} \frac{U_l - u}{Z_l}\,ds$, global charge conservation
    $\sum_{l=1}^m I_l = 0$, weak adjoint state $\psi(\cdot; \sigma, U, u, I)$, and weak inverse
    EIT formulation.
  - Forward EIT variational problem $\mathcal{I}$ on the grounded voltage subspace
    $W = \{U \in \mathbb{R}^m \mid \sum_{l=1}^m U_l = 0\}$, proving convexity and existence and
    uniqueness of the global minimizer attaining $\mathcal{I}(U_{\mathrm{true}}) = 0$.
  - Admissible control set $V_R \subset (L^\infty(Q) \cap W^{\varepsilon,2}(Q)) \times \mathbb{R}^m$,
    cyclic boundary-voltage rotation scheme $U^j$ and inverse shift index $\theta_{kj}$, inverse
    EIT cost functionals $\mathcal{J}$, $\mathcal{K}$, and subset-indexed $\mathcal{K}_S$, reduction
    of $\mathcal{K}_S$ to $\mathcal{J}$ for arbitrary $m \ge 1$ on the trivial permutation
    $S = \{0\}$, and joint global optimality of the two-stage rotation procedure over $(\sigma, U)$.
  - Fréchet differentiability of the forward CEM state map $(\sigma, U) \mapsto u(\cdot; \sigma, U)$
    and Theorem 1 (Fréchet differentiability of $\mathcal{K}$ with explicit gradients
    $\mathcal{K}'_\sigma$ and $\mathcal{K}'_U$).
  - Gradient Projection Method (GPM) relative-error termination functional, pointwise box
    projection onto $[\mu, R]$ with nearest-point variational inequality, orthogonal projection
    onto $W$, Step 6–7 gradient and projection updates, and Barzilai–Borwein adaptive learning
    rates $\alpha_U, \alpha_\sigma$.
  - Finite element Galerkin stiffness matrix and load vectors, symmetry and positive definiteness,
    Galerkin orthogonality, Céa's quasi-optimality estimate, discrete charge conservation, the
    piecewise-constant spherical tumor conductivity model, and concrete 2D disk non-vacuity
    witnesses on $Q = B(0, 0.1) \subset \mathbb{R}^2$.
  - Compiling counterexamples and amended formulations for two notation/formula discrepancies in
    `main.tex` (documented in `## Formalization Notes`).
- **Out of scope**: Empirical MATLAB Partial Differential Equation Toolbox numerical experiments,
  mesh generation statistics, and contour plots in Section 3 (Figures 1–22 and Tables 1–7).

## Module Map

| Module | Source Correspondence (`main.tex`) | Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv_2509_02050.lean`](Papers/arxiv_2509_02050/) | All sections | Umbrella re-exporting all formalization modules |
| [`Basic.lean`](Papers/arxiv_2509_02050/Basic.lean) | §1 (lines 77–88, 95), §2.1 (lines 110–115, 128) | `ElectrodeDomain`, electrode traces/integrals, `cemBilinForm`, uniform coercivity `isCoercive_cemBilinForm` |
| [`ForwardAndAdjoint.lean`](Papers/arxiv_2509_02050/ForwardAndAdjoint.lean) | §1 (lines 80, 91), §2.1 (lines 112–128, 149–158), §2.4 (line 261) | `cemForwardSol`, `elecCurrentFlux`, charge conservation, `cemAdjointSol`, convexity and unique minimizer of Problem $\mathcal{I}$ |
| [`OptimalControl.lean`](Papers/arxiv_2509_02050/OptimalControl.lean) | §2.1 (lines 133–144, 164, 169–174), §2.2 (lines 189–193), §2.4 (lines 261–262) | `IsAdmissibleControl` ($V_R$), cyclic shift `rotVec` and `rotIndex` ($\theta_{kj}$), `costFunctionalJ`, `costFunctionalK`, `costFunctionalKOver`, joint two-stage global optimality |
| [`FrechetDifferentiability.lean`](Papers/arxiv_2509_02050/FrechetDifferentiability.lean) | §2.2 (Theorem 1, lines 175–194) | `tangentForwardSolCLM`, `hasFDerivAt_cemForwardSol`, `frechetGradSigma`, `frechetGradU`, Theorem 1 `hasFDerivAt_costFunctionalK` |
| [`GradientProjection.lean`](Papers/arxiv_2509_02050/GradientProjection.lean) | §2.3 (Steps 1–7, lines 196–255), §3 (lines 304–318) | `gpmRelError`, `boxProject`, `groundingProject`, Step 6–7 updates, `barzilaiBorweinU`, `barzilaiBorweinSigma` |
| [`DiscretizationAndWitnesses.lean`](Papers/arxiv_2509_02050/DiscretizationAndWitnesses.lean) | §3 (lines 275–302, 320–337) | Galerkin stiffness/load system, `galerkin_orthogonality`, `cea_lemma`, discrete charge conservation, `sphericalTumorLp`, 2D disk witnesses |
| [`Errata.lean`](Papers/arxiv_2509_02050/Errata.lean) | §1 (line 87), §2.3 (lines 236–238) | Compiling counterexamples on CEM carriers for `\eqref{bc_3}` and the Step 6 voltage update |
