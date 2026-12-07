# Machine-Precision Prediction of Low-Dimensional Chaotic Systems from Noise-Free Data (`arXiv:2507.09652v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, constructions, structural properties, and
theorems of Christof Schötz and Niklas Boers, *"Machine-Precision Prediction of Low-Dimensional
Chaotic Systems from Noise-Free Data"* (`arXiv:2507.09652v2`), proved under standard Lean axioms.

## Source & Attribution

- **Title**: *Machine-Precision Prediction of Low-Dimensional Chaotic Systems from Noise-Free Data*
- **Author(s)**: Christof Schötz, Niklas Boers
- **Copyright**: Copyright © 2025 Christof Schötz, Niklas Boers (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.09652 (`arXiv:2507.09652v2`); arXiv nlin.CD (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Scope & Foundations

All declarations in `Papers/arxiv_2507_09652/` live inside `namespace Papers.arxiv_2507_09652` and
depend exclusively on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
external megatheorems or unproved conjecture hypotheses.

- **Formalized mathematical content**:
  - Section 1, Section 2, and the Supplementary Materials (including Supplementary Section S4):
    autonomous ODEs $\dot u = f(u)$ on `EuclideanSpace ℝ (Fin d)`, global Lipschitz existence,
    uniqueness, the memoryless propagator step identity $u(t + \Delta t) = \Phi_{\Delta t}(u(t))$
    underlying sequential vs. random test modes, equispaced observation grids $t_i = (i - n)\Delta t$,
    asymptotic and empirical trajectory mean and standard deviation, Valid Prediction Time
    ($\mathsf{VPT}_\varepsilon$), its translation and scale invariance, Lyapunov time conversion,
    and logarithmic threshold scaling $\mathsf{VPT}_{\varepsilon_2} = \mathsf{VPT}_{\varepsilon_1}
    + \log(\varepsilon_2 / \varepsilon_1)$.
  - Specific benchmark dynamical systems: Lorenz-63 (`lorenz63Field`, `standardLorenz63Field`),
    Thomas' cyclically symmetric attractor (`thomasField`, `standardThomasField`), and
    $d$-dimensional Lorenz-96 (`lorenz96Field`, `standardLorenz96Field`, bridged to
    `Dynamics.lorenz96Vec` from `PaperLib.Dynamics.Lorenz96.Basic`), including smoothness,
    quadratic multivariate polynomial representations of Lorenz-63 and Lorenz-96, non-polynomiality
    and global Lipschitz flow of Thomas' system, symmetries, and Lorenz-96 quadratic energy balance
    and trapping-ball dissipativity.
  - Multivariate monomial feature maps $\xi_p : \mathbb{R}^d \to \mathbb{R}^D$, combinatorial
    feature counts $D = \binom{d+p}{d} = \frac{(d+p)!}{d!\,p!}$ ($D = 10, 165, 969$ in $d = 3$ for
    $p = 2, 8, 16$) and $\mathbb{R}^3 \to \mathbb{R}^3$ parameter count $\frac{1}{2}(p+1)(p+2)(p+3)
    < 3000$ for $p \le 16$, ordinary least squares (OLS) regression $\hat\beta =
    (X^\top X)^{-1} X^\top Y$, Euclidean least-squares optimality and uniqueness, and exact
    autoregressive forecast recovery for polynomial propagators of degree at most $p$.
  - Unbiased sample covariance $\hat\Sigma$, full ($\hat\Sigma^{-1/2}$) and diagonal
    ($\hat S^{-1/2}$, under sharp positive coordinate variances $\hat\sigma_k^2 > 0$) data
    normalizations, correlation preservation under diagonal scaling, and exact-arithmetic invariance
    of rescaled OLS polynomial propagators, multi-step forecasts, and $\mathsf{VPT}_\varepsilon$.
  - Both theorems of Supplementary Section S4: Theorem S4.1 (explicit leading polynomial
    decomposition for one fourth-order Runge--Kutta ($\mathsf{RK4}$, backed by `rk4Step` and
    `rk4Trajectory` from `PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour`) step of
    Lorenz-63, formalized as `rk4Lorenz63Poly_one` and `rk4Lorenz63Poly_one_mul_form`), and
    Theorem S4.2 (exact Fibonacci coordinate polynomial degrees $(F_{4k+1}, F_{4k+2}, F_{4k+2})$
    after $k$ $\mathsf{RK4}$ steps, formalized as `rk4Lorenz63Poly_totalDegree`, giving $F_6 = 8$
    at $k = 1$ and $F_{10} = 55$ at $k = 2$), together with Section 3.2 exact degree-$8$ OLS
    recovery at $\Delta t = \Delta t_0$ and impossibility of exact polynomial representation for
    $k \ge 2$ and $p \le 16$.
- **Numerical simulation experiments**: Floating-point benchmark tables, confidence intervals, CPU
  runtime measurements, and Benettin numerical Lyapunov exponent estimates across 32-bit, 64-bit,
  and 512-bit (`MPFR`/`MPLAPACK`/`Armadillo`) simulation runs in Section 3 and the Supplementary
  Materials report empirical computational runs rather than mathematical theorems; every
  mathematical definition, construction, identity, and theorem in the paper is formalized above.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2507_09652/Setup.lean` | Autonomous ODE solutions, Lipschitz flow propagator identity, equispaced observation grid, asymptotic & empirical mean (`TauCeti.finiteMean`)/standard deviation, $\mathsf{VPT}_\varepsilon$, translation/scale invariance, Lyapunov time, and logarithmic threshold scaling |
| `Papers/arxiv_2507_09652/DynamicalSystems.lean` | Lorenz-63, Thomas' cyclically symmetric attractor, and Lorenz-96 vector fields (bridged to `PaperLib.Dynamics.Lorenz96.Basic`), smoothness, polynomial degree vs. non-polynomiality, global Lipschitz flow of Thomas' system, symmetries, and Lorenz-96 energy/dissipativity identities |
| `Papers/arxiv_2507_09652/Propagator.lean` | Monomial feature map $\xi_p$, combinatorial feature/parameter counts, stacked design/target matrices, OLS estimator $\hat\beta = (X^\top X)^{-1} X^\top Y$, Euclidean least-squares optimality, autoregressive forecasts, and exact recovery of degree-$\le p$ polynomial propagators |
| `Papers/arxiv_2507_09652/Normalization.lean` | Unbiased sample covariance (`ProbabilityTheory.besselSampleCov`), full (ZCA) and diagonal normalizations (under sharp positive coordinate variance hypotheses), correlation preservation, and exact-arithmetic affine/normalization invariance of OLS polynomial propagators, forecasts, and $\mathsf{VPT}_\varepsilon$ |
| `Papers/arxiv_2507_09652/PolyOde.lean` | Autonomous $\mathsf{RK4}$ scheme (via `PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaFour`), temporal subsampling, symbolic polynomial representation of $k$-step $\mathsf{RK4}$ Lorenz-63, explicit one-step leading polynomial decomposition (Supplementary Section S4, Theorem S4.1), and exact Fibonacci degree theorem $(F_{4k+1}, F_{4k+2}, F_{4k+2})$ (Supplementary Section S4, Theorem S4.2) |
| `Papers/arxiv_2507_09652/Rk4Recovery.lean` | Synthesis connecting exact degree-$\ge 8$ OLS recovery of one-step $\mathsf{RK4}$ Lorenz-63 ($\Delta t = \Delta t_0$), subsampling degree obstructions ($k \ge 2, p \le 16$), Thomas non-polynomiality for polynomial propagators, and an ODE trajectory variance witness |
| `Papers/arxiv_2507_09652.lean` | Top-level umbrella re-exporting all modules |
