# Formalization of `arXiv:2505.10014v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Wen-Long Jin and Irene Martinez, *"Monotone three-dimensional surface and
equivalent formulations of the generalized bathtub model"*, `arXiv:2505.10014v1` (2025).

## Scope

All definitions, lemmas, theorems, equivalent coordinate formulations, analytical special cases,
discretization error bounds, discrete trip-based formulations, and counterexamples in this
directory are formalized inside `namespace Papers.arxiv_2505_10014` and verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or
unproved conjecture hypotheses. Empirical simulation plots in Figures 5–7 of Section 5.2 are
computational illustrations rather than mathematical theorems; the analytical network/demand model
and comparison inequalities of Section 5 are formalized in `NumericalMethod.lean` and
`BenchmarkExample.lean`.

Three minor formula discrepancies in `arXiv:2505.10014v1` (in Eq. (13), Eq. (16), and Section 4.2
Eqs. (25b)–(25d) & (27b)–(27d)) are documented with compiling counterexamples and repaired
identities in `## Formalization Notes` and `Counterexamples.lean`.

## Module Map

- `Papers/arxiv_2505_10014.lean` — Top-level umbrella module re-exporting all modules below.
- `Papers/arxiv_2505_10014/Defs.lean` — Core cumulative demand, characteristic distance, cumulative
  flow $N(t, x)$, completed trips $G(t)$, active trips $\lambda(t)$, remaining-distance complement
  $K(t, x)$, NFD speed-density closure `IsNFDClosed`, and the inverse travel-time map
  $\tau = z^{-1}$ (`travelTime`) for strictly positive continuous speeds (Sections 2 & 3.1.1).
- `Papers/arxiv_2505_10014/MonotoneSurface.lean` — Cumulative travel-demand derivatives, spatial
  asymptotic limit $F(t, \infty) = F(t)$, characteristic-distance ordering invariance, and Theorem
  2.1: boundary identities and monotonicity of $N(t, x)$ in both $t$ and $x$
  (Section 2.1).
- `Papers/arxiv_2505_10014/NModel.lean` — Transport partial differential equation Lemma 2.2, planar $C^1$ regularity of $N(t, x)$ on $(0, T) \times \mathbb{R}$, the
  nonlocal $N$-model PDE, and its equivalence with the $K$-model PDE (Section 2.2).
- `Papers/arxiv_2505_10014/FlowCoordModels.lean` — All ten flow-coordinate $N$- and $K$-model
  formulations in $(t, x)$, $(z, x)$, $(t, \theta)$, $(x, \theta)$, and $(z, \theta)$ coordinates,
  including integral representations, PDEs, NFD closures, and bidirectional equivalences
  (Section 3.1 & Figure 3).
- `Papers/arxiv_2505_10014/InverseCoordModels.lean` — Local $C^1$ implicit-function existence,
  global slice inverses, implicit differentiation, PDE equivalences, and NFD closures for all ten
  inverse-coordinate formulations ($X$-, $\Theta$-, $T$-, and $Z$-models) using cumulative order $n$
  as an independent coordinate (Section 3.2 & Figure 3).
- `Papers/arxiv_2505_10014/VickreyModel.lean` — Vickrey's bathtub model for negative exponential
  trip-length distributions: closed-form $\lambda(t)$, $K(t, x)$, and $N(t, x)$ formulas, derivation
  of Vickrey's ODE, and initial-value equivalence with the $N$-model PDE (Section 4.1).
- `Papers/arxiv_2505_10014/BasicBathtub.lean` — Basic bathtub model for constant entering trip
  distance $\tilde B > 0$: Heaviside representation, piecewise formulas and homogeneous transport
  PDEs in $(t, x)$ and $(z, x)$ coordinates, strict FIFO ordering, and single-lane LWR
  Hamilton-Jacobi comparison (Section 4.2).
- `Papers/arxiv_2505_10014/NumericalMethod.lean` — Exact characteristic grid-step relation on
  $\Delta x = \Delta z$, constant-speed step integral, forward-Euler $(z, x)$ finite-difference
  consistency, explicit Method 1 and Method 2 recurrences, and analytical under-estimation and
  over-estimation bounds (Section 5.1).
- `Papers/arxiv_2505_10014/BenchmarkExample.lean` — Analytical benchmark road network and
  peak-period demand functions from Section 5.2: regime characterization, continuity, antotonicity
  of $V(\rho)$, trapezoidal symmetry and peak plateaus of $f(t)$ and $\tilde B(t)$, monotonicity of
  $N(t, x)$, and scheme speed comparison (Section 5.2).
- `Papers/arxiv_2505_10014/TripBasedModels.lean` — Discrete trip-based generalized bathtub model for
  finite trip populations: Heaviside cumulative demand and flow, staircase non-invertibility,
  flow-coordinate representations, trip-indexed coordinates ($X_m, T_m, N_m$), relative-order
  invariance, and priority-queue and event-based formulations (Section 6 & Figure 8).
- `Papers/arxiv_2505_10014/Counterexamples.lean` — Explicit smooth non-constant-speed NFD-closed
  joint hypothesis witness, FIFO-violation and temporal $K$-non-monotonicity witness, and compiling
  counterexamples for `## Formalization Notes`.

## Formalization Notes

**Paper**: Wen-Long Jin, Irene Martinez, *"Monotone three-dimensional surface and equivalent
formulations of the generalized bathtub model"*, `arXiv:2505.10014v1` (`physics.soc-ph`, `math.AP`),
2025.

All compiled-source references below refer to `WA20-01_v13-arxiv.tex`
(`arXiv:2505.10014v1`).

### 1. Section 3.1.1, Eq. (13) (line 291): Speed Argument in the $(z, x)$ Integral Formula

- **Compiled source statement**: In Section 3.1.1 (line 291), changing variables from $t$ to
  network travel distance $z = z(t)$ with inverse $t = \tau(z)$ and $v(t) > 0$, Eq. (13) writes
  $$N(\tau(z), x) = F(0, x + z) + \int_0^z \frac{f(\tau(y), x + z - y)}{v(y)}\,\mathrm{d}y.$$
- **Note**: Under the substitution $y = z(s)$ ($s = \tau(y)$) in Eq. (5)
  (`N(t, x) = F(0, x + z(t)) + \int_0^t f(s, x + z(t) - z(s))\,\mathrm{d}s`), the Jacobian is
  $\mathrm{d}s = \tau'(y)\,\mathrm{d}y = \mathrm{d}y / v(\tau(y))$, where $v$ is evaluated at time
  $s = \tau(y)$ rather than at distance $y$ (compare Eqs. (18a) and (19a) on lines 331 and 342,
  which write $v(\tau(y))$). Whenever $v$ is non-constant, $v(y)$ and $v(\tau(y))$ need not agree.
- **Counterexample & amended theorem**:
  - `Papers.arxiv_2505_10014.counterexample_eq13_zx_integral` (`Counterexamples.lean`) exhibits a
    smooth NFD-closed generalized bathtub solution on $[0, 1]$ with strictly positive speed on
    $[0, z(1)]$ ($z(1) = 9/4$) for which the literal Eq. (13) right-hand side strictly exceeds
    $N(\tau(z(1)), 1)$.
  - `Papers.arxiv_2505_10014.cumulFlowZX_eq_integral` (`FlowCoordModels.lean`) proves the exact
    identity with $v(\tau(y))$ in the denominator.

### 2. Section 3.1.1, Eq. (16) (`\label{K-z-x-model}`, line 308): Extra $1 / v(\tau(z))$ Factor

- **Compiled source statement**: Section 3.1.1, Eq. (16) (`\label{K-z-x-model}`, line 308) states
  the $(z, x)$-coordinate $K$-model PDE as
  $$\frac{\partial}{\partial z} K(\tau(z), x) - \frac{\partial}{\partial x} K(\tau(z), x)
    = \frac{1}{v(\tau(z))} \frac{\partial}{\partial z}\bigl[F(\tau(z)) - F(\tau(z), x)\bigr].$$
- **Note**: Differentiating $K(\tau(z), x) = F(\tau(z)) - N(\tau(z), x)$ with
  respect to $z$ and subtracting Eq. (14) (`\partial_z N(\tau(z), x) - \partial_x N(\tau(z), x) =
  \partial_z F(\tau(z), x)`) gives $\partial_z K(\tau(z), x) - \partial_x K(\tau(z), x) =
  \partial_z [F(\tau(z)) - F(\tau(z), x)]$; the chain-rule factor $\tau'(z) = 1 / v(\tau(z))$ is
  already absorbed inside $\partial_z [F(\tau(z)) - F(\tau(z), x)] =
  [f(\tau(z)) - f(\tau(z), x)] / v(\tau(z))$. Including an additional prefactor $1 / v(\tau(z))$
  divides by $v(\tau(z))$ twice whenever $v(\tau(z)) \ne 1$ and $f(\tau(z)) \ne f(\tau(z), x)$.
- **Counterexample & amended theorem**:
  - `Papers.arxiv_2505_10014.counterexample_eq16_K_zx_pde` (`Counterexamples.lean`) refutes
    literal Eq. (16) at $z_0 = z(1/2) = 19/16 \in (0, z(1))$, $x = 1$ on the smooth NFD-closed
    generalized bathtub solution, where $v(\tau(z_0)) = 9/4 > 0$ and
    $\partial_z [F(\tau(z_0)) - F(\tau(z_0), 1)] > 0$.
  - `Papers.arxiv_2505_10014.pde_K_zx_model` and
    `Papers.arxiv_2505_10014.pde_K_zx_model_iff_pde_N_zx_model` (`FlowCoordModels.lean`) prove
    the repaired PDE and its bidirectional equivalence with the $(z, x)$ $N$-model.

### 3. Section 4.2, Eqs. (25b)–(25d) & Eqs. (27b)–(27d) (lines 433–435, 461–463): Duplicated $\lambda(0)$

- **Compiled source statement**: In Section 4.2 (basic bathtub model with constant entering trip
  distance $\tilde B > 0$), Eqs. (25b)–(25d) (lines 433–435) write
  $N(t, x) = \lambda(0) + F(\tau(x + z(t) - \tilde B))$ for $x + z(t) > \tilde B$ ($x \in [0, \tilde B]$),
  $G(t) = \lambda(0) + F(\tau(z(t) - \tilde B))$ for $z(t) > \tilde B$, and
  $\lambda(t) = \lambda(0) + F(t) - G(t)$, and Eqs. (27b)–(27d) (lines 461–463) state the same
  formulas in $(z, x)$ coordinates.
- **Note**: Under the paper's Section 2.1 definitions (lines 189, 197, 240–242,
  and Section 4.2 line 422 where $F(0, x) = F(0)\phi(0, x)$ with $\phi(0, x) = 1$ for
  $x \ge \tilde B$), $F(t) = F(0) + \int_0^t f(s)\,\mathrm{d}s$ is the total cumulative number of
  trips having entered by $t$, including initial trips $F(0) = \lambda(0)$. Adding $\lambda(0)$ to
  $F(\tau(\cdot))$ in Eqs. (25b)–(25c), (27b)–(27c) and to $F(t) - G(t)$ in Eqs. (25d), (27d)
  double-counts $\lambda(0)$ whenever $\lambda(0) > 0$ (as if $F(t)$ locally denoted only
  $\int_0^t f(s)\,\mathrm{d}s$).
- **Counterexample & amended theorems**:
  - `Papers.arxiv_2505_10014.counterexample_sec42_basicBathtub_double_lambda0`
    (`Counterexamples.lean`) constructs an NFD-closed basic bathtub solution with $\tilde B = 1$,
    $L = 1$, $V(\rho) = 2 - \rho$, $F(0) = \lambda(0) = 1$, $f = 1$, and $v = 1$, and verifies that
    all literal formulas in Eqs. (25b)–(25d) and Eqs. (27b)–(27d) fail at $t = z_0 = 3/2 > \tilde B$,
    $x = 1/2$ (and Eq. (25d) also fails for $z(t) \le \tilde B$ at $t = 1/2$).
  - `Papers.arxiv_2505_10014.basicBathtub_cumulFlow_eq`,
    `Papers.arxiv_2505_10014.basicBathtub_completedTrips_eq`,
    `Papers.arxiv_2505_10014.basicBathtub_activeTrips_eq`,
    `Papers.arxiv_2505_10014.basicBathtub_zx_cumulFlow_eq`,
    `Papers.arxiv_2505_10014.basicBathtub_zx_completedTrips_eq`, and
    `Papers.arxiv_2505_10014.basicBathtub_zx_activeTrips_eq` (`BasicBathtub.lean`) prove the
    exact piecewise identities consistent with $F(t) = F(0) + \int_0^t f(s)\,\mathrm{d}s$ and
    $\lambda(t) = F(t) - G(t)$.

## Source & Attribution

- **Title**: *Monotone three-dimensional surface and equivalent formulations of the generalized bathtub model*
- **Author(s)**: Wen-Long Jin, Irene Martinez
- **Copyright**: Copyright © 2025 Wen-Long Jin, Irene Martinez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.10014 (`arXiv:2505.10014v1`); arXiv physics.soc-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
