# Analysis of a nonlinear free boundary problem modeling the radial growth of two-layer tumors

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **arXiv:2501.04212v1** (`2025-01-07`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following six discrepancies were identified between compiled statements in `main.tex` (`arXiv:2501.04212v1`, dated `2025-01-07`) and what follows mathematically from the standing hypotheses `(A1)`–`(A3)`. Each entry includes a compiling Lean counterexample satisfying all standing assumptions of the paper together with the sharp amended theorem proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Consumption Rate in `(3.1)` During Proof of Theorem 3.1

- **Source location**: `arXiv:2501.04212v1`, Section 3, proof of Theorem 3.1, equation `(3.1)` (`main.tex:1389–1401`).
- **Compiled text**: For `\sigma_0 < \bar\sigma \le \sigma_Q`, the proof rewrites the first equation of `(1.1)` as `\Delta_r \sigma = f(\sigma)` for `0 < r < R(t)`.
- **Note**: Because `\sigma_0 < \sigma(r, t) \le \bar\sigma \le \sigma_Q` on `[0, R(t)]`, the Heaviside cutoff vanishes (`H(\sigma - \sigma_Q) = 0`), so the two-phase consumption rate in `(1.1)` evaluates to `h(\sigma)` rather than `f(\sigma)`. Whenever `h(\sigma) < f(\sigma)` on `(\sigma_0, \sigma_Q]` (for example under the linear model `(1.2)` with `f(s) = s` and `h(s) = s / 2`), the radial equation satisfies `\Delta_r \sigma = h(\sigma) \ne f(\sigma)`. Note that the remainder of the proof (`(3.2)` and `R(t) = R_0 e^{-\nu t / 3}`) uses `\sigma \le \sigma_Q` directly and is unaffected.
- **Counterexample**: [`ProliferatingShell.errata_thm3_1_eq3_1_counterexample`](Papers/arxiv_2501_04212/ProliferatingShell.lean) exhibits `f(s) = s`, `h(s) = s / 2`, `g(s) = s - 2`, `\sigma_0 = 0`, `\sigma_Q = 1`, `\tilde\sigma = 2`, `\nu = 1`, `\bar\sigma = 1`, `R = 1`, satisfying `(A1)`–`(A3)` and the unique elliptic profile `w` of `(1.1)`, for which `\Delta_r w(r) = h(w(r))` and `\Delta_r w(r) \ne f(w(r))` for all `r \in (0, 1)`.
- **Formalized statement**: [`ProliferatingShell.isEllipticNutrientProfile_iff_of_le`](Papers/arxiv_2501_04212/ProliferatingShell.lean) characterizes the spatial elliptic profile for `\sigma_0 < \bar\sigma \le \sigma_Q` as the unique solution to `IsQuiescentBVP h \sigma_0 \bar\sigma R` (with `\Delta_r w = h(w)`).

---

### 2. Upper Exponential Bound `(3.4)` in Theorem 3.1

- **Source location**: `arXiv:2501.04212v1`, Section 3, Theorem 3.1, equation `(3.4)` (`main.tex:1371–1379, 1409–1411`).
- **Compiled text**: Under `(A1)`–`(A3)` and `\bar\sigma > \sigma_0`, Theorem 3.1 asserts that the transient radius satisfies
  $$R_0 e^{-\nu t / 3} \le R(t) \le R_0 e^{g(\bar\sigma) t / 3} \qquad \text{for } t > 0.$$
- **Note**: When `\sigma_0 < \bar\sigma \le \sigma_Q`, the tumor is wholly quiescent (`\sigma(r, t) \le \sigma_Q`), so `(3.2)` gives `R(t) = R_0 e^{-\nu t / 3}`. Standing condition `(A3)` only requires `g(\sigma_Q) + \nu \ge 0`; since `g` is strictly increasing on `[\sigma_0, +\infty)`, any `\bar\sigma \in (\sigma_0, \sigma_Q)` with `g(\bar\sigma) + \nu < 0` gives `g(\bar\sigma) / 3 < -\nu / 3`, and therefore `R(t) = R_0 e^{-\nu t / 3} > R_0 e^{g(\bar\sigma) t / 3}` for all `t > 0`.
- **Counterexample**: [`TransientDynamics.errata_thm3_1_eq3_4_counterexample`](Papers/arxiv_2501_04212/TransientDynamics.lean) constructs `f(s) = s`, `h(s) = s / 2`, `g(s) = s - 2`, `\sigma_0 = 0`, `\sigma_Q = 1`, `\tilde\sigma = 2`, `\nu = 1`, `\bar\sigma = 1 / 2`, `R_0 = 1`, satisfying `(A1)`–`(A3)` and `IsTransientTumorSol`, for which `R_0 \exp(g(\bar\sigma) \cdot 1 / 3) < R(1)`.
- **Formalized statement**: [`TransientDynamics.thm3_1_upper_bound_repaired`](Papers/arxiv_2501_04212/TransientDynamics.lean) proves the unconditional bound `R(t) \le R_0 \exp(\max(-\nu / 3, g(\bar\sigma) / 3) t)` for all `t \ge 0`, and recovers the literal bound `R(t) \le R_0 \exp(g(\bar\sigma) t / 3)` whenever `0 \le g(\bar\sigma) + \nu` (in particular for all `\bar\sigma \ge \sigma_Q`).

---

### 3. Transition Endpoint `t = T` in Corollary 3.3(ii)

- **Source location**: `arXiv:2501.04212v1`, Section 3, Corollary 3.3(ii) (`main.tex:1489–1493, 1506–1508`).
- **Compiled text**: For `\bar\sigma > \sigma^*` and `0 < R_0 < R_c`, Corollary 3.3(ii) states that there exists `T > 0` such that the tumor is in the proliferating one-layer state (`0 < R(t) \le R_c`) for `0 < t < T` and in the proliferating-quiescent two-layer state (`R(t) > R_c`) for `t \ge T`.
- **Note**: Because `t \mapsto R(t)` is continuous on `[0, +\infty)`, having `R(t) \le R_c` on `(0, T)` forces `R(T) \le R_c` (in fact `R(T) = R_c`, where the quiescent core radius is `\rho(R_c) = 0`). Thus at the exact transition time `t = T`, the tumor is still in the one-layer proliferating state, and the strict two-layer regime `R(t) > R_c` holds on the open interval `(T, +\infty)` rather than `[T, +\infty)`.
- **Counterexample**: [`TransientDynamics.errata_cor3_3_ii_boundary_disproof`](Papers/arxiv_2501_04212/TransientDynamics.lean) proves this impossibility for any transient solution, and [`TransientDynamics.errata_cor3_3_ii_counterexample`](Papers/arxiv_2501_04212/TransientDynamics.lean) exhibits a concrete non-vacuous instance satisfying `(A1)`–`(A3)`, `\sigma^* < \bar\sigma`, and `0 < R_0 < R_c < R_s` (`f(s) = s`, `h(s) = s / 2`, `g(s) = s - 2`, `\sigma_0 = 0`, `\sigma_Q = 1`, `\tilde\sigma = 2`, `\nu = 1`, `\bar\sigma = \mathrm{shellSolZero}(f, 0, 1, 8)`, `R_c = 8`, `R_0 = 1`).
- **Formalized statement**: [`TransientDynamics.cor3_3_ii`](Papers/arxiv_2501_04212/TransientDynamics.lean) establishes existence and uniqueness of `T > 0` with `R(t) \in (0, R_c]` for `t \in [0, T)`, `R(T) = R_c`, and `R(t) > R_c` with `\rho(R(t)) > 0` for all `t \in (T, +\infty)`.

---

### 4. Boundary Behavior of `(4.8)` at `R = R_c`

- **Source location**: `arXiv:2501.04212v1`, Section 4, equation `(4.8)` (`main.tex:1696–1699`).
- **Compiled text**: Equation `(4.8)` states `\partial \rho / \partial R > 0` and `\partial \rho / \partial K > 0` for `R \ge R_c` and `0 \le K < f(\hat\sigma) / 3`.
- **Note**: At `R = R_c`, equation `(4.9)` gives `\rho(R_c, K) = 0` identically in `K \in [0, f(\hat\sigma) / 3)`, so `\partial \rho / \partial K (R_c, K) = 0` rather than `> 0`. Moreover, for any `K \in [0, f(\hat\sigma) / 3)`, since `R(\rho, K) - R_c = O(\rho^2)` as `\rho \to 0^+`, the right difference quotient `(\rho(R, K) - \rho(R_c, K)) / (R - R_c)` diverges to `+\infty` as `R \to R_c^+`, so `R \mapsto \rho(R, K)` is not right-differentiable at `R = R_c`. Both strict derivative inequalities hold for `R > R_c` and `0 \le K < f(\hat\sigma) / 3` (taking the right-hand `K`-derivative at `K = 0`).
- **Counterexample**: [`AuxShootingVariation.deriv_auxCoreRadius_K_at_criticalRadius`](Papers/arxiv_2501_04212/AuxShootingVariation.lean) and [`AuxShootingVariation.not_differentiableWithinAt_auxCoreRadius_criticalRadius`](Papers/arxiv_2501_04212/AuxShootingVariation.lean) establish both failures at `R = R_c` in general, and [`AuxShootingVariation.errata_eq4_8_counterexample`](Papers/arxiv_2501_04212/AuxShootingVariation.lean) provides a concrete non-vacuous witness satisfying `(A1)`–`(A3)` and `\sigma^* < \bar\sigma`.
- **Formalized statement**: [`AuxShootingVariation.auxCoreRadius_deriv_R_and_K_pos`](Papers/arxiv_2501_04212/AuxShootingVariation.lean) proves `C¹` differentiability with `\partial_R \rho > 0` and `\partial_K^+ \rho > 0` (`\partial_K \rho > 0` for `K > 0`) on `(R_c, +\infty) \times [0, f(\hat\sigma) / 3)`.

---

### 5. Boundary Derivatives `(4.12)`, `(4.15)`, and `(4.20)` at `K = 0`

- **Source location**: `arXiv:2501.04212v1`, Section 4, Lemma 4.2 (`(4.12)`), proof equations `(4.15)`–`(4.16)`, and `(4.20)` (`main.tex:1737–1741, 1784–1796, 1824–1826`).
- **Compiled text**: Lemma 4.2 asserts `\partial_K F(R, K) < 0` for `R > R_c` and `0 \le K < f(\hat\sigma) / 3`, deriving `(4.15)` (`\partial_K \mathcal{U}(s, R, K) < 0` on `(\eta, 1)`) and `(4.16)`; `(4.20)` then states `dR_s / dK < 0` on `0 \le K < f(\hat\sigma) / 3`.
- **Note**: At `K = 0`, the boundary values in `(4.14)` specialize to `v(\eta) = -0 \cdot R^2 \eta \zeta = 0` and `v(1) = 0`. By uniqueness for the homogeneous linear BVP `(4.14)`, `v(s) = \partial_K^+ \mathcal{U}(s, R, 0) = 0` identically for all `s \in [\eta, 1]` rather than `v(s) < 0`. Substituting into `(4.16)` yields
  $$\partial_K^+ F(R, 0) = -(g(\hat\sigma) + \nu)\,\eta(R, 0)^2\,\partial_K^+ \eta(R, 0) = -\frac{(g(\hat\sigma) + \nu)\,\eta(R, 0)^3}{f(\hat\sigma)},$$
  and consequently
  $$(R_s)_+'(0) = \frac{(g(\hat\sigma) + \nu)\,\eta(R_{\mathrm{nec}}, 0)^3}{f(\hat\sigma)\,\partial_R F(R_{\mathrm{nec}}, 0)}.$$
  Under standing hypothesis `(A3)` (`g(\hat\sigma) + \nu \ge 0` with `\hat\sigma = \sigma_Q`), the boundary equality `g(\hat\sigma) + \nu = 0` is permitted and forces `\partial_K^+ F(R, 0) = 0` and `(R_s)_+'(0) = 0`. Both strict inequalities hold on the entire interior `0 < K < f(\hat\sigma) / 3`, and at `K = 0` if and only if `g(\hat\sigma) + \nu > 0`. Regardless of whether `g(\hat\sigma) + \nu = 0`, `K \mapsto F(R, K)` and `K \mapsto R_s(K)` remain strictly decreasing on `[0, f(\hat\sigma) / 3)`.
- **Counterexample**: [`AuxGrowth.errata_lem4_2_counterexample`](Papers/arxiv_2501_04212/AuxGrowth.lean) and [`AuxStationary.errata_eq4_20_counterexample`](Papers/arxiv_2501_04212/AuxStationary.lean) instantiate `f(s) = s`, `h(s) = s / 2`, `g(s) = s - 2`, `\sigma_0 = 0`, `\hat\sigma = 1`, `\tilde\sigma = 2`, `\nu = 1`, `\bar\sigma = \mathrm{shellSolZero}(f, 0, 1, 8)`, and `R = 9 > R_c = 8` (satisfying `(A1)`–`(A3)`, `\sigma^* < \bar\sigma`, and `g(\hat\sigma) + \nu = 0`), proving `\partial_K^+ F(9, 0) = 0` and `(R_s)_+'(0) = 0`.
- **Formalized statement**: [`AuxKVariation.aux_K_variation`](Papers/arxiv_2501_04212/AuxKVariation.lean) gives `v \equiv 0` on `[\eta, 1]` at `K = 0` and `v < 0` on `(\eta, 1)` for `K > 0`; [`AuxGrowth.lem4_2`](Papers/arxiv_2501_04212/AuxGrowth.lean) establishes strict decrease of `K \mapsto F(R, K)` on `[0, f(\hat\sigma) / 3)`, `\partial_K F(R, K) < 0` for `K > 0`, the exact formula for `\partial_K^+ F(R, 0)`, and `\partial_K^+ F(R, 0) < 0` under `0 < g(\hat\sigma) + \nu`; and [`AuxStationary.eq4_20`](Papers/arxiv_2501_04212/AuxStationary.lean) alongside [`AuxStationary.strictAntiOn_auxStationaryRadius`](Papers/arxiv_2501_04212/AuxStationary.lean) proves the matching sharp statements for `R_s(K)`.

---

### 6. Monotonicity in `K` at `\rho = 0` in Lemma 4.1(ii)

- **Source location**: `arXiv:2501.04212v1`, Section 4, Lemma 4.1(ii) (`main.tex:1594, 1602–1603`; see also `main.tex:1671, 1674`).
- **Compiled text**: Lemma 4.1 quantifies over `"\rho \ge 0"` and `"0 \le K < (1 / 3) f(\hat\sigma)"`, stating in `(ii)` that `\sigma(r, \rho, K)` is strictly increasing in `K` and `R(\rho, K)` is strictly decreasing in `K`.
- **Note**: At `\rho = 0`, the inner boundary condition of `(4.3)` reduces to `\sigma'(0) = K \cdot 0 = 0`, independent of `K`. Consequently, for all `K \ge 0`, `\sigma(\cdot, 0, K)` coincides with the `\rho = 0` Cauchy profile (`shellSolZero`) and `R(0, K) = R_c` (`auxRadius_zero_const_K`) identically in `K`, so neither strict monotonicity of `\sigma(r, 0, K)` nor strict decrease of `R(0, K)` holds at `\rho = 0`. Both strict monotonicities in Lemma 4.1(ii) hold on `\rho > 0`.
- **Counterexample**: [`ShootingInverse.errata_lem4_1_ii_disproof`](Papers/arxiv_2501_04212/ShootingInverse.lean) proves equality `σ(r, 0, K_1) = σ(r, 0, K_2)` and `R(0, K_1) = R(0, K_2) = R_c` in general for `0 \le K_1 < K_2`, and [`ShootingInverse.errata_lem4_1_ii_counterexample`](Papers/arxiv_2501_04212/ShootingInverse.lean) instantiates a concrete linear-prototype witness (`f(s) = s`, `h(s) = s / 2`, `g(s) = s - 2`, `\sigma_0 = 0`, `\hat\sigma = 1`, `\tilde\sigma = 2`, `\nu = 2`, `\bar\sigma = 2`, `\rho = 0`, `K_1 = 0`, `K_2 = 1 / 6`) satisfying `(A1)`–`(A3)` and `IsAuxShootingSol` at both `K_1` and `K_2`.
- **Formalized statement**: [`ShootingInverse.lem4_1_ii`](Papers/arxiv_2501_04212/ShootingInverse.lean) proves the sharp statement (`\partial_K` strict increase of `\sigma` for `r > \rho` and strict decrease of `R`) for all `\rho > 0` (and for all `0 \le K_1 < K_2`), while [`ShootingInverse.auxRadius_zero_const_K`](Papers/arxiv_2501_04212/ShootingInverse.lean) records `R(0, K) = R_c` at `\rho = 0`.

## Source & Attribution

- **Title**: *Analysis of a nonlinear free boundary problem modeling the radial growth of two-layer tumors*
- **Author(s)**: Junde Wu, Hao Xu, Yuehong Zhuang
- **Copyright**: Copyright © 2025 Junde Wu, Hao Xu, Yuehong Zhuang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.04212 (`arXiv:2501.04212v1`); arXiv math.AP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Coverage

- **Formalized version**: `arXiv:2501.04212v1` (`main.tex`).
- **Namespace**: Every declaration, definition, lemma, and theorem lies strictly inside `namespace Papers.arxiv_2501_04212` and is exported through [`Papers/arxiv_2501_04212.lean`](Papers/arxiv_2501_04212/).
- **Coverage**: All compiled definitions, standing hypotheses `(A1)`–`(A3)`, free boundary problem formulations `(1.1)`, `(1.2)`, `(2.1)`–`(2.7)`, `(4.1)`, `(4.3)`, Lemmas `2.1`–`2.4`, Theorems `2.5`, `3.1`, `3.2`, `4.3`, Propositions `2.6`–`2.7`, Corollary `3.3`, Lemmas `4.1`–`4.2`, Remark `2.8`, and Remark `4.4` are formalized. Six minor boundary/typographical discrepancies discovered in `arXiv:2501.04212v1` are documented with compiling counterexamples and sharp amended theorems in `## Formalization Notes`.
- **Upstream reuse**: Built on canonical `Mathlib` calculus, ODE, and measure-theory APIs together with `TauCeti.Analysis.ODE.{GlobalSolution, InitialCondition, Gronwall.Interior}`, `PaperLib.Analysis.ODE.{NonautonomousFlow, AutonomousFlow, PeanoDissipative}`, and `PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz`.

## Module Map

| Module | Lines | Mathematical Content |
|:--- | ---: |:--- |
| [`Defs.lean`](Papers/arxiv_2501_04212/Defs.lean) | 699 | `(A1)`–`(A3)`, `heaviside`, `radialLaplacian`, BVP/IVP/transient/necrotic predicates, 1D radial comparison principles, linear prototypes `(1.2)` |
| [`RadialVolterra.lean`](Papers/arxiv_2501_04212/RadialVolterra.lean) | 564 | Non-singular radial Volterra Picard solver, `hExt`, Bielecki stability |
| [`QuiescentCore.lean`](Papers/arxiv_2501_04212/QuiescentCore.lean) | 873 | Quiescent-core profile `V(r, ρ)`, existence/uniqueness, `V_r > 0`, `V_{rr} > 0`, strict convexity (`Lemma 2.1`) |
| [`QuiescentVariation.lean`](Papers/arxiv_2501_04212/QuiescentVariation.lean) | 814 | Linearized shooting sensitivity `Y(r, a)`, `C¹` `a(ρ)`, `V_ρ < 0`, joint continuity (`Lemma 2.1(ii)`) |
| [`QuiescentFlux.lean`](Papers/arxiv_2501_04212/QuiescentFlux.lean) | 1183 | Interface flux `Φ(ρ)`, integral identity `(2.4)`, `(2.3-)`, `Φ'(ρ) > 0`, `Φ ∈ C¹([0, +∞))` (`Lemma 2.1(iii)`) |
| [`ShellExt.lean`](Papers/arxiv_2501_04212/ShellExt.lean) | 642 | `IsConsumptionRate`, global `C¹` Lipschitz extension `fExt`, `ρ = 0` Volterra contraction |
| [`ShellZero.lean`](Papers/arxiv_2501_04212/ShellZero.lean) | 830 | Canonical `ρ = 0` proliferating Cauchy solution `shellSolZero` |
| [`CriticalRadius.lean`](Papers/arxiv_2501_04212/CriticalRadius.lean) | 410 | Even `C²` regularity of `shellSolZero` and critical radius `R_c(σ̄)` |
| [`AuxShooting.lean`](Papers/arxiv_2501_04212/AuxShooting.lean) | 1267 | Unified two-parameter `shellIVP` / `shellFlow`, flux comparison, joint `C¹` parameter regularity |
| [`GeneralShooting.lean`](Papers/arxiv_2501_04212/GeneralShooting.lean) | 562 | `ρ → 0⁺` convergence at `O(ρ²)`, general `shootRadius`, implicit-function `C¹` regularity |
| [`ShootingInverse.lean`](Papers/arxiv_2501_04212/ShootingInverse.lean) | 627 | Inverse core radius `shootCoreRadius`, `shootEta`, `shootEta → 1`, `Lemma 4.1` (`(4.6)`–`(4.9)`), and `Erratum 6` (`ρ = 0`) |
| [`ShootingVariation.lean`](Papers/arxiv_2501_04212/ShootingVariation.lean) | 675 | Moving-boundary Leibniz identities and unified rescaled `R`-variation (`(2.8)`–`(2.9)`, `(4.17)`) |
| [`ProliferatingShell.lean`](Papers/arxiv_2501_04212/ProliferatingShell.lean) | 798 | `proliferatingProfile`, `Lemma 2.2`, `twoLayerProfile`, elliptic uniqueness/characterization, `Erratum 1` (`(3.1)`) counterexample, necrotic characterization |
| [`OneLayerThreshold.lean`](Papers/arxiv_2501_04212/OneLayerThreshold.lean) | 799 | `criticalGrowthFunc` `ℱ(σ̄)`, `criticalNutrient` `σ^*`, `Remark 2.8` (`σ̄_g < σ^*`), `oneLayerProfile`, `oneLayerGrowthFunc` (`(2.14)`–`(2.19)`) |
| [`TwoLayerShooting.lean`](Papers/arxiv_2501_04212/TwoLayerShooting.lean) | 617 | `twoLayerRadius`, `twoLayerCoreRadius`, `twoLayerEta`, `twoLayerScaledProfile`, and `Lemma 2.3` |
| [`TwoLayerGrowth.lean`](Papers/arxiv_2501_04212/TwoLayerGrowth.lean) | 697 | `twoLayerGrowthFunc` `F₂(R)`, `(2.10)`–`(2.13)`, `O(R - R_c)` regularity, and `Lemma 2.4` |
| [`StationarySolutions.lean`](Papers/arxiv_2501_04212/StationarySolutions.lean) | 1485 | Unified growth functional `tumorGrowthFunc` `F(R)`, `stationaryRadius` `R_s`, one-layer characterization, `Theorem 2.5`, and `tumorGrowthFunc_linear_at_criticalRadius` |
| [`RadiusBounds.lean`](Papers/arxiv_2501_04212/RadiusBounds.lean) | 904 | Critical/stationary `R²` lower bounds, `Propositions 2.6`–`2.7`, linear `β` identity, and concrete linear witnesses |
| [`TransientDynamics.lean`](Papers/arxiv_2501_04212/TransientDynamics.lean) | 1490 | `Theorem 3.1`, `Erratum 2` (`(3.4)`), `Theorem 3.2`, exponential convergence, `Corollary 3.3`, and `Erratum 3` |
| [`AuxShootingVariation.lean`](Papers/arxiv_2501_04212/AuxShootingVariation.lean) | 1098 | Auxiliary shooting `R`-variation, joint `(R, K)` `C¹` regularity, `Erratum 4` (`(4.8)` at `R = R_c`), and repaired `∂_R ρ > 0, ∂_K ρ > 0` |
| [`AuxKVariation.lean`](Papers/arxiv_2501_04212/AuxKVariation.lean) | 943 | Rescaled auxiliary BVP `(4.13)`, linearized `K`-variation `(4.14)`–`(4.15)` (with `K = 0` correction), strict monotonicity of `ρ, η` in `K` |
| [`AuxGrowth.lean`](Papers/arxiv_2501_04212/AuxGrowth.lean) | 1401 | `auxGrowthFunc` `F(R, K)`, `Lemma 4.2` (`(4.12)` in sharp form), and `Erratum 5` counterexample at `K = 0` |
| [`AuxStationary.lean`](Papers/arxiv_2501_04212/AuxStationary.lean) | 849 | `auxStationaryRadius` `R_s(K)`, `(4.20)` + `Erratum 5` counterexample, necrotic stationary uniqueness, `(4.21)`–`(4.22)` |
| [`NecroticLimit.lean`](Papers/arxiv_2501_04212/NecroticLimit.lean) | 377 | `quiescentProfile_sub_ge_bound`, auxiliary identification, non-vacuity `exists_conditionA1_quiescentNorm_lt`, `R_s(K) < R_{s,h} < R_{nec}`, and `Theorem 4.3` |
| [`LinearCore.lean`](Papers/arxiv_2501_04212/LinearCore.lean) | 769 | Hyperbolic `cothMul`, linear `shellSolZero`, critical radius `sinh R_c / R_c = σ̄ / σ̂`, explicit profiles `(4.24)` and `(4.29)` |
| [`LinearInterface.lean`](Papers/arxiv_2501_04212/LinearInterface.lean) | 466 | Linear interface relation `L(ρ, R, λ) = 0` (`(4.25)`, `(4.30)`), partial derivative signs, and `(dandiao)` |
| [`LinearRemark.lean`](Papers/arxiv_2501_04212/LinearRemark.lean) | 949 | Linear growth functional `(4.27)`/`(4.30)`, `(dandiao2)`, `λ → 0⁺` convergence `(4.31)`, and concrete linear witness (`Remark 4.4`) |

## Main Theorem Index

All symbols are inside `namespace Papers.arxiv_2501_04212`.

| Paper Result (`arXiv:2501.04212v1`) | Lean Declaration(s) | Notes |
|:--- |:--- |:--- |
| `(A1)`–`(A3)`, `(1.1)`, `(1.2)`, `(2.1)`–`(2.7)`, `(4.1)`, `(4.3)` | `ConditionA1`, `ConditionA2`, `ConditionA3`, `IsTransientTumorSol`, `IsTwoLayerStationarySol`, `IsOneLayerStationarySol`, `IsQuiescentBVP`, `IsProliferatingIVP`, `IsScaledTwoLayerBVP`, `IsNecroticStationarySol`, `IsAuxShootingSol`, `linearConsumption`, `linearProliferation` | Canonical definitions in [`Defs.lean`](Papers/arxiv_2501_04212/Defs.lean); linear witnesses `conditionA1_linear`, `conditionA2_linear`, `conditionA3_linear` |
| `Lemma 2.1` (`(2.3)`, `(2.3-)`, `(2.4)`) | `lem2_1_existsUnique`, `strictMonoOn_quiescentProfile_r`, `strictConvexOn_quiescentProfile`, `strictAntiOn_quiescentProfile_rho`, `quiescentFlux_pos`, `quiescentFlux_lt`, `strictMonoOn_quiescentFlux`, `contDiffOn_quiescentFlux` | Across [`QuiescentCore.lean`](Papers/arxiv_2501_04212/QuiescentCore.lean), [`QuiescentVariation.lean`](Papers/arxiv_2501_04212/QuiescentVariation.lean), [`QuiescentFlux.lean`](Papers/arxiv_2501_04212/QuiescentFlux.lean) |
| `Lemma 2.2` (`(2.5)`) | `lem2_2_existsUnique`, `lem2_2_i`, `lem2_2_ii`, `lem2_2_iii` | Plus `isTwoLayerStationarySol_iff` and `isNecroticStationarySol_iff` in [`ProliferatingShell.lean`](Papers/arxiv_2501_04212/ProliferatingShell.lean) |
| `Lemma 2.3` (`(2.7)`–`(2.9)`) | `lem2_3_existsUnique`, `lem2_3_i`, `lem2_3_ii`, `lem2_3_iii` | In [`TwoLayerShooting.lean`](Papers/arxiv_2501_04212/TwoLayerShooting.lean) |
| `Lemma 2.4` (`(2.10)`–`(2.16)`) | `lem2_4`, `sigmaTilde_lt_criticalNutrient`, `criticalGrowthFunc_criticalNutrient`, `tendsto_twoLayerGrowthFunc_atTop` | In [`OneLayerThreshold.lean`](Papers/arxiv_2501_04212/OneLayerThreshold.lean) and [`TwoLayerGrowth.lean`](Papers/arxiv_2501_04212/TwoLayerGrowth.lean) |
| `Theorem 2.5` (`(2.18)`–`(2.19)`) | `thm2_5`, `oneLayerStationarySol_iff`, `deriv_oneLayerGrowthFunc_neg`, `tendsto_oneLayerGrowthFunc_zero_right` | Complete three-regime classification in [`StationarySolutions.lean`](Papers/arxiv_2501_04212/StationarySolutions.lean) |
| `Proposition 2.6` (`(2.26)`–`(2.28)`) | `prop2_6`, `linear_beta_eq`, `prop2_6_linear_witness` | In [`RadiusBounds.lean`](Papers/arxiv_2501_04212/RadiusBounds.lean) |
| `Proposition 2.7` (`(2.31)`–`(2.32)`) | `prop2_7`, `criticalRadius_sq_lower_bound`, `stationaryRadius_sq_lower_bound`, `prop2_7_linear_witness` | In [`RadiusBounds.lean`](Papers/arxiv_2501_04212/RadiusBounds.lean) |
| `Remark 2.8` (`main.tex:1333–1349`) | `convexGrowthIntegral`, `convexLowerBound`, `sigmaTilde_lt_convexLowerBound`, `convexLowerBound_lt_criticalNutrient` | Convexity lower bound `σ̄_g < σ^*` in [`OneLayerThreshold.lean`](Papers/arxiv_2501_04212/OneLayerThreshold.lean) |
| `Theorem 3.1` (`(3.1)`–`(3.4)`) | `thm3_1`, `thm3_1_upper_bound_repaired`, `isEllipticNutrientProfile_iff_of_le` | See `Erratum 1` (`(3.1)`) and `Erratum 2` (`(3.4)`) in `## Formalization Notes` |
| `Theorem 3.2` | `thm3_2`, `thm3_2_exponential_convergence` | Global asymptotic stability (`σ̄ ≤ σ̃`, `σ̃ < σ̄ ≤ σ^*`, `σ^* < σ̄`) and exponential convergence (`σ̃ < σ̄`) |
| `Corollary 3.3` | `cor3_3_i`, `cor3_3_ii` | See `Erratum 3` for the `t = T` boundary repair in part `(ii)` |
| `Lemma 4.1` (`(4.3)`, `(4.6)`–`(4.9)`) | `lem4_1_existsUnique`, `lem4_1_i`, `lem4_1_ii`, `lem4_1_iii`, `auxRadius_zero_const_K`, `tendsto_auxProfile_and_auxRadius_K_zero`, `tendsto_auxRadius_rho_zero`, `auxCoreRadius_props`, `auxCoreRadius_deriv_R_and_K_pos` | See `Erratum 4` (`(4.8)` at `R = R_c`) and `Erratum 6` (`Lemma 4.1(ii)` at `ρ = 0`) in `## Formalization Notes` |
| `Lemma 4.2` (`(4.10)`–`(4.18)`) | `lem4_2`, `aux_K_variation`, `derivWithin_auxGrowthFunc_K_zero`, `strictAntiOn_auxGrowthFunc_K` | See `Erratum 5` for `(4.12)` and `(4.15)` at `K = 0` |
| `Theorem 4.3` (`(4.1)`, `(4.20)`–`(4.22)`) | `thm4_3`, `eq4_20`, `necroticStationary_existsUnique`, `tendsto_auxGrowthFunc_K_zero`, `tendsto_auxStationaryRadius_K_zero`, `tendsto_auxStationaryCoreRadius_K_zero`, `tendsto_auxStationaryProfile_K_zero`, `stationaryRadius_sandwich`, `exists_conditionA1_quiescentNorm_lt` | See `Erratum 5` for `(4.20)` at `K = 0` |
| `Remark 4.4` (`main.tex:1921–2020`, `(fhg)`, `(dandiao)`, `(dandiao2)`) | `linear_shellSolZero_eq`, `linear_criticalRadius_eq`, `linear_layerProfile_eq`, `linearInterfaceL_eq_zero_iff`, `dandiao_eq`, `linearGrowthF_eq_expr`, `linearStationaryRadius_root`, `dandiao2_eq`, `remark4_4_tendsto_zero`, `remark4_4_linear_witness` | Across [`LinearCore.lean`](Papers/arxiv_2501_04212/LinearCore.lean), [`LinearInterface.lean`](Papers/arxiv_2501_04212/LinearInterface.lean), and [`LinearRemark.lean`](Papers/arxiv_2501_04212/LinearRemark.lean) |
