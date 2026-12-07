# A Conceptual Model for Growth by Capital–Education Investments (`arXiv:2512.08594v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ferdinand Verhulst, *A conceptual model for growth by Capital-Education investments* (`arXiv:2512.08594v1`, `Econmodel.tex`, 2025-12-09).

## Formalization Notes

Source: Ferdinand Verhulst, *A conceptual model for growth by Capital-Education investments*, `arXiv:2512.08594v1` (`Econmodel.tex`, 2025-12-09).

All analytical stability, comparative-statics, and consumption-control conclusions of `arXiv:2512.08594v1` hold under standard Lean axioms. Below we record three minor numerical or condition-level discrepancies in the compiled text of `Econmodel.tex`, together with compiling genuine-carrier disproofs and adjusted formulations in `namespace Papers.arxiv_2512_08594`.

---

### 1. Decimal-Point Shift in Figure 1 Equilibrium Capital Coordinate

- **Compiled location**: Section 2, Figure 1 caption (`\label{fig1}`, `Econmodel.tex`, lines 210–213).
- **Source statement**: For the benchmark parameters $s_r = 0.1$, $\delta_r = 0.25$, $s_k = 0.4$, $\delta_k = 0.15$, $\alpha = 0.2$, $\beta = 0.35$, the caption states *"Stable equilibrium at $(K, E) = (0.38, 0.57)$."*
- **Mathematical note**: At these benchmark parameters, $(1 - \alpha - \beta)^{-1} = 20/9$, $s_r / \delta_r = 2/5$, and $s_k / \delta_k = 8/3$, yielding exact interior equilibrium powers
  $$K_0^9 = \left(\frac{2}{5}\right)^4 \left(\frac{8}{3}\right)^{16}, \qquad E_0^9 = \left(\frac{2}{5}\right)^{13} \left(\frac{8}{3}\right)^7,$$
  so $K_0 \approx 3.8055 \in (3.80, 3.81)$ and $E_0 \approx 0.5708 \in (0.57, 0.58)$. Thus $0.38$ in the caption reflects a single-digit decimal shift from $3.81$ ($3.8055$).
- **Genuine-carrier counterexample**: `Papers.arxiv_2512_08594.benchmark_standing_and_not_isBasicEquilibrium_captionPoint` (`EducationEffectiveness.lean`) verifies all standing parameter and positive-quadrant conditions and proves `¬ IsBasicEquilibrium benchmarkAlpha benchmarkBeta benchmarkSK benchmarkDeltaK benchmarkSR benchmarkDeltaR (38 / 100, 57 / 100)`.
- **Formalization**: `Papers.arxiv_2512_08594.equilCapital_benchmark_bounds` (`380 / 100 < K₀ < 381 / 100`) and `Papers.arxiv_2512_08594.equilEducation_benchmark_bounds` (`57 / 100 < E₀ < 58 / 100`) in `EducationEffectiveness.lean`, together with uniqueness `Papers.arxiv_2512_08594.isBasicEquilibrium_and_mem_posQuadrant_iff` in `BasicModel.lean`.

---

### 2. Initial vs. Trajectory Condition for Monotonicity in the Education Elasticity $\alpha$

- **Compiled location**: Subsection 2.1 (*The effectiveness of education*, `Econmodel.tex`, lines 349–352).
- **Source statement**: *"One could also use the elasticity coefficient $\alpha$ but then, because of the fractal exponent near zero, one has to choose the other parameters such that initially $dY/d\alpha > 0$; with such a choice growth of $Y(t)$ with $\alpha$ is guaranteed."*
- **Mathematical note**: At fixed positive inputs $(E, K)$, $\frac{\partial Y}{\partial \alpha} = (\log E)\, E^\alpha K^\beta$ is positive at $t = 0$ if and only if $E(0) > 1$, which depends only on the initial state $E(0)$ rather than the rate parameters $(s_k, \delta_k, s_r, \delta_r)$. If $E(0) > 1$ holds initially while the rate parameters place the asymptotic equilibrium education stock in $E_0 < 1$ (as occurs at the benchmark rates $s_k = 0.4, \delta_k = 0.15, s_r = 0.1, \delta_r = 0.25, \beta = 0.35$, where $E_0 \approx 0.5708 < 1$), trajectories enter $\{E < 1\}$ and long-run National Product decreases with $\alpha$. Choosing the rate parameters and initial state so that $E(t) > 1$ is maintained along the lower-$\alpha$ trajectory (and $E_0 > 1$ at equilibrium) restores strict growth of $Y(t)$ with $\alpha$ for all $t \ge 0$.
- **Genuine-carrier counterexample**: `Papers.arxiv_2512_08594.exists_trajectories_alpha_reversal_of_init_gt_one` (`EducationEffectiveness.lean`) exhibits the benchmark rate parameters and initial state $(K(0), E(0)) = (4, 2) \in \mathrm{posQuadrant}$, proving `0 < deriv (fun a ↦ cobbDouglasOutput a benchmarkBeta 2 4) benchmarkAlpha` while the unique global forward trajectories $\gamma_1, \gamma_2$ for $\alpha_1 = 1/5 < \alpha_2 = 1/4$ satisfy $Y_{\alpha_2}(t) < Y_{\alpha_1}(t)$ for all sufficiently large $t \ge T$.
- **Formalization**: `Papers.arxiv_2512_08594.cobbDouglasOutput_lt_of_alpha_lt_along_trajectory` (with concrete non-vacuous instantiation `Papers.arxiv_2512_08594.exists_trajectories_output_lt_of_alpha_lt`) proves $Y_{\alpha_1}(t) < Y_{\alpha_2}(t)$ for all $t \ge 0$ whenever $1 < E_1(t)$ along the trajectory, and `Papers.arxiv_2512_08594.deriv_equilOutput_alpha_pos_iff` proves $\frac{dY_0}{d\alpha} > 0 \iff E_0 > 1$.

---

### 3. Finite-Window Simulation Values vs. Asymptotic Limits at $p = 0.55$

- **Compiled location**: Section 3 (*Controlling consumption*, `Econmodel.tex`, lines 510–511).
- **Source statement**: For the controlled system `\eqref{sys2}` at the benchmark parameters ($s_k = 0.4$, $\delta_k = 0.15$, $\delta_r = 0.25$, $\alpha = 0.2$, $\beta = 0.35$), lines 510–511 state *"If $p = 0.55$ we have that $Y(t) \rightarrow 1.2$ and $C(t) \rightarrow 0.66$ so trying a control aiming at higher consumption as part of the National Product may in fact reduce consumption."*
- **Mathematical note**: At $p = 0.55 = 11/20$, the equilibrium education investment share is $s_r = 1 - s_k - p = 0.05 = 1/20 > 0$, so convergence along the slow mode is gradual and the plotted finite integration window in Figure 5 reaches roughly $Y \approx 1.2$ ($C \approx 0.66$) before full relaxation. As $t \to +\infty$, however, the unique positive controlled equilibrium satisfies
  $$Y_0(0.55) = \left(\left(\frac{1}{5}\right)^4 \left(\frac{8}{3}\right)^7\right)^{1/9} \approx 1.0487 \in (1.04, 1.05), \qquad C_0(0.55) = 0.55\, Y_0(0.55) \approx 0.5768 \in (0.57, 0.58).$$
  This exact asymptotic limit strengthens the author's qualitative economic conclusion that raising the target consumption fraction to $p = 0.55$ reduces long-run real consumption below both $C_0(0.47) \in (0.75, 0.76)$ and $C_0(0.40) \in (0.77, 0.78)$.
- **Genuine-carrier counterexample**: `Papers.arxiv_2512_08594.exists_trajectory_benchmark_eleven_twentieths_not_tendsto` and `Papers.arxiv_2512_08594.not_tendsto_benchmark_eleven_twentieths_claimed_limits` (`ConsumptionControl.lean`) construct a smooth non-stationary trajectory $u(t)$ of `controlledField` in `posStateDomain` with $u_2(t) \in (0, 1)$ converging to `controlledEquilState` at $p = 11/20$, and prove that neither $Y(t) \to 12/10$ nor $C(t) \to 66/100$ holds as $t \to +\infty$.
- **Formalization**: `Papers.arxiv_2512_08594.benchmarkControlledEquil_eleven_twentieths_bounds` (`Y₀(11/20) ∈ (104/100, 105/100)` and `C₀(11/20) ∈ (57/100, 58/100)`) and `Papers.arxiv_2512_08594.benchmarkControlledEquilConsumption_reversal` (`C₀(11/20) < C₀(47/100) < C₀(2/5)`) in `ConsumptionControl.lean`.

## Source & Attribution

- **Title**: *A conceptual model for growth by Capital-Education investments*
- **Author(s)**: Ferdinand Verhulst (Mathematisch Instituut, Utrecht University)
- **Copyright**: Copyright © 2025 Ferdinand Verhulst (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.08594 (`arXiv:2512.08594v1`, 2025-12-09); arXiv `math.DS` (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. Mathematical statements, comparative statics, dynamical stability arguments, and rational benchmark bounds have been translated into and proved in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2512_08594` and are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproved conjecture hypotheses.

- **Analytical and dynamical results formalized**: Every model equation, accounting identity, invariant manifold, interior and boundary equilibrium characterization, AK balanced-growth regime ($\alpha + \beta = 1$), Fréchet Jacobian linearization, eigenvalue and Hurwitz stability classification, saddle instability ($\alpha + \beta > 1$), local and global forward asymptotic stability ($0 < \alpha, \beta$ with $\alpha + \beta < 1$), comparative statics in $s_r$, $\delta_r$, and $\alpha$, 3D NE9 structural properties and modulated positive-quadrant compact trapping, 3D consumption-controlled local exponential stability, output tipping share, consumption-maximizing target share, Phelps Golden Rule comparison, and exact two-decimal rational enclosures for the paper's equilibrium benchmarks.
- **Numerical simulation boundary**: The paper illustrates finite-time transient trajectories using Matcont `ode78` plots (Figures 1–6), a 200-timestep snapshot table, and a numerical finite-time integration estimate $A(100) \approx 0.14$ for the chaotic NE9 coordinate $x(t)$. We formalize the exact governing ODEs, maximal/global forward flow properties, time-average identities, and tight rational enclosures for the exact asymptotic equilibria ($t \to +\infty$), without re-implementing floating-point Runge–Kutta integration tables. See `## Formalization Notes` for three minor discrepancies noted during formalization.

## Module Structure

| Module | Contents | Source (`Econmodel.tex`) |
|:--- |:--- |:--- |
| [`Papers/arxiv_2512_08594/Defs.lean`](Papers/arxiv_2512_08594/Defs.lean) | Cobb–Douglas production `cobbDouglasOutput`, investments & residual consumption, `basicField`, `equilPoint`, `basicJacobianMatrix`, `modulatedBasicField`, `ne9Field`, `timeAverage`, `controlledField`, `controlledEquilState`, `controlledJacobianMatrix`, benchmark parameters | §§1.1, 2, 2.2, 3 |
| [`Papers/arxiv_2512_08594/BasicModel.lean`](Papers/arxiv_2512_08594/BasicModel.lean) | Strict concavity & sublinear scaling, equal-decay invariant manifold `equalDecayManifold`, interior/boundary equilibrium uniqueness, AK knife-edge & exponential balanced-growth rays, Fréchet derivative & planar divergence, saddle instability (`1 < α + β`), stable-node roots, coupled Bernoulli barriers, and global asymptotic stability on `posQuadrant` (`α + β < 1`) | §2 (lines 179–320) |
| [`Papers/arxiv_2512_08594/EducationEffectiveness.lean`](Papers/arxiv_2512_08594/EducationEffectiveness.lean) | Strict monotonicity in $s_r$ and strict antitonicity in $\delta_r$, elasticity derivatives $dY/d\alpha$ and $dY_0/d\alpha$, trajectory growth in $\alpha$ when $1 < E(t)$ vs. asymptotic reversal when $E_0 < 1$, exact ninth-power benchmark formulas, and two-decimal enclosures for Figure 1 and Eq. `\eqref{effectdr}` | §2 & §2.1 (lines 205–214, 316–363) |
| [`Papers/arxiv_2512_08594/ChaoticFluctuations.lean`](Papers/arxiv_2512_08594/ChaoticFluctuations.lean) | Smoothness, equilibrium-free property ($a \neq 0$), $a = 0$ axis bifurcation, divergence $-x - z$, and maximal smooth flow of NE9; generalized time-average properties; global forward existence, uniqueness, and compact positive-quadrant trapping for `modulatedBasicField` (including hype-cycle $c = 1/2$ and erratic-policy $c = -1/2$) | §2.2 (lines 364–418) |
| [`Papers/arxiv_2512_08594/ConsumptionControl.lean`](Papers/arxiv_2512_08594/ConsumptionControl.lean) | Feedback control sign laws, unique positive 3D equilibrium for $s_k + p < 1$, Fréchet derivative & block-triangular characteristic polynomial, Hurwitz & nonlinear local asymptotic stability, tipping threshold `outputTippingShare`, optimal target share `optimalConsumptionShare`, Phelps Golden Rule at $(s_k, s_r) = (\beta, \alpha)$, and benchmark enclosures at $p \in \{0.40, 0.47, 0.55\}$ | §§3–4 (lines 420–543) |
| [`Papers/arxiv_2512_08594.lean`](Papers/arxiv_2512_08594/) | Top-level umbrella re-exporting all five modules | Full paper |
