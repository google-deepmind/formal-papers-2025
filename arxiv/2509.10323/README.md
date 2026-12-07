# Formalization of `arXiv:2509.10323v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled LaTeX source
`article_APNLHJ.tex` (`arXiv:2509.10323v1`).

### 1. Interpolation Weights (Equation (2.13)) and Commensurate Step Remark ($\Delta t\,\Delta v = \Delta x$)

- **Compiled location**: Section 2.1, Equation (2.13) (lines 385–391); Section 5.3
  (line 1594); Section 6.2 (line 1738).
- **Note**: Equation (2.13) writes
  $\overline{\varphi}_{i_j, j}^{\varepsilon, n} = \alpha_j \varphi_{i_j, j}^{\varepsilon, n} + (1 - \alpha_j) \varphi_{i_j - 1, j}^{\varepsilon, n}$
  with $i_j = i - \lfloor v_j \Delta t / \Delta x \rfloor$ and
  $\alpha_j = v_j \Delta t / \Delta x - \lfloor v_j \Delta t / \Delta x \rfloor$, whereas standard
  linear interpolation at $x_i - \Delta t\, v_j = (i_j - \alpha_j)\Delta x$ places weight
  $1 - \alpha_j$ on node $x_{i_j}$ and $\alpha_j$ on node $x_{i_j - 1}$. When
  $\Delta t\,\Delta v = \Delta x$ ($\alpha_j = 0$), the literal printed weights evaluate at
  $x_{i_j - 1} = x_{i - j - 1}$ instead of $x_{i - j} = x_i - \Delta t\, v_j$, producing a
  deterministic $-n\,\Delta x$ spatial shift.
- **Verification & resolution**: `transportInterp` in `Schemes.lean` matches Equation (2.13)
  verbatim, and `abs_sub_transportInterp_le_two_mul` / `limitSemiTV_sub_limitFull_le_convViscDx`
  show that the $2 L \Delta x$ single-step and $2 L T \Delta x / \Delta t$ multi-step bounds hold
  under the printed weights. Under $\Delta t\,\Delta v = \Delta x$,
  `limitFull_eq_shifted_limitSemiTV_of_dt_mul_dv_eq_dx` (`FullConvergence.lean`) establishes the exact
  $-n$ grid-cell shift relation, and `erratum_limitFull_ne_limitSemiTV_of_dt_mul_dv_eq_dx` exhibits
  the smooth datum $\varphi_{\mathrm{in}}(x, v) = v^2 / 2 + \cos(\pi x)$ ($\Delta t = 1/2$,
  $\Delta x = 1$, $\Delta v = 2$) where `limitFullPhi ≠ limitSemiTVPhi` at unshifted `posNode dx i`.

### 2. Velocity-Lipschitz Hypothesis in Theorem 2.2

- **Compiled location**: Section 2.2, Theorem 2.2 (line 455), contrasted with Sections 5
  and 6 (lines 1280, 1408, 1588, 1676).
- **Note**: Theorem 2.2 states that $\varphi_{\mathrm{in}}$ satisfies Assumption 1
  ($|\varphi_{\mathrm{in}}(x, v) - v^2 / 2| \le M$) and "$L$-Lipschitz regularity in velocity",
  omitting the quadratic subtraction $- v^2 / 2$ present in Lemmas 5.2, 5.3, 5.4 and Section 6. Since
  $v \mapsto v^2 / 2$ has unbounded derivative on $\mathbb{R}$, no bounded perturbation of $v^2 / 2$
  can be globally Lipschitz in $v$.
- **Verification & resolution**: `erratum_convVisc_literal_vel_lipschitz` (`FullConvergence.lean`)
  proves that no function $\varphi_{\mathrm{in}} \colon \mathbb{R}^2 \to \mathbb{R}$ satisfies both
  $|\varphi_{\mathrm{in}}(x, v) - v^2 / 2| \le M$ and `LipschitzWith L (φ_in x)`. Theorem 2.2
  (`abs_limitFullPhi_sub_viscositySol_le`, `Convergence.lean`) is proved under the intended
  $L_v$-Lipschitz assumption on $v \mapsto \varphi_{\mathrm{in}}(x, v) - v^2 / 2$.

### 3. Sign of the Source Constant in Lemma 4.6 (Unlabelled Discrete PDE Lemma)

- **Compiled location**: Section 4.1, Lemma 4.6 (unlabelled, lines 1084–1092).
- **Note**: The displayed discrete PDE equivalence prints `+ 1` inside
  $\max(\dots + 1, \dots) = 0$ rather than `- 1` matching $(\mathcal{P}^0)$.
- **Verification & resolution**: `limitSemiTVPhi_pde_plus_one_counterexample` (`DiscreteStability.lean`)
  refutes the `+ 1` formulation on the equilibrium $\varphi_{\mathrm{in}}(x, v) = v^2 / 2$ (where the
  exact scheme gives $0 = -1$ at $v_j = 0$, failing with `+ 1`), while
  `limitSemiTVStepPhi_eq_iff_max_eq_zero` and `limitSemiTVPhi_pde_form` prove the exact equivalence
  with `- 1`.

### 4. Discrete Action Jump-Time Formula (Lemma 4.13)

- **Compiled location**: Section 4.2, Lemma 4.13, Convention 1 discrete action identity
  (lines 1181–1183).
- **Note**: The printed identity
  $\sum_{k=0}^{N_* - 2} (s^{k+1} - s^k - \Delta t)\mathbf{1}_{w^{k+1} \neq 0} + \max\{T - s^{N_*} - \Delta t, 0\}\mathbf{1}_{w^{N_*} \neq 0}$
  attributes the $-\Delta t$ jump-interval reduction to $w^{k+1}$ rather than the pre-jump velocity
  $w^k$ (for $0 \le k \le N_* - 1$) and subtracts $\Delta t$ from the terminal segment $T - s^{N_*}$
  where no subsequent jump occurs.
- **Verification & resolution**: `erratum_discrepancyDt_literal` (`DiscreteRepresentation.lean`) gives
  an explicit time-grid path ($N_t = 4$, $\Delta t = 1$, $N_* = 2$, $s = (0, 2, 3)$, $w = (2, 0, 2)$)
  for which `discAction` equals `4` while the literal printed formula equals `2`. The corrected
  identity `discAction_toDiscVelocityPath` and the discrepancy estimate
  `abs_kineticAction_sub_discAction_le` are proved in `DiscreteRepresentation.lean`.

### 5. Continuous Action Reduction (Proposition 5.1) and Velocity-Bound Remark

- **Compiled location**: Section 5.1, Proposition 5.1 (lines 1266–1276) and item (1) of the
  subsequent velocity-bound remark (line 1326).
- **Note**:
  1. Proposition 5.1 omits the initial position $y$ from both the free-transport
     velocity $w^0 = (x - y)/T$ and the three-stage displacement constraint
     $s^0 w^0 + s^1 w^1 + s^2 w^2 = x - y$ (printing $x/T$ and $x$).
  2. Item (1) of the remark following Proposition 5.1 states that initial and intermediate
     minimizing velocities satisfy $|w^0|, |w^1| \le |v|$ (or $w^0, w^1 \le v$).
- **Verification & resolution**: `erratum_reducedActionCont_literal` and
  `erratum_remark_actionReduc_velBound` (`KineticPaths.lean`) construct explicit counterexamples on
  $\varphi_{\mathrm{in}}(y, w) = w^2 / 2 + 2\min(1, |y - c|)$ ($c = 1$ and $c = 0$), while
  `sInf_reducedContActionSet_eq_kineticHopfLax` and `abs_vel_le_of_reducedThreeStageCost_le` prove
  the repaired three-stage reduction with $x - y$ and the coercivity bound
  $|w^0|, |w^1| \le \sqrt{4M + v^2 + 2}$.

### 6. Ungridded Time-Discrete Action Reduction (Lemma 5.2)

- **Compiled location**: Section 5.1, Lemma 5.2 and its reduced discrete action formula
  (lines 1279–1292).
- **Note**: Over ungridded real velocity sequences $\mathbb{R}^{\llbracket 0, N_t \rrbracket}$,
  the lemma states that a minimizer exists and reduces to at most two jumps with
  $|w^0|, |w^1| \le |v_j|$. When $0 < |w| < \sqrt{2 \Delta t}$, alternating jumps between $0$ and $w$
  strictly outperform all paths with at most two jumps ("step-surfing"), and the upward discontinuity
  of `discJumpCost dt w v` at $w = v$ when $\Delta t > v^2 / 2$ prevents infimum attainment.
- **Verification & resolution**: `erratum_actionReducDisc_stepSurfing` (`SemiDiscreteConvergence.lean`)
  proves both phenomena on $\varphi_{\mathrm{in}}(y, w) = w^2 / 2 + 2\min(1, |y|)$ at $\Delta t = 1$
  ($6$-jump path with cost $1/6 < 1/4$ over all $\le 2$-jump paths; non-attainment at
  $N_t = 1, x = v = 1/2$). In `kineticHopfLax_le_semiDiscHopfLax_add_two_dt`, Step 1 of Lemma 5.3 is
  proved directly on the discrete velocity grid $\Delta v\,\mathbb{Z}$ where $\Delta t \le \Delta v^2 / 2$
  forces every nonzero velocity to satisfy $w^2 / 2 \ge \Delta t$.

### 7. Benchmark Initial Data Growth (Section 6)

- **Compiled location**: Section 6, benchmark initial datum definition (lines 1674–1676).
- **Note**: The benchmark initial datum
  $\varphi_{\mathrm{in}}(x, v) = \min\{3(v-3)^2 + 5, 5(v+7)^2 + 2\} + 0.9\cos\bigl(\frac{4\pi x v}{x_\star v_\star}\bigr)$
  is described as satisfying Assumption 1 and $L$-Lipschitz regularity of $\varphi_{\mathrm{in}} - v^2 / 2$
  in $v$. On unbounded $\mathbb{R}^2$, $\varphi_{\mathrm{in}} - v^2 / 2 \sim \frac{5}{2}v^2$ as
  $|v| \to \infty$, so boundedness and global Lipschitz regularity hold only on the truncated periodic
  computational box $[-x_\star, x_\star] \times [-v_\star, v_\star]$.
- **Verification & resolution**: `erratum_benchmarkInitData_unbounded` and
  `benchmarkInitData_bounded_and_lipschitz_on_box` (`FullConvergence.lean`) formalize both the
  unbounded counterexample and the bounded-box estimates, while `periodicCosInitData` /
  `periodicCosInitData_ap_and_convVisc_witness` (`FullConvergence.lean`, `Convergence.lean`) provide
  a global oscillatory datum satisfying all hypotheses of Theorems 2.1 and 2.2 on $\mathbb{R}^2$.

## Source & Attribution

- **Title**: *Numerical analysis of the large deviation regime of a kinetic equation with a nonlocal Hamilton-Jacobi limit*
- **Author(s)**: Hélène Hivert, Tino Laidin
- **Copyright**: Copyright © 2025 Hélène Hivert, Tino Laidin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.10323 (`arXiv:2509.10323v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

This formalization covers every definition, analytical scheme, stability lemma, trajectory
representation theorem, error estimate, and mathematical claim from Sections 1–6 of
`article_APNLHJ.tex` (`arXiv:2509.10323v1`), building on
`PaperLib.NumericalAnalysis.SemiLagrangian.GridNorm` and
`PaperLib.Analysis.PDE.KineticHopfLax`.

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2509_10323/Schemes.lean` | §§1, 2.1–2.2, 3, 5.3, 6 | Continuous BGK/Hopf–Cole, uniform meshes, quadrature (Equation (2.12)), interpolation (Equation (2.13) and interpolation error bound), AP & limit schemes ($\mathcal{S}^\varepsilon$, $\mathcal{S}^0$), `semiTimeStep*` identities, `benchmarkInitData`, `IsKineticInitData` |
| `Papers/arxiv_2509_10323/AsymptoticPreserving.lean` | §§2.2, 3 (Theorem 2.1, Lemmas 3.1–3.2, Corollary 3.3, Lemma 3.4, Remark 1; the source Maximum Principle lemma is suppressed in the compiled PDF) | Equilibrium preservation, uniform bounds, monotonicity, Lipschitz stability, minimizer localization, locally uniform $\varepsilon \to 0^+$ convergence |
| `Papers/arxiv_2509_10323/DiscreteStability.lean` | §4.1 (Lemmas 4.1–4.6, Corollary 4.3) | Limit-scheme stability, variational link, monotone decay of $\min_j \varphi_j^n$, discrete PDE characterization |
| `Papers/arxiv_2509_10323/KineticPaths.lean` | §§4.2, 5.1 (continuous paths and action, Proposition 5.1, velocity-bound remark) | 1D trajectory profiles, kinetic action/Hopf–Lax DPP on `PDE.KineticVelocityPath` / `PDE.kineticHopfLax`, repaired three-stage action reduction and coercivity |
| `Papers/arxiv_2509_10323/DiscreteRepresentation.lean` | §§4.2–4.3 (discrete paths and action, Lemmas 4.13, 4.15, Proposition 4.14) | Time-discrete & time-velocity discrete paths, convention equivalence, repaired action discrepancy, one-step and multi-step semi-discrete Hopf–Lax representations |
| `Papers/arxiv_2509_10323/SemiDiscreteConvergence.lean` | §§4.2, 5.1–5.2 (Theorem 4.9, Lemmas 5.2, 5.3) | 1D viscosity Cauchy bridge, step-surfing / non-attainment analysis, $O(\Delta t + \Delta v)$ semi-discrete convergence |
| `Papers/arxiv_2509_10323/FullConvergence.lean` | §§2.2, 5.3, 6 (Lemma 5.4, benchmark initial datum, fundamental action kernel) | $O(\Delta x / \Delta t)$ spatial error propagation, commensurate step $\Delta t \Delta v = \Delta x$ shift, benchmark datum analysis, closed-form fundamental action kernel |
| `Papers/arxiv_2509_10323/Convergence.lean` | §2.2 (Theorem 2.2) | Quantitative $O(\Delta t + \Delta x / \Delta t + \Delta v)$ convergence to $(\mathcal{P}^0)$ viscosity solutions on bounded velocity ranges and at arbitrary $(T, x, v)$ with $T > 0$, $(\varepsilon, \Delta)$ convergence, joint non-equilibrium witness |

The companion reusable library module `PaperLib/Analysis/PDE/KineticHopfLax.lean` defines
universe-polymorphic piecewise-linear kinetic trajectories, the constrained nonlocal Hamilton–Jacobi
viscosity predicates for $(\mathcal{P}^0)$, equilibrium and sharpness results, and fully proved
theorems for the Bouin–Calvez–Grenier–Nadin (2023) viscosity representation, comparison uniqueness,
and identification (`PDE.bouin_calvez_grenier_nadin_hopfLax_viscosity`,
`PDE.bouin_calvez_grenier_nadin_uniqueness`, `PDE.eq_kineticHopfLax_of_isKineticHJCauchySolution`),
all verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope

- **Conventions and scope boundaries**: Equation (2.16) omits a redundant `(x)` argument on
  $\varphi_{ij}^{\varepsilon, 0}$; Equation (H1.b) enforces
  $|\mu_{\mathrm{in}} + \varepsilon \ln(c_{\Delta v}^\varepsilon)| \le M$ uniformly over all
  $x \in \mathbb{R}$ (and grid indices $i \in \mathbb{Z}$); the Section 6 benchmark initial datum
  omits the stray $t$ parameter. Numerical simulation plots in Section 6 are outside formal scope,
  whereas the mathematical properties of `benchmarkInitData`, exact equilibrium deviation
  (`equilibrium_max_deviation_eq_zero`), and the analytical fundamental-solution action kernel
  (Section 6) are formalized. See `## Formalization Notes` for verified statement discrepancies
  and compiling counterexamples.
