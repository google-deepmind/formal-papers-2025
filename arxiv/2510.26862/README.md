# Positivity-Preserving Well-Balanced PAMPA Schemes for One-Dimensional Shallow Water Models

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of all mathematical definitions, propositions, remarks, and proofs in
`arXiv:2510.26862v1` inside `namespace Papers.arxiv_2510_26862`.

## Formalization Notes

The notes below record four minor typographical and statement discrepancies encountered when formalizing
`arXiv:2510.26862v1` (`Abgrall_Liu_Ricchiuto.tex`), together with the corresponding repaired
statements proved in `Positivity.lean` and `WellBalanced.lean` and concrete strictly wet
shallow-water counterexamples verified in `Errata.lean`.

---

### 1. Sub-Cell Reconstructed Height Indices and $\Delta x / 2$ Residual Scaling in Nodal Positivity Limiters

- **Source location**: `arXiv:2510.26862v1`, Section 2.3, Equation `(2.25)` (lines 903–906 of `Abgrall_Liu_Ricchiuto.tex`).
- **Source formula**: Equation `(2.25)` defines the nodal point-value positivity blending weights at node $x_j$ as
  $$\theta_{j-1/2} = \min\!\left(1,\, \frac{\alpha_{j-1/4}\,\frac{h_{j-1/4}^+}{2}\left(1 + \frac{\bar{u}_{j-1/2}}{\alpha_{j-1/4}}\right)}{\lvert \Delta \overrightarrow{\Phi}_{j-1/2}^{(1)} \rvert}\right), \qquad \theta_{j+1/2} = \min\!\left(1,\, \frac{\alpha_{j+1/4}\,\frac{h_{j+1/4}^-}{2}\left(1 - \frac{\bar{u}_{j+1/2}}{\alpha_{j+1/4}}\right)}{\lvert \Delta \overleftarrow{\Phi}_{j+1/2}^{(1)} \rvert}\right).$$
- **Mathematical note**: In the low-order nodal update (derived in Section 2.3, lines 884–906, and Proposition 1, lines 1091–1101 of `Abgrall_Liu_Ricchiuto.tex`), the non-negative sub-cell water-depth contributions multiplying $1 + \bar{u}_{j-1/2} / \alpha_{j-1/4}$ and $1 - \bar{u}_{j+1/2} / \alpha_{j+1/4}$ come from the cell-side reconstructed depths $h_{j-1/4}^-$ and $h_{j+1/4}^+$ (whereas the node-side depths $h_{j-1/4}^+$ and $h_{j+1/4}^-$ are absorbed into the central $h_j$ coefficient), and the low-order nodal residuals $\widetilde{\mathbf{\Phi}}_{j\mp 1/2}$ carry the spatial prefactor $2 / \Delta x$ (`Eqs. (2.16)–(2.19)`), so the nodal flux-jump budget scales with $(\Delta x / 2)\,\lvert \Delta \mathbf{\Phi}_{j\mp 1/2}^{(1)} \rvert$.
  - Using $h_{j-1/4}^+$ and $h_{j+1/4}^-$ in `(2.25)` overestimates the available positivity budget when $h_j \gg \bar{h}_{j\pm 1/2}$ (even at $\Delta x = 2$, where $\Delta x / 2 = 1$).
  - Omitting the $\Delta x / 2$ factor overestimates the budget for $\Delta x > 2$ even when all four sub-cell heights equal $1$.
- **Counterexamples in `Errata.lean`**:
  - `paperNodePPTheta_height_swap_neg_depth`: on flat frictionless bathymetry with $\Delta x = 2$ ($\Delta x / 2 = 1$), strictly positive depths everywhere, and $(\Delta t / \Delta x)\,\alpha_{\max} \le 1/4$, one forward-Euler step using `paperNodePPThetaRight`/`paperNodePPThetaLeft` produces $h_0^{\mathrm{new}} < 0$.
  - `paperNodePPTheta_missing_half_dx_neg_depth`: on flat frictionless bathymetry with $\Delta x = 4$, strictly positive depths, all four sub-cell heights at $x_0$ equal to $1$, and $(\Delta t / \Delta x)\,\alpha_{\max} \le 1/4$, one forward-Euler step using the unscaled denominator produces $h_0^{\mathrm{new}} < 0$.
- **Formalized statement**: `repairedNodePPThetaRight` and `repairedNodePPThetaLeft` in `HighOrderScheme.lean` use $h_{j-1/4}^-$, $h_{j+1/4}^+$, and $\lvert (\Delta x / 2)\,\Delta \mathbf{\Phi}^{(1)} \rvert$; `svBlended_positivity_preserving` and `rswBlended_positivity_preserving` in `Positivity.lean` prove water-depth non-negativity under the repaired CFL condition $(\Delta t / \Delta x)\,\alpha_{\max} \le 1/4$ and local wave-speed dominance.

---

### 2. Inverted Mesh Ratio $\lambda$ and Sub-Cell Wave Speeds in the CFL Condition of Proposition 1

- **Source location**: `arXiv:2510.26862v1`, Section 3, Proposition 1 and Equation `(3.1)` (lines 1040–1046, proof lines 1081–1102 of `Abgrall_Liu_Ricchiuto.tex`).
- **Source formula**: Equation `(3.1)` writes
  $$\lambda \alpha \le \frac{1}{4}, \qquad \lambda = \frac{\Delta x}{\Delta t}, \qquad \alpha = \max_j\{\alpha_j, \alpha_{j+1/2}\}.$$
- **Mathematical note**: In lines 1081–1102 of the compiled proof of Proposition 1, $\lambda$ is used throughout as the standard time-to-space step ratio $\Delta t / \Delta x$ (so writing $\lambda = \Delta x / \Delta t$ in `(3.1)` is a typographical inversion), and the nodal positivity step on lines 1091–1101 bounds both $\alpha_{j-1/4}$ and $\alpha_{j+1/4}$ by $\alpha$, whereas $\max_j\{\alpha_j, \alpha_{j+1/2}\}$ only takes the maximum over cell-interface and cell-midpoint wave speeds and can be strictly smaller than the nodal/sub-cell wave speeds $\alpha_{j\pm 1/4}$ when nodal velocities exceed cell-average velocities.
- **Counterexamples in `Errata.lean`**:
  - `svFirstOrder_inverted_lambda_neg_depth`: a strictly wet Saint–Venant configuration with $\Delta x = 1$, $\Delta t = 8$, $\alpha_{\max} = 2$, and $(\Delta x / \Delta t)\,\alpha_{\max} = 1/4$ yields strictly negative cell-average and nodal water depths in one forward-Euler step.
  - `svFirstOrder_omitted_subcell_speed_neg_depth`: a strictly wet Saint–Venant PAMPA configuration satisfying $(\Delta t / \Delta x)\,\max_k\{\alpha_k, \alpha_{k+1/2}\} = 1/4$ (while nodal momentum induces $\alpha_{\pm 1/4} = 13$) yields strictly negative nodal depth $h_0^{\mathrm{new}} < 0$ in one first-order forward-Euler step.
- **Formalized statement**: `svFirstOrder_positivity_preserving`, `svFirstOrder_llf_positivity_preserving`, `rswFirstOrder_positivity_preserving`, and `rswFirstOrder_llf_positivity_preserving` in `Positivity.lean` state the CFL condition with $(\Delta t / \Delta x)\,\alpha_{\max} \le 1/4$ where $\alpha_{\max}$ upper-bounds both the cell-interface wave speeds $\alpha_j$ and the sub-cell wave speeds $\alpha_{j\pm 1/4}$.

---

### 3. Positivity-Budget Condition for General Non-Constant Equilibria in Remark 3

- **Source location**: `arXiv:2510.26862v1`, Section 3, Remark 3 (lines 1231–1243 of `Abgrall_Liu_Ricchiuto.tex`).
- **Source statement**: Remark 3 notes that when a discrete steady state satisfies $\mathbf{G}_j = \mathbf{G}_{j+1/2} = \mathbf{G}_{j+1}$, the steady-state oscillation sensor vanishes ($\phi_{j+1/2} = 0$, hence $\theta^{\mathrm{OE}}_{\mathrm{eff}} = 1$) and states that the positivity blending parameters $\theta_j, \theta_{j\pm 1/2}$ also equal $1$, reducing the blended PP WB PAMPA scheme to the unblended WB PAMPA scheme.
- **Mathematical note**:
  - At any **still-water** steady state ($h + B = w_0$, $u = v = 0$), both the high-order and hydrostatic low-order mass fluxes and mass residuals vanish identically, so $\Delta G_j^{(1)} = \Delta \overrightarrow{\Phi}_{j-1/2}^{(1)} = \Delta \overleftarrow{\Phi}_{j+1/2}^{(1)} = 0$ and all positivity blending weights equal $1$ unconditionally (`svStillWater_ppThetas_eq_one` and `rswStillWater_ppThetas_eq_one` in `WellBalanced.lean`).
  - For a **non-constant geostrophic or moving** steady state with $\mathbf{G}_j = \mathbf{G}_{j+1/2} = \mathbf{G}_{j+1}$ where $h$ varies across cell interfaces (balancing Coriolis or momentum-flux gradients over flat or varying topography), $\theta^{\mathrm{OE}}_{\mathrm{eff}} = 1$ still holds unconditionally (`steadyIndicatorPhi_eq_zero_of_const`, `effectiveThetaOE_eq_one_of_zero`), but the first-order hydrostatic Lax–Friedrichs mass flux introduces numerical mass diffusion $-\frac{\alpha_j}{2}(h_j^+ - h_j^-) \ne 0$. When $\lvert \Delta G_j^{(1)} \rvert$ exceeds the local interface depth budget $\alpha_j \frac{h_j^\pm}{2}(1 \mp \bar{u}/\alpha_j)$, `fluxPPTheta < 1` and the monolithically blended flux shifts the semi-discrete update away from zero.
- **Counterexample in `Errata.lean`**:
  - `rswGeostrophic_blended_non_equilibrium`: constructs a strictly wet rotating shallow water geostrophic state at rest ($u = 0$, $B = 0$, $f_{\mathrm{Cor}} = 1$, $g = 2$) whose exact `LobattoIIIA` global fluxes satisfy $\mathbf{G}_k = \mathbf{G}_{k+1/2} = \mathbf{G}_{k+1} = (0, 1, 0)^\top$ for all $k \in \mathbb{Z}$ and $\theta^{\mathrm{OE}}_{\mathrm{eff}} = 1$, yet at $j = 0$ the low-order mass diffusion forces `fluxPPTheta = 3 / 11 < 1` and a strictly non-zero blended cell-average mass update rate.
- **Formalized statement**: `WellBalanced.lean` proves unconditional $\theta = 1$ reduction for all Saint–Venant and rotating shallow water still-water equilibria (`svStillWater_ppThetas_eq_one`, `rswStillWater_ppThetas_eq_one`, yielding `scLobattoIII_svStillWater_preserved` and `scLobattoIII_rswStillWater_preserved` when the midpoint floor does not clip), and proves general steady-state reduction `rmk1_blended_reduces_to_highOrder` under the explicit local positivity-budget inequalities guaranteeing $\theta_j = \theta_{j\pm 1/2} = 1$.

---

### 4. Midpoint Positivity-Limiter $10^{-13}$ Floor Perturbation at Wet Still Water

- **Source location**: `arXiv:2510.26862v1`, Section 2.2.2, Equation `(2.22)` (lines 675–682 of `Abgrall_Liu_Ricchiuto.tex`) and Section 3, Proposition 4(1) (lines 1327–1366 of `Abgrall_Liu_Ricchiuto.tex`).
- **Source statement**: Proposition 4(1) states that the proposed `sc-LobattoIII` WB PAMPA scheme preserves still-water equilibria exactly for arbitrary smooth or non-smooth bathymetry.
- **Mathematical note**: Without midpoint clipping (`scLobattoIII_svStillWater_unclipped_preserved` and `scLobattoIII_rswStillWater_unclipped_preserved`), exact quadrature preservation holds unconditionally at still water for arbitrary topography. When the midpoint positivity limiter `(2.22)` (`pampaCellMidpoint`) is active, however, it resets any raw quadratic midpoint depth satisfying $0 < \mathring{h}_{k+1/2} < \varepsilon_h = \min(10^{-13}, \bar{h}_{k+1/2})$ upward toward $\varepsilon_h$ via a convex combination with $\bar{h}_{k+1/2}$. Even on a strictly wet still-water configuration where every nodal and cell-average depth exceeds $1/3$ and the quadratic PAMPA water depth $h_{\mathrm{h}}(x)$ is strictly positive everywhere on $\mathbb{R}$, having $0 < \mathring{h}_{1/2} = 10^{-14} < 10^{-13} = \varepsilon_h$ triggers midpoint clipping, breaks the exact midpoint pressure-source increment $(g/2)(h_{1/2}^2 - h_0^2)$, yields non-constant discrete global fluxes $\mathbf{G}_1 \ne \mathbf{G}_0$, and produces a strictly non-zero semi-discrete momentum update.
- **Counterexample in `Errata.lean`**:
  - `scLobattoIII_svStillWater_midpoint_clipping_non_equilibrium`: constructs a strictly wet Saint–Venant still-water state ($g = 1$, $w_0 = 2$, $n = 0$, $\Delta x = 1$, $h_k \in \{1, 1 + 10^{-8}\}$, $\bar{h}_{1/2} = 1/3 + 10^{-8}/6 + 2\cdot 10^{-14}/3$) whose quadratic reconstruction $h_{\mathrm{h}}(x)$ is strictly positive for all $x \in \mathbb{R}$ and whose raw midpoint depth satisfies $0 < \mathring{h}_{1/2} = 10^{-14} < 10^{-13} = \varepsilon_h$, yet `pampaCellMidpoint` clips $h_{1/2}$ to $10^{-13}$, resulting in $\mathbf{G}_1 \ne \mathbf{G}_0$ and a strictly negative blended cell-average momentum update rate.
- **Formalized statement**: `WellBalanced.lean` proves unconditional still-water preservation for the unclipped scheme (`scLobattoIII_svStillWater_unclipped_preserved`, `scLobattoIII_rswStillWater_unclipped_preserved`) and proves exact still-water preservation for the midpoint-limited blended PP WB PAMPA scheme (`scLobattoIII_svStillWater_preserved`, `scLobattoIII_rswStillWater_preserved`) under the explicit non-clipping hypothesis $\varepsilon_h \le \mathring{h}_{k+1/2}$.

## Source & Attribution

- **Title**: *Positivity-preserving Well-balanced PAMPA Schemes with Global Flux quadrature for One-dimensional Shallow Water Models*
- **Author(s)**: Remi Abgrall, Yongle Liu, Mario Ricchiuto
- **Copyright**: Copyright © 2025 Remi Abgrall, Yongle Liu, Mario Ricchiuto (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.26862 (`arXiv:2510.26862v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Formalized version**: `arXiv:2510.26862v1` (`Abgrall_Liu_Ricchiuto.tex`).
- **Axiomatic foundation**: Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external megatheorems (incorporating the amended theorem conditions summarized below and in `## Formalization Notes`).
- **Mathematical scope**: Covers all theoretical sections and appendices of `arXiv:2510.26862v1` (Sections 1–3 and Appendix A: quasi-conservative global-flux formulation, quadratic PAMPA reconstruction and midpoint positivity limiter, hydrostatic low-order global-flux and sub-cell residual schemes, `LobattoIIIA` and `sc-LobattoIII` collocation quadratures, cubic exactness and fourth-order Taylor consistency, upwind sign matrices, scheme compactness and basepoint-anchor invariance, water-depth positivity preservation for forward Euler and Shu–Osher SSP-RK3, still-water well-balancedness, discrete-Gronwall fourth-order super-consistency of moving equilibria, Froude critical-point characterization and flux invertibility, and rotating shallow water geostrophic states at rest). Numerical benchmark simulations in Section 4 are empirical experiments rather than mathematical theorems; the three-stage SSP-RK3 time integrator specified at the start of Section 4 is formalized with full stagewise and multi-step positivity proofs in `Positivity.lean`.
- **Canonical carriers reused**: `NumericalAnalysis.FiniteVolume.laxFriedrichsFlux` (`PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs`), `Quadrature.UnitRule` and Gauss–Lobatto rules (`PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto`), `ButcherTableau.lobattoCollocation`, `forwardEulerStep`, and `shuOsherStages` (`PaperLib.NumericalAnalysis.TimeIntegration.{RungeKutta,SplitSDC}`), and `taylor_mean_remainder_bound` (`Mathlib.Analysis.Calculus.Taylor`).
- **Statement discrepancies**: Four minor typographical/statement discrepancies in `arXiv:2510.26862v1` (nodal positivity blending height indices and residual scaling in Eq. `(2.25)`, CFL ratio and sub-cell wave speeds in Eq. `(3.1)`, the non-still-water positivity budget condition in Remark 3, and the midpoint positivity-limiter $10^{-13}$ floor perturbation to wet still-water states in Proposition 4(1)) are documented in `## Formalization Notes` alongside amended theorems in `Positivity.lean` and `WellBalanced.lean` and compiling counterexamples in `Errata.lean`.

## Module Structure & Main Results

| Module | Contents & Formalized Results |
|:--- |:--- |
| `Defs.lean` | Uniform 1D grid geometry, continuous global flux (`Eqs. 1.2–1.3`), Saint–Venant and rotating shallow water fluxes (`Eqs. 1.5–1.6`), Manning friction, linear Coriolis parameter, Jacobians and upwind eigenvalue sign matrices (`Section 2.2.2`), near-dry velocity filter (`Remark 2.4`), quadratic PAMPA basis (`Eq. 2.1`), and midpoint depth limiter (`Eq. 2.22`). |
| `LowOrderScheme.lean` | Audusse-type hydrostatic interface and sub-cell reconstructions (`Sections 2.1.1, 2.2.1`) and local Lax–Friedrichs low-order global fluxes (`Eqs. 2.4–2.8`) and point-value residuals (`Eqs. 2.16–2.19`). |
| `HighOrderScheme.lean` | `LobattoIIIA` (`Eqs. 2.10–2.12`) and sub-cell `sc-LobattoIII` (`Eqs. 2.13–2.14`) quadrature operators, cumulative source sums, high-order global fluxes (`Eq. 2.9`) and biased upwind residuals (`Eqs. 2.20–2.21`), positivity blending coefficients (`Eqs. 2.24–2.25`), and oscillation-eliminating damping (`Section 2.3.1`, `Eqs. 2.26–2.28`). |
| `LobattoConsistency.lean` | PAMPA partition of unity and cell-average exactness, connection to canonical 3-point Gauss–Lobatto quadrature, cubic polynomial exactness and fourth-order local and cumulative Taylor consistency of `sc-LobattoIII` (`Proposition 2.1`, `Appendix A`). |
| `Positivity.lean` | Reconstructed height bounds, wave-speed dominance, first-order positivity (`Proposition 1`), abstract hydrostatic scheme positivity, blended PAMPA cell-average and nodal positivity (`Section 2.3`), and 3-stage Shu–Osher SSP-RK3 stagewise and `N`-step positivity (`Section 4`). |
| `Compactness.lean` | Continuous global-flux derivative and steady constancy (`Eqs. 1.3–1.4`), upwind sign-matrix partition of unity and Jacobian commutativity, quadratic residual consistency (`Eqs. 2.20–2.21`), anchor invariance and compact stencils of the blended PAMPA scheme (`Proposition 2.2`), and continuity/positivity of the desingularized velocity filter (`Remark 2.4`). |
| `WellBalanced.lean` | Exact first-order still-water preservation (`Proposition 2`), steady-state reduction of the oscillation-eliminating and positivity-preserving limiters (`Remark 3`), and exact high-order still-water preservation for `sc-LobattoIII` and source-reformulated `LobattoIIIA` (`Proposition 4(1)`). |
| `MovingEquilibria.lean` | Exact kernel membership, local fourth-order half-cell defect bounds, and discrete-Gronwall fourth-order nodal convergence of `LobattoIIIA` and `sc-LobattoIII` moving equilibria (`Proposition 3`). |
| `FluxInvertibility.lean` | Froude critical-point bound $\kappa \le 8/27$ and subcritical/supercritical flux injectivity for Saint–Venant and rotating shallow water (`Remark 3.5`), hydrostatic pressure flux invertibility at rest, and explicit moving-water witnesses. |
| `GeostrophicEquilibria.lean` | Exact kernel preservation, discrete-Gronwall fourth-order depth convergence, and explicit beta-plane inhabitation witness for rotating shallow water geostrophic states at rest (`Proposition 4(2)`). |
| `Errata.lean` | Strictly wet shallow-water counterexamples for the four compiled-source discrepancies (`## Formalization Notes`) and joint intended-domain non-vacuity witnesses. |
