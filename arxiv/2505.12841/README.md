# The Ozawa Solution to the Davey--Stewartson II Equations and Surface Theory

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yi C. Huang and Iskander A. Taimanov, *The Ozawa solution to the Davey--Stewartson II equations and surface theory* (`arXiv:2505.12841v1`).

## Formalization Notes

The notes below record two minor phase-exponent discrepancies observed while formalizing Yi C. Huang and Iskander A. Taimanov, *The Ozawa solution to the Davey--Stewartson II equations and surface theory* (`arXiv:2505.12841v1`, `main.tex`). Compiling counterexamples and adjusted formulations are formalized in `Papers/arxiv_2505_12841/Errata.lean`.

### 1. Omitted Factor `1/t` in the Phase Exponent of Equation `\label{ozawa}`

- **Source location**: `arXiv:2505.12841v1`, Section 1, Equation `\label{ozawa}` (`main.tex:359-362`).
- **Note**: Equation `\label{ozawa}` prints the exponential phase factor without `t` in the denominator:
  $$\widetilde{U}(z,\bar{z},t) = \frac{1}{t} e^{-i\frac{z^2+\bar{z}^2}{8}} \frac{1}{1 + \frac{|z|^2}{t^2}},$$
  whereas Section 2 (`main.tex:419-424`, `439-440`) defines the pseudo-conformal potential with `8t` in the denominator:
  $$\widetilde{U}(z,\bar{z},t) = \frac{1}{t} e^{-i\frac{z^2+\bar{z}^2}{8t}} U\!\left(\frac{z}{t},\frac{\bar{z}}{t}\right).$$
  Without `1/t` in the exponent, the potential is incompatible with the Section 2 transformed Dirac spinor $\widetilde{\Psi}$ (`main.tex:451-457`).
- **Lean counterexample & repair (`Papers/arxiv_2505_12841/Errata.lean`)**:
  - `ozawaPotentialLiteralEq14_not_isDiracSol` proves that at $t = 2 \neq 0$ and $z = 1$, the literal formula `ozawaPotentialLiteralEq14 2` fails the Dirac equation $\mathcal{D}_{\widetilde{U}}\widetilde{\Psi} = 0$ for the first column of `ozawaPsiMat 2`.
  - `ozawaPotential_erratum1_repair` proves that restoring the factor $1/t$ (`ozawaPotential t`, with exponent $-i(z^2 + \bar{z}^2)/(8t)$) satisfies $\mathcal{D}_{\widetilde{U}}\widetilde{\Psi} = 0$ for every $t \neq 0$.

### 2. Phase Exponent `-i(z^2 + \bar{z}^2)/(8t)` vs. `i(z^2 + \bar{z}^2)/(4t)` in Equation `\label{dsii}`

- **Source location**: `arXiv:2505.12841v1`, Section 1, Equation `\label{dsii}` (`main.tex:257-261`, `284-285`) and Section 2 (`main.tex:419-424`).
- **Note**: Under the paper's Wirtinger convention $\partial = \frac{1}{2}(\partial_x - i\partial_y)$, $\bar{\partial} = \frac{1}{2}(\partial_x + i\partial_y)$ (`main.tex:284-285`), applying the stationary pseudo-conformal transformation
  $$\widetilde{U}_\alpha(z,t) = \frac{1}{t} e^{i\alpha\frac{z^2 + \bar{z}^2}{t}} U_0\!\left(\frac{z}{t}\right), \qquad \widetilde{V}(z,t) = \frac{1}{t^2} V_0\!\left(\frac{z}{t}\right)$$
  to a stationary solution $(U_0, V_0)$ of Equation `\label{dsii}`,
  $$U_t = i(U_{zz} + U_{\bar{z}\bar{z}} + (V + \bar{V})U), \qquad V_{\bar{z}} = 2(|U|^2)_z,$$
  yields
  $$\partial_t \widetilde{U}_\alpha - i\bigl(\widetilde{U}_{\alpha,zz} + \widetilde{U}_{\alpha,\bar{z}\bar{z}} + (\widetilde{V} + \overline{\widetilde{V}})\widetilde{U}_\alpha\bigr) = e^{i\alpha\frac{z^2+\bar{z}^2}{t}}\left[\frac{4\alpha - 1}{t^2} U_0 + \frac{4\alpha - 1}{t^3}(z U_{0,z} + \bar{z} U_{0,\bar{z}}) + \frac{i\alpha(4\alpha - 1)(z^2+\bar{z}^2)}{t^3} U_0\right].$$
  This vanishes identically if and only if $\alpha = \frac{1}{4}$, i.e., with phase factor $\exp\bigl(i\frac{z^2+\bar{z}^2}{4t}\bigr)$, rather than $\alpha = -\frac{1}{8}$ ($\exp\bigl(-i\frac{z^2+\bar{z}^2}{8t}\bigr)$), which reflects a different spatial-coordinate normalization of the DSII equation.
- **Lean counterexample & repair (`Papers/arxiv_2505_12841/Errata.lean`, `OzawaPotential.lean`)**:
  - `ozawaPotential_not_isDSIISolution` proves that `ozawaPotential` ($\alpha = -1/8$) paired with the unique decaying companion field `ozawaCompanionV` fails the time-evolution equation of `\label{dsii}` at $(t, z) = (1, 0)$.
  - `ozawaPotentialDSII_isDSIISolution` (and `ozawaPotential_dsii_repair`) proves that `ozawaPotentialDSII` ($\alpha = 1/4$) paired with `ozawaCompanionV` satisfies Equation `\label{dsii}` identically for all $t \neq 0$ and all $z \in \mathbb{C}$.

## Source & Attribution

- **Title**: *The Ozawa solution to the Davey--Stewartson II equations and surface theory*
- **Author(s)**: Yi C. Huang, Iskander A. Taimanov
- **Copyright**: Copyright © 2025 Yi C. Huang, Iskander A. Taimanov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.12841 (`arXiv:2505.12841v1`); arXiv nlin.SI (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled mathematical definitions, observations, equations, and theorems of `arXiv:2505.12841v1` are formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), stated on planar Wirtinger calculus (`Complex.planarWirtingerDeriv`, `Complex.planarWirtingerDerivBar`), $2 \times 2$ complex matrices (`Matrix (Fin 2) (Fin 2) ℂ`), `EuclideanSpace ℝ (Fin 4)`, Lebesgue measure on $\mathbb{C}$, and `BoundedContinuousFunction ℂ ℂ`. Two phase-exponent discrepancies between Section 1 and Section 2 of the preprint are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes` and `Papers/arxiv_2505_12841/Errata.lean`.

## Modules

- `Papers/arxiv_2505_12841.lean`: root module re-exporting all formalization submodules.
- `Papers/arxiv_2505_12841/DiracWeierstrass.lean`: 2D Dirac operators $\mathcal{D}$ and $\mathcal{D}^\vee$, quaternionic partner symmetry for real potentials, pseudo-conformal covariance of $\mathcal{D}$ and $\mathcal{D}^\vee$, the Davey--Stewartson II (DSII) system, quaternionic $2 \times 2$ matrix embedding of $\mathbb{R}^4$, the Weierstrass spinor surface $1$-form, its closure for $C^2$ Dirac spinors, reduction to $\mathbb{R}^3$ ($x^4 = 0$) when $\Phi = \Psi$, and pseudo-conformal scaling of Weierstrass surface potentials.
- `Papers/arxiv_2505_12841/OzawaPotential.lean`: stationary radial potential $U(z) = (1 + |z|^2)^{-1}$ and companion field $V(z) = -2\bar{z}^2 (1 + |z|^2)^{-2}$, stationary DSII verification, Ozawa blowup potential $\widetilde{U}(z, t)$, $C^\infty$ smoothness for $t \neq 0$, pointwise decay $|\widetilde{U}(z, t)| \to 0$ as $t \to 0$ for $z \neq 0$, exact $L^2$ norm conservation $\int_{\mathbb{C}} |\widetilde{U}(z, t)|^2 \, dx\,dy = \pi$, non-integrability ($U, \widetilde{U}(\cdot, t) \notin L^1(\mathbb{C})$), weak-$*$ concentration $|\widetilde{U}(\cdot, t)|^2 \to \pi\delta_0$ as $t \to 0$, and full DSII verification for the pseudo-conformal Ozawa solution.
- `Papers/arxiv_2505_12841/OzawaSurface.lean`: explicit stationary Dirac spinor $(\psi_1, \psi_2) = (\bar{z}/(1+|z|^2), 1/(1+|z|^2))$, $2 \times 2$ pseudo-conformal matrix spinors $\widetilde{\Psi}$ and $\widetilde{\Phi}$, explicit Weierstrass surface potentials $S_0(z)$ and $S(t, z) = t \cdot S_0(z/t)$, and the surface immersion in $\mathbb{R}^3 \subset \mathbb{R}^4$ forming $2$-spheres $(x^1)^2 + (x^2)^2 + (x^3 + t/2)^2 = (t/2)^2$ that shrink to the origin as $t \to 0$.
- `Papers/arxiv_2505_12841/Errata.lean`: formal counterexamples and adjusted formulations for the phase factors in Equation `\label{ozawa}` and Equation `\label{dsii}`.

## Source Correspondence

| Source Location (`main.tex`) | Mathematical Content | Lean Declarations |
|:--- |:--- |:--- |
| Sec. 1, Eq. `\label{dsii}` (`257-261`) | Davey--Stewartson II system | `IsDSIISolution`, `stationary_isDSIISolution`, `ozawaPotentialDSII_isDSIISolution` |
| Sec. 1, Eq. `\label{diracc}` (`269-281`) | 2D Dirac operators $\mathcal{D}$ and $\mathcal{D}^\vee$ | `IsDiracSol`, `IsDualDiracSol`, `IsDiracSol.quaternionicPartner` |
| Sec. 1, Eq. `\label{weier}` (`293-305`) | Quaternionic $\mathbb{R}^4$ embedding & Weierstrass $1$-form | `quatMat`, `weierstrassDz`, `weierstrassDbar`, `IsWeierstrassSurface`, `weierstrassForm_closed`, `weierstrass_trace_eq_zero_of_selfDual` |
| Sec. 1, Eq. `\label{ozawa}` (`359-373`) | Ozawa blowup potential, $L^2$ conservation, $\pi\delta_0$ limit | `ozawaPotential`, `ozawaPotential_contDiff`, `tendsto_ozawaPotential_zero`, `integral_norm_ozawaPotential_sq`, `tendsto_integral_mul_norm_ozawaPotential_sq` |
| Sec. 2 (`419-437`) | Pseudo-conformal covariance of Dirac equations | `pseudoConformalPotential`, `pseudoConformal_isDiracSol`, `pseudoConformal_isDualDiracSol`, `isWeierstrassSurface_pseudoConformalPhase` |
| Sec. 2 (`446-483`) | Stationary & Ozawa matrix spinors and Weierstrass integral | `stationaryPsi₁`, `stationaryPsi₂`, `stationarySpinor_isDiracSol`, `ozawaPsiMat`, `ozawaPhiMat`, `ozawaPsiMat_isDiracSol`, `ozawaPhiMat_isDualDiracSol`, `stationarySurfaceMat`, `ozawaSurfaceMat`, `ozawaSurfaceMat_isWeierstrassSurface` |
| Sec. 2, Thm. `\label{theo}` (`486-501`) | Shrinking sphere family in $\mathbb{R}^3 \subset \mathbb{R}^4$ | `ozawaSurface`, `quatMat_ozawaSurface`, `ozawaSurface_sphere`, `ozawaSurface_norm_le`, `ozawa_surface_theorem` |
| Sec. 3, Remark 1 (`511-514`) | Non-integrability $U, \widetilde{U}(\cdot, t) \notin L^1(\mathbb{C})$ | `not_integrable_stationaryPotential`, `not_integrable_ozawaPotential` |
