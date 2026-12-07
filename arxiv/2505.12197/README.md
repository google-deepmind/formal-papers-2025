# Filamentation Near Monotone Zonal Vortex Caps (`arXiv:2505.12197`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

> Gian Marco Marin and Emeric Roulley, *"Filamentation near monotone zonal vortex caps"*,
> `arXiv:2505.12197` (`main.tex`).

## Scope

All geometric, analytic, stability, and dynamical results of the paper — including Green-operator
inversion on `𝕊²` (`Lemma 2.1`), the explicit zonal stream-function derivative (`Lemma 2.2`,
`Remark 2.1`), chordal potential and global Biot–Savart velocity estimates (`Lemma 2.3`(i)–(iii)),
the full `L^p(𝕊²)` (`p > 2`) Caprino–Marchioro nonlinear `L¹`-stability theorem (`Theorem 1.2`),
spherical chart flow ODEs (`Proposition 3.1`), unconditional finite-time trajectory confinement
deriving pole avoidance and continuous angle lifting (`Proposition 3.2`), non-vanishing differential
rotation across jump latitudes (`Lemma 3.1`), linear-in-time rectifiable arc-length stretching
(`Proposition 3.3`), the main filamentation theorem (`Theorem 1.1`, covering all rotation speeds
`γ ∈ ℝ`, including the non-rotating Euler case `γ = 0`), stationary zonal vortex cap witnesses at
`γ = 0, -1, 1`, and the `μ = 0` counterexample — are proved unconditionally in Lean 4 under
standard Lean axioms only.

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2505_12197/Basic.lean` | Sections 1.1–1.3 | `UnitSphere2`, `sphereSurfaceMeasure`, `sphereChart1`, `absVorticity`, `greenKernel`, `streamFunction`, `biotSavartSphere`, `ZonalVortexCap`, `ZonalVortexCap.IsMonotone`, `BarotropicSolution`, `VortexCapSolution`, `IsL1LyapunovStable` |
| `Papers/arxiv_2505_12197/StreamAndZonal.lean` | Section 2.1 | `sphereLaplacianChart_streamFunction_absVorticity` (`Lemma 2.1`), `zonalFlux`, `zonalStreamDeriv`, `exists_lipschitzOnWith_zonalStreamDeriv` (`Remark 2.1`) |
| `Papers/arxiv_2505_12197/PotentialBounds.lean` | Section 2.2 | `chordalInvConv_norm_le` (`Lemma 2.3`(i)), `hasDerivAt_streamFunction_curve` |
| `Papers/arxiv_2505_12197/AngleLift.lean` | Sections 3.1–3.2 | `horizComplex`, `exists_continuous_angleLift`, `angleLift_unique`, `hasDerivWithinAt_angleLift`, `exists_homotopy_angleLift`, `eVariationOn_sphereChart1_ge`, `eVariationOn_le_ofReal_integral_norm_deriv`, `exists_subinterval_in_band` |
| `Papers/arxiv_2505_12197/BiotSavart.lean` | Sections 1.3, 2.2 | `exists_biotSavartSphere_norm_le_of_Lp`, `biotSavartSphere_norm_le` (`Lemma 2.3`(ii)), `biotSavartSphere_eq_orthoGradChart`, `biotSavartSphere_zonal_coordThree_eq_zero`, `integral_mul_biotSavartSphere_coordThree_eq_zero`, `integral_coordThree_mul_absVort_eq` |
| `Papers/arxiv_2505_12197/CaprinoMarchioro.lean` | Section 1.3 | `caprino_marchioro_l1_stability_absVort`, `caprino_marchioro_l1_stability` (`Theorem 1.2`, Caprino–Marchioro 1988), `zonalVortexCap_isL1LyapunovStable`, `BarotropicSolution.toRotatingFrame`, `BarotropicSolution.toRotatingFrame_zonal_l1_eq`, `exists_strictMono_relVort_not_monotone_absVort` |
| `Papers/arxiv_2505_12197/ZonalFlow.lean` | Sections 2.1, 3.1.1 | `hasDerivAt_colatFlow_and_lonFlow_barotropic`, `hasDerivAt_colatFlow_and_lonFlow_orthoGrad` (`Proposition 3.1`), `deriv_streamFunction_zonalVortexCap` (`Lemma 2.2`), `zonalAngularVel`, `zonalChartVelocity_eq`, `zonalBiotSavart_eq` |
| `Papers/arxiv_2505_12197/VelocityEstimates.lean` | Section 2.2 | `orthoGradChart_streamFunction_norm_le`, `vortexCap_velocity_norm_le` (`Lemma 2.3`(ii)), `velocity_diff_norm_le_of_monotone_zonal`, `velocity_diff_norm_lt_of_monotone_zonal`, `velocity_diff_norm_le_vortexCap` (`Lemma 2.3`(iii)) |
| `Papers/arxiv_2505_12197/ZonalWitness.lean` | Sections 1.2–1.3 | `zonalTwist`, `measurePreserving_zonalTwist`, `ZonalVortexCap.toVortexCapSolution`, `exists_nonvacuous_monotone_zonalCap`, `exists_nonvacuous_caprino_marchioro_witness`, `witness_gamma_zero`, `witness_gamma_neg_one`, `witness_gamma_one` |
| `Papers/arxiv_2505_12197/FlowConfinement.lean` | Section 3.1.2 | `flow_confinement` (`Proposition 3.2`), `flow_confinement_unique_lift` |
| `Papers/arxiv_2505_12197/Filamentation.lean` | Sections 1.3, 3.2 | `exists_zonalAngularVel_diff_ne_zero` (`Lemma 3.1`), `filamentation_max_length_lower_bound`, `filamentation_length_lower_bound` (`Proposition 3.3`), `filamentation_near_monotone_zonal_cap` (`Theorem 1.1`), `erratum_zero_perturbation_counterexample`, `filamentation_theorem_nonvacuous` |
| `Papers/arxiv_2505_12197.lean` | — | Root module re-exporting all eleven submodules |

## Formalization Notes

### 1. Omitted `μ ≠ 0` Hypothesis in `Theorem 1.1`, `Lemma 3.1`, and `Proposition 3.3`

- **Source location**: `main.tex` (`arXiv:2505.12197`),
  - Section 1.3, `Theorem 1.1` (`\label{thm filamentation}`, line 180):
    *"There exists $\mu_0>0$, such that for all $\mu\in(-\mu_0,\mu_0)$, there exist
    $\kappa\triangleq\kappa(\mu)>0$ and $T_0\triangleq T_0(\mu)>0$..."*
  - Section 3.2, `Lemma 3.1` (`\label{lem alpha non zero}`, line 689):
    *"There exists $\mu_0>0$ such that for any $\mu\in(-\mu_0,\mu_0)$,
    $\dot{\Phi}_{\star}(\theta_{\mathbf{x}_1}(\mu))-\dot{\Phi}_{\star}(\theta_{\mathbf{x}_0})\neq0$."*
  - Section 3.2, `Proposition 3.3` (`\label{prop length}`, lines 754 and 804):
    *"Then, for any $\mu\in(-\mu_0,\mu_0)$, there exist $\kappa\triangleq\kappa(\mu)>0$ and
    $T_0\triangleq T_0(\mu)>0$..."*
- **Note**: In the introductory paragraph of Section 3.2 (line 680), the perturbation parameter is
  introduced with $0 < |\mu| \ll 1$, whereas the formal statements of `Theorem 1.1`, `Lemma 3.1`,
  and `Proposition 3.3` allow $\mu \in (-\mu_0, \mu_0)$ including $\mu = 0$. At $\mu = 0$,
  $\theta_{\mathbf{x}_1}(0) = \theta_{k_0} = \theta_{\mathbf{x}_0}$, so the differential angular
  velocity $\alpha(0) = \dot{\Phi}_{\star}(\theta_{k_0}) - \dot{\Phi}_{\star}(\theta_{k_0})$
  vanishes identically, and the unperturbed zonal cap evolves by rigid latitudinal rotation
  preserving the arc length $2\pi \sin(\theta_{k_0})$ of the latitude circle $\{\theta = \theta_{k_0}\}$
  for all $t \ge 0$. Hence $\sup_{0 \le t \le T} \mathrm{Length}(\Gamma(t))$ remains bounded by
  $2\pi$ and cannot satisfy $\ge \kappa(T - T_0)$ with $\kappa > 0$ as $T \to \infty$.
- **Lean counterexample & repaired statements (`Papers/arxiv_2505_12197/Filamentation.lean`)**:
  - `Papers.arxiv_2505_12197.erratum_zero_perturbation_counterexample` constructs, for every
    rotation speed $\gamma \in \mathbb{R}$, an explicit 2-zone monotone zonal vortex cap
    (`twoZoneCapPos` for $\gamma \le 0$, `twoZoneCapNeg` for $\gamma > 0$) and its genuine
    stationary `VortexCapSolution γ` (via `ZonalVortexCap.toVortexCapSolution`), proving that at
    $\mu = 0$ the equatorial circle $\gamma_0(s) = \psi_1(\pi/2, 2\pi s)$ has constant arc length
    $2\pi$ (both in `sphereCurveLength` and `eVariationOn`) for all $t \ge 0$, so
    $\sup_{0 \le t \le T} \mathrm{Length}(\gamma_t([0, 1])) < \kappa(T - T_0)$ for sufficiently
    large $T > T_0$.
  - `Papers.arxiv_2505_12197.exists_zonalAngularVel_diff_ne_zero`,
    `Papers.arxiv_2505_12197.filamentation_length_lower_bound`, and
    `Papers.arxiv_2505_12197.filamentation_near_monotone_zonal_cap` restore the intended
    hypothesis $\mu \neq 0$ ($\mu \in (-\mu_0, \mu_0) \setminus \{0\}$).

### 2. Monotonicity of Absolute vs. Relative Vorticity in `Theorem 1.2` and `Remark 1.3`

- **Source location**: `main.tex` (`arXiv:2505.12197`), Section 1.3, `Theorem 1.2`
  (`\label{thm stab CM}`, lines 305–310) and following `Remark` (lines 311–315):
  *"Let $p>2$ and $\omega_{\star}\in L^p(\mathbb{S}^2)$ be a monotone zonal solution of
  \eqref{barotropic model}... Nevertheless, the monotone condition in the Theorem \ref{thm stab CM}
  hits the actual vorticity $\omega$..."*
- **Note**: Under the barotropic model `\eqref{def abso-vort}`–`\eqref{barotropic model}`, the
  Lagrangian-transported quantity conserved in rearrangement class and angular momentum is the
  **absolute vorticity** $\zeta(t, \mathbf{x}) = \omega(t, \mathbf{x}) - 2\gamma x_3$, whereas
  the Coriolis term $2\gamma x_3$ adds rigid solid-body rotation $\gamma \mathbf{e}_3 \times
  \mathbf{x}$ around the vertical axis. Passing to the rotating frame conjugates the $\gamma = 0$
  Euler equations to arbitrary $\gamma \in \mathbb{R}$ while preserving the $L^1(\mathbb{S}^2)$
  distance to any zonal profile; thus stability depends only on the absolute vorticity
  $\zeta_{\star}$, not on whether $\omega_{\star} = \zeta_{\star} + 2\gamma x_3$ is monotone for
  $\gamma \neq 0$ (which aligns with Caprino–Marchioro 1988, Thm. 1.1).
- **Lean formalization & witnesses (`Papers/arxiv_2505_12197/CaprinoMarchioro.lean`)**:
  - `Papers.arxiv_2505_12197.caprino_marchioro_l1_stability` and
    `Papers.arxiv_2505_12197.caprino_marchioro_l1_stability_absVort` prove `Theorem 1.2`
    (Caprino–Marchioro 1988, Thm. 1.1) for every monotone zonal absolute vorticity profile
    $\zeta_{\star}(\mathbf{x}) = f(x_3) \in L^p(\mathbb{S}^2)$ ($p > 2$), yielding stability in
    $\|\omega(t, \cdot) - \omega_{\star}\|_{L^1(\mathbb{S}^2)} =
    \|\zeta(t, \cdot) - \zeta_{\star}\|_{L^1(\mathbb{S}^2)}$.
  - `Papers.arxiv_2505_12197.BarotropicSolution.toRotatingFrame` and
    `Papers.arxiv_2505_12197.BarotropicSolution.toRotatingFrame_zonal_l1_eq` formalize the exact
    rotating-frame conjugacy `BarotropicSolution 0 → BarotropicSolution γ` preserving zonal
    $L^1(\mathbb{S}^2)$ distances; `Papers.arxiv_2505_12197.exists_strictMono_relVort_not_monotone_absVort`
    exhibits an explicit mean-zero profile ($\gamma = 2$, $f(z) = z^2 - 1/3$) whose relative
    vorticity $\omega_{\star}(z) = z^2 - 1/3 + 4z$ is strictly increasing on $[-1, 1]$ while its
    absolute vorticity $\zeta_{\star} = f$ is neither monotone nor antitone.
  - For monotone zonal vortex caps satisfying `\eqref{monotone cond}` (`ZonalVortexCap.IsMonotone γ`),
    both $\zeta_{\star}$ and $\omega_{\star}$ are monotone, and `zonalVortexCap_isL1LyapunovStable`
    follows unconditionally.

## Source & Attribution

- **Title**: *Filamentation near monotone zonal vortex caps*
- **Author(s)**: Gian Marco Marin, Emeric Roulley
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication.
- **Source**: https://arxiv.org/abs/2505.12197 (`arXiv:2505.12197v1`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (https://creativecommons.org/publicdomain/zero/1.0/, legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.
