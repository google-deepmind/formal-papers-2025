# Asymptotically Well-Balanced Geostrophic Reconstruction Schemes for the 2D Rotating NLSWE in Spherical Coordinates

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Asymptotically well-balanced geostrophic reconstruction finite volumes numerical schemes for the 2D rotating NLSWE in spherical coordinates*
- **Author(s)**: Alejandro González del Pino, Manuel Jesús Castro Díaz, Jorge Macías Sánchez
- **Copyright**: Copyright © 2025 Alejandro González del Pino, Manuel Jesús Castro Díaz, Jorge Macías Sánchez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.16002 (`arXiv:2510.16002v1`); arXiv physics.ao-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This directory formalizes the continuous PDE systems, finite-volume discretizations, well-balanced
geostrophic reconstruction operators, asymptotic well-balancing proofs, time-integration stability
properties, and analytical benchmark setups of `arXiv:2510.16002v1` (Sections 1–5 and Supplementary
Materials `SM1`–`SM2` in `anc/supplementary.pdf`).

All formalized definitions and theorems are proved `sorry`-free under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero `megatheorem` axioms,
and zero open-conjecture hypotheses, strictly inside `namespace Papers.arxiv_2510_16002`. Four
statement discrepancies identified in `arXiv:2510.16002v1` (Remark 2's fixed-mesh
$\mathcal{O}(\epsilon\Delta\varphi^2)$ Coriolis quadrature residual in Section 4.2.4, the sign in
Section 4.2.3's third-order Gauss quadrature constant $C$, the missing exponential in Section 5.3's
normalization constant $e_n$, and Section 4.2.1 Steps 1/5 ($p_{h_\sigma,i}$ jump, $p_0^a \neq 0$
residual) alongside Theorem 1 fixed-mesh North-South neighbor jump behavior) are witnessed with
compiling counterexamples and proved in sharp repaired form; see `## Formalization Notes` below
(no downstream deductive claims in `arXiv:2510.16002v1` are omitted). Empirical GPU simulation plots
and converged $L^1$ accuracy tables in Sections 5.1–5.5 lie outside the deductive theorem scope.

## Formalization Notes

1. **Remark 2 fixed-mesh $\mathcal{O}(\epsilon\Delta\varphi^2)$ Coriolis quadrature residual
   (Section 4.2.4, `review1_ex_article.tex:877-881`, `arXiv:2510.16002v1`)**:
   Because the third-order local geostrophic free-surface approximation (4.11) freezes the Coriolis
   parameter at the cell center $f_i = 2\Omega\sin\varphi_i$ while the third-order $2 \times 2$
   Gauss volume quadrature rule evaluates `sourcePhi1` at off-center Gauss nodes
   $\varphi_\pm = \varphi_i \pm \Delta\varphi/\sqrt{12}$ with latitude-dependent
   $f(\varphi_\pm) = 2\Omega\sin\varphi_\pm \neq f_i$, the momentum components of
   `semidiscreteRHSOrder3` retain an $\mathcal{O}(\epsilon\Delta\varphi^2)$ residual at fixed mesh.
   This is disproved in `Papers.arxiv_2510_16002.awbOrder3_fixedMesh_not_isBigO_sq`
   (standing-hypothesis witness `Papers.arxiv_2510_16002.awbOrder3_earth_midlat_witness`), with
   sharp repairs under fixed-mesh mass conservation
   (`Papers.arxiv_2510_16002.awbOrder3_mass_isBigO_fixedMesh`), fixed-mesh frozen Coriolis
   (`Papers.arxiv_2510_16002.awbOrder3_frozenCoriolis_isBigO_fixedMesh`), and mesh-Rossby coupling
   $\Delta\theta, \Delta\varphi = \mathcal{O}(|\epsilon|)$
   (`Papers.arxiv_2510_16002.awbOrder3_meshCoupled_isBigO` and
   `Papers.arxiv_2510_16002.awbOrder3_endToEnd_cweno_meshCoupled_isBigO`).
2. **Third-order Gauss quadrature constant $C$ and general null-divergence projection
   (Section 4.2.3, `review1_ex_article.tex:682-683, 715`, `arXiv:2510.16002v1`)**:
   Evaluating the $2 \times 2$ Gauss quadrature average of $\eta^*(\theta,\varphi)\cos\varphi$
   against $\eta_{\sigma,i}$ isolates $+\sqrt{3}\,\Delta\varphi(18 u_0 - \Delta\varphi^2 u_4)(\cos\varphi_+ - \cos\varphi_-)$
   inside the second bracket of $C$ (whereas lines 682–683 print the opposite sign inside that
   parenthetical). The literal printed formula is refuted by
   `Papers.arxiv_2510_16002.localC3Unrepaired_gauss2x2_avg_ne`, and the repaired constant
   `Papers.arxiv_2510_16002.localC3` is verified in
   `Papers.arxiv_2510_16002.localEtaSigma3_gauss2x2_avg_eq`. To preserve full generality of
   Section 4.2.3's unspecified null-divergence projection (`review1_ex_article.tex:715`),
   `LocalGeostrophicEquilibrium.lean` introduces the general predicate
   `Papers.arxiv_2510_16002.IsDivFreeProjection3`, and `EndToEndCWENO.lean` proves the
   projection-parametric end-to-end theorem
   `Papers.arxiv_2510_16002.awbOrder3_endToEnd_cweno_meshCoupled_isBigO_of_proj`, specialized both
   to the canonical orthogonal $\ell^2$-projection (`cwenoDivFreeCoeffs3` in
   `awbOrder3_endToEnd_cweno_meshCoupled_isBigO`) and to an asymmetric projection
   `uKeepDivFreeProj3` (`awbOrder3_cweno_earth_midlat_altProj_witness`).
3. **Normalization constant $e_n$ in the Galewsky zonal jet (Section 5.3,
   `review1_ex_article.tex:1088`, `arXiv:2510.16002v1`)**:
   Line 1088 omits $\exp(\cdot)$ and prints $e_n = -4 / (\varphi_1 - \varphi_0)^2 < 0$, reversing
   the jet sign instead of attaining peak velocity $u_{\max} = 80\,\mathrm{m/s}$ at the strip
   midpoint. The literal printed formula is refuted by
   `Papers.arxiv_2510_16002.galewskyZonalVelUnrepaired_midpoint_lt_zero`, while the repaired
   profile with $e_n = \exp(-4 / (\varphi_1 - \varphi_0)^2)$ is formalized in
   `Papers.arxiv_2510_16002.galewskyZonalVel` (`Papers.arxiv_2510_16002.galewskyZonalVel_midpoint`).
4. **Section 4.2.1 Steps 1 & 5 and Theorem 1 fixed-mesh vs. mesh-coupled genuine-neighbor behavior
   (`review1_ex_article.tex:430-494, 722-735`, `arXiv:2510.16002v1`)**:
   Applying literal Step 1 (`musclRecon2D` on $h_\sigma$) produces inter-cell edge jumps across
   latitudes even at $\epsilon = 0$, literal Step 5 with nonzero constant atmospheric pressure
   $p_0^a \neq 0$ leaves a nonzero $\epsilon = 0$ meridional momentum residual
   (`Papers.arxiv_2510_16002.awbOrder2_literal_step1_and_step5_p0a_discrepancy`), and passing
   genuine North–South neighbor reconstructions (whose local equilibria freeze $f_j \neq f_i$) at
   fixed mesh yields a mass residual not in $\mathcal{O}(\epsilon^2)$
   (`Papers.arxiv_2510_16002.awbOrder2_ns_neighbor_fixedMesh_not_isBigO_sq`). Normalizing the
   constant atmospheric pressure gradient contribution to zero ($p^a \equiv 0$, i.e., $p_0^a = 0$) is
   mathematically required for literal Step 5 even under mesh-Rossby coupling: because
   $(p_0^a / (\rho g))\sigma(\varphi)$ is $\mathcal{O}(1)$ in $\epsilon$ and nonlinear in $\varphi$,
   minmod-limited piecewise-linear reconstruction of $\overline{p_\sigma^a}$ introduces an
   uncompensated $\mathcal{O}(\Delta\varphi)$ slope error—hence a nonzero $\mathcal{O}(1)$ residual
   at $\epsilon = 0$ (`cm 0` has $\Delta\varphi = c_\varphi$) and an $\mathcal{O}(|\epsilon|)$
   residual under $\Delta\varphi = \mathcal{O}(|\epsilon|)$—whenever $p_0^a \neq 0$. Under
   $p^a \equiv 0$, we formalize both the fixed-mesh East–West genuine-neighbor theorem
   `Papers.arxiv_2510_16002.awbOrder2_endToEnd_muscl_isBigO` (`awbOrder2_earth_midlat_witness`) and
   the full 4-edge genuine-neighbor mesh-coupled second-order MUSCL theorem
   `Papers.arxiv_2510_16002.awbOrder2_endToEnd_muscl_meshCoupled_isBigO`
   (`MeshCoupledMUSCL.lean`, with joint Earth mid-latitude witness
   `Papers.arxiv_2510_16002.awbOrder2_muscl_meshCoupled_earth_midlat_witness`), alongside the
   4-edge mesh-coupled CWENO theorem
   `Papers.arxiv_2510_16002.awbOrder3_endToEnd_cweno_meshCoupled_isBigO_of_proj`.

## Module Architecture

| Module | Paper Coverage | Main Contents |
| :--- | :--- | :--- |
| [`SphericalNLSWE.lean`](Papers/arxiv_2510_16002/SphericalNLSWE.lean) | Sections 2, 4.1, 4.2.4 | Spherical rotating NLSWE systems, conservative splitting, rotational invariance, asymptotic linearization, geostrophic equilibrium and meridional compatibility |
| [`FiniteVolumeScheme.lean`](Papers/arxiv_2510_16002/FiniteVolumeScheme.lean) | Section 3, `SM1`, Figure 1 | Longitude-latitude cells, 5-/9-cell stencils, midpoint & 2-point Gauss quadrature via `PaperLib` `Quadrature.UnitRule`, 1D PVM & 2D rotated fluctuations, `semidiscreteRHSOrder2` & `semidiscreteRHSOrder3` |
| [`WellBalancedReconstruction.lean`](Papers/arxiv_2510_16002/WellBalancedReconstruction.lean) | Sections 4.2, 4.2.1, Figure 1 | `IsExactlyWellBalanced`, 5-step well-balanced reconstruction `wbReconstruct`, water-at-rest equilibrium, 2D MUSCL and 2D CWENO operators |
| [`LocalGeostrophicEquilibrium.lean`](Papers/arxiv_2510_16002/LocalGeostrophicEquilibrium.lean) | Sections 4.2.2, 4.2.3 | 2nd-/3rd-order local geostrophic fields (`localEta2`, `localEta3`), 5-cell least squares (`cond_2 = 2`), Gauss constant `localC3` & Section 4.2.3 sign counterexample, 3rd-order normal-matrix `cond_2` quadrupling under mesh halving, general predicate `IsDivFreeProjection3`, canonical CWENO null-divergence projection |
| [`AsymptoticWellBalanced.lean`](Papers/arxiv_2510_16002/AsymptoticWellBalanced.lean) | Sections 4.2.1 Remark 1, 4.2.4 Theorem 1 | Full-scheme water-at-rest exact well-balancing, Theorem 1 `(4.13)` (`awbOrder2_semidiscreteRHS_isBigO`) and proof chain `(4.14)`–`(4.21)` |
| [`EndToEndMUSCL.lean`](Papers/arxiv_2510_16002/EndToEndMUSCL.lean) | Sections 4.2.1, 4.2.2, 4.2.4 Theorem 1 | End-to-end 2nd-order fixed-mesh MUSCL wiring (`awbOrder2_endToEnd_muscl_isBigO`), Earth mid-latitude witness, Section 4.2.1 / Theorem 1 counterexamples (literal Step 1/5 $p_0^a \neq 0$ and fixed-mesh North-South neighbor jumps) |
| [`ThirdOrderAWBRemark.lean`](Papers/arxiv_2510_16002/ThirdOrderAWBRemark.lean) | Sections 4.2.3, 4.2.4 Remark 2 | $\epsilon$-scaled 3rd-order geostrophic state, fixed-mesh $\mathcal{O}(\epsilon\Delta\varphi^2)$ asymptotic expansion & Remark 2 counterexample, sharp repairs (fixed-mesh mass, fixed-mesh frozen-Coriolis, mesh-Rossby coupled scheme) |
| [`ThirdOrderPerturbation.lean`](Papers/arxiv_2510_16002/ThirdOrderPerturbation.lean) | Sections 3, 4.2.4 Remark 2 | Uniform non-sonic Lipschitz and perturbation stability bounds for `fluctuation1D`, `fluctuation2D`, `semidiscreteRHSOrder2`, and `semidiscreteRHSOrder3` |
| [`MeshCoupledMUSCLBase.lean`](Papers/arxiv_2510_16002/MeshCoupledMUSCLBase.lean) | Sections 4.2.1, 4.2.2, 4.2.4 Theorem 1 | 4-edge genuine-neighbor mesh-coupled MUSCL operator (`musclAwb2MeshCoupledRHS`), exact-state $\mathcal{O}(\epsilon^2)$ bound, and exact $\epsilon = 0$ evaluation |
| [`MeshCoupledMUSCL.lean`](Papers/arxiv_2510_16002/MeshCoupledMUSCL.lean) | Sections 4.2.1, 4.2.2, 4.2.4 Theorem 1 | Uniform single-cell accuracy (`musclAwb2_cell_approx`), end-to-end 4-edge genuine-neighbor mesh-coupled 2nd-order MUSCL theorem (`awbOrder2_endToEnd_muscl_meshCoupled_isBigO`), Earth mid-latitude witness |
| [`CWENOApproximation.lean`](Papers/arxiv_2510_16002/CWENOApproximation.lean) | Sections 4.2.1, 4.2.3, 4.2.4 | CWENO-Z basis representation, $2 \times 2$ Gauss quadrature exactness, bivariate Jiang-Shu indicator perturbation bounds, trigonometric Taylor remainders |
| [`CWENOWellBalancedBase.lean`](Papers/arxiv_2510_16002/CWENOWellBalancedBase.lean) | Sections 4.2.1, 4.2.3 | Full 9-cell 3rd-order CWENO well-balanced pipeline (`cwenoAwb3WbRecWith`, `cwenoAwb3WbRec`), box bounds, general `IsDivFreeProjection3` stability, Step-1 `phσ` quadratic bound |
| [`CWENOWellBalancedCell.lean`](Papers/arxiv_2510_16002/CWENOWellBalancedCell.lean) | Sections 4.2.1, 4.2.3, 4.2.4 | Uniform single-cell $\mathcal{O}(|\epsilon|^3)$ value and $\mathcal{O}(|\epsilon|^2)$ gradient accuracy theorem (`cwenoAwb3_cell_approx_of_proj`) for `cwenoAwb3WbRecWith` |
| [`EndToEndCWENO.lean`](Papers/arxiv_2510_16002/EndToEndCWENO.lean) | Sections 4.2.1, 4.2.3, 4.2.4 Remark 2 | $\epsilon = 0$ exact evaluation, end-to-end 3rd-order CWENO mesh-coupled $\mathcal{O}(\epsilon^2)$ theorem for arbitrary `IsDivFreeProjection3` (`awbOrder3_endToEnd_cweno_meshCoupled_isBigO_of_proj`), canonical specialization, Earth mid-latitude witnesses |
| [`TimeIntegrationAndCFL.lean`](Papers/arxiv_2510_16002/TimeIntegrationAndCFL.lean) | Sections 3, 5 | TVD RK2 / RK3 strong stability preservation, global spherical CFL time step, `Geos-NAWB2`/`NAWB3` vs. `Geos-AWB2`/`AWB3` |
| [`NumericalBenchmarks.lean`](Papers/arxiv_2510_16002/NumericalBenchmarks.lean) | Sections 1, 5.1–5.5, `SM2` | Cartesian rotating SWE & jets `(1.3)`–`(1.5)`, Chertock vortex, Gaussian hump, Galewsky zonal jet + `SM2` balanced height integral `(SM2.2)` + $e_n$ normalization counterexample, perturbation & PV, NTHMP pressure profile bounds |
