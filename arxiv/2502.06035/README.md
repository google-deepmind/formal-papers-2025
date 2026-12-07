# Geometric Flows and Space-Periodic Solitons on the Light-Cone (`arXiv:2502.06035v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yun Yang, *"Geometric flows and space-periodic solitons on the light-cone"* (`arXiv:2502.06035v1`, DOI: `https://doi.org/10.1016/j.jde.2026.114666`).

## Overview

This package formalizes the differential geometry of curves on the right half $LC^* = \{x \in \mathbb{E}_1^3 : x_0 > 0,\, \langle x, x \rangle_L = 0\}$ of the three-dimensional Minkowski light-cone, geometric curve evolutions $\partial_t \mathbf{r} = U \mathbf{r} + V \mathbf{Y} + W \mathbf{T}$, the Li–Yau differential Harnack inequality for the light-cone heat flow $\partial_t \mathbf{r} = k_g \mathbf{r}$, the third-order non-stretching centro-affine (KdV) curvature flow $\partial_t \mathbf{r} = (k_g)_s \mathbf{r} - k_g \mathbf{T}$, the complete classification and existence of closed solitons $\mathbf{x}_{p,q}$ ($p/q \in (\sqrt{2/3}, 1)$), the unboundedness and asymptotic cycle-angle behavior of space-periodic solitons rotating around light-like and space-like axes, and the exact general solution and qualitative classification of the associated second-order nonlinear ODEs.

## Modules

- [Papers/arxiv_2502_06035/Defs.lean](Papers/arxiv_2502_06035/Defs.lean): Minkowski inner product (`lorentzInner`, `lorentzInner3`), cross product (`lorentzCross3`), causal classifications, pseudo-planes and quadrics, light-cone Frenet frames (`HasLightConeFrenet`), spherical coordinates `(ψ, ψ cos θ, ψ sin θ)`, Lorentz rotation matrices, Killing vector fields, curve evolution predicates, and depressed cubic / Jacobi $\mathrm{sn}^2$ soliton definitions.
- [Papers/arxiv_2502_06035/LightConeGeometry.lean](Papers/arxiv_2502_06035/LightConeGeometry.lean): Minkowski Frenet Cases 1 and 2 reduction to `{r, T, Y}`, spherical frame formulas, Proposition 2.1 (`prop-plane`) planar intersection characterization, and polar conic classification.
- [Papers/arxiv_2502_06035/CurveEvolution.lean](Papers/arxiv_2502_06035/CurveEvolution.lean): Proof that normal velocity $V = 0$ on $LC^*$, metric and curvature evolution equations, Lemma 3.1 (`lem-kf-c`) Killing field characterization, and a counterexample to the printed `Y_t` equation in Section 3.
- [Papers/arxiv_2502_06035/CubicElliptic.lean](Papers/arxiv_2502_06035/CubicElliptic.lean): Depressed cubic roots $x_1 < x_2 < x_3$, asymptotic limits, monotonicity of $x_2 / x_1$, Jacobi $\mathrm{sn}^2$ curvature ODE, minimal period, and scaling reduction to $\mu = 2$ (plus a counterexample to the printed $-2/3$ scaling exponent in Remark 4.9).
- [Papers/arxiv_2502_06035/LorentzSymmetries.lean](Papers/arxiv_2502_06035/LorentzSymmetries.lean): One-parameter time-like, space-like, and light-like Lorentz transformations, Lemma 2.2 (`lem=kf`), Lorentz axis alignment, universal soliton axis conservation law, and Frenet ODE uniqueness.
- [Papers/arxiv_2502_06035/HeatAndKdVFlow.lean](Papers/arxiv_2502_06035/HeatAndKdVFlow.lean): Example 1.1 shrinking circles, Lemma 3.2 $k_{\min}$ monotonicity, Theorem 1.2 (`thm-hk`) Li–Yau differential Harnack inequality, and Section 3.2 KdV flow conservation laws.
- [Papers/arxiv_2502_06035/ProgressionAngle.lean](Papers/arxiv_2502_06035/ProgressionAngle.lean): Progression angle $\Lambda^\Theta(\lambda, \mu)$ expressed via complete Legendre elliptic integrals $\Pi$, $v \leftrightarrow 1/v$ symmetrization, Proposition 4.8 (`prop-lim`) boundary limits $2\sqrt{2/3}\pi$ and $2\pi$, strict monotonicity, and unique inversion.
- [Papers/arxiv_2502_06035/TimelikeSolitons.lean](Papers/arxiv_2502_06035/TimelikeSolitons.lean): Time-like axis solitons ($\mu > 0$), Proposition 4.4 (`prop-mug0`), Theorem 4.5 (`thm-ang`), Remark 4.6 profile $\psi = -k_g / \sqrt{\mu}$ (with counterexample to the omitted leading minus sign), and non-closure for $\mu \le 0$.
- [Papers/arxiv_2502_06035/ClosedSolitons.lean](Papers/arxiv_2502_06035/ClosedSolitons.lean): Theorem 1.3 complete classification of closed solitons on $LC^*$ (planar ellipses and non-planar $\mathbf{x}_{p,q}$ solitons with coprime $\sqrt{2/3} < p/q < 1$) and converse existence for every coprime $(p, q)$ in $(\sqrt{2/3}, 1)$.
- [Papers/arxiv_2502_06035/LightlikeSolitons.lean](Papers/arxiv_2502_06035/LightlikeSolitons.lean): Light-like axis solitons ($\mu = 0$), Proposition 4.11 (`prop-mu0`), Remark 4.12 (`rem-02pi`), Remark 4.13 incomplete $\Pi$/$\mathrm{am}$ representation, and explicit global $\mu = 0$ soliton construction.
- [Papers/arxiv_2502_06035/LightlikeSolitonBounds.lean](Papers/arxiv_2502_06035/LightlikeSolitonBounds.lean): Proposition 4.14 (`prop-b-lignt`) unboundedness and zero infimum of $\psi$, and Corollary 4.15 (`cor-light`) cycle-angle bounds and limit $\theta(nT) - 2n\pi \to 0$.
- [Papers/arxiv_2502_06035/SpacelikeSolitons.lean](Papers/arxiv_2502_06035/SpacelikeSolitons.lean): Space-like axis solitons ($\mu < 0$), Proposition 4.17 ($z$-axis), Hill/spinor representation, and explicit global $\mu < 0$ soliton construction.
- [Papers/arxiv_2502_06035/SpacelikeSolitonAux.lean](Papers/arxiv_2502_06035/SpacelikeSolitonAux.lean): Remark 4.18 $\cosh$ and incomplete $\Pi$/$\mathrm{am}$ representations on $[0, s_1)$ and multi-period hyperbolic boost iteration.
- [Papers/arxiv_2502_06035/SpacelikeSolitonBounds.lean](Papers/arxiv_2502_06035/SpacelikeSolitonBounds.lean): Proposition 4.19 (`prop-b-space`) unboundedness and zero infimum of $\psi$, and Corollary 4.20 (`cor-space`) cycle-angle bounds and limit $\theta(nT) - 2n\pi \to 0$.
- [Papers/arxiv_2502_06035/NonlinearODE.lean](Papers/arxiv_2502_06035/NonlinearODE.lean): Theorem 1.4 (`thm-ode`) general solution of the second-order radial ODE, Section 4.4 $G(\theta)$ ODE, and Corollary 1.5 boundedness, unboundedness/zero-infimum, repaired fixed point, and counterexample to the printed swapped condition.

## Source Correspondence

| Paper Item | Source Location | Lean Declaration(s) |
| --- | --- | --- |
| Example 1.1 | `cfc250204.tex:241-250` | `shrinkingCircle_isLightConeHeatFlow`, `shrinkingCircle_isClosedLightConeHeatFlow` |
| Theorem 1.2 (`thm-hk`) | `cfc250204.tex:255-260` | `closedHeatFlow_harnack_inequality` |
| Theorem 1.3 (Classification) | `cfc250204.tex:316-323` | `closed_soliton_classification` |
| Theorem 1.3 (Existence) | `cfc250204.tex:316-323` | `exists_closed_timelike_soliton_pq` |
| Theorem 1.4 (`thm-ode`) | `cfc250204.tex:380-392` | `thm14_forward_solution`, `thm14_exists_global_solution`, `thm14_converse_representation`, `thm14_section44_G_ode` |
| Corollary 1.5 | `cfc250204.tex:402-413` | `cor15_bounded_of_neg_norm`, `cor15_unbounded_and_inf_zero_of_nonneg_norm`, `cor15_fixed_point_repaired`, `cor15_printed_fixed_point_counterexample` |
| Proposition 2.1 (`prop-plane`) | `cfc250204.tex:608-611` | `hasLightConeFrenet_mem_pseudoPlane_iff_const_kg`, `hasLightConeFrenet_plane_conic_classification` |
| Lemma 2.2 (`lem=kf`) | `cfc250204.tex:654-657` | `killingTimelike_lightConePolar`, `killingSpacelike_lightConePolar`, `killingLightlike_lightConePolar` |
| Lemma 3.1 (`lem-kf-c`) | `cfc250204.tex:717-725` | `preservesMetricAndCurvature_iff_killing_eqns` |
| Lemma 3.2 (`k_min` monotonicity) | `cfc250204.tex:740-743` | `closedHeatFlow_inf_neg_kg_monotoneOn` |
| Section 3.2 KdV Conservation | `cfc250204.tex:803-807` | `thirdOrderFlow_deriv_integral_g`, `thirdOrderFlow_deriv_integral_kg`, `thirdOrderFlow_deriv_integral_kg_sq`, `thirdOrderFlow_unitSpeed_conservation_laws` |
| Proposition 4.4 (`prop-mug0`) | `cfc250204.tex:863-865` | `timelike_soliton_prop44` |
| Theorem 4.5 (`thm-ang`) | `cfc250204.tex:901-906` | `timelike_soliton_progressionAngle`, `progressionAngle_eq_legendrePic` |
| Proposition 4.8 (`prop-lim`) | `cfc250204.tex:929-934` | `tendsto_progressionAngle_threshold`, `tendsto_progressionAngle_atTop`, `strictMonoOn_progressionAngle`, `progressionAngle_mem_Ioo` |
| Proposition 4.11 (`prop-mu0`) | `cfc250204.tex:1042-1048` | `lightlike_soliton_mu_zero_and_profile` |
| Proposition 4.14 (`prop-b-lignt`) | `cfc250204.tex:1111-1113` | `lightlike_periodic_soliton_unbounded_and_sInf_zero`, `lightlikePsi_unbounded_and_sInf_zero` |
| Corollary 4.15 (`cor-light`) | `cfc250204.tex:1152-1155` | `lightlike_periodic_soliton_cor_4_11`, `lightlikeTheta_cor_4_11` |
| Proposition 4.17 (`z`-axis) | `cfc250204.tex:1184-1189` | `spacelike_soliton_prop412` |
| Proposition 4.19 (`prop-b-space`) | `cfc250204.tex:1232-1234` | `spacelike_soliton_prop413`, `spacelikeSolitonPsi_unbounded_and_inf_zero` |
| Corollary 4.20 (`cor-space`) | `cfc250204.tex:1251-1254` | `spacelike_soliton_cor414`, `spacelikeSolitonTheta_cor414` |

## Formalization Notes

During formalization against `cfc250204.tex` (`arXiv:2502.06035v1`), five minor typographical discrepancies in the source text were identified, proved false as printed via explicit counterexamples (or repaired directly in the definition for the ambient-dimension typo), and paired with repaired statements and full downstream proofs, together with two explicit domain/orientation clarifications:

1. **Ambient dimension in hyperbolic space (`cfc250204.tex:474`)**: Section 2 defines $H^{n-1}(c)$ with ambient space $\mathbb{E}_1^{n-1}$ rather than $\mathbb{E}_1^n$. In `Defs.lean`, `hyperbolicSpace` uses the $n$-dimensional ambient space `Fin n → ℝ` matching `deSitterSpace` and `lightCone`.
2. **Null-normal time derivative $\mathbf{Y}_t$ (`cfc250204.tex:706`)**: Section 3 prints $\mathbf{Y}_t = -(W_s + W k_g)\mathbf{T} - U\mathbf{Y}$. Differentiating $\langle \mathbf{Y}, \mathbf{T} \rangle_L = 0$ gives $\langle \mathbf{Y}_t, \mathbf{T} \rangle_L = -(U_s + W k_g)$, so the true formula is $\mathbf{Y}_t = -(U_s + W k_g)\mathbf{T} - U\mathbf{Y}$. Proved in `Papers.arxiv_2502_06035.curveFlow_deriv_Y`, with the printed formula refuted in `Papers.arxiv_2502_06035.curveFlow_deriv_Y_printed_counterexample` (`CurveEvolution.lean`).
3. **Omitted minus sign in Remark 4.6 (`cfc250204.tex:919`)**: For $\mu > 0$, Remark 4.6 omits the leading minus sign in $\psi(s) = (x_1 + (x_2 - x_1)\mathrm{sn}^2(\cdots)) / \sqrt{\mu}$. Since $x_1 < x_2 < 0$, the printed expression is strictly negative and contradicts $\psi(0) = -x_1/\sqrt{\mu} > 0$. The repaired formula $\psi(s) = -k_g(s)/\sqrt{\mu}$ is proved in `Papers.arxiv_2502_06035.remark44_repaired_psi_solves_ode`, and the printed formula is refuted in `Papers.arxiv_2502_06035.remark44_printed_sign_counterexample` (`TimelikeSolitons.lean`).
4. **Arc-length scaling exponent in Remark 4.9 (`cfc250204.tex:974-975`)**: Reducing $(k_g)_{ss} - \frac{3}{2} k_g^2 + \frac{\lambda}{2} = 0$ with $k_g(s) = (\mu/2)^{1/3} \bar{k}_g(p)$ to $\bar{\mu} = 2$ requires $(ds/dp)^{-2} = (\mu/2)^{1/3}$, i.e., $s = (\mu/2)^{-1/6} p$ rather than the printed $s = (\mu/2)^{-2/3} p$. Proved in `Papers.arxiv_2502_06035.satisfiesSolitonCurvatureODE_scale_mu` and `Papers.arxiv_2502_06035.progressionAngle_scale_mu`, with the printed exponent refuted at $\lambda = \mu = 16$ in `Papers.arxiv_2502_06035.remark47_printed_scaling_counterexample` (`CubicElliptic.lean`).
5. **Swapped fixed-point condition in Corollary 1.5 (`cfc250204.tex:412`)**: When $-c_1^2 + c_2^2 + c_3^2 = 0$ with $(c_1, c_2, c_3) \neq (0, 0, 0)$, the fixed-point condition $u(\theta_0) = u(\theta_0 + 2\pi)$ holds when $(c_2, c_3) = (c_1 \cos \theta_0, c_1 \sin \theta_0)$ (so $-c_1 + c_2 \cos \theta_0 + c_3 \sin \theta_0 = 0$), whereas the printed swapped condition $c_1 \sin \theta_0 = c_2$, $c_1 \cos \theta_0 = c_3$ fails whenever $c_2 \neq c_3$. Proved in `Papers.arxiv_2502_06035.cor15_fixed_point_repaired`, with the printed condition refuted in `Papers.arxiv_2502_06035.cor15_printed_fixed_point_counterexample` (`NonlinearODE.lean`).
6. **Closedness / spatial-periodicity hypothesis in Theorem 1.2 (`cfc250204.tex:255-260`) and Lemma 3.2 (`cfc250204.tex:740-743`)**: The manuscript states Lemma 3.2 and Theorem 1.2 for an immersed solution to the light-cone heat flow $\partial_t \mathbf{r} = k_g \mathbf{r}$ without explicitly stating closedness, whereas the proofs in Section 3.1 (`cfc250204.tex:740-789`) rely on the compact maximum principle (attaining global spatial infima and applying barrier minima, as for closed curves such as the shrinking circles in Example 1.1 at `cfc250204.tex:241-250`). Accordingly, `Papers.arxiv_2502_06035.closedHeatFlow_inf_neg_kg_monotoneOn` and `Papers.arxiv_2502_06035.closedHeatFlow_harnack_inequality` (`HeatAndKdVFlow.lean`) make this closedness / spatial $L$-periodicity hypothesis explicit via `IsClosedLightConeHeatFlow` (representing smooth closed curves on `AddCircle L`).
7. **Positive polar orientation in `HasPolarLift` (`cfc250204.tex:605-606`)**: Section 2 writes $ds / d\theta = \psi$ for polar graphs $\psi = \psi(\theta)$ on $LC^*$; `HasPolarLift` (`Defs.lean`) records the equivalent positive angular orientation $\theta'(s) = (\psi(s))^{-1}$ globally along unit-speed curves on $LC^*$.

## Source & Attribution

- **Title**: *Geometric flows and space-periodic solitons on the light-cone*
- **Author(s)**: Yun Yang
- **Copyright**: Copyright © 2025 Yun Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.06035 (`arXiv:2502.06035v1`); DOI: https://doi.org/10.1016/j.jde.2026.114666; arXiv math.DG
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
