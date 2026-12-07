# Extension of a problem of Euler in $\mathbb{H}^2$ and in $\mathbb{S}^2$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, propositions, theorems, corollaries, and
remarks in Muhittin Evren Aydin, Antonio Bueno, and Rafael López, *"Extension of a problem of Euler
in $\mathbb{H}^2$ and in $\mathbb{S}^2$"* (`arXiv:2510.00544v1`).

## Source & Attribution

- **Title**: *Extension of a problem of Euler in $\mathbb{H}^2$ and in $\mathbb{S}^2$*
- **Author(s)**: Muhittin Evren Aydin, Antonio Bueno, Rafael López
- **Copyright**: Copyright © 2025 Muhittin Evren Aydin, Antonio Bueno, Rafael López (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.00544 (`arXiv:2510.00544v1`, staged source `stationary-curves-s2h2-submission.tex`, dated 2025-10-01); arXiv math.DG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, theorems, corollaries, and mathematical remarks in the compiled
source (`stationary-curves-s2h2-submission.tex`, `arXiv:2510.00544v1`)
are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no
extra axioms, conjectures, or `sorry`s. Figures 1 and 2 of the paper are numerical plots of example
curves rather than mathematical theorems and are outside formal proof scope.

The ambient geometric carriers are the shared Lorentzian hyperboloid model
`HypPlane := TauCeti.HyperboloidSpace (EuclideanSpace ℝ (Fin 2))` for $\mathbb{H}^2$ and the unit
$2$-sphere model `Sphere2 := SpaceForm.SphereSpace 2 1` for $\mathbb{S}^2$, with reference north
pole $N = (0, 0, 1)$ in both spaces. Every public declaration in `Papers/arxiv_2510_00544/` lives
inside `namespace Papers.arxiv_2510_00544`.

A small number of printed sign, interval-endpoint, and parametrization discrepancies identified
during formalization are documented with compiling counterexamples on `HypPlane` and `Sphere2` and
repaired formal statements in `## Formalization Notes` below.

## Module Map

| Module | Source sections | Main results |
| :--- | :--- | :--- |
| `Papers.arxiv_2510_00544.Variational` | Secs. 2.1, 2.4, 3.1 | Fundamental lemma of variations for $C^2$ variations (`eq_zero_on_Icc_of_integral_mul_eq_zero`), polar energy `polarEnergy`, Euler–Lagrange equivalence (`isPolarStationary_iff_polarCurvatureBracket`), conserved angular first integral (`polarFirstIntegral_const_on`), reduced radial ODE (`polar_unitSpeed_ode_of_firstIntegral`) |
| `Papers.arxiv_2510_00544.Hyperbolic.Geometry` | Secs. 1, 2.1 | `HypPlane`, `hypNorthPole`, polar map `hypPsi`, distance `dist_hypPsi_northPole`, speed `hypSpeed`, energy `hypEnergy`, outward/inward normals `hypNormal`/`hypInwardNormal`, curvatures `hypCurvature`/`hypOutwardCurvature`, radial tangent `hypRayTangent` |
| `Papers.arxiv_2510_00544.Hyperbolic.Stationary` | Secs. 2.1, 2.2 | Variational `IsHyperbolicStationary` and `IsHyperbolicStationaryOn`, polar lifting `exists_hypPsi_lift`, coordinate and geometric Euler–Lagrange characterizations (`isHyperbolicStationaryOn_hypPsi_iff_coord`, `isHyperbolicStationary_iff_curvature`, Propositions 2.1 & 2.2), rotations/reflections fixing $N$ (`isometry_fixing_northPole_eq_rotate_or_reflect`, `isometry_fixing_northPole_preserves_stationary`, Remark 2.3) |
| `Papers.arxiv_2510_00544.Hyperbolic.ConstCurvature` | Sec. 2.2 | Radial geodesics (`hypGeodesic_through_northPole_stationary`), centered circles (`hypCircle_centered_northPole_stationary_iff`), constant-curvature level sets (`hypConstCurvSet`, `hypCurvature_of_mem_hypConstCurvSet`, `exists_hypConstCurvSet_of_const_curvature`, Proposition 2.4), stationary constant-curvature classification for $\alpha \ne 0$ (`hyperbolic_constCurvature_stationary_classification`, `hyperbolic_constCurvature_stationary_iff`, Theorem 2.5), and curves of constant curvature through $N$ (`hypConstCurvSet_through_northPole_classification`) |
| `Papers.arxiv_2510_00544.Hyperbolic.Rigidity` | Sec. 2.2 | Symmetry rigidity converses for $\alpha \ne 0$ (`eq_northPole_of_maps_stationary_to_stationary`, `eq_northPole_of_maps_circle_stationary`, Remark 2.3), $\alpha = 0$ Lorentz boost counterexample (`not_eq_northPole_of_maps_stationary_zero`), and $\alpha = 0$ non-radial geodesic boundary example (`exists_nonRadial_geodesic_stationary_zero`) |
| `Papers.arxiv_2510_00544.Hyperbolic.MaximumPrinciple` | Sec. 2.3 | Weighted curvature `hypWeightedCurvature`, gradient identity `hasDerivAt_alpha_mul_log_dist`, geometric comparison & ODE-uniqueness maximum principle (`hyp_maximumPrinciple_le`, `hyp_maximumPrinciple_eq_of_const_weightedCurvature`, Proposition 2.6), closed-curve classification (`hyperbolic_closed_stationary_eq_circle`, Theorem 2.7), unboundedness for $\alpha \ge -1$ (`hyperbolic_stationary_unbounded_of_isClosed_image`, `hyperbolic_stationary_unbounded_of_proper_punctured`, `hyperbolic_stationary_unbounded_of_proper`, Corollary 2.8) |
| `Papers.arxiv_2510_00544.Hyperbolic.Parametrization` | Sec. 2.4 | Conserved first integral `hypFirstIntegral`, reduced radial ODE `hyp_radial_ode_of_stationary` (Remark 2.10), integral and local-inverse parametrizations (`hyp_stationary_param_integrals`, `hyp_stationary_param_inverse`, Theorem 2.9), admissible domain classification (`hypAdmissibleDomain_*`) |
| `Papers.arxiv_2510_00544.Spherical.Geometry` | Secs. 1, 3.1, 3.3 | `Sphere2`, `sphNorthPole`, open hemispheres `upperHemisphere`/`lowerHemisphere`, polar map `sphPsi`, speed `sphSpeed`, energy `sphEnergy`, normal `sphNormal`, curvature `sphCurvature`, radial tangent `sphRayTangent` |
| `Papers.arxiv_2510_00544.Spherical.Stationary` | Sec. 3.1 | Variational `IsSphericalStationary` and `IsSphericalStationaryOn`, polar lifting `exists_sphPsi_lift`, Euler–Lagrange characterizations (`isSphericalStationaryOn_sphPsi_iff_coord`, `isSphericalStationary_iff_curvature`, Proposition 3.1) |
| `Papers.arxiv_2510_00544.Spherical.Symmetry` | Sec. 3.1 | Rotations `sphRotate`, reflections `sphReflect`, ambient orthogonal extensions (`exists_linearIsometryEquiv_of_sphereIsometry`), and invariance under isometries fixing $N$ (`sphIsometry_fixing_northPole_preserves_stationary`) |
| `Papers.arxiv_2510_00544.Spherical.ConstCurvature` | Sec. 3.2 | Spherical examples (`sphGeodesic_through_northPole_stationary`, `sphCircle_centered_northPole_stationary_iff`, `range_neg_mul_cot_Ioo`), constant-curvature level sets (`sphConstCurvSet`, `sphCurvature_of_mem_sphConstCurvSet`, `exists_sphConstCurvSet_of_const_curvature`, Proposition 3.2), stationary constant-curvature classification (`spherical_constCurvature_stationary_classification`, `exists_meridian_or_circle_of_const_curvature_stationary`, Proposition 3.3), symmetry converses |
| `Papers.arxiv_2510_00544.Spherical.MaximumPrinciple` | Sec. 3.3 | Weighted curvature `sphWeightedCurvature`, geometric comparison & ODE-uniqueness maximum principle (`sph_maximumPrinciple_le`, `sph_maximumPrinciple_eq_of_const_weightedCurvature`), hemisphere sign theorems (`spherical_closed_stationary_upperHemisphere_alpha_neg`, `spherical_closed_stationary_lowerHemisphere_alpha_pos`, Theorem 3.4), lower bound $\alpha > -1$ (`spherical_stationary_alpha_gt_neg_one_of_isClosed_image`, `_of_isClosed_in_punctured`, `_of_periodic`, Theorem 3.5) |
| `Papers.arxiv_2510_00544.Spherical.Parametrization` | Sec. 3.4 | Conserved first integral `sphFirstIntegral`, reduced radial ODE `sph_radial_ode_of_stationary`, integral and local-inverse parametrizations (`sph_stationary_param_integrals`, `sph_stationary_param_inverse`, Theorem 3.6), admissible domain classification (`sphAdmissibleDomain_*`) |
| `Papers.arxiv_2510_00544.EnergyMinimization` | Secs. 2.5, 3.5 | Arc-length distance bounds (`dist_le_integral_hypSpeed`, `dist_le_integral_sphSpeed`), hyperbolic and spherical ray and through-$N$ geodesic minimizers (`hypEnergy_ray_minimizer`, `hypEnergy_geodesic_through_northPole_minimizer`, `sphEnergy_ray_minimizer`, `sphEnergy_geodesic_through_northPole_minimizer`, Theorems 2.11 & 3.7), south-pole geodesic energy formula (`sphEnergy_geodesic_through_southPole`, Remark 3.8) |
| `Papers.arxiv_2510_00544.Witnesses` | Secs. 2.1–3.4 | Compiling counterexamples for all verified source discrepancies and intended-domain non-vacuity witnesses, including Picard–Lindelöf constructions of non-constant-curvature stationary curves (`exists_nonConstCurv_hypStationary_witness`, `exists_nonConstCurv_sphStationary_witness`) |

## Formalization Notes

- **Standing assumptions and symmetry converses**: As stated in Section 1 of
  `stationary-curves-s2h2-submission.tex` (`arXiv:2510.00544v1`), $\alpha \ne 0$ is assumed in the
  constant-curvature classifications (Theorem 2.5 and Proposition 3.3; the boundary counterexample
  `Papers.arxiv_2510_00544.exists_nonRadial_geodesic_stationary_zero` shows non-radial geodesics are
  $0$-stationary), and stationary curves avoid $N$ (and additionally $-N$ in $\mathbb{S}^2$ so that
  polar coordinates and the minimizing ray tangent $\xi$ are smooth). In the isometry-rigidity
  converses (`Papers.arxiv_2510_00544.eq_northPole_of_maps_stationary_to_stationary` and
  `Papers.arxiv_2510_00544.sph_eq_northPole_of_maps_stationary_to_stationary`), invariance under an
  isometry $T$ is stated on subintervals avoiding $T^{-1}(N)$ (and $T^{-1}(-N)$ in $\mathbb{S}^2$).
- **Properly immersed curves in $\mathbb{S}^2$ (Theorem 3.5)**: Because $\mathbb{S}^2$ is
  compact, a map from a non-compact open interval $I \subseteq \mathbb{R}$ cannot be topologically
  proper into $\mathbb{S}^2$ (and by conservation of `sphFirstIntegral`, no $\alpha$-stationary
  curve on an open interval $I$ bounded away from $N$ can be proper into
  $\mathbb{S}^2 \setminus \{N, -N\}$). Theorem 3.5 (`stationary-curves-s2h2-submission.tex:635`)
  is therefore formalized in three non-vacuous forms: for closed image in $\mathbb{S}^2$
  (`Papers.arxiv_2510_00544.spherical_stationary_alpha_gt_neg_one_of_isClosed_image`), closed
  image in $\mathbb{S}^2 \setminus \{N, -N\}$ with $N \notin \overline{\gamma(I)}$
  (`Papers.arxiv_2510_00544.spherical_stationary_alpha_gt_neg_one_of_isClosed_in_punctured`), and
  periodic closed curves (`Papers.arxiv_2510_00544.spherical_stationary_alpha_gt_neg_one_of_periodic`).
- **Unit normal orientation in $\mathbb{H}^2$ (`stationary-curves-s2h2-submission.tex:134–150, 194–197`, `arXiv:2510.00544v1`)**:
  Equation (7) defines $\mathbf{n}(t) = (\gamma'(t) \times_{-1} \gamma(t)) / |\gamma'(t)|_{-1}$
  with the printed coordinate vector pointing *outward* from $N$, whereas line 196 prints
  $\langle \mathbf{n}, \xi \rangle_{-1} = -v' \sinh(u) / |\gamma'|_{-1}$ and Equation (8) prints
  the inward geodesic curvature. Because both signs reverse together, Equation (11) is invariant
  under normal orientation. `Papers.arxiv_2510_00544.errata_hypNormal_sign_discrepancy` exhibits
  both conventions on $\gamma(t) = \Psi(1, t)$, and `Papers.arxiv_2510_00544.hypNormal` /
  `Papers.arxiv_2510_00544.hypInwardNormal` together with
  `Papers.arxiv_2510_00544.hypCurvature_eq_stationary_iff_outward` formalize the equivalence.
- **Introductory parameter value for centered circles in $\mathbb{H}^2$ (`stationary-curves-s2h2-submission.tex:219`, `arXiv:2510.00544v1`)**:
  The prose sentence at line 219 writes $\alpha = r \cosh(r)$ before deriving the exact condition
  $\alpha = -r \coth(r)$ at line 225. `Papers.arxiv_2510_00544.errata_hypCircle_prose_alpha_counterexample`
  verifies at $r = 1$ that `t ↦ hypPsi 1 t` is not $(1 \cdot \cosh 1)$-stationary, and
  `Papers.arxiv_2510_00544.hypCircle_centered_northPole_stationary_iff` proves $\alpha = -r \coth(r)$.
- **Signed curvature of horocycles (`stationary-curves-s2h2-submission.tex:237–243`, Proposition 2.4(3), `arXiv:2510.00544v1`)**:
  With normal $\mathbf{n}(p) = -\lambda(\tau p + a)$, $\lambda = 1 / \sqrt{\tau^2 + \delta}$, and
  signed curvature $\kappa = \lambda \tau$, horocycles ($\delta = 0$, $\tau \ne 0$) satisfy
  $\kappa = \tau / |\tau| = \pm 1$ (in particular $\kappa = -1$ when $\tau < 0$, which holds for
  every future-directed null vector $a$ with $a_3 > 0$).
  `Papers.arxiv_2510_00544.errata_horocycle_curvature_sign_counterexample` exhibits a unit-speed
  horocycle in $C_{a, -1}$ with $\kappa(0) = -1 \ne 1$, and
  `Papers.arxiv_2510_00544.hypCurvature_of_mem_hypConstCurvSet` /
  `Papers.arxiv_2510_00544.exists_hypConstCurvSet_of_const_curvature` formalize the signed formula
  $\kappa = \tau / \sqrt{\tau^2 + \delta}$ and $|\kappa| = 1$ for horocycles.
- **Admissible radial domain at $c = f(u_0)$ for $\alpha < -1$ in $\mathbb{H}^2$ (`stationary-curves-s2h2-submission.tex:419–426`, `arXiv:2510.00544v1`)**:
  For $\alpha < -1$, $f(u) = u^\alpha \sinh(u)$ strictly decreases on $(0, u_0]$ and strictly
  increases on $[u_0, \infty)$, so $\{u > 0 : f(u) > f(u_0)\}$ is $(0, \infty) \setminus \{u_0\}$
  rather than $(u_0, \infty) \setminus \{u_0\}$.
  `Papers.arxiv_2510_00544.errata_hypAdmissibleDomain_lt_neg_one_eq_counterexample` checks
  $u_0 / 2 \in \mathrm{hypAdmissibleDomain}(-2, f(u_0))$, and
  `Papers.arxiv_2510_00544.hypAdmissibleDomain_of_lt_neg_one_eq` proves
  `hypAdmissibleDomain α c = Set.Ioi 0 \ {u₀}`.
- **Sign in the reduced second-order radial ODE in $\mathbb{H}^2$ (`stationary-curves-s2h2-submission.tex:430–435`, Remark 2.10, `arXiv:2510.00544v1`)**:
  Differentiating $(u')^2 + c^2 / (u^{2\alpha} \sinh^2 u) = 1$ yields
  $u'' = \frac{c^2}{u^{2\alpha + 1} \sinh^2 u}(\alpha + u \coth u)$ rather than
  $(\alpha - u \coth u)$. `Papers.arxiv_2510_00544.errata_hypRadialODE_sign_counterexample`
  verifies the discrepancy along the unit-speed stationary circle $u(t) = 1$, $v(t) = t / \sinh(1)$,
  and `Papers.arxiv_2510_00544.hyp_radial_ode_of_stationary` proves the identity with
  $\alpha + u \coth u$.
- **Geodesic branch parametrization on $[a_1, 0]$ in Theorem 2.11(2) (`stationary-curves-s2h2-submission.tex:473–478`, `arXiv:2510.00544v1`)**:
  For $a_1 < 0 < a_2$, the first branch of the geodesic joining $p_1$ to $p_2$ through $N$ is
  $\beta(t) = \Psi(-t, v_0)$ on $[a_1, 0]$ rather than $\Psi(a_1 - t, v_0)$ in Equation (20).
  `Papers.arxiv_2510_00544.errata_th1_proof_param_counterexample` checks the endpoint mismatch at
  $a_1 = -1$, while `Papers.arxiv_2510_00544.hypNorthPoleGeodesic` and
  `Papers.arxiv_2510_00544.hypEnergy_geodesic_through_northPole_minimizer` formalize Theorem 2.11(2).
- **Denominator exponent in Equation (22) (`stationary-curves-s2h2-submission.tex:531`, `arXiv:2510.00544v1`)**:
  Because $\mathbf{n} = (\gamma' \times \gamma) / |\gamma'|$ is unit-normalized,
  $\kappa = \langle \gamma'', \mathbf{n} \rangle / |\gamma'|^2 = \det(\gamma'', \gamma', \gamma) / |\gamma'|^3$
  (the coordinate expression on line 532 and triple-product formula use $|\gamma'|^3$).
  `Papers.arxiv_2510_00544.errata_sphCurvature_denom_power_counterexample` checks $\gamma(t) = \Psi(\pi/4, 2t)$
  with speed $\sqrt{2}$, and `Papers.arxiv_2510_00544.sphCurvature` /
  `Papers.arxiv_2510_00544.sphCurvature_eq_tripleProd` formalize both exact expressions.
- **Intermediate parameter bound in Theorem 3.5 (`stationary-curves-s2h2-submission.tex:643–646`, `arXiv:2510.00544v1`)**:
  Simplifying $0 \ge -\cot(r_1) - \alpha / r_1$ yields $\alpha \ge -r_1 \cot(r_1) > -1$ rather
  than $\alpha \ge r_1 \cot(r_1)$. `Papers.arxiv_2510_00544.errata_t12_proof_sign_counterexample`
  checks $r_1 = \pi/4$, $\alpha = -\pi/4$, while `Papers.arxiv_2510_00544.sphWeightedCurvature_circle_outward`
  and `Papers.arxiv_2510_00544.spherical_stationary_alpha_gt_neg_one_of_*` prove Theorem 3.5.
- **Open interval and critical threshold in $\mathbb{S}^2$ for $\alpha > -1$ (`stationary-curves-s2h2-submission.tex:668, 679–686`, `arXiv:2510.00544v1`)**:
  For $\alpha > -1$, $f(u) = u^\alpha \sin(u)$ on $(0, \pi)$ has a unique critical point and global
  maximum $\bar{u} \in (0, \pi)$. The strict superlevel set $I = \{u \in (0, \pi) : f(u) > c\}$ is
  the open interval $(u_0^1, u_0^2)$ for $0 < c < f(\bar{u})$ and $\emptyset$ for $c = f(\bar{u})$.
  `Papers.arxiv_2510_00544.errata_sphAdmissibleDomain_gt_neg_one_closed_counterexample` and
  `Papers.arxiv_2510_00544.errata_sphAdmissibleDomain_gt_neg_one_eq_max_counterexample` verify both
  at $\alpha = 1$, and `Papers.arxiv_2510_00544.sphAdmissibleDomain_of_gt_neg_one_lt` /
  `Papers.arxiv_2510_00544.sphAdmissibleDomain_of_gt_neg_one_ge` prove the exact domain characterization.

- **Build entry point**: `lake build`.
