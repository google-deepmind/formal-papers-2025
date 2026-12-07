# Khinchin Inequalities for Uniforms on Spheres with a Deficit

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Khinchin inequalities for uniforms on spheres with a deficit*
- **Author(s)**: Jacek Jakimiuk, Colin Tang, Tomasz Tkocz
- **Copyright**: Copyright © 2026 Jacek Jakimiuk, Colin Tang, Tomasz Tkocz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.22040 (`arXiv:2506.22040v4`); DOI: https://doi.org/10.1007/s00209-026-04016-5; *Mathematische Zeitschrift* (2026). *(Version note: the staged source bundle `NOTICE` identifies `arXiv:2506.22040` and DOI `10.1007/s00209-026-04016-5` for the compiled LaTeX source `khinchin-spheres-stab.tex` without an explicit arXiv `vN` version suffix and without an accompanying `arxiv_metadata.json` file.)*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied. The Lean 4 formalization files are distributed under the Apache 2.0 license (see repository `LICENSE`).

## Scope

This formalization proves every definition, lemma, claim, theorem, and asymptotic remark in the compiled LaTeX source `khinchin-spheres-stab.tex` of `arXiv:2506.22040` under standard Lean axioms, with zero `sorry`s.

All paper-specific declarations live inside `namespace Papers.arxiv_2506_22040`, stated on arbitrary finite-dimensional real inner product spaces $(E, \langle\cdot,\cdot\rangle)$ of dimension $d = \dim_{\mathbb{R}} E \ge 2$ using the canonical uniform sphere measure `TauCeti.Probability.uniformSphereMeasure`, ambient spherical measure `ProbabilityTheory.uniformSphereAmbientMeasure`, isotropic spherical Gaussian measure `ProbabilityTheory.isotropicSphereGaussian` (mean $0$, covariance $\frac{1}{d} I_E$), and chi-squared distribution `TauCeti.Probability.chiSquaredMeasure`.

Reusable mathematical prerequisites (Wendel's Gamma inequalities, isotropic spherical Gaussian moments and polar factorization, radial derivatives and biharmonicity of shifted spherical integrals, König–Kwapień moment comparisons, dimension-shifting coordinate integration by parts, planar Bessel–Fourier and Haagerup bounds, Baernstein–Culverhouse Schur monotonicity on spheres, and the universal lower Khinchin bound with constant $0.77$ for $d \ge 2$ together with its $d = 1$ sharpness) are formalized as standalone modules under `PaperLib/Probability/Moments/SphericalKhinchin/`.

## Formalization Notes

None.

## Main Results and Source Mapping

| Paper Item (`khinchin-spheres-stab.tex`) | Lean Declaration (`Papers.arxiv_2506_22040`) | Module |
| :--- | :--- | :--- |
| Constants $\beta_{p,d}, \kappa_{p,d}, c_{p,d}, \tilde{c}_{p,d}$, $\delta(a)$ (`eq:beta-def`, `eq:delta-diag`) | `sphericalBetaConst`, `sphericalKappaConst`, `sphericalMainDeficitConst`, `sphericalDiagDeficitConst`, `diagDeficit`, `diagDeficit_eq_sum_pow_four_sub` | `DeficitDefs.lean` |
| Unit second moments $\mathbb{E}\|\xi\|^2 = 1 = \mathbb{E}\|Z\|^2$ | `integral_norm_sq_uniformSphere`, `integral_norm_sq_isotropicSphereGaussian_eq_one` | `DeficitDefs.lean` |
| Pointwise deficit $D_p(a, v)$ (`eq:def-deficit`) | `sphericalGaussianDeficit`, `sphericalGaussianDeficit_eq_hasLaw`, `sphericalGaussianDeficit_eq_hasLaw_ambient`, `sphericalGaussianDeficit_scale`, `sphericalGaussianDeficit_two` | `DeficitDefs.lean` |
| Lemma 3 (`lm:2nd-derivative`, `eq:f'`, `eq:f''`) | `hasDerivAt_shiftedSphereIntegral_of_contDiff`, `deriv_shiftedSphereIntegral_of_contDiff`, `hasDerivAt_deriv_shiftedSphereIntegral_of_contDiff`, `iteratedDeriv_two_shiftedSphereIntegral_of_contDiff` | `DeficitDefs.lean` |
| Section 2.1 nonnegativity $D_p(a, v) \ge 0$ | `sphericalGaussianDeficit_nonneg` | `PointwiseDeficit.lean` |
| Claim in Lemma 4 (`eq:monot-lower-bd`, `eq:monot`) | `shiftedSphereMoment_monotoneOn`, `norm_rpow_le_shiftedSphereMoment_of_pos`, `shiftedSphereMoment_eq_two_sphere_norm`, `hasLaw_shiftedSphereMoment_eq_two_sphere_norm`, `shiftedSphereMoment_mono_norm_and_time` | `PointwiseDeficit.lean` |
| Lemma 4 (`lm:Dp`) | `sphericalGaussianDeficit_ge_of_le_four`, `sphericalGaussianDeficit_ge_of_four_lt`, `sphericalGaussianDeficit_ge` | `PointwiseDeficit.lean` |
| Remark after Theorem 1 ($c_{p,d} = \Theta_p(1/d)$, Gamma formula, $O_p(1/d)$, $\chi^2(d)$ law & density) | `sphericalMainDeficitConst_bounds_inv_dim`, `sphericalMainDeficitConst_eq_theta_inv_dim`, `integral_rpow_norm_isotropicSphereGaussian_sub_one_eq_gamma`, `exists_bound_integral_rpow_norm_isotropicSphereGaussian_sub_one`, `integral_rpow_norm_isotropicSphereGaussian_sub_one_isBigO`, `map_dim_mul_norm_sq_isotropicSphereGaussian`, `hasLaw_dim_mul_norm_sq_isotropicSphereGaussian`, `chiSquaredMeasure_dim_eq_withDensity_and_pdf` | `Asymptotics.lean` |
| Wendel inequalities (`eq:Wen`) & Lemma 5 (`lm:Khin`, $c_{\mathrm{Kh}} = 0.77$) | `wendel_gamma_ineq`, `wendel_gamma_ratio_le`, `lower_khinchin_sphere_bound`, `lower_khinchin_hybrid_bound` | `GaussianDeficit.lean` |
| Section 1.2 Schur-concavity & homogeneous $L_p$-$L_2$ comparison (`eq:LpL2`) | `khinchin_sphere_schur_concave`, `khinchin_sphere_homogeneous` | `GaussianDeficit.lean` |
| **Theorem 1** (`thm:main`, `eq:LpL2-deficit`) | `khinchin_sphere_gaussian_deficit`, `khinchin_sphere_gaussian_deficit_of_isGaussian`, `khinchin_sphere_gaussian_deficit_ambient`, `khinchin_sphere_gaussian_deficit_eq_of_two` | `GaussianDeficit.lean` |
| Remark after Theorem 1 ($n = 1$ optimality bound $c_{p,d} \le \mathbb{E}\|Z\|^p - 1$) | `sphericalMainDeficitConst_le_gaussian_moment_sub_one` | `GaussianDeficit.lean` |
| Claim (`eq:theta-by-parts`, dimension-shifting coordinate IBP) & (`eq:ab-prod-to-sum`) | `coordinate_ibp_sphere`, `sq_prod_sub_eq_half_pow_four` | `DiagonalLocal.lean` |
| Lemma 6 (`lm:diag-local`, `eq:diag-local`) | `two_sphere_robinHood_deficit_ge_of_le_four`, `two_sphere_robinHood_deficit_ge_of_four_lt`, `two_sphere_robinHood_deficit_ge`, `hasLaw_two_sphere_robinHood_deficit_ge` | `DiagonalLocal.lean` |
| **Theorem 2** (`thm:main-diag`, `eq:LpL2-deficit-diag`) | `khinchin_sphere_diagonal_deficit`, `khinchin_sphere_diagonal_deficit_diagDeficit`, `khinchin_sphere_diagonal_deficit_ambient`, `khinchin_sphere_diagonal_deficit_eq_of_two` | `DiagonalStability.lean` |
| Non-vacuity witnesses ($E = \mathbb{R}^2$ & $\mathbb{R}^3$, $n = 3$, $p \in \{2, 3, 4, 5\}$) | `sphericalGaussianDeficit_four_fin_two`, `sphericalGaussianDeficit_four_fin_two_pos`, `sphericalGaussianDeficit_two_fin_two`, `theorem1_intended_domain_witness_subquartic`, `theorem1_intended_domain_witness_superquartic`, `theorem2_intended_domain_witness_subquartic`, `theorem2_intended_domain_witness_superquartic` | `Asymptotics.lean`, `GaussianDeficit.lean`, `DiagonalStability.lean` |

## Reusable Library Modules

The underlying general theory is organized into 11 modules under `PaperLib/Probability/Moments/SphericalKhinchin/`:

- `IsotropicGaussian.lean`: Wendel's Gamma ratio inequalities and the isotropic spherical Gaussian measure $\gamma_{S(E)}$.
- `CoordinateByParts.lean`: dimension-shifting integration by parts for one-dimensional spherical coordinate marginals ($d \mapsto d + 2$).
- `RadialDerivative.lean`: first and second radial derivatives of shifted spherical integrals and biharmonic identities for regularized radial powers.
- `ShiftedMoment.lean`: convexity ($p \ge 2, d \ge 2$), concavity ($1 \le q \le 2, d \ge 3$), radial monotonicity, and ball polar disintegration for shifted spherical moments.
- `ShiftedMomentTaylor.lean`: integral Taylor remainder and quantitative biharmonic second-derivative lower bounds.
- `KonigKwapien.lean`: sharp König–Kwapień upper and concave lower moment comparisons for hybrid spherical–Gaussian sums.
- `PlanarBessel.lean`: planar spherical characteristic function $J_0$, cosine-difference identities, alternating power-series bounds, and tail estimates.
- `PlanarHaagerup.lean`: uniform lower bound $\Phi(s) \ge \sqrt{771/1000}$ on the planar Haagerup coordinate functional for $s \in (0, 1/\sqrt{2}]$.
- `TwoSphereDerivative.lean`: two-vector spherical rotational reduction and dimension-shifting derivative/FTC identities.
- `SchurMonotonicity.lean`: pairwise Robin Hood monotonicity and Baernstein–Culverhouse Schur concavity/convexity on spheres.
- `LowerKhinchin.lean`: planar shifted radial first-moment lower bound, universal spherical–Gaussian lower Khinchin bound with constant $77/100$ for all $d \ge 2$ and $q > 0$, and the $d = 1$ Rademacher sharpness counterexample.

## Building

```bash
lake build
```
