# On the Lower Bounds for the Spherical Cap Discrepancy (`arXiv:2502.15984`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the lower bounds for the spherical cap discrepancy*
- **Author(s)**: Dmitriy Bilyk, Johann S. Brauchart
- **Copyright**: Copyright © 2025 Dmitriy Bilyk, Johann S. Brauchart (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.15984 (`arXiv:2502.15984v1`); arXiv math.CA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory contains a Lean 4 formalization of Dmitriy Bilyk and Johann S. Brauchart, *On the lower bounds for the spherical cap discrepancy* (`arXiv:2502.15984`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All definitions, lemmas, propositions, theorems, corollaries, explicit uniform and asymptotic constants, power-distance generalizations, and mathematical remarks in `Lower_bound_spherical_discrepancy_d_sphere_03.tex` (Sections 1–6 and Appendices A–B) are formalized in `namespace Papers.arxiv_2502_15984` on standard Euclidean and measure-theoretic carriers from Mathlib (`EuclideanSpace ℝ (Fin (d + 1))`, `Metric.sphere`, normalized Haar/Hausdorff probability measure on $\mathbb{S}^d$, and `MeasureTheory.Measure.hausdorffMeasure`).

Using Stolarsky's invariance principle and the Maclaurin expansion of $(1 - \langle \mathbf{x}, \mathbf{y} \rangle)^{\alpha/2}$, the paper gives a short elementary proof of József Beck's $N^{-1/2 - 1/(2d)}$ lower bound for the $\mathbb{L}_2$ spherical cap discrepancy on $\mathbb{S}^d$, derives geometric single-degree bounds (centroid and frame potential), extends the lower bound to $s$-dimensional lower Ahlfors–David regular sets and rectifiable curves, establishes explicit uniform ($c_d^*$) and asymptotic ($c_d^{***}$) constants (recovering over $93\%$ of the conjectured minimal-discrepancy asymptotics in dimensions $d = 2, 4, 8, 24$), and generalizes the method to Wagner's power-of-distance discrepancy $S_\alpha$ and positive-coefficient analytic zonal kernels $K(\langle \mathbf{x}, \mathbf{y} \rangle)$.

## Module Architecture

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2502_15984.lean` | Top-level umbrella module re-exporting all leaf modules |
| `Papers/arxiv_2502_15984/Defs.lean` | Unit sphere `SpherePt d`, `uniformSphere d`, `sphericalCap`, discrete/measure/Hausdorff cap discrepancies, lower Ahlfors–David regularity `IsLowerAhlforsDavidRegular`, rectifiable curves `IsRectifiableCurve`, Pochhammer symbol `pochhammer`, Stolarsky constant `stolarskyConst`, explicit constants `uniformBoundConst` ($c_d^*$) & `asympBoundConst` ($c_d^{***}$), and `powerDistDiscrepancy` ($S_\alpha$) |
| `Papers/arxiv_2502_15984/SpecialFunctions.lean` | Fractional binomial coefficients `binomCoeff`, telescoping tail identity `tsum_binomCoeff_from`, closed-interval binomial series on $[-1, 1]$, chord power series on $\mathbb{S}^d$, and Gautschi Gamma/Pochhammer inequalities |
| `Papers/arxiv_2502_15984/TailAsymptotics.lean` | Gamma ratio asymptotics, Appendix B proofs of both weighted tail sum asymptotics (`sum_asymptotics_alpha_first`, `sum_asymptotics_alpha_second`), and maximization of $(c - \beta) c^{-(1 + \gamma)}$ on $[\beta, \infty)$ |
| `Papers/arxiv_2502_15984/ZonalMoments.lean` | Zonal moment energy `zonalMomentEnergy`, Appendix A odd/even zonal moment integrals, positive-definiteness of monomial kernels, and spherical $t$-design characterizations (`IsSphericalDesign`) |
| `Papers/arxiv_2502_15984/StolarskyBeck.lean` | Stolarsky's invariance principle (`stolarsky_invariance_measure`, `stolarsky_invariance_principle`, `stolarsky_invariance_hausdorff`), i.i.d. expected squared discrepancy, zonal series representation of squared discrepancy, and Beck's lower bound (`beck_lower_bound`) |
| `Papers/arxiv_2502_15984/HausdorffDiscrepancy.lean` | Centroid bound (`sphericalCapDiscrepancy_ge_centroid`), frame-potential bound (`sphericalCapDiscrepancy_sq_ge_frame_potential`), discrepancy of $s$-dimensional Ahlfors–David regular sets (`hausdorffCapDiscrepancy_lower_bound`), and rectifiable curves (`curve_hausdorffCapDiscrepancy_lower_bound`) |
| `Papers/arxiv_2502_15984/ExplicitConstants.lean` | Uniform lower bound `sphericalCapDiscrepancy_ge_uniformBoundConst` ($c_d^* N^{-1/2 - 1/(2d)}$ for all $d \ge 2, N \ge 2$), asymptotic constants `asympBoundConst` ($c_d^{***}$) and `powerAsympConst` ($c_{\alpha,d}^{\mathrm{asymp}}$), round-sphere surface-area formulas, and exact evaluations in dimensions $d = 2, 4, 8, 24$ |
| `Papers/arxiv_2502_15984/ZonalKernels.lean` | Wagner's bound for $S_\alpha$ ($0 < \alpha < 2$), analytic zonal kernel lower bounds (`zonalKernel_discrepancy_lower_bound` and hypergeometric example `hypergeomKernel_discrepancy_lower_bound`), antipodal `liminf`/`limsup` identities, and concrete witnesses on $\mathbb{S}^2$ |

## Source-to-Lean Correspondence

| Source item (`Lower_bound_spherical_discrepancy_d_sphere_03.tex`) | Lean declaration(s) in `Papers.arxiv_2502_15984` |
| :--- | :--- |
| §1 Spherical cap $C(\mathbf{x}, t)$, empirical & probability cap discrepancies (`eq:discdef`) | `sphericalCap`, `sphericalCapDiscrepancy`, `empiricalSphereMeasure`, `measureCapDiscrepancy`, `sphericalCapDiscrepancy_eq_measureCapDiscrepancy` |
| §1–§2 Stolarsky's invariance principle (`eq:Stolarsky.s.invariance.principle`, `eq:Stolarsky.s.invariance.principle1`), constant $C_d$ (`eq:Cd`), and i.i.d. expectation | `stolarsky_invariance_principle`, `stolarsky_invariance_measure`, `stolarsky_invariance_hausdorff`, `stolarskyConst`, `stolarskyConst_eq_roundSphereVolume_ratio`, `stolarskyConst_two`, `expected_sq_sphericalCapDiscrepancy_iid` |
| §2 Lemma 1 (`lem:1st.non.negativity`, `eq:pos`), spherical $t$-design vanishing, and Lemma 2 / Appendix A (`lem:2nd.inner.product.integrals.asymptotics`, `eq:lem.1.id.2`, `app:lem`) | `zonalMomentEnergy_sub_uniformSphere_nonneg`, `empirical_inner_pow_sub_integral_nonneg`, `IsSphericalDesign`, `empirical_inner_pow_sub_integral_eq_zero_of_design`, `double_integral_inner_pow_odd`, `double_integral_inner_pow_even`, `tendsto_double_integral_inner_pow_even`, `double_integral_inner_pow_even_lt` |
| §2 Chord expansion (`eq:series.expansion.distance`), squared discrepancy series (`eq:discrepancy.formula.02`), and Beck's bound (`eq:Beck`, `eq:discrepancy.formula.lower.bound.01`) | `hasSum_norm_sub_sphere`, `sphericalCapDiscrepancy_sq_eq_tsum`, `sphericalCapDiscrepancy_sq_ge_even_tail`, `beck_lower_bound` |
| §3 Proposition 3 (`prop:m1`, `eq:m1`), 1-design characterization, and Proposition 4 (`prop:m2`, `eq:m2`) | `sphericalCapDiscrepancy_sq_ge_single_term`, `sphericalCapDiscrepancy_ge_centroid`, `centroid_eq_zero_iff_isSphericalDesign_one`, `double_integral_inner_sq`, `sphericalCapDiscrepancy_sq_ge_frame_potential` |
| §4 $s$-dimensional Hausdorff discrepancy (`eq:discdef1`), ADR condition (`eq:ADR`), Theorem 5 (`thm:sdimensional`, `eq:sdimensional`), and rectifiable curve corollary | `hausdorffCapDiscrepancy`, `hausdorffCapDiscrepancy_zero_range_eq`, `IsLowerAhlforsDavidRegular`, `hausdorffCapDiscrepancy_sq_eq_tsum`, `hausdorffCapDiscrepancy_lower_bound`, `IsRectifiableCurve`, `isRectifiableCurve_isLowerAhlforsDavidRegular`, `curve_hausdorffCapDiscrepancy_lower_bound` |
| §5 Lemma 7 (`lem:sum.asymptotics`, `lem:sum.asymptotics.alpha`) and Appendix B proofs (`app:proof.lem:sum.asymptotics`, `app:proof.lem:sum.asymptotics.alpha`) | `hasSum_binomCoeff_from`, `tsum_binomCoeff_from`, `sum_asymptotics_alpha_first`, `sum_asymptotics_alpha_second` |
| §5.1 Optimization lemma (`eq:a.m.lower.bound`), uniform lower bound $c_d^*$ (`eq:uniform.lower.bound`), and $d = 2$ specialization (line 696) | `binomCoeff_one_gt`, `tsum_binomCoeff_one_two_mul_gt`, `sub_div_rpow_le_max`, `sub_div_rpow_eq_max_iff`, `sphericalCapDiscrepancy_ge_uniformBoundConst`, `uniformBoundConst_two_sq`, `uniformBoundConst_two`, `uniformBoundConst_two_ne` |
| §5.2 Diagonal pre-asymptotic bound (`eq:pre.bound.asymp.const`), asymptotic constant $c_d^{***}$ (`eq:c.d.***`, `eq:c.2.***`), and surface-area form | `sphericalCapDiscrepancy_sq_ge_pre_asymp`, `eventually_sphericalCapDiscrepancy_ge_asympBoundConst`, `asympBoundConst_le_liminf`, `asympBoundConst_sq_eq_stolarsky_mul_powerAsympConst`, `asympBoundConst_eq_roundSphereVolume` |
| §5.3 Exact evaluations of $c_d^{***}$ in dimensions $d = 2, 4, 8, 24$ (Table 1, `tbl:summary`) | `asympBoundConst_two`, `asympBoundConst_four`, `asympBoundConst_eight`, `asympBoundConst_twentyFour` |
| §5.4 Coarse tail bound $\mathcal{O}(M^{-1/2})$ and antipodal `liminf`/`limsup` oscillation identities | `tsum_binomCoeff_mul_zonalDiscrepancyTerm_le`, `orderedAntipodalCount`, `liminf_zonalDiscrepancyTerm_antipodal`, `limsup_zonalDiscrepancyTerm_antipodal` |
| §6 Power-distance discrepancy $S_\alpha$, Wagner's bound (`eq:wagner`), asymptotic constant (`eq:c.d.s.asymp`, `eq:c.2.s.asymp`), Proposition 8 (`prop:wagner+`, `eq:wagner+`), and hypergeometric example | `powerDistDiscrepancy_eq_tsum`, `powerDistDiscrepancy_ge_pre_asymp`, `wagner_powerDistDiscrepancy_eventually`, `wagner_powerDistDiscrepancy_lower_bound`, `eventually_powerDistDiscrepancy_ge_asymp`, `powerAsympConst_le_liminf`, `powerAsympConst_eq_roundSphereVolume`, `powerAsympConst_two`, `summable_zonalKernel_Icc`, `zonalKernel_discrepancy_lower_bound_of_even`, `zonalKernel_discrepancy_lower_bound`, `hasSum_hypergeomKernel_Icc`, `hypergeomKernel_discrepancy_lower_bound` |
| Concrete joint non-vacuity witnesses on $\mathbb{S}^2$ | `antipodalPairS2`, `witness_antipodalPair_S2`, `orthoTripleS2`, `witness_orthoTriple_S2`, `equatorCurveS2`, `witness_equatorCurve_S2` |

## Formalization Notes

One minor display-equation typo in Section 5.1 (`Lower_bound_spherical_discrepancy_d_sphere_03.tex:696`, where the outer square root was omitted in the fraction for $c_2^*$ while the accompanying decimal value matches the intended square root) is documented below alongside both the disproof of the literal fraction (`Papers.arxiv_2502_15984.uniformBoundConst_two_ne`) and the sharp closed-form identity (`Papers.arxiv_2502_15984.uniformBoundConst_two`).

This note records a minor typographical discrepancy observed while formalizing Dmitriy Bilyk and Johann S. Brauchart, *On the lower bounds for the spherical cap discrepancy* (`arXiv:2502.15984`, compiled source `Lower_bound_spherical_discrepancy_d_sphere_03.tex`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Omitted Outer Square Root in the $d = 2$ Specialization of $c_d^*$ (Section 5.1, line 696)

- **Source location**: Section 5.1, unnumbered display immediately following Eq. (26) (`Lower_bound_spherical_discrepancy_d_sphere_03.tex:688–697`, `arXiv:2502.15984`).
- **Source statement**: Eq. (26) defines, for $d \ge 2$ and all $N \ge 2$,
  $$D_{\mathbb{L}_2}^{\mathrm{C}}(\mathbf{x}_1, \dots, \mathbf{x}_N) \ge c_d^* \, N^{-\frac{1}{2} - \frac{1}{2d}}, \qquad c_d^* = \sqrt{\frac{C_d}{2\sqrt{\pi}} \frac{1}{1 + \frac{1}{d}} \left( \frac{\Gamma(\frac{3}{2})}{\Gamma(\frac{d+3}{2})} \right)^{\frac{1}{d}}}.$$
  Immediately below (lines 695–697), the $d = 2$ specialization is written as
  $$c_2^* = \frac{1}{6\sqrt{6\pi}} = 0.1959291678902056\dots.$$
- **Observation**: Substituting $d = 2$, $C_2 = \frac{1}{4}$, and $\frac{\Gamma(3/2)}{\Gamma(5/2)} = \frac{2}{3}$ into the expression inside the outer square root of Eq. (26) gives
  $$(c_2^*)^2 = \frac{1/4}{2\sqrt{\pi}} \cdot \frac{2}{3} \cdot \sqrt{\frac{2}{3}} = \frac{1}{6\sqrt{6\pi}} \approx 0.03838823883\dots,$$
  whereas taking the outer square root from Eq. (26) yields
  $$c_2^* = \frac{1}{\sqrt{6\sqrt{6\pi}}} = 0.1959291678902056\dots.$$
  Thus the decimal expansion printed on line 696 is accurate for $c_2^*$ as defined in Eq. (26), and only the outer radical over $\frac{1}{6\sqrt{6\pi}}$ was omitted in the symbolic fraction. This specialization is an illustrative remark and does not affect any subsequent result in the paper.
- **Lean declarations** (in `Papers/arxiv_2502_15984/ExplicitConstants.lean` and `Papers/arxiv_2502_15984/ZonalKernels.lean`, proved under standard Lean axioms):
  - `Papers.arxiv_2502_15984.uniformBoundConst_two_ne`: proves `uniformBoundConst 2 ≠ 1 / (6 * Real.sqrt (6 * Real.pi))`.
  - `Papers.arxiv_2502_15984.uniformBoundConst_two_sq`: proves `(uniformBoundConst 2) ^ 2 = 1 / (6 * Real.sqrt (6 * Real.pi))`.
  - `Papers.arxiv_2502_15984.uniformBoundConst_two`: proves the repaired closed form `uniformBoundConst 2 = 1 / Real.sqrt (6 * Real.sqrt (6 * Real.pi))`.
  - `Papers.arxiv_2502_15984.witness_antipodalPair_S2` (on `Papers.arxiv_2502_15984.antipodalPairS2 : Fin 2 → SpherePt 2`): instantiates the $d = 2, N = 2$ standing hypotheses and verifies the uniform lower bound `(1 / Real.sqrt (6 * Real.sqrt (6 * Real.pi))) * 2 ^ (-3 / 4) ≤ sphericalCapDiscrepancy antipodalPairS2`.
