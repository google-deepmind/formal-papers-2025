# Directional Pliability, Whitney Extension, and Lusin Approximation for Curves in Carnot Groups

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gareth Speight and Scott Zimmerman, *Directional Pliability, Whitney Extension, and Lusin Approximation for Curves in Carnot Groups* (`arXiv:2505.14678v1`).

## Source & Attribution

- **Title**: *Directional Pliability, Whitney Extension, and Lusin Approximation for Curves in Carnot Groups*
- **Author(s)**: Gareth Speight, Scott Zimmerman
- **Copyright**: Copyright © 2025 Gareth Speight, Scott Zimmerman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.14678 (`arXiv:2505.14678v1`); arXiv math.DG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, theorems, corollaries, and appendix derivations in the compiled TeX source (`main.tex`, `arXiv:2505.14678v1`) are formalized in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, megatheorems, or unproved conjecture hypotheses.

Reusable paper-independent Carnot-group prerequisites — including Pansu's Rademacher differentiability theorem (`CarnotGroup.ae_pansuDifferentiableWithinAt_of_lipschitzWith` and its curve specialization `CarnotGroup.ae_hasCurvePansuDerivAt_of_lipschitzOnWith`), Haar measure scaling on homogeneous groups, Carnot nilpotency and commutator depth, and global Carathéodory/Picard existence for horizontal ODEs — are proved under standard Lean axioms in `PaperLib/Geometry/SubRiemannian/`. All paper-specific constructions and theorems reside inside `namespace Papers.arxiv_2505_14678`.

## Main Formalized Results

| Paper Reference | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Proposition 2.4: BCH polynomial group law structure | `AdaptedCarnotBasis`, `bch_groupLaw_structure` | `BCHStructure.lean` |
| Section 2.1 (Cassano 2016): Cassano's subadditive box norm | `AdaptedCarnotBasis.stratumNorm`, `AdaptedCarnotBasis.boxNorm`, `exists_boxNorm_subadditive` | `CassanoBoxNorm.lean` |
| Definitions 2.5–2.7 & Eq. (2.2): horizontal curves, CC distance, and box bi-Lipschitz equivalence | `IsHorizontalCurveOn`, `isHorizontalCurveOn_iff_L1`, `isHorizontalCurveOn_iff_range`, `horLength`, `ccDist`, `boxNorm`, `boxDist`, `exists_biLipschitz_boxDist` | `CarnotPreliminaries.lean` |
| Theorem 2.10: Pansu's theorem for Lipschitz maps between Carnot groups | `CarnotGroup.ae_pansuDifferentiableWithinAt_of_lipschitzWith`, `CarnotGroup.ae_hasCurvePansuDerivAt_of_lipschitzOnWith` | `PaperLib/Geometry/SubRiemannian/PansuRademacher.lean`, `CurvePansuRademacher.lean` |
| Definitions 2.8, 2.9, & 2.11: $C^1_H$ curves, pliability, and directional Whitney extension property | `IsC1Horizontal`, `C1HorizontalCurve`, `IsPliableCurve`, `IsPliableVector`, `IsPliableGroup`, `whitneyRemainder`, `HasC1HWhitneyExtensionOn` | `Pliability.lean` |
| Definition 2.12, Eq. (2.3), Lemma 2.13, & Section 5 Appendix (Eqs. 5.1–5.2) | `isCarnotStratification_engel`, `bchMul_of_stepThree`, `engelSecondExpMulEquiv`, `hasDerivAt_engelSecondExp_mul_exp_X1`, `hasDerivAt_engelSecondExp_mul_exp_X2`, `IsEngelHorizontalCurve`, `isEngelHorizontalCurve_iff`, `engelCCDist`, `instCarnotGroupEngelGroup` | `EngelCarnot.lean`, `EngelMetric.lean`, `EngelInstance.lean` |
| Proposition 3.1, Lemma 3.2, & Lemma 3.3 | `exists_c1Horizontal_from_to`, `uniform_pliable_on_compact`, `euclidean_quotient_lt_of_carnot_quotient_lt`, `exists_modulus_euclidean_whitney_of_carnot_whitney`, `exists_modulus_euclidean_whitney_abs` | `UniformPliability.lean` |
| **Theorem 1.1**: directional $C^1_H$ Whitney extension on pliable direction sets | `hasC1HWhitneyExtensionOn_of_isPliableVector` | `PartialWhitney.lean` |
| **Theorem 4.1**: classification of pliable directions in the Engel group | `engelEndpointMap`, `det_engelEndpointJacobian`, `isPliableVector_engelHorVec_iff`, `isPliableVector_engel_iff`, `isPliableVector_of_notMem_span_engelX2`, `not_isPliableGroup_engelGroup` | `EngelPliability.lean` |
| **Corollary 4.2**: $C^1_H$ Whitney extension on $V_1 \setminus \mathrm{span}\{X_2\}$ | `engelGroup_hasC1HWhitneyExtensionOn` | `EngelMain.lean` |
| **Theorem 4.3**: partial $C^1_H$ Lusin approximation in the Engel group (via Pansu chain rule & arc-length reparameterization) | `ae_hasCurvePansuDerivWithinAt_of_lipschitz_comp_monotone`, `exists_compact_whitneyData_of_ae_hasCurvePansuDeriv`, `exists_lipschitz_arclength_of_isEngelHorizontalCurve`, `ae_hasCurvePansuDerivWithinAt_of_isEngelHorizontalCurve`, `exists_c1Horizontal_measure_inter_gt_sub`, `exists_c1Horizontal_measure_inter_gt_sub_horVelocity` | `EngelLusin.lean`, `EngelMain.lean` |
| **Theorem 1.2**: positive-measure $C^1_H$ intersection for every horizontal curve in the Engel group & negative resolution of the unit-interval question | `isPliableVector_euclideanSpace`, `exists_c1Horizontal_measure_inter_pos`, `not_exists_engelHorizontalCurve_ae_ne_all_c1Horizontal`, `engelCornerCurve`, `isEngelHorizontalCurve_engelCornerCurve`, `volume_engelCornerCurve_notMem_span_engelX2_pos`, `not_isC1Horizontal_engelCornerCurve` | `EngelLusin.lean`, `EngelMain.lean` |

## Formalization Notes

- **Section 5 Appendix, Equations (5.1) and (5.2)**: In the illustrative Baker–Campbell–Hausdorff calculation in Section 5 of the preprint, an intermediate line in the derivation of Equation (5.1) writes $x_2 X_2$ in place of $t X_2$ before recovering the exact expression $(x_2 + t) X_2$, and Equation (5.2) writes $x_4$ in place of $y_4$ when substituting $y$ for $x$. Neither typographical slip affects the subsequent coefficient comparison or the derived vector field formulas.
- **Theorem 1.2 (nontrivial interval)**: `exists_c1Horizontal_measure_inter_pos` explicitly assumes `hab : a < b` to exclude degenerate zero-measure intervals $[a, a]$.

## Module Map

- `Papers/arxiv-2505.14678.lean` — Root public umbrella module.
- `Papers/arxiv-2505.14678/BCHStructure.lean` — Adapted Carnot bases and BCH polynomial group law structure.
- `Papers/arxiv-2505.14678/CassanoBoxNorm.lean` — Cassano's subadditive homogeneous box norm in first-kind exponential coordinates.
- `Papers/arxiv-2505.14678/CarnotPreliminaries.lean` — Horizontal curves, horizontal length, CC distance, and box bi-Lipschitz equivalence on `CarnotGroup`.
- `Papers/arxiv-2505.14678/Pliability.lean` — $C^1_H$ curves, uniform $C^1_H$ metric space, pliability, and directional Whitney extension property.
- `Papers/arxiv-2505.14678/UniformPliability.lean` — Endpoint-jet interpolation, uniform pliability on compact sets, and Carnot-to-Euclidean Whitney modulus estimates.
- `Papers/arxiv-2505.14678/PartialWhitney.lean` — Proof of Theorem 1.1 (`hasC1HWhitneyExtensionOn_of_isPliableVector`).
- `Papers/arxiv-2505.14678/EngelCarnot.lean` — Engel Lie algebra Carnot stratification, step-`3` BCH formula, second exponential coordinates, and horizontal curve ODE characterization.
- `Papers/arxiv-2505.14678/EngelMetric.lean` — Carnot–Carathéodory geodesic metric and Ball–Box estimates on `EngelGroup`.
- `Papers/arxiv-2505.14678/EngelInstance.lean` — Scoped `MetricSpace`, `SmoothHomogeneousGroup`, and `CarnotGroup` instances on `EngelGroup`.
- `Papers/arxiv-2505.14678/EngelPliability.lean` — Proof of Theorem 4.1 classifying pliable horizontal directions in `EngelGroup`.
- `Papers/arxiv-2505.14678/EngelLusin.lean` — Pansu chain rule, Lusin–Egorov compact Whitney data extraction, and Euclidean Carnot pliability.
- `Papers/arxiv-2505.14678/EngelMain.lean` — General directional Lusin approximation, Corollary 4.2, Theorem 4.3, Theorem 1.2, and non-smooth horizontal witness `engelCornerCurve`.
