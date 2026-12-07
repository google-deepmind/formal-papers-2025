# Formalization of *A Note on Helicoidal Singular Minimal Surfaces*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Rafael López, *"A Note on Helicoidal Singular Minimal Surfaces"* (`arXiv:2507.13669v1`), proving the rigidity and classification of helicoidal $\alpha$-singular minimal surfaces in Euclidean 3-space.

## Source & Attribution

- **Title**: *A Note on Helicoidal Singular Minimal Surfaces*
- **Author**: Rafael López (Departamento de Geometría y Topología, Universidad de Granada, 18071 Granada, Spain)
- **Copyright**: Copyright © 2025 Rafael López (retained by the author under the license)
- **Source**: [https://arxiv.org/abs/2507.13669](https://arxiv.org/abs/2507.13669) (`arXiv:2507.13669v1`, dated `2025-07-18`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source preprint and this adapted formalization are provided without warranties of any kind; see Section 5 of CC BY 4.0 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications & Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2507_13669/` and `Papers/arxiv_2507_13669.lean`, together with this `README.md`, are an AI-generated formalization adapted from the source preprint, translating its definitions, curvature computations, and classification proofs into Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Formalization Notes

None.

## Mathematical Scope

All declarations are isolated inside `namespace Papers.arxiv_2507_13669` and built on canonical `Mathlib`, `TauCeti`, and `PaperLib` parametric-surface carriers (`PaperLib.Geometry.DifferentialGeometry.ParametricSurface.MeanCurvature`). Formalization scope and conventions matching the preprint:

- **Singular minimal equation and halfspace domain (`\eqref{eq1}`)**: `Papers.arxiv_2507_13669.sumMeanCurvature` matches the preprint's sum-of-principal-curvatures convention $H = \kappa_1 + \kappa_2 = 2 H_{\mathrm{avg}}$, and `Papers.arxiv_2507_13669.IsSingularMinimalOn` requires regularity (`ParametricSurface.normalCross σ p ≠ 0`), ambient inclusion in `halfSpace v = {p ∈ ℝ³ | 0 < ⟪p, v⟫}`, and $H(p) = \alpha \langle N(p), v \rangle / \langle p, v \rangle$. As proved in `Papers.arxiv_2507_13669.not_subset_halfSpace_of_helicoidalInvariant`, no nonempty $\mathcal{H}_t$-invariant surface with $h \neq 0$ or $v_3 = 0$ can be globally contained in `halfSpace v` for all $t \in \mathbb{R}$, so the equation is evaluated on the nonempty open intersection of the helicoidal surface with `halfSpace v` (or on nonempty open parameter rectangles).
- **Standing assumptions and generalizations**: Following Section 1 of the preprint, the minimal case $\alpha = 0$ is excluded (`α ≠ 0`). Both Proposition 2.1 and Theorem 1.1 are proved first for $C^2$ unit-speed planar profile curves $(x(s), 0, z(s))$ ($x'^2 + z'^2 = 1$) on open (and connected, for Theorem 1.1) intervals $I$, and then extended to arbitrary non-unit-speed $C^2$ regular curves ($x'^2 + z'^2 > 0$) via local arc-length reparametrization in `RegularClassification.lean`. Theorem 1.1 further generalizes the unit-norm assumption $\|v\| = 1$ to arbitrary $v \in \mathbb{R}^3$, as nonemptiness of the halfspace intersection enforces $v \neq 0$ and the equation is positively scale-invariant in $v$.

## Module Map & Paper Correspondence

| Paper section / result | Lean module | Main declarations |
| :--- | :--- | :--- |
| §1–2 Halfspace, $z$-axis, $H = \kappa_1 + \kappa_2$, `\eqref{eq1}`, $\mathcal{H}_t$, `\eqref{para}` | `Defs.lean` | `halfSpace`, `zAxis`, `zAxis_subset_orthogonal_iff`, `sumMeanCurvature`, `IsSingularMinimalOn`, `IsSingularMinimalOn.comp_reparam`, `helicoidalMotion`, `helicoidalMotionEquiv`, `helicoidalProfile`, `helicoidalParam`, `image_helicoidalMotion_helicoidalParam`, `not_subset_halfSpace_of_helicoidalInvariant` |
| §2 Normal `\eqref{normal}`, $E,F,G$, $e,f,g$, `\eqref{reg}`, `\eqref{mean}`, angle lift `\eqref{arc}`, `\eqref{mean2}`, `\eqref{normal2}` | `HelicoidalCurvature.lean` | `contDiffAt_helicoidalParam`, `normalCross_helicoidalParam_ne_zero_iff`, `unitNormal_helicoidalParam`, `firstFundForm_helicoidalParam_*`, `secondFundFormMat_helicoidalParam_*`, `sumMeanCurvature_helicoidalParam`, `turningAngle`, `exists_angle_of_unitSpeed`, `unitNormal_helicoidalParam_eq_angle`, `sumMeanCurvature_helicoidalParam_eq_angle` |
| §2 Proposition 2.1 & §1–2 Theorem 1.1 (unit-speed) | `Classification.lean` | `pitch_eq_zero_of_isSingularMinimalOn_zAxis_of_open`, `pitch_eq_zero_of_isSingularMinimalOn_zAxis`, `helicoidal_classification_of_isSingularMinimalOn`, `helicoidal_classification_of_isSingularMinimalOn_rect`, `helicoidal_classification_of_isSingularMinimalOn_univ` |
| §1–2 Proposition 2.1 & Theorem 1.1 (general regular curves) | `RegularClassification.lean` | `pitch_eq_zero_of_isSingularMinimalOn_zAxis_of_regular`, `helicoidal_classification_of_isSingularMinimalOn_of_regular` |
| Cylinders, minimal helicoid ($\alpha = 0$), hyperbolic plane ($\alpha = -2$), sharpness | `Witnesses.lean` | `isSingularMinimalOn_cylinder`, `cylinder_joint_witness_theorem11`, `not_isSingularMinimalOn_cylinder_of_ne_neg_one`, `isSingularMinimalOn_helicoid_zero`, `isSingularMinimalOn_upperHemisphere_negTwo`, `upperHemisphere_joint_witness_prop21` |
| Umbrella re-export | `Papers/arxiv_2507_13669.lean` | Publicly re-exports `Defs`, `HelicoidalCurvature`, `Classification`, `RegularClassification`, `Witnesses` |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2507_13669'
```
