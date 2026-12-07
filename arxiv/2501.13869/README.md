# Formalization of `arXiv:2501.13869v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of:

> Max Engelstein and Ignasi Guillén-Mola,  
> *Unique continuation for locally uniformly distributed measures*,  
> `arXiv:2501.13869v2`, DOI [`10.1007/s12220-025-01978-6`](https://doi.org/10.1007/s12220-025-01978-6) (compiled TeX source: `main.tex`).

All declarations in `Papers/arxiv_2501_13869/` live inside `namespace Papers.arxiv_2501_13869` and are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The paper-independent background predicates `MeasureTheory.IsLocallyUniformMeasure`, `MeasureTheory.IsLocallyUniformlyDistributedMeasure`, and `MeasureTheory.KowalskiPreissLocallyQuadraticConjecture` (Section 1, Kowalski--Preiss 1987 Conjecture 5.14) are formalized in [`PaperLib/MeasureTheory/Geometric/LocallyUniformMeasure.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/MeasureTheory/Geometric/LocallyUniformMeasure.lean).

## Formalization Notes

Compiled source: `main.tex` (`arXiv:2501.13869v2`).

None.

## Source & Attribution

- **Title**: *Unique continuation for locally uniformly distributed measures*
- **Author(s)**: Max Engelstein, Ignasi Guillén-Mola
- **Copyright**: Copyright © 2025 Max Engelstein, Ignasi Guillén-Mola (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.13869 (`arXiv:2501.13869v2`); DOI: https://doi.org/10.1007/s12220-025-01978-6; Springer Mathematics Journals
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

| Module | Paper Section | Key Contents |
|:--- |:--- |:--- |
| [`PaperLib/MeasureTheory/Geometric/LocallyUniformMeasure.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/MeasureTheory/Geometric/LocallyUniformMeasure.lean) | Sections 1--2 (`localuniformcondition`, `localunifdistrcondition`, `con:locallyanalytic`) | Paper-independent `IsLocallyUniformMeasure`, `IsLocallyUniformlyDistributedMeasure`, `KowalskiPreissLocallyQuadraticConjecture`, basic properties, affine Hausdorff measures, and separating Dirac witnesses. |
| [`Papers/arxiv_2501_13869/Defs.lean`](Papers/arxiv_2501_13869/Defs.lean) | Sections 1, 3 | Unit ball volume `ballVolume`, moment vectors and quadratic forms (`bVecTilde`, `bVec`, `qFormTilde`, `qForm`), orthogonal splitting (`splitFirst`, `splitSecond`, `ambientPair`, `horizontalSubplane`), normalized mean curvature `normalizedMeanCurvature`, `graphImmersionCodim`, `IsLocallyC2GraphAt`, `IsLocallyC2SubmanifoldAt`, `HasVanishingMeanCurvatureAt`. |
| [`Papers/arxiv_2501_13869/UniformIntegrals.lean`](Papers/arxiv_2501_13869/UniformIntegrals.lean) | Section 3.1 (`uniform measures integral 0`, `inequality b Q and modulus`, `statement orthogonal`) | Layercake second-moment radial identity `uniform_integral_norm_sq`, quadratic form upper bound `qForm_le`, explicit-constant and existential DKT inequality `inequality_bVec_qForm_modulus`, and tangent-plane orthogonality `bVec_mem_orthogonal_tangent`. |
| [`Papers/arxiv_2501_13869/MeanCurvature.lean`](Papers/arxiv_2501_13869/MeanCurvature.lean) | Section 3 (`e:MCflat`) | Graph Laplacian `graphLaplacian`, flat-point codimension-$m$ formula `normalizedMeanCurvature_graphImmersionCodim_flat`, ambient/domain rigid-motion invariance, local flat-ball criteria, and chart independence `normalizedMeanCurvature_chart_indep`. |
| [`Papers/arxiv_2501_13869/KeyIdentity.lean`](Papers/arxiv_2501_13869/KeyIdentity.lean) | Section 3.1 (`lemma:equality for every e in sphere`, `lemma:key equality`) | Second-order Taylor little-$o$ bounds, unit-sphere identity `inner_bVec_fderiv_fderiv_eq` / `sum_bVec_hessian_eq_one_sub_qForm`, and key identity `half_inner_bVecTilde_graphLaplacian_eq` / `key_equality`. |
| [`Papers/arxiv_2501_13869/StrongUCP.lean`](Papers/arxiv_2501_13869/StrongUCP.lean) | Sections 1, 3 (`t:SUCP`) | Besicovitch Hausdorff density comparison, local flattening on $B(0, 1/2)$, connectedness propagation, Strong Unique Continuation `strong_unique_continuation` / `strong_unique_continuation_measure`, and positive-codimension witness `strong_unique_continuation_nonvacuity_witness`. |
| [`Papers/arxiv_2501_13869/WeakUCP.lean`](Papers/arxiv_2501_13869/WeakUCP.lean) | Sections 1, 2 (`c:WUCP`, `s:WUCP`) | Kirchheim--Preiss local proportionality on flat balls, small-scale uniform density and rescaling, Weak Unique Continuation `weak_unique_continuation` / `weak_unique_continuation_existsUnique` / `weak_unique_continuation_measure`, and non-`1`-uniform witness `weak_unique_continuation_nonvacuity_witness`. |
| [`Papers/arxiv_2501_13869.lean`](Papers/arxiv_2501_13869/) | All | Root module importing and re-exporting all six paper modules. |

## Theorem & Lemma Correspondence

- **Definitions & Open Conjecture (Section 1)**:
  - Locally $k$-uniform measures (`localuniformcondition`, L382--384): `MeasureTheory.IsLocallyUniformMeasure`, `ballVolume`.
  - Locally uniformly distributed measures (`localunifdistrcondition`, L420--423): `MeasureTheory.IsLocallyUniformlyDistributedMeasure`.
  - Kowalski--Preiss locally quadratic conjecture (`con:locallyanalytic`, L402--404): `MeasureTheory.KowalskiPreissLocallyQuadraticConjecture` (open conjecture `Prop` definition in `PaperLib/MeasureTheory/Geometric/LocallyUniformMeasure.lean`; not assumed by `t:SUCP` or `c:WUCP`).
- **Moment Estimates & Mean Curvature (Section 3)**:
  - Flat-point mean curvature (`e:MCflat`, L514--518): `normalizedMeanCurvature_graphImmersionCodim_flat`, `normalizedMeanCurvature_graphImmersionCodim_flat_eq_zero_iff`.
  - Moment radial identity (`uniform measures integral 0`, L568; KP87 (4.5)): `uniform_integral_norm_sq`.
  - DKT / PTT inequality (`inequality b Q and modulus`, L572; DKT01 (10.3), PTT09 (2.12)): `inequality_bVec_qForm_modulus_explicit`, `inequality_bVec_qForm_modulus`.
  - Tangent orthogonality (`statement orthogonal`, L580): `bVec_mem_orthogonal_tangent`, `splitFirst_bVec_eq_zero`, `inner_bVec_eq_zero_of_mem_direction`.
  - Unit-sphere Hessian identity (`lemma:equality for every e in sphere`, L585--625): `inner_bVec_fderiv_fderiv_eq`, `inner_bVec_fderiv_fderiv_eq_of_mem_sphere`, `sum_bVec_hessian_eq_one_sub_qForm`, `sum_bVec_hessian_eq_one_sub_qForm_of_mem_sphere`.
  - Key equality (`lemma:key equality`, L540--545): `half_inner_bVecTilde_graphLaplacian_eq`, `key_equality`.
- **Main Theorems**:
  - **Theorem `t:SUCP` (Strong Unique Continuation, L408--410 & L414)**: `strong_unique_continuation`, `strong_unique_continuation_measure`, `restrict_eq_euclideanHausdorffMeasure_of_hasVanishingMeanCurvatureAt`.
  - **Theorem `c:WUCP` (Weak Unique Continuation, L429--431)**: `weak_unique_continuation`, `weak_unique_continuation_existsUnique`, `weak_unique_continuation_measure`.
