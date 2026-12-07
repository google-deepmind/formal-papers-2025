# Fractals as Sculptures (`arXiv:2510.25949`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Title**: *Fractals as Sculptures*
- **Author**: Şahin Koçak
- **Source**: [arXiv:2510.25949v1](https://arxiv.org/abs/2510.25949) (`math.DS`, `2025-10-29`, CC BY 4.0; staged at `FractalsAsSculptures.tex`). Because `arxiv_metadata.json` is not present in the staged source directory, no `vN` revision suffix is recorded locally.

## Source & Attribution

- **Title**: *Fractals as Sculptures*
- **Author(s)**: Şahin Koçak
- **Copyright**: Copyright © 2025 Şahin Koçak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.25949 (`arXiv:2510.25949`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The formalization covers all mathematical statements and constructions in the compiled source (`FractalsAsSculptures.tex`, lines 1–241 up to `\end{document}`):

1. **Nested Hutchinson "Sculpture" Representation (`Abstract`, `lines 80–104`)**: Existence and uniqueness of the compact self-similar attractor $A = \bigcup_i f_i(A)$ for finite contractions on a nonempty complete metric space, Hausdorff-metric convergence $\mathcal{H}_w^{[n]}(B) \to A$ from any nonempty compact seed $B$, and—whenever $\mathcal{H}_w(B) \le B$ (equivalently $w_i(B) \subseteq B$ for all $i$)—decreasing iterates $\mathcal{H}_w^{[n]}(B)$ whose intersection $\bigcap_{n \ge 0} \mathcal{H}_w^{[n]}(B)$ coincides with the attractor $A$ and equals the Hausdorff-metric limit.
2. **Multi-foci Maxwell Ellipses & Existence of Invariant Compact Sets (`lines 106–113`, `Proposition 1`, `lines 123–157`)**: Closedness, boundedness, and compactness (in proper metric spaces) of multi-foci Maxwell ellipses $\{x \in X \mid \sum_j d(x, a_j) \le M\}$, forward invariance under every contraction $f_i$ at threshold $M = \frac{1+\lambda}{1-\lambda} \max_i \sum_j d(a_i, a_j)$ (where $\lambda = \max_i r_i$ and $a_i$ are branch fixed points), and the resulting existence of a nonempty compact invariant subspace (both in `NonemptyCompacts X` and as a raw `Set X`) whose nested Hutchinson iterates intersect to the attractor. Following standard IFS conventions, the space $X$ and finite index family $\iota$ are taken nonempty (`[Nonempty X]`, `[Finite ι] [Nonempty ι]`), and `ContractingWith r f` permits contraction ratio $r \in [0, 1)$, cleanly generalizing $0 < \lambda_i < 1$.
3. **Planar Contracting-Rotation IFS Example (`Example 1`, `lines 160–207`)**: Explicit construction on `EuclideanSpace ℝ (Fin 2)` of $f_1$ (counterclockwise rotation by $\pi / 6$ about $(0, 0)$ scaled by $1 / 2$) and $f_2$ (clockwise rotation by $\pi / 6$ about $(1, 0)$ scaled by $3 / 5$), counterexamples showing non-invariance of both the closed and open unit disks centered at $(0, 0)$, algebraic equivalence between $\frac{(x - 1/2)^2}{4} + \frac{y^2}{15/4} \le 1$ and the $2$-foci Maxwell ellipse of radius $4$, first- and second-iterate nesting (at both `NonemptyCompacts` and `Set` levels), nested-intersection convergence to the attractor, Hausdorff-metric convergence from the singleton $\{(1, 1)\}$ (which itself is not invariant), and non-degeneracy / non-vacuity of the attractor.

The closing paragraph (`line 209`) poses an exploratory geometric question for readers regarding the distance-sum-$2$ locus around the vertices of a unit equilateral triangle (a 3-foci Maxwell ellipse definable via `maxwellEllipse`) rather than a formal claim or theorem.

## Module Overview

| Module | Source correspondence | Key declarations |
| :--- | :--- | :--- |
| [`arxiv-2510.25949.lean`](Papers/arxiv_2510_25949/) | Umbrella module | Re-exports both sub-modules |
| [`MaxwellEllipse.lean`](Papers/arxiv_2510_25949/MaxwellEllipse.lean) | Abstract, Introduction (`lines 80–113`), `Proposition 1` (`lines 123–157`) | `Papers.arxiv_2510_25949.existsUnique_attractor_of_forall_exists_contractingWith`, `Papers.arxiv_2510_25949.iterate_hutchinsonOp_succ_le`, `Papers.arxiv_2510_25949.antitone_iterate_hutchinsonOp`, `Papers.arxiv_2510_25949.hutchinsonOp_le_iff_forall_mapsTo`, `Papers.arxiv_2510_25949.iInterNonemptyCompacts_iterate_hutchinsonOp_eq_attractor`, `Papers.arxiv_2510_25949.iInter_coe_iterate_hutchinsonOp_eq_attractor`, `Papers.arxiv_2510_25949.tendsto_hausdorffDist_iterate_hutchinsonOp_iInter`, `Papers.arxiv_2510_25949.tendsto_hausdorffDist_iterate_hutchinsonOp_attractor`, `Papers.arxiv_2510_25949.maxwellEllipse`, `Papers.arxiv_2510_25949.isCompact_maxwellEllipse`, `Papers.arxiv_2510_25949.maxwellInvariantRadius`, `Papers.arxiv_2510_25949.mapsTo_maxwellEllipse_of_contractingWith`, `Papers.arxiv_2510_25949.mapsTo_maxwellEllipse_maxwellInvariantRadius`, `Papers.arxiv_2510_25949.invariantMaxwellCompacts`, `Papers.arxiv_2510_25949.exists_invariant_nonemptyCompacts`, `Papers.arxiv_2510_25949.exists_nonempty_isCompact_mapsTo`, `Papers.arxiv_2510_25949.exists_sculpture_nonemptyCompacts`, `Papers.arxiv_2510_25949.exists_sculpture_nonemptyCompacts_of_exists_contractingWith` |
| [`PlanarRotationExample.lean`](Papers/arxiv_2510_25949/PlanarRotationExample.lean) | `Example 1` (`lines 160–207`) | `Papers.arxiv_2510_25949.planarRotationMapOne`, `Papers.arxiv_2510_25949.planarRotationMapTwo`, `Papers.arxiv_2510_25949.planarRotationIFS`, `Papers.arxiv_2510_25949.isHyperbolicIFSWith_planarRotationIFS`, `Papers.arxiv_2510_25949.planarUnitDisk`, `Papers.arxiv_2510_25949.planarRotationMapTwo_not_mapsTo_unitDisk`, `Papers.arxiv_2510_25949.not_hutchinsonOp_planarUnitDisk_le`, `Papers.arxiv_2510_25949.not_setHutchinsonOp_planarUnitDisk_subset`, `Papers.arxiv_2510_25949.not_setHutchinsonOp_unitOpenBall_subset`, `Papers.arxiv_2510_25949.planarAlgebraicEllipseSet`, `Papers.arxiv_2510_25949.mem_planarAlgebraicEllipseSet_iff_mem_maxwellEllipse`, `Papers.arxiv_2510_25949.maxwellInvariantRadius_planarRotation`, `Papers.arxiv_2510_25949.planarAlgebraicEllipse`, `Papers.arxiv_2510_25949.planarAlgebraicEllipse_eq_invariantMaxwellCompacts`, `Papers.arxiv_2510_25949.hutchinsonOp_planarAlgebraicEllipse_le`, `Papers.arxiv_2510_25949.setHutchinsonOp_planarAlgebraicEllipse_subset`, `Papers.arxiv_2510_25949.iterate_two_hutchinsonOp_planarAlgebraicEllipse_le`, `Papers.arxiv_2510_25949.setHutchinsonOp_iterate_two_planarAlgebraicEllipse_subset`, `Papers.arxiv_2510_25949.iInter_iterate_hutchinsonOp_planarAlgebraicEllipse_eq_attractor`, `Papers.arxiv_2510_25949.planarSingletonSeed`, `Papers.arxiv_2510_25949.tendsto_iterate_hutchinsonOp_planarSingletonSeed`, `Papers.arxiv_2510_25949.tendsto_hausdorffDist_iterate_planarSingletonSeed`, `Papers.arxiv_2510_25949.not_hutchinsonOp_planarSingletonSeed_le`, `Papers.arxiv_2510_25949.nontrivial_attractor_planarRotationIFS`, `Papers.arxiv_2510_25949.nonvacuity_sculpture_planarRotationIFS` |

## Formalization Notes

None.
