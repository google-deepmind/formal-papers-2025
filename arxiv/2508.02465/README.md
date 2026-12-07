# All rectangles exhibit canonical Ramsey property (`arXiv:2508.02465`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Gennian Ge, Yang Shu, and Zixiang Xu**, *"All rectangles exhibit canonical Ramsey property"* (`arXiv:2508.02465`).

## Formalization Notes

Formalization notes for Gennian Ge, Yang Shu, and Zixiang Xu, *"All rectangles exhibit canonical Ramsey property"* (`arXiv:2508.02465`):

None.

## Source & Attribution

- **Title**: *All rectangles exhibit canonical Ramsey property*
- **Author(s)**: Gennian Ge, Yang Shu, Zixiang Xu
- **Copyright**: Copyright © 2025 Gennian Ge, Yang Shu, Zixiang Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.02465 (`arXiv:2508.02465v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, cited theorem, auxiliary lemma, and main result in `arXiv:2508.02465` is formalized unconditionally in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external megatheorems, and zero conditional conjecture hypotheses.

Every rectangle $T$ in an arbitrary pseudometric space is modeled via `EuclideanGeometry.IsRectangle T`, and the canonical Ramsey property is modeled via `Set.HasCanonicalRamseyProperty T` (uniform threshold dimension $n_0 = n_0(T)$ independent of the color count $r \ge 1$ such that $\mathbb{R}^n \xrightarrow{r} (T, T)_{\mathrm{Gallai}}$ for all $n \ge n_0$). All paper-specific constructions and proofs live inside `namespace Papers.arxiv_2508_02465`:

1. **Planar polygonal bridges $B_t(x, y)$**: `IsPolygonalBridge`, `polygonalBridgePoint`, and `polygonalBridge` realize $B_t(x, y)$ in $\mathbb{R}^2$ for all $t \ge \max\{2, \lceil x / y \rceil\}$ (`isPolygonalBridge_polygonalBridgePoint`, `ncard_polygonalBridge`), prove the uniqueness of the span-$x$ pair when $m = \lceil x / y \rceil$ (`IsPolygonalBridge.dist_eq_iff`), and establish affine independence and Euclidean Ramseyness of $B_2(a, b)$ when $0 < a < 2b$ (`IsPolygonalBridge.triangle_affineIndependent`, `isEuclideanRamsey_polygonalBridge_two`).
2. **Cited classical theorems**: `frankl_rodl_simplex`, `frankl_rodl_simplex_range`, and `egmrss_product` are proved directly under standard Lean axioms from `PaperLib.Combinatorics.EuclideanRamsey.Simplex` and `PaperLib.Combinatorics.EuclideanRamsey.Compactness`.
3. **Auxiliary product Gallai–Ramsey lemma**: `aux_product_gallai_ramsey` proves $(S_{3s+1}(a) \times_2 B_s(a, b)) \xrightarrow{r} (\ell_a; T)_{\mathrm{GR}}$ for every $r \in \mathbb{N}$ (strictly generalizing the paper's $r \ge 4$ hypothesis to all $r \in \mathbb{N}$), together with the Type 1 / Type 2 segment classification `isLineSegment_euclidProd_bridge_iff` at $m = \lceil a / b \rceil$.
4. **Main theorem**: `ncard_lineSegmentCopies_product` establishes the exact segment count $q = (m + 1)\binom{3m+1}{2} + 3m + 1$ for $0 < y < x$ and $m = \lceil x / y \rceil$, `rectangle_gallaiArrow_of_le_three` records the $r \le 3$ case from Euclidean Ramseyness, `rectangle_canonical_ramsey_bound` / `rectangle_canonical_ramsey_of_arrow` prove the uniform dimension $n_0 + (3m + 2)$ construction, and `hasCanonicalRamseyProperty_of_isRectangle` / `rectangle_canonical_ramsey` conclude the canonical Ramsey property for all rectangles (including squares and rectangles with irrational squared aspect ratio, verified explicitly in `irrational_sq_aspect_rectangle_hasCanonicalRamseyProperty` for sides $1$ and $1 + \sqrt{2}$).

## Module Map

- `PaperLib/Combinatorics/EuclideanRamsey/GallaiRamsey.lean`: paper-independent definitions and functorial calculus for `Set.HasMonochromaticCopy`, `Set.HasRainbowCopy`, `Set.EuclideanGallaiArrow`, `Set.HasCanonicalRamseyProperty`, pigeonhole reduction, and bounded-color stabilization from `Set.IsEuclideanRamsey`.
- `PaperLib/Combinatorics/EuclideanRamsey/Configurations.lean`: canonical `EuclideanGeometry.lineSegment`, `EuclideanGeometry.regularSimplex`, `EuclideanGeometry.IsRegularSimplex`, `EuclideanGeometry.rectangle`, `EuclideanGeometry.IsRectangleOfSides`, `EuclideanGeometry.IsRectangle`, affine independence, product congruence, and Ramseyness.
- `Papers/arxiv_2508_02465/PolygonalBridge.lean`: planar polygonal bridges $B_t(x, y)$, explicit zig-zag construction, span-$x$ pair uniqueness, and Ramseyness of $B_2(a, b)$ for $0 < a < 2b$.
- `Papers/arxiv_2508_02465/AuxiliaryLemma.lean`: monochromatic segment extraction, auxiliary product Gallai–Ramsey lemma (`aux_product_gallai_ramsey`), and Type 1 / Type 2 segment classification (`isLineSegment_euclidProd_bridge_iff`).
- `Papers/arxiv_2508_02465/CanonicalRectangle.lean`: Frankl–Rödl and EGMRSS theorems, exact segment-copy count $q$, small-color reduction, main canonical Ramsey theorem for all rectangles (`rectangle_canonical_ramsey`), and irrational squared-aspect-ratio witness.
- `Papers/arxiv_2508_02465.lean`: top-level umbrella module re-exporting `PolygonalBridge`, `AuxiliaryLemma`, and `CanonicalRectangle`.
