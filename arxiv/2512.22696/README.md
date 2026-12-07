# Formalization of *Tiling Triangles With $2\pi/3$ Angles* (`arXiv:2512.22696v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Overview

This directory contains a `sorry`-free Lean 4 formalization of all original results and constructions of Yan X Zhang, *Tiling Triangles With $2\pi/3$ Angles* (`arXiv:2512.22696v4`), proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All planar tilings are modeled faithfully in `EuclideanSpace ℝ (Fin 2)` using `Affine.Triangle` from `Mathlib` and `EuclideanGeometry.IsTriangleDissection` from `PaperLib.Geometry.Polygon.Equidissection`: a region $S \subseteq \mathbb{R}^2$ tiles into $N$ copies of $(a, b, c)$ (`TilesInto S N a b c`) when there is a finite triangle dissection of $S$ of cardinality $N$ whose triangles all have exact Euclidean side lengths $(a, b, c)$.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  - `Papers.arxiv_2512_22696.RationalityOfIncommensurableTilingsHypothesis` (`Papers/arxiv_2512_22696/Constructions.lean`) — statement predicate for external **Theorem 1** (`\label{thm:rationality}`, `\cite[Theorem 1.2]{rationality}`, `main.tex:98–107`), cited without proof from the unrefereed preprint Michael Beeson and Yan X Zhang, *Rationality of certain triangle tilings* (`arXiv:2604.01314`, 2026). As noted at `main.tex:109`, this external theorem is not used in any constructive proof in `arXiv:2512.22696v4`; it is recorded solely as a named `Prop` predicate motivating the paper's integrality standing assumption.
  - Open conjectures posed in the paper (Conjectures 1–5) are stated as named `Prop` predicates (`EquilateralDivisibilityConjecture`, `EquilateralTileCountConjecture`, `AltEquilateralConjecture`, `ArithmeticTileCountConjecture`, `IdealTrapezoidIffConjecture`); none enter as hypotheses of any proved theorem.

## Formalization Notes

The following discrepancies in the compiled source `main.tex` of Yan X Zhang, *Tiling Triangles With $2\pi/3$ Angles* (`arXiv:2512.22696v4`), were identified and addressed during formalization:

### 1. Section 2.2 Ideal-Trapezoid Parameter Definition (`main.tex:114` vs. `main.tex:117, 208`)

- **Compiled prose (`main.tex:114`)**: Defines $x(ABCD)$ as the length of the shorter parallel side $|CD|$ and $y(ABCD)$ as the length of the longer parallel side $|AB|$.
- **Note**: In an ideal trapezoid $ABCD$ with $AB \parallel CD$ and $\angle DAB = \angle ABC = \pi/3$, elementary trigonometry gives $|AB| = |CD| + |AD| > |CD|$. Consequently, if $y$ were literally $|AB|$, one would always have $y > x$, contradicting Lemma 1 (`main.tex:117`), which sets $x = a^2 + b^2$ and $y = ab$ (where $a^2 + b^2 > ab$ for all positive $a, b$). The proof of Proposition 3 (`main.tex:208`, `y = |AD| = kab`) and Figures 2, 4, and 6 instead use $y = |AD| = |BC|$ (the common lateral side length, so $|AB| = x + y$).
- **Formal verification**: `Papers.arxiv_2512_22696.idealTrapezoid_longer_parallel_side_eq_add` and `Papers.arxiv_2512_22696.tileSetup_a_sq_add_b_sq_gt_ab` in `Papers/arxiv_2512_22696/Trapezoids.lean` prove $|AB| = x + y$ for every ideal trapezoid and $a^2 + b^2 > ab$ for every `TileSetup`. Throughout the formalization, `idealTrapezoid ξ₀ η₀ x y` uses the geometrically consistent convention $x = |CD|$ and $y = |AD| = |BC|$ from `main.tex:208` and Figures 2, 4, and 6.

### 2. Section 4 Side-Ordering Condition in Proposition 6, Part 2 and Theorem 7 (`main.tex:355–365, 376–383`)

- **Compiled statement (`main.tex:355`, `main.tex:376–378`)**: Proposition 6, Part 2 states for every $m \ge 1$ a tiling of the $((a+2b)mab, (b+2a)mb^2, bc^2 m)$ triangle into $(b+2a)(a+2b)m^2 b^2$ copies of $(a, b, c)$, and Theorem 7 states $(b+2a)(a+2b)m^2$-tilings for every integer $m > bc - c - b$, without stating an ordering hypothesis between $a$ and $b$.
- **Note**: The proof of Proposition 6 (`main.tex:359`) decomposes the triangle into four triangles similar to $(a, b, c)$ and an ideal trapezoid of shorter base $x = m a c^2$ and lateral side written as $y = ab(a - b)$ in the prose (`main.tex:359`, a sign slip for Figure 7's $ab(b - a)$). When $b < a$, every side of the triangle $((a+2b)mab, (b+2a)mb^2, bc^2 m)$ is strictly shorter than $m a c^2$, so the proof's ideal trapezoid cannot lie inside the triangle (and in Figure 7 bottom, the boundary segment $BG = bc^2$ exceeds the full side $BC = (b+2a)b^2$). For instance, for $R = (5, 3, 7)$ and $m = 1$, the triangle sides are $(165, 117, 147)$ whereas the proof's trapezoid has shorter base $x = 245 > 165$. This also explains why Table 1, Row 8 (`main.tex:577–578`) for $(3, 5, 7)$ restricts to $m \in 5\mathbb{N}_0 + 7\mathbb{N}_0$ (smallest $N = 3575$ at $m = 5$) rather than $m = 3$ ($N = 1287$).
- **Formal verification & repair**:
  - `Papers.arxiv_2512_22696.prop6_part2_trapezoid_not_subset_of_b_lt_a` and the concrete non-vacuity witness `Papers.arxiv_2512_22696.prop6_part2_trapezoid_counterexample_537` in `Papers/arxiv_2512_22696/ArithmeticThm.lean` prove that when $b < a$, no translate of the proof's ideal trapezoid $(m a c^2, m a b (a - b))$ is a subset of any triangle with side lengths $((a+2b)mab, (b+2a)mb^2, bc^2 m)$.
  - Proposition 6, Part 1 (`tilesInto_arithmeticTriangle_mul_c`) and the Figure 8 combination lemma (`tilesInto_arithmeticTriangle_add`) are proved for all `TileSetup` with no ordering restriction.
  - Proposition 6, Part 2 and Theorem 7 are proved under the required ordering $a < b$ (`tilesInto_arithmeticTriangle_mul_b`, `tilesInto_arithmeticTriangle_of_gt`), symmetrically for $b < a$ with scale $m a$ and threshold $m > ac - a - c$ (`tilesInto_arithmeticTriangle_mul_a`, `tilesInto_arithmeticTriangle_of_gt_a`), and in unified ordering-free form for arbitrary `TileSetup` using $\max(a, b)$ (`tilesInto_arithmeticTriangle_mul_max`, `tilesInto_arithmeticTriangle_of_gt_max`). Whether the literal $b < a$ instances below $\max(a, b) c - \max(a, b) - c$ (such as $R = (5, 3, 7)$, $m = 1$, i.e., $1287$ copies of $(3, 5, 7)$ in $(117, 165, 147)$) admit any tiling outside the paper's construction remains open.

## Source & Attribution

- **Title**: *Tiling Triangles With $2\pi/3$ Angles*
- **Author(s)**: Yan X Zhang
- **Copyright**: Copyright © 2026 Yan X Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.22696 (`arXiv:2512.22696v4`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Paper Section | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2512_22696/Defs.lean` | Sections 1–2 | Oblique coordinates, `HasSideLengths`, `HasAngles`, `HasSidesAndAngles`, `TileSetup` ($\gamma = 2\pi/3$), `AltTileSetup` ($\gamma = \pi/3$), `TilesInto`, area conservation |
| `Papers/arxiv_2512_22696/Dissection.lean` | Dissection engine | `isTriangleDissection_of_convex_of_sum_volume_eq`, `tilesInto_of_convex_partition`, `tilesInto_scaled_triangle` ($k^2$-subdivision), binary/ternary gluing |
| `Papers/arxiv_2512_22696/Trapezoids.lean` | Section 2 | `parallelogram60`, `idealTrapezoid`, Lemma 1 (`tilesInto_idealTrapezoid_basic`), Proposition 2 (`exists_nat_comb_of_frobenius`), Lemma 2 (`tilesInto_parallelogram60`), Proposition 3 (`tilesInto_idealTrapezoid`, `tilesInto_idealTrapezoid_of_dvd`) |
| `Papers/arxiv_2512_22696/Equilateral.lean` | Section 3 | `IsEquiconstructibleWith`, `IsEquiconstructible`, Theorem 4 (`equiconstructible_mul_ab_of_ge`), Lemma 3 (`equiconstructible_dvd_of_squarefree`), Conjectures 1–2, $(3,5,7)$ example, Lemma 4 (`tilesInto_idealTrapezoid_basic_alt`), Theorem 5 (`equiconstructible_mul_ab_of_ge_alt`), $(5,8,7)$ example, Conjecture 3 |
| `Papers/arxiv_2512_22696/ArithmeticBasic.lean` | Sections 4–5 setup | Quinary gluing (`tilesInto_of_quinary_partition`), `TileSetup.swap`, oblique isometries (`obliqueFlipXi`), trigonometric formulas, `arithmeticTriangle` |
| `Papers/arxiv_2512_22696/ArithmeticPart2.lean` | Section 4 | Proposition 6, Part 2 (`tilesInto_arithmeticTriangle_mul_b` for $a < b$, `tilesInto_arithmeticTriangle_mul_a` for $b < a$) |
| `Papers/arxiv_2512_22696/Arithmetic.lean` | Section 4 | Proposition 6, Part 1 (`tilesInto_arithmeticTriangle_mul_c`, unconditional), Corollary 1 (`tileSetup357_arithmetic_3575`) |
| `Papers/arxiv_2512_22696/ArithmeticThm.lean` | Section 4 | Ordering-free Proposition 6, Part 2 (`tilesInto_arithmeticTriangle_mul_max`), geometric obstruction for $b < a$ (`prop6_part2_trapezoid_not_subset_of_b_lt_a`, `prop6_part2_trapezoid_counterexample_537`), Theorem 7 (`tilesInto_arithmeticTriangle_add`, `tilesInto_arithmeticTriangle_of_gt`, `tilesInto_arithmeticTriangle_of_gt_a`, `tilesInto_arithmeticTriangle_of_gt_max`) |
| `Papers/arxiv_2512_22696/BoundaryIntegrality.lean` | Section 4 setup | Boundary-edge integrality for planar triangle tilings by integer-sided tiles (`exists_nat_dist_edge_of_tilesInto`) |
| `Papers/arxiv_2512_22696/ArithmeticLemma5.lean` | Section 4 | Law of Sines for $(2\alpha, 2\beta, \alpha+\beta)$ triangles (`hasSideLengths_and_ratios_of_hasAngles_arithmetic`), Lemma 5 (`coprime_arithmetic_sides`, `arithmetic_tile_count_of_mod_three_ne`), Conjecture 4 (`ArithmeticTileCountConjecture`, `arithmeticTileCountConjecture_of_mod_three_ne`) |
| `Papers/arxiv_2512_22696/Constructions.lean` | Sections 5–6 & Sec. 2.1 | Proposition 8 (`tilesInto_isosceles_alpha`, `tilesInto_isosceles_beta`), Proposition 9 (`tilesInto_arithmetic2_alpha`, `tilesInto_arithmetic2_beta`), Proposition 10 (`tilesInto_odd_alpha`, `tilesInto_odd_beta`), Proposition 11 (`tilesInto_tripleAngle_alpha`, `tilesInto_tripleAngle_beta`), all 11 rows of Table 1 (`table1_row1`–`table1_row11`), Conjecture 5 (`IdealTrapezoidIffConjecture`), external Theorem 1 statement (`RationalityOfIncommensurableTilingsHypothesis`) |
| `Papers/arxiv_2512_22696.lean` | Umbrella | Re-exports all eleven modules |

## Scope & Conventions

- Every original compiled lemma, proposition, theorem, corollary, worked example, Table 1 row, and conjecture statement in `main.tex` (`arXiv:2512.22696v4`) is formalized in `namespace Papers.arxiv_2512_22696` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- External **Theorem 1** (`\label{thm:rationality}`, `\cite[Theorem 1.2]{rationality}`, `main.tex:98–107`) is cited without proof from the separate unrefereed 2026 preprint `arXiv:2604.01314` (Beeson–Zhang) and is explicitly noted at `main.tex:109` not to be used in any proof in this paper; it is recorded in full generality (for arbitrary non-right triangles $R$) as the named `Prop` predicate `RationalityOfIncommensurableTilingsHypothesis` and is out of scope for proof here.
- Open conjectures posed in the paper (Conjectures 1–5) are defined as `Prop` predicates; the partial unconditional cases proved in the paper (Lemma 3 implying Conjecture 1 for square-free $a, b$, and Lemma 5 implying Conjecture 4 for $a \not\equiv b \pmod 3$) are proved as `equilateralDivisibilityConjecture_of_squarefree` and `arithmeticTileCountConjecture_of_mod_three_ne`.
- See `## Formalization Notes` for the Section 2.2 ideal-trapezoid parameter clarification and the Section 4 $a < b$ side-ordering condition in Proposition 6, Part 2 and Theorem 7.
