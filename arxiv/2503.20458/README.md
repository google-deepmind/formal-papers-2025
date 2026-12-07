# Amicable Triangles and Rectangles on the Integer Lattice

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (under standard Lean axioms) of Iwan Praton and Weiran Zeng, *"Amicable Triangles and Rectangles on the Integer Lattice"* (`arXiv:2503.20458`, version `arXiv:2503.20458v1`).

## Formalization Notes

1. **Section *Rectangles*, proof of Theorem 4 (`main.tex`, `arXiv:2503.20458v1`, lines 103–107)**:
   - **Note**: From the rectangle amicability equations $ab = 2(x + y)$ and $2(a + b) = xy$, written as the linear system
     $$\begin{pmatrix} a & -2 \\ -2 & x \end{pmatrix} \begin{pmatrix} b \\ y \end{pmatrix} = \begin{pmatrix} 2x \\ 2a \end{pmatrix},$$
     solving for $y$ when $ax \neq 4$ yields
     $$(ax - 4)y = 2(2x) + a(2a) = 4x + 2a^2, \qquad y = \frac{4x + 2a^2}{ax - 4}.$$
     The preprint (`arXiv:2503.20458v1`, lines 105–107) instead writes
     $$y = \frac{4x + 4a}{ax - 4}$$
     and states that $ax - 4$ must be a divisor of $2x^2 + 4a$ and $4x + 4a$. Whenever $a \notin \{0, 2\}$, $2a^2 \neq 4a$, so both the rational expression and the divisibility condition fail for the $a = 1$ amicable rectangle pairs (for example, $(a, b) = (1, 34)$ with $(x, y) = (7, 10)$, where $ax - 4 = 3$ does not divide $4x + 4a = 32$ and $10 \neq 32/3$; and $(a, b) = (1, 38)$ with $(x, y) = (6, 13)$, where $ax - 4 = 2$ divides $4x + 4a = 28$ yet $13 \neq 28/2 = 14$). In the subsequent paragraph (`main.tex`, line 109), when specializing to $a = 1$, the preprint substitutes the true expression $y = (4x + 2)/(x - 4)$.
   - **Formalization**:
     - Counterexamples on genuine amicable lattice rectangles: `Papers.arxiv_2503_20458.erratum_rectangle_linear_system_counterexample` (using `(1, 34)` and `(7, 10)`) and `Papers.arxiv_2503_20458.erratum_rectangle_nat_div_counterexample` (using `(1, 38)` and `(6, 13)`) in [Errata.lean](Papers/arxiv_2503_20458/Errata.lean).
     - Amended statements and proof: `Papers.arxiv_2503_20458.repaired_rectangle_linear_system_int` and `Papers.arxiv_2503_20458.repaired_rectangle_linear_system_rat` in [Errata.lean](Papers/arxiv_2503_20458/Errata.lean), and `Papers.arxiv_2503_20458.amicable_rect_linear_system_div` in [Rectangles.lean](Papers/arxiv_2503_20458/Rectangles.lean), using $(ax - 4)y = 4x + 2a^2$ and $(ax - 4) \mid (4x + 2a^2)$.

## Source & Attribution

- **Title**: *Amicable Triangle and Rectangles on the Integer Lattice*
- **Author(s)**: Iwan Praton, Weiran Zeng
- **Copyright**: Copyright © 2025 Iwan Praton, Weiran Zeng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.20458 (`arXiv:2503.20458`, version `arXiv:2503.20458v1`, submitted 2025-03-26); arXiv math.MG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, and theorem in `main.tex` (`arXiv:2503.20458v1`) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Lattice polygons and side-length integrality (Lemma 2)**: Enclosed Lebesgue area (`polygonArea`), equable polygons (`IsEquablePolygon`), rigid-motion congruence (`AreCongruentPolygons`), amicability (`AreAmicablePolygons`), rationality of simple lattice polygon areas via the shoelace determinant formula, and integrality of side lengths of amicable lattice polygons via linear independence of square roots of squarefree integers (alongside the paper's elementary two- and three-radical arguments).
- **Amicable lattice triangles (Theorem 1)**: Reduction to Heronian triangles (`isHeronianTriangle_of_amicable_lattice_triangles`), an internal self-contained Pell-equation descent proof of the Praton–Shalqini (2021) classification of amicable Heronian triangles (`nat_amicable_heronian_sides_unique`, `amicable_heronian_triangles_unique`), and uniqueness up to rigid motion of the companion lattice triangles `(9, 12, 15)` (`amicableTriangleA`) and `(3, 25, 26)` (`amicableTriangleB`).
- **Amicable lattice rectangles (Lemma 3 & Theorem 4)**: Short-side bound `a = 1` or `a = 2` (`amicable_lattice_rectangle_short_side_eq_one_or_two`), linear-system elimination using the repaired numerator `4x + 2a^2` for `y` (see `## Formalization Notes`), and exact classification up to rigid motion of the five canonical pairs `(1, 34)` & `(7, 10)`, `(1, 38)` & `(6, 13)`, `(1, 54)` & `(5, 22)`, `(2, 10)` & `(4, 6)`, and `(2, 13)` & `(3, 10)`.

## Section-to-Module Mapping

| Source location (`main.tex`, `arXiv:2503.20458v1`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Introduction & geometric setup | [Defs.lean](Papers/arxiv_2503_20458/Defs.lean) | `polygonArea`, `IsEquablePolygon`, `AreCongruentPolygons`, `AreAmicablePolygons`, `IsLatticeTriangle`, `IsHeronianTriangle`, `IsRectangle`, `IsLatticeRectangle`, `latticeRectangle` |
| Section *Triangles*, Lemma 2 (radical sums) | [SqrtSums.lean](Papers/arxiv_2503_20458/SqrtSums.lean) | `exists_sq_eq_of_sqrt_add_sqrt_mem_rat`, `exists_sq_eq_of_sqrt_add_sqrt_add_sqrt_mem_rat`, `exists_sq_eq_of_sum_rat_mul_sqrt_mem_rat`, `exists_natCast_eq_sqrt_of_sum_rat_mul_sqrt_mem_rat` |
| Section *Triangles*, Lemma 2 & Heronian reduction | [AmicablePolygon.lean](Papers/arxiv_2503_20458/AmicablePolygon.lean) | `polygonArea_mem_rat_of_isLatticePolygon`, `integer_side_lengths_of_isLatticePolygon_of_perimeter_mem_rat`, `amicable_lattice_polygon_integer_side_lengths`, `isHeronianTriangle_of_amicable_lattice_triangles`, `exists_nat_sides_of_amicable_lattice_rectangles`, `amicableTriangleA`, `amicableTriangleB` |
| Section *Triangles*, Theorem 1 | [Triangles.lean](Papers/arxiv_2503_20458/Triangles.lean) | `nat_amicable_heronian_sides_unique`, `amicable_heronian_triangles_unique`, `amicable_lattice_triangles_unique`, `amicable_lattice_triangles_iff`, `exists_unique_pair_amicable_lattice_triangles` |
| Section *Rectangles*, Lemma 3 & Theorem 4 | [Rectangles.lean](Papers/arxiv_2503_20458/Rectangles.lean) | `nat_amicable_rect_short_side_eq_one_or_two`, `amicable_lattice_rectangle_short_side_eq_one_or_two`, `amicable_rect_linear_system_div`, `nat_amicable_rectangles_unique`, `CongruentRectanglePair`, `amicableRectPair1`–`amicableRectPair5`, `amicable_lattice_rectangles_unique`, `amicable_lattice_rectangles_iff` |
| Section *Rectangles*, Theorem 4 linear-system note | [Errata.lean](Papers/arxiv_2503_20458/Errata.lean) | `repaired_rectangle_linear_system_int`, `repaired_rectangle_linear_system_rat`, `erratum_rectangle_linear_system_counterexample`, `erratum_rectangle_nat_div_counterexample` |
| Umbrella export | [arxiv_2503_20458.lean](Papers/arxiv_2503_20458/) | Public re-export of all six submodules |
