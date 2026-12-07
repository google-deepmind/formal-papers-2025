# Formalization of *Grationality, With a Spoon* (`arXiv:2508.08267v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Grationality, With a Spoon*
- **Author(s)**: L. Jeneva Clark
- **Copyright**: Copyright © 2025 L. Jeneva Clark (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.08267 (`arXiv:2508.08267v1`); arXiv math.HO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, examples, lemmas, and theorems of L. Jeneva Clark, *Grationality, With a Spoon* (`arXiv:2508.08267v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **The Carpets Theorem & Tennenbaum's Proof** (`Papers.arxiv_2508_08267.Carpets`): measure-theoretic overlap multiplicity identity (`carpets_theorem_general`), the Carpets Theorem equating doubly carpeted and uncarpeted area when at most two layers overlap (`carpets_theorem`, `carpets_theorem_two`, with non-vacuous witness `carpets_theorem_two_witness`), and Tennenbaum's two-squares descent (`tennenbaum_two_squares_descent`, `no_sq_eq_two_mul_sq`, `irrational_sqrt_two_tennenbaum`).
- **Nice `n`-gons, Grationality & Base Examples** (`Papers.arxiv_2508_08267.NicePolygon`): regular planar `n`-gons in `EuclideanSpace ℝ (Fin 2)` with positive integer side length (`IsNicePolygon`, `nicePolygon`, `nicePolygon_eq_regularOfInradius`), grationality (`IsGrational`, `IsGrationalInt`, `isGrational_iff_exists_congruent_family`, `isGrational_iff_exists_side_ratio`), non-grationality for `n < 3` (`not_isGrational_of_lt_three`, `not_isGrational_two`, `not_isGrationalInt_of_le_two`), and constructive proofs that `4` (`isGrational_four`) and `9` (`isGrational_nine`) are grational.
- **Small Non-Grational Cases** (`Papers.arxiv_2508_08267.SmallCases`): geometric 3-carpet overlap descent for `n = 3` (`three_descent_step`, `not_isGrational_three`), golden-ratio diagonal proportions and dissection descent for `n = 5` (`pentagonDiagonal_golden_ratio`, `sq_eq_five_mul_sq_of_pentagonDiagonal_eq`, `pentagonDiagonal_eq_half_sum`, `pentagon_small_diagonal_eq`, `pentagon_small_side_eq`, `pentagon_small_side_of_proportion`, `five_descent_step`, `not_isGrational_five`), and non-grationality of `n = 6` (`not_isGrational_six`), including formal disproofs of the `3b`-divisibility claim at `article-template.tex:339` and the sharp `√3`-rescaled descent (`six_descent_step`).
- **Triangular Tiling of Congruent Isosceles Triangles** (`Papers.arxiv_2508_08267.TriangularTiling`): complete geometric formalization of Lemma 2.2, showing `k²` congruent copies of any isosceles triangle cover a scaled isosceles triangle with pairwise disjoint open interiors, preserved angles, and base scaled by `k` (`isoscelesRowTile`, `iUnion_isoscelesRowTile_eq_large`, `isoscelesRowTile_pairwise_disjoint_interior`, `lemma_J1_isosceles_tiling`, `lemma_J1_witness`).
- **General Characterization** (`Papers.arxiv_2508_08267.MainTheorems`): grationality of squares `n²` for `n ≥ 2` (`isGrational_sq`, `isGrationalInt_sq`), the quadratic side-length relation `n * b² = a²` (`regularPolygonApothem`, `dist_center_midpoint_nicePolygon`, `quadratic_of_nicePolygon_area_eq`, `exists_sq_eq_mul_sq_of_isGrational`), row-tiling rational remainder elimination and doubled-triangle parallelogram reflection (`row_tiling_remainder_eq_zero`, `doubled_triangle_parallelogram_count`, `exists_eq_sq_of_isGrational`, `exists_eq_sq_of_isGrationalInt`), and the full iff characterization (`isGrational_iff`, `isGrational_iff_exists_two_le_sq`, `isGrationalInt_iff`).

## Formalization Notes

- **Subsection 2.5 (`article-template.tex:339`, `arXiv:2508.08267v1`) — Non-divisibility of hexagon diagonals by $3b$ (Case 1, repaired):**
  - *Compiled source statement:* In the `n = 6` rhombus dissection discussion (Figures 34, 38, 40, 41, and 49), after finding the rearranged regular hexagon's side length `(d / (3b)) * (3b - a)`, the text remarks: *"The proof then required showing $d$ to be divisible by $3b$ via hexagonal tiling and similar triangles."*
  - *Counterexample / disproof:* For any nice `6`-gon of integer side length `b ≥ 1` (`Papers.arxiv_2508_08267.nicePolygon 6 b c θ₀`), the short diagonal has length `d = b * √3` (`Papers.arxiv_2508_08267.dist_nicePolygon_six_zero_two`) and the long diagonal has length `2b` (`Papers.arxiv_2508_08267.dist_nicePolygon_six_zero_three`). Neither `b * √3 / (3b) = 1 / √3` nor `2b / (3b) = 2 / 3` is an integer, so `d` is never an integer multiple of `3b`, proved in `Papers.arxiv_2508_08267.hexagon_shortDiagonal_not_int_mul_three_side` and `Papers.arxiv_2508_08267.hexagon_longDiagonal_not_int_mul_three_side` (with `b = 1` witness `Papers.arxiv_2508_08267.hexagon_unit_diagonals_not_int_mul_three`).
  - *Sharp repair and downstream proof:* In Figure 49, the rhombus of side `3b - a` has long diagonal `(d / b)(3b - a) = √3 (3b - a)` split into three equal parts, giving a rearranged regular hexagon of side `(d / (3b))(3b - a) = (3b - a) / √3`, while the central uncarpeted regular hexagon in Figure 41 has side `√3 (a - 2b) = 3(a - 2b) / √3`. Rescaling both hexagons by `√3` yields positive integers `a' = 3(a - 2b)` and `b' = 3b - a` satisfying `1 ≤ a' < a`, `1 ≤ b' < b`, `Area(P_{a'}) = 6 * Area(P_{b'})`, and `(a')² = 6(b')²` (`Papers.arxiv_2508_08267.six_descent_step`), completing the infinite-descent proof that `6` is not grational (`Papers.arxiv_2508_08267.not_isGrational_six`).

## Source-to-Module Mapping

| Paper Reference (`article-template.tex`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Subsection 2.3, Theorem 2.1 | `Papers/arxiv-2508.08267/Carpets.lean` | `carpetLayerCount`, `carpets_theorem_general`, `carpets_theorem`, `carpets_theorem_two`, `carpets_theorem_two_witness` |
| Subsection 2.4 (Tennenbaum's Proof) | `Papers/arxiv-2508.08267/Carpets.lean` | `planarRect`, `tennenbaum_two_squares_descent`, `no_sq_eq_two_mul_sq`, `irrational_sqrt_two_tennenbaum` |
| Subsection 2.5, Definitions 1–2 | `Papers/arxiv-2508.08267/NicePolygon.lean` | `IsNicePolygon`, `nicePolygon`, `nicePolygon_eq_regularOfInradius`, `IsGrational`, `IsGrationalInt`, `isGrational_iff_exists_congruent_family`, `isGrational_iff_exists_side_ratio` |
| Subsection 2.5, Examples 1 & 4, `n < 3` | `Papers/arxiv-2508.08267/NicePolygon.lean` | `not_isGrational_of_lt_three`, `not_isGrational_two`, `not_isGrationalInt_of_le_two`, `isGrational_four`, `isGrational_nine` |
| Subsection 2.5, Examples 2–3, `n = 6` | `Papers/arxiv-2508.08267/SmallCases.lean` | `three_descent_step`, `not_isGrational_three`, `pentagonDiagonal_golden_ratio`, `pentagon_small_side_eq`, `five_descent_step`, `not_isGrational_five`, `hexagon_shortDiagonal_not_int_mul_three_side`, `hexagon_longDiagonal_not_int_mul_three_side`, `six_descent_step`, `not_isGrational_six` |
| Subsection 2.6, Lemma 2.2 | `Papers/arxiv-2508.08267/TriangularTiling.lean` | `isoscelesUnitTriangle`, `isoscelesLargeTriangle`, `isoscelesRowTile`, `isosceles_tiling_card_eq_sq`, `isoscelesRowTile_congruent_unit`, `iUnion_isoscelesRowTile_eq_large`, `isoscelesRowTile_pairwise_disjoint_interior`, `lemma_J1_isosceles_tiling`, `lemma_J1_witness` |
| Subsection 2.6, Theorem 2.3 | `Papers/arxiv-2508.08267/MainTheorems.lean` | `isGrational_sq`, `isGrationalInt_sq` |
| Subsection 2.6, Theorem 2.4 | `Papers/arxiv-2508.08267/MainTheorems.lean` | `regularPolygonApothem`, `dist_center_midpoint_nicePolygon`, `quadratic_of_nicePolygon_area_eq`, `exists_sq_eq_mul_sq_of_isGrational` |
| Subsection 2.6, Theorem 2.5 | `Papers/arxiv-2508.08267/MainTheorems.lean` | `row_tiling_remainder_eq_zero`, `doubled_triangle_parallelogram_count`, `exists_eq_sq_of_isGrational`, `exists_eq_sq_of_isGrationalInt`, `isGrational_iff`, `isGrationalInt_iff` |
