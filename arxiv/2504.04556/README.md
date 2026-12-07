# Online Facility Assignments on Polygons (`arXiv:2504.04556`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Online Facility Assignments on Polygons* by Sumaiya Malik, Reyan Ahmed,
and Md. Manzurul Hasan (`arXiv:2504.04556`). All definitions, theorems, lower-bound constructions,
tight upper bounds, and formal disproofs are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Online Facility Assignments on Polygons*
- **Author(s)**: Sumaiya Malik, Reyan Ahmed, Md. Manzurul Hasan
- **Copyright**: Copyright © 2025 Sumaiya Malik, Reyan Ahmed, Md. Manzurul Hasan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.04556 (`arXiv:2504.04556v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes the greedy online facility assignment (OFA) competitive-ratio analysis of
`arXiv:2504.04556` across all four geometric settings studied in the paper — equilateral triangles
(Section 3), equal-side rectangles/squares (Section 4), regular `n`-sided polygons (Section 5),
and circles with equidistant, linearly varying, and exponentially varying facility spacings
(Section 6) — in both the ambient planar Euclidean metric (`EuclideanSpace ℝ (Fin 2)`, reusing
`Mathlib.Geometry.Polygon.Basic` and `PaperLib.Geometry.Euclidean.EquilateralTriangle`) and the
intrinsic boundary/circular arc-length metric (`AddCircle L` from Mathlib).

All four main theorems (Theorems 1–4, with Theorem 4 stated in its scale-invariant form `2n - 1`
matching its proof, Abstract, Introduction, and Conclusions) and all four circular competitive-ratio
analyses (Section 6, Cases 1–4, with Case 3 proved for linearly varying gaps matching the Abstract)
are proved in full, including tie-breaking-independent strict-greedy strengthenings and tight
matching upper bounds where applicable. The four auxiliary universal lower-bound lemmas on
`Cost_OPT(I)` (Lemmas 1–4) do not hold for arbitrary valid input sequences and are formally refuted
under all standing hypotheses; none of Theorems 1–4 or Section 6 Cases 1–4 depend on Lemmas 1–4, so
no downstream main results are omitted.

## Module Structure

- `Papers/arxiv_2504_04556.lean`: top-level umbrella re-exporting all submodules.
- `Papers/arxiv_2504_04556/Defs.lean`: general metric-space OFA framework (`FacilityInstance`,
  `IsValidInput`, `IsFeasibleAssignment`, `IsGreedyAssignment`, `IsStrictGreedyAssignment`,
  `assignmentCost`, `optCost`, `IsCompetitive`), universal Kalyanasundaram–Pruhs `2 ^ N - 1` upper
  bound (`isCompetitive_two_pow_sub_one`), and `AddCircle` arc-length helpers.
- `Papers/arxiv_2504_04556/Triangle.lean`: Section 3 — Theorem 1 (lower bound `5`), Theorem 2
  (tight upper bound `5` for any uniform capacity), derivative calculation (`main.tex:348-386`),
  refutation of the intermediate `CR ≤ 2` proof claim, and formal disproofs of Lemma 1.
- `Papers/arxiv_2504_04556/Rectangle.lean`: Section 4 — Theorem 3 (exact competitive ratio `7` with
  tight lower and upper bounds in both Euclidean and perimeter metrics) and formal disproofs of
  Lemma 2.
- `Papers/arxiv_2504_04556/RegularPolygon.lean`: Section 5 — shared cyclic `2n - 1` construction,
  Theorem 4 (repaired `2n - 1` lower bound for all `n ≥ 3` and `d > 0`, exact, strict, and
  perimeter), scale invariance, formal refutation of literal `2d + n - 1`, and formal disproofs of
  Lemma 3.
- `Papers/arxiv_2504_04556/Circle.lean`: Section 6 (equidistant circle) — formal disproofs of
  Lemma 4, Case 1 (exact ratio `5` for `3` equidistant facilities), Case 2 (`2n - 1` lower bound
  for `n ≥ 3` equidistant facilities, exact and strict), and refutation of the "equidistantly"
  wording in Case 3 at `n = 4`.
- `Papers/arxiv_2504_04556/CircleNonUniform.lean`: Section 6 (non-uniform circle) — Case 3
  (`n^2 - n + 1` lower bound for linearly varying gaps, exact and strict) and Case 4 (exact
  competitive ratio `2^n - 1` for exponentially varying gaps, matching the universal upper bound).

## Main Results

| Source Item (`main.tex`, `arXiv:2504.04556`) | Lean Declaration(s) (`namespace Papers.arxiv_2504_04556`) | Status |
| :--- | :--- | :--- |
| Section 2 OFA model (`main.tex:82-107`) | `FacilityInstance`, `IsValidInput`, `IsGreedyAssignment`, `IsStrictGreedyAssignment`, `optCost`, `IsCompetitive`, `isCompetitive_two_pow_sub_one` | Formalized |
| Lemma 1 (`main.tex:168-174`) | `lemma1_triangle_opt_lower_bound_false`, `lemma1_triangle_opt_lower_bound_false_strict_interior`, `lemma1_triangle_standing_hyps_nonvacuous` | Refuted |
| Theorem 1 (`main.tex:184-187`) | `theorem1_triangle_lower_bound`, `theorem1_triangle_lower_bound_cap2`, `theorem1_triangle_lower_bound_strict`, `theorem1_triangle_perimeter_lower_bound` | Proved |
| Theorem 2 (`main.tex:249-254`) | `equidistant_three_greedy_le_five_mul_opt`, `theorem2_triangle_upper_bound`, `theorem2_triangle_perimeter_upper_bound`, `triangle_competitive_ratio_eq_five` | Proved |
| Lemma 2 (`main.tex:452-457`) | `lemma2_rectangle_opt_lower_bound_false`, `lemma2_rectangle_opt_lower_bound_false_strict_interior`, `lemma2_rectangle_standing_hyps_nonvacuous` | Refuted |
| Theorem 3 (`main.tex:465-470`) | `square_metric_greedy_le_seven_mul_opt`, `theorem3_rectangle_upper_bound`, `theorem3_rectangle_lower_bound`, `theorem3_rectangle_lower_bound_strict`, `theorem3_rectangle_perimeter_upper_bound`, `theorem3_rectangle_perimeter_lower_bound`, `rectangle_competitive_ratio_eq_seven` | Proved |
| Lemma 3 (`main.tex:526-532`) | `lemma3_polygon_opt_lower_bound_false`, `lemma3_polygon_opt_lower_bound_false_strict_interior`, `lemma3_polygon_standing_hyps_nonvacuous` | Refuted |
| Theorem 4 (`main.tex:541-585`) | `theorem4_literal_scale_dependent_bound_false`, `regularPolygon_scale_invariant`, `theorem4_polygon_lower_bound`, `theorem4_polygon_lower_bound_strict`, `theorem4_polygon_perimeter_lower_bound` | Repaired & Proved |
| Lemma 4 (`main.tex:607-617`) | `lemma4_circle_opt_lower_bound_false`, `lemma4_circle_opt_lower_bound_false_strict`, `lemma4_circle_standing_hyps_nonvacuous` | Refuted |
| Section 6, Case 1 (`main.tex:621-644`) | `circle_case1_three_equidistant_lower_bound`, `circle_case1_three_equidistant_upper_bound`, `circle_case1_three_equidistant_ratio_eq_five` | Proved |
| Section 6, Case 2 (`main.tex:646-668`) | `circle_case2_equidistant_lower_bound`, `circle_case2_equidistant_lower_bound_strict` | Proved |
| Section 6, Case 3 (`main.tex:48, 670-688`) | `circle_case3_equidistant_quadratic_false`, `circle_case3_linear_gap_lower_bound`, `circle_case3_linear_gap_lower_bound_strict` | Repaired & Proved |
| Section 6, Case 4 (`main.tex:48, 65, 691-712, 722`) | `circle_case4_exponential_gap_lower_bound`, `circle_case4_exponential_gap_lower_bound_strict`, `circle_case4_exponential_gap_upper_bound`, `circle_case4_competitive_ratio_eq_two_pow_sub_one` | Proved |

## Formalization Notes

1. **Universal `Cost_OPT(I)` lower bounds (Lemmas 1–4, `main.tex:168-174, 452-457, 526-532, 607-617`,
   `arXiv:2504.04556`)**: The proofs of Lemmas 1–4 state universal positive lower bounds on
   `Cost_OPT(I)` over arbitrary valid customer sequences `I`, assuming that every customer must
   travel at least half the adjacent facility spacing even in an optimal assignment. When customers
   arrive at vertices (giving `Cost_OPT = 0`) or strictly inside open edges/arcs close to distinct
   facilities, `Cost_OPT(I)` can be made arbitrarily small. Each refutation holds under all standing
   and local hypotheses of the respective section, is proved unconditionally under standard Lean
   axioms, and is paired with a standing-hypothesis non-vacuity witness:
   - **Lemma 1 (`main.tex:168-174`, `arXiv:2504.04556`)**: Claims `Cost_OPT(I) ≥ (n / 3) * (S / 2)`
     for any input sequence `I` of `n` customers on an equilateral triangle of side length `S`.
     Refuted by `Papers.arxiv_2504_04556.lemma1_triangle_opt_lower_bound_false` and
     `Papers.arxiv_2504_04556.lemma1_triangle_opt_lower_bound_false_strict_interior` (even for
     pairwise distinct customers strictly inside open edges); non-vacuity witnessed by
     `Papers.arxiv_2504_04556.lemma1_triangle_standing_hyps_nonvacuous`.
   - **Lemma 2 (`main.tex:452-457`, `arXiv:2504.04556`)**: Claims `Cost_OPT(I) ≥ d / 2` for any
     input sequence `I` on the equal-side rectangular/square configuration of side length `d`.
     Refuted by `Papers.arxiv_2504_04556.lemma2_rectangle_opt_lower_bound_false` and
     `Papers.arxiv_2504_04556.lemma2_rectangle_opt_lower_bound_false_strict_interior`; non-vacuity
     witnessed by `Papers.arxiv_2504_04556.lemma2_rectangle_standing_hyps_nonvacuous`.
   - **Lemma 3 (`main.tex:526-532`, `arXiv:2504.04556`)**: Claims `Cost_OPT(I) ≥ d / 2` for any
     input sequence `I` on a regular `n`-sided polygon of side length `d`. Refuted by
     `Papers.arxiv_2504_04556.lemma3_polygon_opt_lower_bound_false` and
     `Papers.arxiv_2504_04556.lemma3_polygon_opt_lower_bound_false_strict_interior`; non-vacuity
     witnessed by `Papers.arxiv_2504_04556.lemma3_polygon_standing_hyps_nonvacuous`.
   - **Lemma 4 (`main.tex:607-617`, `arXiv:2504.04556`)**: Claims `Cost_OPT(I) ≥ (m / n) * (d / 2)`
     for any input sequence `I` of `m` customers on a circle with `n` equidistant facilities spaced by
     arc length `d = 2πR / n`. Refuted by
     `Papers.arxiv_2504_04556.lemma4_circle_opt_lower_bound_false` and
     `Papers.arxiv_2504_04556.lemma4_circle_opt_lower_bound_false_strict` (even for pairwise
     distinct customers strictly off every facility); non-vacuity witnessed by
     `Papers.arxiv_2504_04556.lemma4_circle_standing_hyps_nonvacuous`.

   Downstream results not formalized (depend on Lemma 1, Lemma 2, Lemma 3, or Lemma 4): None —
   Theorems 1–4 and Section 6 Cases 1–4 are mathematically independent of Lemmas 1–4 and are all
   proved directly under standard Lean axioms.
2. **Intermediate `CR ≤ 2` claim in the proof of Theorem 2 (`main.tex:274-318`, `arXiv:2504.04556`)**:
   In the worst-case subcase of Theorem 2's proof, an intermediate bound `CR ≤ 2` is deduced, which
   conflicts with Theorem 1 (`CR ≥ 5`). `Papers.arxiv_2504_04556.triangle_proof_cr_le_two_false`
   refutes `IsCompetitive (equilateralTriangleInstance S hS cap) 2`, while Theorem 2 itself
   (`CR ≤ 5`) holds unconditionally for every uniform capacity `cap` and is proved via a direct
   three-phase charging argument in
   `Papers.arxiv_2504_04556.equidistant_three_greedy_le_five_mul_opt`,
   `theorem2_triangle_upper_bound`, and `theorem2_triangle_perimeter_upper_bound`.
3. **Equal-side convention and Step-4 arithmetic in Theorem 3 (`main.tex:47, 63, 465-509`,
   `arXiv:2504.04556`)**: Following the standing equal-side-length convention of `main.tex:47, 63,
   504`, Section 4 models the four-facility polygon as a square of side length `d`. At
   `main.tex:483-489`, the fourth step writes `Cost_4 = 2d` and sums `d/2 + d + d + 2d = 7d/2`;
   the actual distance from `C_4` (at `F_3`) to `F_4` is `d`, yielding `d/2 + d + d + d = 7d/2` and
   exact competitive ratio `7`. Both the matching lower bound and tight `7`-competitiveness upper
   bound hold in both the Euclidean metric (`δ = √2 d`) and the perimeter metric (`δ = 2d`), proved
   by `Papers.arxiv_2504_04556.square_metric_greedy_le_seven_mul_opt` and
   `Papers.arxiv_2504_04556.rectangle_competitive_ratio_eq_seven`.
4. **Scale-dependent statement typo in Theorem 4 (`main.tex:246, 544`, `arXiv:2504.04556`)**: The
   statement of Theorem 4 writes `2d + n - 1` (depending on the side length `d`), whereas its own
   proof (`main.tex:570-585`), the Abstract (`main.tex:47`), the Introduction (`main.tex:65`), and
   the Conclusions (`main.tex:720`) derive the scale-invariant bound `2n - 1`.
   `Papers.arxiv_2504_04556.regularPolygon_scale_invariant` proves scale invariance of
   `IsCompetitive`, `Papers.arxiv_2504_04556.theorem4_literal_scale_dependent_bound_false`
   refutes `2d + n - 1` at `n = 3` for every `d > 2` (where the exact ratio is `5 < 2d + 2`), and
   `theorem4_polygon_lower_bound`, `theorem4_polygon_lower_bound_strict`, and
   `theorem4_polygon_perimeter_lower_bound` prove the sharp `2n - 1` lower bound for all `n ≥ 3`
   and `d > 0`.
5. **Linearly varying vs. equidistant wording in Section 6, Case 3 (`main.tex:48, 672, 722`,
   `arXiv:2504.04556`)**: While the Abstract (`main.tex:48`) attributes the ratio `n^2 - n + 1` to
   "varying distances linearly", the opening sentence of Case 3 (`main.tex:672`, echoed at
   `main.tex:722`) says "equidistantly". For `n = 4` equidistant facilities on a circle of any
   radius `R > 0`, `Papers.arxiv_2504_04556.circle_case3_equidistant_quadratic_false` proves that
   every greedy assignment is `7`-competitive (`7 < 13 = 4^2 - 4 + 1`). For `n ≥ 2` facilities with
   linearly varying consecutive arc gaps `d, 2d, ..., (n - 1)d` and closing gap `d`,
   `Papers.arxiv_2504_04556.circle_case3_linear_gap_lower_bound` and
   `circle_case3_linear_gap_lower_bound_strict` prove the exact `n^2 - n + 1` lower bound.
6. **Display typo `2^{n-1}` vs. `2^n - 1` in Section 6, Case 4 (`main.tex:48, 65, 704-712, 722`,
   `arXiv:2504.04556`)**: The display line at `main.tex:707` writes `2^{n-1}`, whereas the Abstract
   (`main.tex:48`), Introduction (`main.tex:65`), Section 6 summary (`main.tex:712`), and
   Conclusions (`main.tex:722`) state `2^n - 1`. For `n ≥ 2` unit-capacity facilities with
   exponentially varying consecutive arc gaps `d, 2d, ..., 2^{n-2} d` and closing gap `d`, the
   exact greedy-to-optimal ratio is `(d/2 + (2^{n-1} - 1)d) / (d/2) = 2^n - 1 > 2^{n-1}`, which
   matches the universal upper bound `isCompetitive_two_pow_sub_one`; both the exact/strict lower
   bounds and matching upper bound are proved in
   `Papers.arxiv_2504_04556.circle_case4_competitive_ratio_eq_two_pow_sub_one`.
