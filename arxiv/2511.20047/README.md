# Formalization of `arXiv:2511.20047`: Non-dissective coverings by planks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Andrey Kupavskii and János Pach, *"Non-dissective coverings by planks"* (`arXiv:2511.20047`, `main.tex`). All theorems are proved unconditionally from **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

## Source & Attribution

- **Title**: *Non-dissective coverings by planks*
- **Author(s)**: Andrey Kupavskii, János Pach
- **Copyright**: Copyright © 2025 Andrey Kupavskii, János Pach (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.20047 (`arXiv:2511.20047v1`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Map

### Shared `PaperLib` Foundations
- [`PaperLib/Geometry/Convex/Plank/NonDissective.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Convex/Plank/NonDissective.lean): `Convex.Plank.PermitsTranslativeCovering`, `Convex.Plank.IsNonDissectiveCovering`, `Convex.Plank.PermitsNonDissectiveCovering`, `Convex.Plank.nonDissectiveCoverNum`, the Makai–Pach plank conjecture `Convex.MakaiPachPlankConjectureAt` / `Convex.MakaiPachPlankConjecture` (with base cases $d = 0, 1$), convex-cut preservation (`diff_closedSet_eq_lt_or_gt_of_isPreconnected`), outer parallel body (`Metric.cthickening 1`) inclusions, Tarski's `2 / ε` lower bound (`two_div_le_nonDissectiveCoverNum`), and Groemer's `O(ε^(-(d+1)/2))` upper bound (`nonDissectiveCoverNum_le_groemer`).
- [`PaperLib/Geometry/Convex/PlanarInradius.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Convex/PlanarInradius.lean): planar convex diameter–inradius area bound `Convex.volume_real_le_six_mul_diam_of_isBounded_no_closedBall`.

### Paper Formalization (`Papers.arxiv_2511_20047`)
- [`Papers/arxiv-2511.20047.lean`](Papers/arxiv_2511_20047/): public re-export module for the paper formalization.
- [`Papers/arxiv-2511.20047/Defs.lean`](Papers/arxiv_2511_20047/Defs.lean): `northPole3`, `oneDegree`, chord-to-angle comparison `angle_le_two_mul_norm_sub`, and upper/lower supporting plank translates (`upperSupportPlank`, `lowerSupportPlank`) with half-space cut and outer parallel body identities.
- [`Papers/arxiv-2511.20047/Planar.lean`](Papers/arxiv_2511_20047/Planar.lean): planar ($d = 2$) non-dissective plank covering bound `f(2, ε) = Θ(1 / ε)` (`nonDissectiveCoverNum_two_theta`) and the Makai–Pach (1983) theorem in dimension `2` (`makaiPachPlankConjectureAt_two`).
- [`Papers/arxiv-2511.20047/LowerBound.lean`](Papers/arxiv_2511_20047/LowerBound.lean): Section 2 lower bound `c * ε^(-4 / 3) ≤ f(3, ε)` (`lowerBound_theorem1`), including the explicit $1^\circ$ cap packing (`exists_separated_oneDegree_cap_family`), Lemma 1 (`lem1_no_disk_in_face`), Fubini + planar-inradius slice bound (`volume_real_upperPlankSlice_le`), stopping-time argument, and reflection symmetry.
- [`Papers/arxiv-2511.20047/ParallelBody.lean`](Papers/arxiv_2511_20047/ParallelBody.lean): Section 3 outer parallel body machinery (`outerParallelBody`, `prop1_outerParallel_inclusion`, `prop2_unitBall_at_max`, `prop2_unitBall_at_frontier_max`), Case A spherical-cap volume drop (`caseA_volume_drop`), normal-angle perturbation bound (`angle_le_of_isMaxOn_closedBall_inter`), and Case B cone-volume drop (`caseB_cone_volume_drop_of_gap`, `caseB_cone_volume_drop`, `caseB_volume_drop`).
- [`Papers/arxiv-2511.20047/UpperBound.lean`](Papers/arxiv_2511_20047/UpperBound.lean): Section 3 spherical 6-face 2D-grid pigeonhole cluster (`exists_angle_cluster`), single-stage Case A / Case B drop (`stage_volume_drop`), multi-stage greedy `cutSeq` iteration, Theorem 1 upper bound `upperBound_theorem1` (`0 < ε ≤ 1`), and all-`ε > 0` bound `nonDissectiveCoverNum_three_le_max`.
- [`Papers/arxiv-2511.20047/Main.lean`](Papers/arxiv_2511_20047/Main.lean): top-level assembly of Equation (1) (`eq_one_bounds`), Theorem 1 (`thm1`, `thm1_all_pos`), the refutation of the non-dissective Makai–Pach analogue in $\mathbb{R}^3$ (`not_nonDissective_makaiPach_three`), Section 4 Remark 1 high-dimensional section lower bound (`nonDissectiveCoverNum_three_le_of_three_le`, `lowerBound_highDim`), planar summary (`planar_asymptotic_and_makaiPach`), and concrete non-vacuity bounds (`nonDissectiveCoverNum_three_one_bounds`).
- `## Formalization Notes`: formalization notes (`None.`).

## Formalized Results & Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) | Scope / notes |
|:--- |:--- |:--- |
| Conjecture 1 (`conj1`, `main.tex:88-90`) | `Convex.MakaiPachPlankConjectureAt`, `Convex.MakaiPachPlankConjecture`, `makaiPachPlankConjectureAt_two` | Open for $d \ge 3$; proved for $d = 2$ (Makai–Pach 1983) and $d = 0, 1$. |
| Definition (`defi`, `main.tex:98-103`) | `Convex.Plank.IsNonDissectiveCovering`, `Convex.Plank.PermitsNonDissectiveCovering`, `Convex.Plank.nonDissectiveCoverNum` | Uses `IsPreconnected` at every prefix $0 \le j < f$ and empty complement at the end. |
| Planar asymptotic $f(2, \varepsilon) = \Theta(1/\varepsilon)$ (`main.tex:108`) | `nonDissectiveCoverNum_two_le`, `nonDissectiveCoverNum_two_theta`, `nonDissectiveCoverNum_two_one_mem_Icc` | Explicit bounds `2 / ε ≤ f(2, ε) ≤ 7 / ε` for `0 < ε ≤ 1`. |
| Equation `(EQ)` (`main.tex:109-111`) | `eq_one_bounds` | Tarski lower bound `2 * ε⁻¹` and Groemer upper bound `C * ε^(-(d+1)/2)` for `d ≥ 3`, `0 < ε ≤ 1`. |
| Theorem 1 (`thm1`, `main.tex:115`) | `thm1`, `thm1_all_pos`, `lowerBound_theorem1`, `upperBound_theorem1`, `nonDissectiveCoverNum_three_le_max` | `0 < ε ≤ 1` in `thm1` matching asymptotic small-width convention; `thm1_all_pos` uses `max 1 (ε^(-7/4))` for all `ε > 0`. |
| Non-dissective Makai–Pach refutation (`main.tex:117`) | `not_nonDissective_makaiPach_three` | Proves no linear `C / ε` bound suffices for non-dissective plank coverings in $\mathbb{R}^3$. |
| Lemma 1 (`lem1`, `main.tex:144-181`, Figs. 1–2) | `lem1_no_disk_in_face`, `volume_real_upperPlankSlice_le` | No closed disk of radius `10 * ε^(1/3)` inside any horizontal slice of `K̃_i ∩ P'_i`. |
| Proposition 1 (`prop1`, `main.tex:216-224`) | `prop1_outerParallel_inclusion`, `cthickening_diff_upperSupportPlank_subset` | `B(K \ P') ⊆ B(K) \ H ⊆ B(K) \ P''_open`. |
| Proposition 2 (`prop2`, `main.tex:229-233`) | `prop2_unitBall_at_max`, `prop2_unitBall_at_frontier_max` | Inscribed unit ball tangent at extremal boundary points of `B(K)`. |
| Single-stage Case A / Case B (`main.tex:250-303`, Fig. 3) | `caseA_volume_drop`, `caseB_volume_drop`, `stage_volume_drop` | Combines spherical-cap volume drop (`c_A * δ^2`) and Case B cone drop (`c_B * ε^(5/2) / θ`). |
| Multi-stage iteration (`main.tex:306-316`) | `exists_angle_cluster`, `cutSeq`, `upperBound_theorem1` | Explicit 6-face 2D-grid spherical clustering with $\theta = \varepsilon^{3/4}$ and multi-stage greedy cuts. |
| Concluding remarks (`main.tex:318-333`) | `nonDissectiveCoverNum_three_le_of_three_le`, `lowerBound_highDim` | Remark 1 (`Ω(ε^(-4/3))` lower bound for all `d ≥ 3`) formalized; Remark 2 states an unproved `d > 3` upper-bound exponent, and Remark 3 describes the polynomial-time algorithmic view reflected in the explicit `cutSeq` / angle-cluster construction. |
