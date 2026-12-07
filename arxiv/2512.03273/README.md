# Balancing Games on Unbounded Sets (`arXiv:2512.03273`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Imre Bárány and Jeck Lim, *"Balancing games on unbounded sets"* (`arXiv:2512.03273v1`, submitted 2025-12-02, updated 2025-12-04). All definitions, lemmas, claims, theorems, examples, and proofs in the paper (through Appendix A) are formalized in `namespace Papers.arxiv_2512_03273` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

## Formalization Notes

- **Typographical heading in Lemma A.2**: In the proof of Lemma A.2 (Appendix A), the heading for the second small-case table is printed as `Case n = 4.` even though the accompanying offset vector `w = (3, -1, -1, -1, 3, -1, -1, -1)` and the 22 length-8 binary strings correspond to `n = 8`. The formalization in `SmallCases.lean` (`lem_npow2small`) verifies the `n = 8` case using these 22 length-8 vectors.
- **Integer radius in Lemma 4.7(2)**: In the proof of Lemma 4.7(2) for even powers of two `n ≥ 16`, Lemma 4.4 is invoked with `R = n / 2 + 3 / 2`, which is a half-integer whereas Lemma 4.4 assumes a positive integer `R`. The formalization in `SpecialGameChooser.lean` (`lem_nevencenter_pow2`) uses the integer `R = n / 2 + 2`, for which the binomial inequality of Lemma 4.4 still holds for all `n ≥ 16`, leaving the statement of Lemma 4.7(2) unchanged.

## Source & Attribution

- **Title**: *Balancing games on unbounded sets*
- **Author(s)**: Imre Bárány, Jeck Lim
- **Copyright**: Copyright © 2025 Imre Bárány, Jeck Lim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.03273 (`arXiv:2512.03273v1`, submitted 2025-12-02, updated 2025-12-04); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Architecture

### Reusable Shared Dependencies

- `PaperLib.Analysis.Convex.UnboundedStraszewicz`: unbounded Straszewicz exposed-point density (`Convex.mem_closure_exposedPoints_of_mem_extremePoints_of_isClosed`), exposed-point cap shrinking (`Convex.exists_cap_subset_ball_of_mem_toExposed`), and Milman's partial converse for closed convex hulls (`Convex.exposedPoints_closure_convexHull_subset_closure`, `Convex.extremePoints_closure_convexHull_subset`).
- `PaperLib.Combinatorics.Discrepancy.VectorBalancing`: fractional hypercube rounding and the Bárány–Grinberg Euclidean vector-balancing theorem (`Discrepancy.exists_sign_sum_norm_le`, `Discrepancy.exists_sign_sum_norm_le_euclideanSpace`).
- `PaperLib.Geometry.Convex.Zonotope`: subset sums `Convex.subsetSums`, zonotopes `Convex.zonotope`, and `Convex.zonotope_eq_convexHull_subsetSums`.
- `TauCeti.Analysis.Convex.Recession.Basic`: `Set.recessionCone` and `Set.isClosed_recessionCone`.
- `TauCeti.NumberTheory.Padics.Factorial`: Legendre's formula `TauCeti.padicValNat_factorial_eq_add_sum`.

### Paper Modules (`Papers.arxiv_2512_03273`)

| Module | Contents & Correspondence |
|:--- |:--- |
| `Defs.lean` | `IsVClosed`, `gravityCenter`, `PusherStrategy`, `ChooserStrategy`, `gameState`, `PusherWins`, `ChooserWins`, `IsNonParallel`, and zonotope/subset-sum APIs (Sections 1–2). |
| `Determinacy.lean` | Determinacy of `G(V, K)` (Theorem 1.2), `chooserWins_of_vadd_subsetSums`, and 2D witnesses. |
| `VClosedSupport.lean` | Lemma 2.1, Lemma 2.2, Fact 3.1, and convex recession helpers (Sections 2–3). |
| `VClosedPlanarUnbounded.lean` | Claim 3.2 and the unbounded planar (`n = 2`) zonotope inclusion (Section 3). |
| `VClosedPlanar.lean` | Compact planar case and full planar exposed-point `n = 2` case of Theorem 1.3 (Section 3). |
| `VClosed.lean` | Extreme-point line-free equivalence, general `n > 2` orthogonal-projection reduction, Claim 3.3, extreme-to-exposed passage (Theorem 1.3), and Figure 1 left strip witness (Sections 1–3). |
| `Examples.lean` | Section 2 orthogonal-projection lifting (`isVClosed_add_orthogonal`, `contains_line_add_orthogonal`), failure of `IsNonParallel` under projection, and Figure 1 right 10-point witness (Sections 1–2). |
| `SmallCases.lean` | Appendix cyclic-shift orbit reduction and SAT-verified tables for `n ∈ {6, 10, 12}` (Lemma A.1) and `n ∈ {2, 4, 8}` (Lemma A.2). |
| `MiddleLayer.lean` | 2-adic valuation of central binomials (Lemma 4.1), `catalanHalf`, middle-layer gravity center, and the `(n - 1)`-dimensional lattice `middleLayerLattice` (Section 4). |
| `MiddleLayerPairing.lean` | Signed middle layer `middleLayerPmVectors`, `(∼)`-distinctness, and greedy pair construction for Lemma 4.4 (Section 4.2). |
| `MiddleLayerBall.lean` | Lattice coset representation (Claim 4.5), box inclusion (Claim 4.6), and Bárány–Grinberg combination (Lemma 4.4) (Section 4.2). |
| `SpecialGameDefs.lean` | `cubePmVectors`, `specialGameVectors`, `coordUpperSet`, `sum_specialGameVectors_eq_single`, and off-middle-layer signed sums (Sections 1 & 4). |
| `SpecialGamePusher.lean` | Section 4.1 lattice intersection, supporting-hyperplane extreme-point argument, and Pusher winning bounds across all three parity regimes. |
| `SpecialGameChooser.lean` | Section 4.2 odd `n` (Claim 4.2, Claim 4.3), binomial threshold inequalities (`n ≥ 14`, `n ≥ 16`), Lemma 4.7, Lemma 4.8, and Lemma 4.9. |
| `SpecialGame.lean` | Exact critical thresholds (Theorem 1.4) and `O(n^{-1/2})` asymptotics for both `specialGameVectors n` and `cubePmVectors n = {-1, 1}^n` (`criticalThreshold`, `th_bgame`, `th_bgame_critical_asymptotic`, `th_bgame_cubePm`, `th_bgame_small_values`). |
| `Coloring.lean` | Combinatorial colouring theorem (Theorem 1.5: `th_comb_not_pow2`, `th_comb_pow2`, `th_comb`) and Section 1/5 L1 optimality proof (`sum_red_eq_sum_blue`, `red_add_blue_eq_choose`, `odd_red_add_blue_of_pow2`, `red_sub_blue_modEq_four_of_pow2`, `exists_three_le_abs_red_sub_blue_of_pow2`, `three_mul_le_sum_abs_red_sub_blue_of_pow2`). |

## Formalized Results Index

- **Theorem 1.2**: `pusherWins_iff_not_exists_isVClosed`, `chooserWins_iff_exists_isVClosed`, `determined_iff`.
- **Theorem 1.3**: `th_vclos_pi`, `th_vclos_euclidean` (via `VClosedSupport`, `VClosedPlanarUnbounded`, `VClosedPlanar`, `VClosed`).
- **Figure 1 & Section 2 remarks**: `not_exists_vadd_subsetSums_strip_fin_two`, `strip_fin_two_contains_line` (Figure 1 left); `figure1_right_counterexample`, `not_mem_extremePoints_figure1_right` (Figure 1 right); `isVClosed_add_orthogonal`, `contains_line_add_orthogonal`, `not_isNonParallel_orthogonalProjection_witness` (Section 2 projection remarks).
- **Lemma 2.1 & Lemma 2.2**: `mem_closure_exposedPoints_of_mem_extremePoints`, `mem_closure_of_mem_exposedPoints_closure_convexHull`, `mem_of_isClosed_of_mem_exposedPoints_closure_convexHull`.
- **Fact 3.1, Claim 3.2 & Claim 3.3**: `supportingLine_inter_eq_segment_or_halfline`, `claim_UW_unbounded_planar`, `vadd_subsetSums_subset_of_mem_toExposed`, `zonotope_vadd_subset_of_mem_toExposed`.
- **Theorem 1.4**: `criticalThreshold`, `chooserWins_specialGame_iff_ge_criticalThreshold`, `th_bgame`, `th_bgame_odd`, `th_bgame_even_not_pow2`, `th_bgame_pow2`, `th_bgame_pusher`, `criticalThreshold_abs_sub_le`, `th_bgame_critical_asymptotic`, `th_bgame_cubePm`, `th_bgame_small_values`, proved via Lemma 4.1 (`odd_choose_half_div_two_iff`), Claim 4.2 (`chooser_odd_sign_sum`), Claim 4.3 (`claim_subsetKM_odd`), Lemma 4.4 (`lem_PV0ball`), Claim 4.5 (`claim_L_sub_gravityCenter_U`), Claim 4.6 (`claim_L_cap_box_subset_subsetSums`), Lemma 4.7 (`lem_nevencenter_not_pow2`, `lem_nevencenter_pow2`), Lemma 4.8 (`lem_neven`), Lemma 4.9 (`lem_npow2`), Lemma A.1 (`lem_nevensmall`), Lemma A.2 (`lem_npow2small`), and `pusherWins_specialGame_of_lt`.
- **Theorem 1.5 & Optimality Remark**: `th_comb`, `th_comb_not_pow2`, `th_comb_pow2`, `sum_red_eq_sum_blue`, `red_add_blue_eq_choose`, `odd_red_add_blue_of_pow2`, `red_sub_blue_modEq_four_of_pow2`, `exists_three_le_abs_red_sub_blue_of_pow2`, and `three_mul_le_sum_abs_red_sub_blue_of_pow2`.
