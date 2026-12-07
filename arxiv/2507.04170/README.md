# Input-Sensitive Reconfiguration of Sliding Cubes (`arXiv:2507.04170`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Hugo Akitaya, Matias Korman, and Frederick Stock,
*"Input-Sensitive Reconfiguration of Sliding Cubes"* (`arXiv:2507.04170`), under
`namespace Papers.arxiv_2507_04170`.

All sound definitions and independent results of `arXiv:2507.04170` (**Lemma 2** and **Lemma 8**)
are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with explicit non-vacuity witnesses and `O(1)` time-per-move accounting via
`Cslib.Algorithms.Lean.TimeM`. During formalization, **Lemma 3**, **Lemma 4**, and **Lemma 5**
(Algorithm 1 `Compactify`) were found to admit concrete counterexamples satisfying all standing
and local hypotheses of `main.tex`; each refutation is proved as a
public theorem under standard Lean axioms, accompanied by exact positive soundness boundaries for
Algorithm 1 lines 335–337 and Algorithm 2 `Fix` Case (iii) (`2 ≤ m.1 ∨ 2 ≤ m.2.1`). Strictly
dependent downstream claims (**Lemma 6**, **Lemma 7**, and **Theorem 1**) are omitted.

## Source & Attribution

- **Title**: *Input-Sensitive Reconfiguration of Sliding Cubes*
- **Author(s)**: Hugo Akitaya, Matias Korman, Frederick Stock
- **Copyright**: Copyright © 2025 Hugo Akitaya, Matias Korman, Frederick Stock (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.04170 (`arXiv:2507.04170v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Source-to-Lean Correspondence

`main.tex` compiles with `\abstractfalse` (`\fulltrue`,
`main.tex:51-53`) and a single shared counter for `theorem` and `lemma` (`main.tex:113-115`).

| Source claim (`main.tex`) | Status | Lean declaration(s) |
| --- | --- | --- |
| Theorem 1 (`thm:main`, `main.tex:207-210`) | Omitted (depends on refuted Lemma 3–5) | — |
| Lemma 2 (`lem:buildMusketeers`, `main.tex:298-301`) | Proved (explicit `4kn + 2k`, in-place) | `Papers.arxiv_2507_04170.lem_buildMusketeers`, `lem_buildMusketeers_witness` |
| Lemma 3 (`lem:melt`, `main.tex:479-483`) | Refuted | `Papers.arxiv_2507_04170.lem_melt_refuted` |
| Lemma 4 (`lem:fix-connected`, `main.tex:598-602`) | Refuted (+ exact Case (iii) boundary proved) | `lem_fix_connected_refuted_line529`, `lem_fix_connected_refuted_line532`, `lem_fix_connected_refuted_line534`, `fix_column_obstruction_family`; positive boundary: `fix_case_iii_sound_of_ge_two`, `fix_case_iii_sound_witness` |
| Lemma 5 (`main.tex:633-635`, Algorithm 1 `Compactify`) | Refuted (+ lines 335–337 proved) | `Papers.arxiv_2507_04170.lem_compactify_refuted`; positive boundary: `quasiCompact_slideDown_sound`, `quasiCompact_slideDown_witness` |
| Lemma 6 (`lem:2comp`, `main.tex:653-656`) | Omitted (depends on refuted Lemma 3–5) | — |
| Lemma 7 (`lem:runtime`, `main.tex:775-778`) | Omitted (depends on refuted Lemma 3–5) | — |
| Lemma 8 (`lem:comp2comp`, `main.tex:853-856`) | Proved (in-place + `TimeM` `O(1)`/move) | `Papers.arxiv_2507_04170.lem_comp2comp`, `compactWalkM_time_eq_moves`, `lem_comp2comp_witness` |

## Module Structure

- `Papers/arxiv_2507_04170.lean`: Umbrella export module.
- `Papers/arxiv_2507_04170/Defs.lean`: Sliding-cube model (`Cell`, `Config`, `Dir`, `IsSlide`,
  `IsConvexTransition`, `ValidMove`, `IsValidTrace`), bounding box and `InPlaceTrace`, domination,
  `IsCompactCell` / `IsQuasiCompactCell`, slices, clusters, `IsExtremalCluster`, `HorizSquare`,
  `IsFixable`, unbounded empty complement / `IsOuterBoundary`, and connectivity/peeling lemmas.
- `Papers/arxiv_2507_04170/Comp2Comp.lean`: Unconditional proof of **Lemma 8** (`lem_comp2comp`),
  in-place trace bound (`InPlaceTrace C₁ C₂ 0`), `Cslib.Algorithms.Lean.TimeM` `O(1)`-time-per-move
  staircase walk (`compactWalkStepM`, `compactWalkM`, `compactWalkM_time_eq_moves`), and witness
  `lem_comp2comp_witness`.
- `Papers/arxiv_2507_04170/SurfaceGraph.lean`: Surface-area bound (`card_boundaryFaces_le`,
  `≤ 4 * D.card + 2`), 4-regular boundary-face adjacency `FaceAdj`, discrete `ℤ/2` ray-parity
  surface connectivity (`faceAdj_connected_of_sameEmptyComp`), punctured surface connectivity
  (`faceAdj_connected_punctured`), and face-walk trace lifting.
- `Papers/arxiv_2507_04170/Musketeers.lean`: `locateAndFree`, `IsPeelableMusketeers`,
  unconditional proof of **Lemma 2** (`lem_buildMusketeers`) in `≤ 4 * k * C.card + 2 * k` moves
  within the bounding box (`InPlaceTrace C C' 0`), and 7-module witness
  `lem_buildMusketeers_witness`.
- `Papers/arxiv_2507_04170/CompactifySlideDown.lean`: Positive soundness of Algorithm 1 lines
  335–337 (`quasiCompact_slideDown_step`, `quasiCompact_slideDown_sound`,
  `quasiCompact_slideDown_witness`), showing that downward slides preserve connectivity,
  `HasOriginCorner`, quasi-compactness above `z = 0`, and the bounding box while terminating in a
  configuration compact above `z = 0` in at most `totalL1Norm C` moves.
- `Papers/arxiv_2507_04170/FixSoundness.lean`: Formal specification `FixCaseIiiSpec` of Algorithm 2
  `Fix` Case (iii) (`main.tex:531-536`), positive soundness theorem `fix_case_iii_sound_of_ge_two`
  showing that lines 532–536 preserve connectivity in exactly `l1Dist m p + 2` moves whenever
  `2 ≤ m.1 ∨ 2 ≤ m.2.1` and leave `(p.1, p.2.1, z₀)` quasi-compact, and 14-module witness
  `fix_case_iii_sound_witness`.
- `Papers/arxiv_2507_04170/Refutations.lean`: Public constructive counterexamples refuting
  Lemma 3, Lemma 4 (lines 529, 532, 534, and the height-`H` column obstruction family), and
  Lemma 5 / Algorithm 1 `Compactify`.

## Formalization Notes

During formalization of `arXiv:2507.04170` (`main.tex`), we
identified three compiled claims whose stated conclusions do not hold under all standing and local
hypotheses (proved as public `0`-`sorry` theorems on standard Lean axioms in
`Papers/arxiv_2507_04170/Refutations.lean`), together with exact positive boundaries where the
corresponding steps do hold:

1. **Lemma 3 (`lem:melt`, `main.tex:479-483`, `arXiv:2507.04170`) — Lowering all modules in `T` without lower neighbors
   can disconnect the configuration (`Papers.arxiv_2507_04170.lem_melt_refuted`)**:
   On the 6-module configuration `configMeltC5 = {(0,0,0), (0,0,1), (0,0,2), (0,1,2), (0,2,2),
   (0,3,2)}`, the top slice `z = 2` is an extremal cluster `S = {(0,0,2), (0,1,2), (0,2,2),
   (0,3,2)}` whose non-quasi-compact modules form the connected Steiner tree `T = {(0,2,2),
   (0,3,2)}`. Neither module in `T` has a lower neighbor in `C`. Simultaneously moving every module
   of `T` without a lower neighbor down by `(0, 0, -1)` yields `(C \ T) ∪ {(0,2,1), (0,3,1)}`, in
   which `{(0,2,1), (0,3,1)}` is disconnected from `{(0,0,0), (0,0,1), (0,0,2), (0,1,2)}`. This
   disconnection persists for every finite musketeer configuration `M` positioned at height
   `z ≥ 3`, so no valid move sequence of any length can reach the target state claimed in
   `main.tex:482`. (In the prose procedure `Lower`, leaf `(0,3,2)` is instead placed below its
   parent at `(0,2,1)` while `(0,2,2)` stays as a straggler, which leads directly into item 2a.)

2. **Lemma 4 (`lem:fix-connected`, `main.tex:598-602`, `arXiv:2507.04170`) — Three distinct disconnection obstructions
   in Algorithm 2 `Fix`, and the exact Case (iii) soundness boundary**:
   - *Line 529 / `main.tex:604` (`Papers.arxiv_2507_04170.lem_fix_connected_refuted_line529`)*: On `configFixLine529 =
     {(0,0,0), (0,0,1), (0,0,2), (0,1,2), (0,2,2), (0,2,1)}` (the post-`Lower` state from
     `configMeltC5`), the root straggler `m = (0,2,2)` is fixable, has lower neighbor `(0,2,1)`,
     satisfies `m.1 = 0`, and has its `-y` neighbor `(0,1,2)` occupied. However, `m` is an
     articulation point separating `(0,2,1)` from the rest of the configuration, contradicting
     `main.tex:604` and making Algorithm 2 line 529 disconnect `(0,2,1)`.
   - *Line 532 / `main.tex:613` (`Papers.arxiv_2507_04170.lem_fix_connected_refuted_line532`)*: On the 8-module
     configuration `towerConfig 2 = {(0,0,0), (0,0,1), (1,0,1), (1,1,1), (0,0,2), (1,0,2),
     (0,1,2), (1,1,2)}`, `m = (1,1,2)` satisfies `FixCaseIiiSpec` with unique closest dominated
     empty cell `p = (0,1,1)` and `q = (0,0,1)`. Although `q` is compact, `q` is articulate (it
     separates `(0,0,0)` from the rest of the configuration), contradicting the proof step at
     `main.tex:613` (`"q is a compact nonarticulate module"`); executing line 532 (`q → p`)
     disconnects `(0,0,0)`.
   - *Line 534 (`Papers.arxiv_2507_04170.lem_fix_connected_refuted_line534`)*: Even when `z_p = 0` and `q = (0,0,0)` is
     nonarticulate so line 532 succeeds, on `configFixLine534 = {(0,0,0), (1,0,0), (1,1,0),
     (0,0,1), (1,0,1), (0,1,1), (1,1,1), (0,0,2)}` (`m = (1,1,1)`, `p = (0,1,0)`, `q = (0,0,0)`),
     line 532 produces a connected configuration `C₁`, and then line 534 (`i = 1`, sliding
     `(0,0,1) → (0,0,0)`) attempts to move an articulate module and disconnects `(0,0,2)`.
   - *Parametric obstruction (`Papers.arxiv_2507_04170.fix_column_obstruction_family`) and exact Case (iii) boundary
     (`fix_case_iii_sound_of_ge_two`)*: For every `H ≥ 3`, `towerConfig H` has every interior
     column cell `(0, 0, z)` (`1 ≤ z < H`) both compact and articulate, showing that no local
     column shift along `(0, 0, ·)` fixes Case (iii) when `m.1 = 1 ∧ m.2.1 = 1`. Conversely,
     `fix_case_iii_sound_of_ge_two` proves that whenever `2 ≤ m.1 ∨ 2 ≤ m.2.1`, Algorithm 2
     Case (iii) (lines 532–536) is unconditionally sound: it preserves connectivity, takes
     exactly `l1Dist m p + 2` valid moves, and leaves `(p.1, p.2.1, z₀)` quasi-compact.

3. **Lemma 5 (unlabeled, `main.tex:633-635`, Algorithm 1 `Compactify`, `main.tex:320-342`, `arXiv:2507.04170`) — Full-algorithm
   disconnection (`Papers.arxiv_2507_04170.lem_compactify_refuted`) and post-loop soundness (`quasiCompact_slideDown_sound`)**:
   On the 14-module configuration `towerConfig 8`, the 6 modules `M₆ = [(0,0,8), (0,0,7), (0,0,6),
   (0,0,5), (0,0,4), (0,0,3)]` are already compact and form a verified peelable 6-musketeer
   sequence (`IsPeelableMusketeers (towerConfig 8) M₆`) directly above the extremal cluster `S₈`
   at `z = 2`. Inside `S₈`, `m = (1,1,2)` is the unique non-quasi-compact module and already has
   lower neighbor `(1,1,1)`, so `Lower` performs 0 moves and Algorithm 1 line 332 invokes
   `Fix((1,1,2))`, whose line 532 attempts to move articulate `q = (0,0,1)` to `(0,1,1)` and
   disconnects `(0,0,0)`. By contrast, `quasiCompact_slideDown_sound` confirms that Algorithm 1's
   final slide-down loop (lines 335–337, `main.tex:646-648`) is unconditionally sound on any
   connected `HasOriginCorner` configuration that is already quasi-compact above `z = 0`.

Downstream results not formalized (depend on Lemma 3 (`lem:melt`), Lemma 4
(`lem:fix-connected`), and Lemma 5 / Algorithm 1 `Compactify`): Lemma 6 (`lem:2comp`,
`main.tex:653-656`), Lemma 7 (`lem:runtime`, `main.tex:775-778`), Theorem 1 (`thm:main`,
`main.tex:207-210`).

## Upstream Libraries Reused

- **Mathlib**: `Finset`, `List`, `SimpleGraph` / `Relation.ReflTransGen`, `Int` / `Nat` arithmetic
  and `omega`.
- **CSLib**: `Cslib.Algorithms.Lean.TimeM` in `Comp2Comp.lean` to model the `O(1)`-time-per-move
  staircase walk (`compactWalkStepM`, `compactWalkM`, `compactWalkM_time_eq_moves`) alongside the
  move-count bound of **Lemma 8**.
