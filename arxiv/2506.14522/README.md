# Transparent Rectangle Visibility Graphs (`arXiv:2506.14522v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Chaipattana Juntarapomdach and Teeradej Kittipassorn, *Transparent Rectangle
Visibility Graphs* (`arXiv:2506.14522v1`) in Lean 4, proved completely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external megatheorems.

## Formalization Notes

The notes below record boundary-case hypotheses made explicit during the Lean 4 formalization of
Chaipattana Juntarapomdach and Teeradej Kittipassorn, *Transparent Rectangle Visibility Graphs*,
`TRVGs.tex` (`arXiv:2506.14522v1`).

No formalization notes affect the main theorems of the paper. Every compiled theorem, lemma, and
construction in `TRVGs.tex` is valid and formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). The minor edge-case conventions noted below reflect natural
nonemptiness assumptions implicit in the source notation.

### 1. Empty-Set Edge Cases in Lemma 8 and Theorem 2 (`TRVGs.tex:773–789`, `149–151`, `845–859`)

- **Statement context**:
  - Lemma 8 (`\label{lemma:gseer}`, `TRVGs.tex:773–777`) writes $g_1, g_2, \dots, g_p$ green
    rectangles and $r_1, r_2, \dots, r_q$ red rectangles, concluding
    $q \ge \alpha_1 + \alpha_2 + \dots + \alpha_p - (p - 1)$.
  - Theorem 2 (`\label{thm:bipartTRVG}`, `TRVGs.tex:149–151, 845–859`) concludes that every
    bipartite TRVG on $n$ vertices has at most $2n - 2$ edges.
- **Boundary behavior**:
  - When $p = 0$ and $q = 0$, Lemma 8's inequality $q \ge \sum_{i=1}^p \alpha_i - (p - 1)$
    evaluates to $0 \ge 1$.
  - When $n = 0$ (the empty graph on $0$ vertices), $0$ edges still satisfies $e(G) \le 2n - 2$
    under truncated natural-number subtraction ($0 \le 0$), whereas over $\mathbb{Z}$ the bound
    $e(G) + 2 \le 2n$ would read $2 \le 0$. Moreover, Theorem 2's proof in `TRVGs.tex:848–856`
    applies Lemma 8 to a part $g_1, \dots, g_p$ of size $p \ge 1$ (`A.Nonempty`), handling the
    case $p = 0$ separately (where there are $0$ edges and $0 + 2 \le 2n$ holds as long as
    $n \ge 1$).
- **Formalization resolution**:
  - `sum_card_seeHoriz_add_one_le`, `sum_card_seeHoriz_sub_le`, `sum_card_seeVert_add_one_le`,
    and `sum_card_seeVert_sub_le` in `Papers/arxiv_2506_14522/BipartitePlane.lean` explicitly assume
    `[Nonempty P]` ($p \ge 1$).
  - `card_edgeFinset_add_two_le_of_isBipartite_of_isTRVG` and
    `card_edgeFinset_le_of_isBipartite_of_isTRVG` explicitly assume `[Nonempty V]` ($n \ge 1$), and
    treat the empty-part case $A = \emptyset$ directly in Lean.
- **Negative check**: For $P = \emptyset$ and $Q = \emptyset$ ($p = q = 0$),
  `sum_card_seeHoriz_add_one_le` without `[Nonempty P]` would state
  `(0 : ℕ) + 1 ≤ 0 + 0`, which is false; for $n = 0$ (`Fin 0`),
  `(⊥ : SimpleGraph (Fin 0)).edgeFinset.card + 2 = 2 > 0 = 2 * 0`.

## Source & Attribution

- **Title**: *Transparent Rectangle Visibility Graphs*
- **Author(s)**: Chaipattana Juntarapomdach, Teeradej Kittipassorn
- **Copyright**: Copyright © 2025 Chaipattana Juntarapomdach, Teeradej Kittipassorn (retained under
  CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.14522 (`arXiv:2506.14522v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` /
  `## Formalization Notes` files are an AI-generated mathematical formalization adapted from the source
  preprint. No endorsement by or affiliation with the original authors or copyright holders is
  implied.

## Formalization Scope & Canonical Carriers

- **Namespace**: Every paper declaration resides in `Papers.arxiv_2506_14522`, exported by
  [Papers/arxiv_2506_14522.lean](Papers/arxiv_2506_14522/).
- **Canonical carriers reused**:
  - `SimpleGraph`, `SimpleGraph.IsTree`, `SimpleGraph.IsAcyclic`, `SimpleGraph.IsBipartite`,
    `completeBipartiteGraph`, `SimpleGraph.cycleGraph`, and `AddCircle (1 : ℝ)` from `Mathlib`.
  - `SimpleGraph.IsThresholdGraph`, `Combinatorics.Grid.gridGraphZ2`,
    `Combinatorics.Grid.rectGridGraph`, `SimpleGraph.triangularLatticeGraph`,
    `SimpleGraph.hexagonalLatticeGraph` (added in
    [PaperLib/Combinatorics/Grid/HexagonalLattice.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Grid/HexagonalLattice.lean)),
    `SimpleGraph.graphPower`, and `SimpleGraph.IsWagnerPlanar` from `PaperLib`.
- **Open Problems (`Prop` predicates, never axiomatized)**: Section 7's open question and three
  conjectures are formalized as explicit `Prop` definitions (`PlanarNonTRVGQuestion`,
  `MinEdgeNonTRVGConjecture`, `CyclePowerComplGapConjecture`, `CycleSquareComplNonTRVGConjecture`),
  paired with unconditional sharpness checks and conditional characterizations.

## Module Map

| File | Paper Content | Main Theorems / Declarations |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_2506_14522/Defs.lean) | Sec. 1 & Sec. 5 remark | `PlaneRect`, `IsTRVG`, `IsRVG`, `IsBoundingBox`, `fig1Rect`, `IsTRVG.isRVG_of_cliqueFree_three`, `IsTRVG.induce` |
| [TorusAndCycleDefs.lean](Papers/arxiv_2506_14522/TorusAndCycleDefs.lean) | Sec. 1, 5 & 6 defs | `TorusRect`, `IsTorusTRVG`, `IsTRVG.isTorusTRVG`, `cyclicDist`, `edist_cycleGraph`, `cyclePower`, `cyclePowerCompl` |
| [ThresholdAndTree.lean](Papers/arxiv_2506_14522/ThresholdAndTree.lean) | Sec. 2–3 (Thm. 1(i)–(ii), Lem. 7) | `isTRVG_of_isThresholdGraph`, `isTRVG_sup_of_inter_eq_singleton`, `isTRVG_of_isTree`, `isTRVG_of_isAcyclic` |
| [GridGraphs.lean](Papers/arxiv_2506_14522/GridGraphs.lean) | Sec. 4 (Thm. 1(iv)–(vi)) | `isTRVG_gridGraphZ2`, `isTRVG_rectGridGraph`, `isTRVG_triangularLatticeGraph`, `isTRVG_hexagonalLatticeGraph` |
| [BipartitePlane.lean](Papers/arxiv_2506_14522/BipartitePlane.lean) | Sec. 5 plane (Lem. 8, Thm. 2–3) | `sum_card_seeHoriz_add_one_le`, `card_edgeFinset_le_of_isBipartite_of_isTRVG`, `exists_bipartite_isTRVG_card_edgeFinset_eq`, `isTRVG_completeBipartiteGraph_iff` |
| [BipartiteTorus.lean](Papers/arxiv_2506_14522/BipartiteTorus.lean) | Sec. 5 torus (Lem. 9, Thm. 4–5) | `torus_sum_card_seeHoriz_le`, `card_edgeFinset_le_of_isBipartite_of_isTorusTRVG`, `exists_bipartite_isTorusTRVG_card_edgeFinset_eq`, `isTorusTRVG_completeBipartiteGraph_iff` |
| [CyclePowers.lean](Papers/arxiv_2506_14522/CyclePowers.lean) | Sec. 6 (Thm. 1(iii), Thm. 6(i)–(ii)) | `isTRVG_cycleGraph`, `isTRVG_cyclePower`, `isTRVG_cyclePowerCompl_one` |
| [CyclePowerComplements.lean](Papers/arxiv_2506_14522/CyclePowerComplements.lean) | Sec. 6 (Thm. 6(iii)–(iv)) & Sec. 7 | `not_isTRVG_cyclePowerCompl_of_ge`, `isTRVG_cyclePowerCompl_of_le`, `isTRVG_cyclePowerCompl_nine_two`, `isTorusTRVG_cyclePowerCompl_ten_two`, Section 7 conjectures |

## Building

```bash
lake build
```
