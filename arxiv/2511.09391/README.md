# On Wegner's 8-Coloring Theorem for Planar Graphs of Maximum Degree Three

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Gabriel Elvin, Hajrudin Fejzić, and Youngsu Kim,
*On Wegner's 8-Coloring Theorem for Planar Graphs of Maximum Degree Three*
(`arXiv:2511.09391v1`, `wegner2025.tex`).

## Scope

- **Scope**: Complete formalization of every compiled definition, construction, lemma, remark,
  case reduction, and main theorem in `wegner2025.tex` (`arXiv:2511.09391v1`):
  distance-2 adjacency and coloring, Wegner's 7-vertex sharpness example (Figure 1),
  connectedness / low-degree / triangle reductions (Figure 2), Euler's formula
  existence of a shortest `4`-cycle or `5`-cycle in triangle-free cubic planar graphs,
  Lemma 1 (Inside-Outside Lemma), Remark 1 (planar inversion to an empty cycle
  interior), external-neighbor distinctness and diagonal non-adjacency (Figure 4),
  Section 2 (`4`-cycle reduction and recoloring), Section 3 (`5`-cycle
  reduction and recoloring), and Theorem 1 (Wegner's 8-coloring theorem for
  finite subcubic topologically planar graphs).
- **Formalization notes**: None.

## Module Map

All declarations live in `namespace Papers.arxiv_2511_09391` and are exported via
`Papers/arxiv_2511_09391.lean`:

| Module | Contents & Source Correspondence (`wegner2025.tex`) |
| --- | --- |
| `Papers/arxiv_2511_09391/Basic.lean` | Distance-2 relations (`AdjSecondOrder`, `DistTwoAdj`), distance-2 colorings (`IsDistTwoColoring`, `IsDistTwoColorable`), equivalence with `G.graphPower 2`, subcubic neighborhood bounds (lines 91–95), and Wegner's 7-vertex planar graph (`wegnerSevenGraph`, Figure 1, lines 50–69, 94). |
| `Papers/arxiv_2511_09391/CubicReductions.lean` | Connectedness, degree `≤ 1`, degree `2`, and triangle reductions (Figure 2, lines 104–163), handshaking identity `2 |E| = 3 |V|`, and Euler-formula existence of a shortest `4`-cycle or `5`-cycle (lines 164–177). |
| `Papers/arxiv_2511_09391/InsideOutside.lean` | Cycle Jordan curves and inside/outside vertex sets, **Lemma 1 (Inside-Outside Lemma)** (`insideOutside_lemma`, lines 182–201), **Remark 1 (planar inversion)** (`exists_planarDrawing_empty_inside_of_empty_outside`, lines 224–228), and theta-triad Jordan separation (`jordanSeparates_of_thetaPaths`). |
| `Papers/arxiv_2511_09391/CycleReduction.lean` | Shared partial distance-2 `8`-coloring framework (`IsPartialDist2Coloring`), greedy and repeated-color extension bounds, and topological-planarity and degree preservation for `(G - X) + ab` (Sections 2–3, lines 270–361). |
| `Papers/arxiv_2511_09391/CycleExtension.lean` | **Section 2 (`4`-cycle case)** (`fourCycleReducedGraph`, `colorable_eight_of_fourCycleReducedGraph`, Figure 5a, lines 268–339) and **Section 3 (`5`-cycle case)** (`fiveCycleReducedGraph`, `colorable_eight_of_fiveCycleReducedGraph`, Figure 5b, lines 340–361). |
| `Papers/arxiv_2511_09391/MainTheorem.lean` | External-neighbor distinctness and diagonal non-adjacency (`fourCycle_external_neighbors_or_colorable`, `fiveCycle_external_neighbors_or_colorable`, Figure 4, lines 233–266), **Theorem 1** (`wegner_eight_coloring_theorem`, `colorable_graphPower_two_eight`, `chromaticNumber_graphPower_two_le_eight`, `wegner_eight_coloring_fintype_degree`, lines 97–99), and non-vacuity witness (`exists_subcubic_planar_graph_witness`). |

## Source & Attribution

- **Title**: *On Wegner's 8-Coloring Theorem for Planar Graphs of Maximum Degree Three*
- **Author(s)**: Gabriel Elvin, Hajrudin Fejzić, Youngsu Kim
- **Copyright**: Copyright © 2025 Gabriel Elvin, Hajrudin Fejzić, Youngsu Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.09391 (`arXiv:2511.09391v1`, submitted 2025-11-12); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
