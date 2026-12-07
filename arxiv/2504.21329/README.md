# Formalization of "Drawing Reeb Graphs" (`arXiv:2504.21329v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package contains a complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of all definitions,
constructions, lemmas, and theorems in Erin Chambers, Brittany Terese Fasy, Erfan Hosseini
Sereshgi, and Maarten Löffler, *Drawing Reeb Graphs* (`arXiv:2504.21329v2`), proved unconditionally
under standard Lean axioms.

## Source & Attribution

- **Title**: *Drawing Reeb Graphs*
- **Author(s)**: Erin Chambers, Brittany Terese Fasy, Erfan Hosseini Sereshgi, Maarten Löffler
- **Copyright**: © 2025 Erin Chambers, Brittany Terese Fasy, Erfan Hosseini Sereshgi, and Maarten Löffler
- **Source**: https://arxiv.org/abs/2504.21329v2 (`arXiv:2504.21329v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Package Structure

All declarations live in `namespace Papers.arxiv_2504_21329` and are re-exported by
`Papers/arxiv_2504_21329.lean`:

| Module | Scope (`main.tex` section) |
| :--- | :--- |
| `Defs.lean` | Section 2 (`main.tex:266-385`): `ReebGraph`, `IsGeneric`, `IsRefined`, `ReebDrawing`, `IsStraightLine`, `IsXYMonotone`, `crossingCount`, `pairCrossingCount`, `crossingNumber`, finite-crossing & optimal-drawing existence, non-vacuity witnesses. |
| `StraightLine.lean` | Section 3 (`main.tex:433-485`): Lemma `lem:straight` (`exists_straightLine_planar_of_refined`, `exists_straightLine_planar_of_refined_xyMonotone`, `exists_drawing_no_level_crossings`). |
| `Refined.lean` | Section 2.3 (`main.tex:387-419`): constructing a refined Reeb graph preserving crossing number (`refineGeneric`, `refineGeneric_isRefined`, `exists_refined_crossingNumber_eq`). |
| `NonStretchableDefs.lean` | Section 3 (`main.tex:490-540`): explicit non-stretchable Reeb graph `nsReebGraph` and curved `xy`-monotone drawing `nsCurvedDrawing`. |
| `NonStretchableCurved.lean` | Section 3 (`main.tex:490-540`): exact crossing count `nsCurvedDrawing_crossingCount` (`= 15`). |
| `NonStretchable.lean` | Section 3 (`main.tex:490-540`): straight-line lower bound `nsReebGraph_straightLine_crossingCount_ge` (`≥ 16`) and Lemma `lem:nonstretchable` (`exists_nonstretchable_reebDrawing`). |
| `HexGrid.lean` | Section 4.1 (`main.tex:569-592`): triangular hexagonal grid `T_k` (`triangularHexGrid`, `card_hexGridVert`, `two_mul_card_hexGridEdges`, `triangularHexGrid_degree_bounds`, `card_hexGrid_bottom_minima`). |
| `OLAHardness.lean` | Section 4 (`main.tex:558-568`): `OLAInstance`, `olaCost`, `OLA`, polynomial-time reduction `SimpleMaxCut ≤_p OLA` (`simpleMaxCutToOLA`), and `ola_npHard : NPHard encOLA OLA`. |
| `NPHardnessDefs.lean` | Section 4.2 (`main.tex:548-639`): `RGCNInstance`, `encRGCN`, `RGCN`, non-degenerate witness `exists_nondegenerate_rgcn_yes`, and the generic brick-wall reduction `olaToRGCN`. |
| `NPHardnessPolyTime.lean` | Section 4.2 (`main.tex:636-637`): polynomial-time computability `computableInPolyTime_olaToRGCN`. |
| `NPHardnessStruct.lean` | Section 4.2 (`main.tex:604-639`): band bounds, ID injectivity, vertex/edge classification, and `rgcnMainReebGraph`. |
| `NPHardnessGeneric.lean` | Section 4.2 (`main.tex:607-616`): strict genericity `rgcnMain_isGeneric`. |
| `NPHardnessForward.lean` | Section 4.2 (`main.tex:668-671`): Lemma `lem:G-implies-H` (`ola_implies_rgcn`). |
| `NPHardnessCounterexample.lean` | Section 4.2 (`main.tex:616-635`): Case-1 counterexample `single_extension_cord_shortcut_K5` for the literal single-extension-cord gadget on `K_5`. |
| `NPHardnessChains.lean` | Section 4.2 (`main.tex:686-730`): `ReebMonotoneChain`, 1D IVT crossing lemma `ReebMonotoneChain.exists_cross_of_swap`, column chains `exists_colChain`, and 1D order helpers. |
| `NPHardness.lean` | Section 4.2 (`main.tex:548-552, 686-730`): Lemma `lem:H-implies-G` (`rgcn_implies_ola`), `olaToRGCN_mem_iff`, `polyTimeReducible_OLA_RGCN`, and Theorem `thm:NP-hardness` (`rgcn_npHard`). |
| `Acyclic.lean` | Section 5.1 (`main.tex:742-832`): Constructions `construct:path` and `construct:caterpillar` (`exists_planar_straightLine_drawing_of_isPath`, `exists_planar_straightLine_drawing_of_isCaterpillar`, `crossingNumber_eq_zero_of_isPath`, `crossingNumber_eq_zero_of_isCaterpillar`). |
| `CyclesUniqueExtrema.lean` | Section 5.2 (`main.tex:868-886`): `IsCycleGraph` and crossing-free straight-line drawing for cycles with unique global minimum and maximum (`exists_planar_straightLine_drawing_of_cycle_unique_extrema`). |
| `CyclesBowtie.lean` | Section 5.2 (`main.tex:911-960`): Construction `construct:bowtie` (`bowtieDrawing`, `bowtieDrawing_crossingCount`), Lemma `lem:bowtiebest` (`bowtie_crossingCount_ge`, `bowtie_optimal`), and Case-1 witnesses `bowtie_literal_collision_n2`, `bowtie_literal_nonoptimal_n3`. |
| `CyclesTopDown.lean` | Section 5.2 (`main.tex:842-861, 1018-1084`): Definition `def:topdown` (`topDownIterationNumber`, `exists_greedy_topDown_decomposition`) and Lemma `lem:type2` (`exists_type2_drawing_one_crossing`). |
| `CyclesDrawingDefs.lean` | Section 5.2 (`main.tex:863-866, 965-1015`): vertex placement, single-bend curves, and continuity invariants for the general cycle drawing. |
| `CyclesDrawingZone.lean` | Section 5.2 (`main.tex:863-866, 965-1015`): spatial zone classification `cycleEdgeCurve_zone` of all cycle edge curves. |
| `Cycles.lean` | Section 5.2 (`main.tex:863-866`): Theorem `thm:cycle-drawing` (`exists_cycle_drawing`) and non-degenerate witness `exists_nondegenerate_cycle_k2`. |

## Theorem-to-Source Map

| Source item (`main.tex`) | Formalized Lean declaration(s) |
| :--- | :--- |
| Section 2.1–2.2 (`main.tex:274-351`): Reeb graphs, degrees, generic graphs, drawings, RGCN | `ReebGraph`, `ReebGraph.downDeg_add_upDeg`, `ReebGraph.IsGeneric`, `ReebDrawing`, `ReebDrawing.crossingCount`, `ReebGraph.crossingNumber`, `ReebGraph.exists_optimal_drawing` |
| Section 2.3 Lemma (`main.tex:387-419`): Constructing a refined Reeb graph | `refineGeneric`, `refineGeneric_isRefined`, `exists_refined_crossingNumber_eq` |
| Section 3 Lemma `lem:straight` (`main.tex:433-485`) | `exists_straightLine_planar_of_refined`, `exists_straightLine_planar_of_refined_xyMonotone`, `exists_drawing_no_level_crossings` |
| Section 3 Lemma `lem:nonstretchable` (`main.tex:490-540`) | `nsCurvedDrawing_crossingCount`, `nsReebGraph_straightLine_crossingCount_ge`, `exists_nonstretchable_reebDrawing` |
| Section 4 Theorem `thm:NP-hardness` (`main.tex:548-552`) | `rgcn_npHard`, `polyTimeReducible_OLA_RGCN`, `olaToRGCN_mem_iff` |
| Section 4.1 Triangular hexagonal grid `T_k` (`main.tex:569-592`) | `triangularHexGrid`, `card_hexGridVert`, `two_mul_card_hexGridEdges`, `triangularHexGrid_degree_bounds`, `card_hexGrid_bottom_minima` |
| Section 4.2 Lemma `lem:G-implies-H` (`main.tex:668-671`) | `ola_implies_rgcn` |
| Section 4.2 Lemma `lem:H-implies-G` (`main.tex:686-688`) | `rgcn_implies_ola` |
| Section 5.1 Construction `construct:path` (`main.tex:759-795`) | `pathDrawing`, `pathDrawing_isStraightLine`, `pathDrawing_crossingCount_eq_zero`, `exists_planar_straightLine_drawing_of_isPath`, `crossingNumber_eq_zero_of_isPath` |
| Section 5.1 Construction `construct:caterpillar` (`main.tex:797-832`) | `IsCaterpillarGraph`, `exists_planar_straightLine_drawing_of_isCaterpillar`, `exists_planar_straightLine_drawing_of_generic_caterpillar`, `crossingNumber_eq_zero_of_isCaterpillar` |
| Section 5.2 Definition `def:topdown` (`main.tex:842-861`) | `HasAlternatingExtremalSeq`, `topDownIterationNumber`, `topDownIterationNumber_pos`, `exists_greedy_topDown_decomposition` |
| Section 5.2 Theorem `thm:cycle-drawing` (`main.tex:863-866`) | `exists_cycle_drawing`, `exists_nondegenerate_cycle_k2` |
| Section 5.2 Unique-extrema cycles (`main.tex:868-886`) | `exists_planar_straightLine_drawing_of_cycle_unique_extrema` |
| Section 5.2 Construction `construct:bowtie` (`main.tex:911-926`) | `IsBowtieReebGraph`, `bowtieDrawing`, `bowtieDrawing_isStraightLine`, `bowtieDrawing_crossingCount` |
| Section 5.2 Lemma `lem:bowtiebest` (`main.tex:930-960`) | `bowtie_crossingCount_ge`, `bowtie_optimal` |
| Section 5.2 Lemma `lem:type2` (`main.tex:1018-1084`) | `Type2Subproblem`, `exists_type2_drawing_one_crossing` |

## Formalization Notes

Four minor source-level discrepancies in `arXiv:2504.21329v2` were encountered during formalization
and are documented below together with compiling standard-Lean-axioms witnesses and the repaired
formalizations used to establish all headline theorems in full:

1. **Bowtie second-half vertex placement (`construct:bowtie`, `main.tex:921`; `lem:bowtiebest`,
   `main.tex:941`)**:
   In `main.tex:921`, the second-half horizontal coordinate formula is written as $x = i - n$
   for $i > n$ (1-based indexing), while Step 6 (`main.tex:923-924`) states that the final edge
   connects $b_n$ and $t_1$ vertically. Literally evaluating $x = i - n$ places two vertices
   at the same coordinates when $n = 2$ (proved in
   `Papers.arxiv_2504_21329.bowtie_literal_collision_n2`) and fails to achieve the optimal
   $n - 1 = 2$ crossings when $n = 3$ (proved in
   `Papers.arxiv_2504_21329.bowtie_literal_nonoptimal_n3`; note also that `main.tex:941` writes
   $(n - 4)/2$ crossings for an $n$-vertex alternating cycle rather than $(n - 2)/2$, i.e.,
   $n - 1$ crossings for a $2n$-vertex bowtie). Indexing the second half by
   $2n + 1 - i$ (in 0-based indexing, `bowtieXFun n i = 2 * n - i` for $n \le i < 2n$) aligns $b_n$
   vertically with $t_1$ as intended in Step 6 and achieves the exact optimal crossing count
   $n - 1$ (`bowtieDrawing_crossingCount`, `bowtie_optimal`).

2. **Triangular hexagonal grid $T_k$ edge and bottom-vertex counts (`main.tex:573, 615-616, 633`)**:
   In `main.tex:573`, $T_k$ is stated to have $k^2 + 4k + 1$ vertices and $\frac{3}{2}(k^2 + 3k)$
   edges; both formulas are verified verbatim in `Papers.arxiv_2504_21329.card_hexGridVert` and
   `Papers.arxiv_2504_21329.two_mul_card_hexGridEdges` (whereas `main.tex:633` writes
   $\frac{3}{2}(|E|^2 + |E|)$). In `main.tex:615-616`, $T_{|E|}$ is described as having
   $|E|^2 + 1$ vertices at the bottom of the triangular structure, whereas row $k$ of $T_k$ has
   exactly $k$ bottom local minima (`Papers.arxiv_2504_21329.card_hexGrid_bottom_minima`, with
   concrete witness `triangularHexGrid_witness_two`).

3. **Single-extension-cord shortcut in the OLA-to-RGCN gadget (`main.tex:616-635`,
   `lem:H-implies-G`)**:
   In `main.tex:616-635`, each vertex bundle has $M = |E|^2$ vertical edges and a single middle
   connector ("extension cord") carrying all incident $G$-edges, with threshold
   $k' = M(k - |E|) + (M - 1)$. For $G = K_5$ ($|V| = 5$, $|E| = 10$, $M = 100$) and $k = 19$,
   every linear arrangement has cost $20 > 19$ (`Papers.arxiv_2504_21329.olaCost_K5_eq_twenty`),
   yet routing all five extension cords into the middle bundle yields a valid straight-line Reeb
   drawing with strictly fewer than $k' = 999$ crossings (proved in
   `Papers.arxiv_2504_21329.single_extension_cord_shortcut_K5`). Replacing the single shared
   connector by dedicated per-edge port columns flanked by $W = n^4 + 1$ pure columns on each side
   and locked by $R = 2Wn^3 + n^4 + 1$ brick-wall layers (`olaToRGCN`, `rgcnMainReebGraph`)
   preserves strict genericity (`rgcnMain_isGeneric`), polynomial-time computability
   (`computableInPolyTime_olaToRGCN`), and both directions of the reduction (`ola_implies_rgcn`,
   `rgcn_implies_ola`), yielding an unconditional proof of Theorem `thm:NP-hardness` (`rgcn_npHard`).

4. **Top-down iteration index recurrence (`def:topdown`, `main.tex:848`)**:
   In `main.tex:848`, the recurrence for the next top-level index is written as
   $t_i = \min_{j > t_{i-1}} \{ h(v_j) = t \}$, whereas the prose specifies "the first alternating
   indices where the cycle uses the top and bottom level respectively". Following the intended
   alternating definition, the formalization corrects the lower bound to $j > b_{i-1}$
   (`Papers.arxiv_2504_21329.HasAlternatingExtremalSeq`,
   `Papers.arxiv_2504_21329.topDownIterationNumber`, and
   `Papers.arxiv_2504_21329.exists_greedy_topDown_decomposition` in `CyclesTopDown.lean`) to prove
   Theorem `thm:cycle-drawing` (`Papers.arxiv_2504_21329.exists_cycle_drawing`).

## Upstream Libraries Reused

- **`Mathlib`**: `SimpleGraph`, `Sym2`, `Fintype`, `Finset`, `Set.encard` / `Set.ncard`, `ENat`,
  `Real`, `ContinuousOn`, `intermediate_value_Icc`.
- **`Cslib`**: `Cslib.Complexity.NPHard`, `Cslib.Complexity.PolyTimeReducible`,
  `Cslib.Complexity.Graph`, `Cslib.Complexity.SimpleMaxCut`,
  `Cslib.Complexity.SimpleMaxCut_npHard`, `Cslib.Complexity.ComputableInPolyTime`.
- **`CslibFrontier`**: `CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary`,
  `CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime.Nat.Binary`,
  `CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime.Int.Binary`.
