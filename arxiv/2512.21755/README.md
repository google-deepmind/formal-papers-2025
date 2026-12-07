# On Shellability of 3-Cut Complexes of Hexagonal Grid Graphs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Himanshu Chandrakar, *"On Shellability of 3-Cut Complexes of Hexagonal Grid Graphs"* (`arXiv:2512.21755`, formalized against `arXiv:2512.21755v2`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The main results of `arXiv:2512.21755v2` (Theorem 1 / Theorem 4 on shellability of $\Delta_3(H_{1 \times m \times n})$ and Theorem 2 / Theorem 5 on the sphere-wedge homotopy type with count $\psi_{m,n}$) hold as stated for all $m, n \ge 1$. Below we record five local index or typographical discrepancies encountered in intermediate formulas of `arXiv:2512.21755v2`, together with their formal Lean counterexamples and amended statements.

### 1. Punctured index range for $\mathcal{E}_4$ and stray comma in $\mathcal{E}_3$ (Section 2.2, Definition 2.1, `main.tex`)

- **Compiled source statement (`arXiv:2512.21755v2`)**: Definition 2.1 prints the third and fourth edge families as
  $$\mathcal{E}_3 = \{\{i, i + m + n + mn + 1\} \mid i \in [m, n + nm, m + n + nm - 1]\},$$
  $$\mathcal{E}_4 = \{\{i, i + m + n + mn + 2\} \mid i \in [m + 1, n + nm - 2]\},$$
  with a typographical middle entry in $\mathcal{E}_3$ (standing for $[1, m + n + nm - 1]$) and without excluding the column-bottom vertices $i = k(m + 1) - 1$ ($2 \le k \le n - 1$) from $\mathcal{E}_4$.
- **Note**: In the hexagonal grid $H_{1 \times m \times n}$ (illustrated for $H_{1 \times 4 \times 6}$ in Figure 1 of the same section), each intermediate column bottom $i = k(m + 1) - 1$ ($2 \le k \le n - 1$) is a boundary vertex of degree $2$ with no downward-right $\mathcal{E}_4$ edge (as stated explicitly in Section 4, proof of Lemma 4.3, Case 1(ii)). Including those $n - 2$ indices when $n \ge 3$ adds non-grid edges (for example $\{3, 12\}$ in $H_{1 \times 1 \times 3}$, or $\{9, 46\}$ in $H_{1 \times 4 \times 6}$, absent from Figure 1), raising the edge count by $n - 2$ and altering the induced-$P_3$ count away from $\delta_{m,n} = 6mn + 2m + 2n - 4$ (Lemma 3.1).
- **Lean counterexample & amended definition**:
  - Counterexample on $(m, n) = (1, 3)$: `Papers.arxiv_2512_21755.unpuncturedE4_extra_edge_3_12`, `Papers.arxiv_2512_21755.card_inducedP3_hexGridGraphUnpuncturedE4_1_3`, and `Papers.arxiv_2512_21755.unpuncturedE4_inducedP3_count_ne_hexDelta` in `Papers/arxiv_2512_21755/HexagonalP3.lean` verify that the unpunctured $\mathcal{E}_4$ formula gives $26 \ne \delta_{1,3} = 22$ induced $P_3$ subgraphs.
  - Amended definition: `Papers.arxiv_2512_21755.hexE3Indices` and `Papers.arxiv_2512_21755.hexE4Indices` in `Papers/arxiv_2512_21755/HexagonalGrid.lean` set $\mathcal{E}_3$ on $[1, m + n + nm - 1]$ and puncture $\{k(m + 1) - 1 \mid 2 \le k \le n - 1\}$ from $\mathcal{E}_4$, yielding $|\mathcal{E}_4| = m(n - 1)$, $|E(H_{1 \times 4 \times 6})| = 91$, and $\delta_{m,n} = 6mn + 2m + 2n - 4$ (`card_inducedP3_hexGridGraph`).

### 2. Boundary degree-$2$ vertex count in Lemma 3.1 (Section 3.1, `main.tex`)

- **Compiled source statement (`arXiv:2512.21755v2`)**: In the proof of Lemma 3.1, Section 3.1 writes *"and exactly $2m + 2n$ vertices of degree two (the vertices on the boundary), contributing to $2m + 2n + 2$ induced $P_3$'s"*.
- **Note**: Because $|V(H_{1 \times m \times n})| = 2m + 2n + 2mn$ and there are $2mn - 2$ interior vertices of degree $3$, the number of degree-$2$ boundary vertices is $2m + 2n + 2$ (each contributing $\binom{2}{2} = 1$ induced $P_3$, matching the immediately following summand $2m + 2n + 2$ in the same sentence).
- **Lean counterexample & amended theorem**:
  - Counterexample on $(m, n) = (1, 1)$ and general disproof: `Papers.arxiv_2512_21755.card_degree_eq_two_hexGridGraph_1_1_ne_four` and `Papers.arxiv_2512_21755.card_degree_eq_two_hexGridGraph_ne` in `Papers/arxiv_2512_21755/HexagonalP3.lean` verify that $H_{1 \times 1 \times 1}$ has $6 \ne 2(1) + 2(1) = 4$ vertices of degree $2$, and that the count is never $2m + 2n$ for any $m, n \ge 1$.
  - Amended theorem: `Papers.arxiv_2512_21755.card_degree_eq_two_hexGridGraph` in `Papers/arxiv_2512_21755/HexagonalP3.lean` proves that the number of degree-$2$ vertices is $2m + 2n + 2$ for all $m, n \ge 1$.

### 3. Complement superscripts in Observation 3.4, Lemma 3.2, and Lemma 4.2 (Sections 3.2 & 4, `main.tex`)

- **Compiled source statement (`arXiv:2512.21755v2`)**: Observation 3.4 writes *"Consequently, $T_i = \{x_1, x_2, x_2 + 1\}$"*, the proof of Lemma 3.2 writes *"$T_i$ is the open neighborhood of a vertex $x_i$"*, and the proof of Lemma 4.2 (Section 4) writes *"$F_k = \mathcal{N}(i - (m + 1)n)$"*.
- **Note**: Since facets of $\Delta_3(H_{1 \times m \times n})$ have cardinality $2m + 2n + 2mn - 3 \ge 7$ whenever $\beta_{m,n} \ge 1$, the $3$-element open neighborhood $\mathcal{N}(x_i) = \{x_1, x_2, x_2 + 1\}$ is the **complement** $T_i^c$ (or $F_k^c$) rather than the facet $T_i$ itself (consistent with Section 3.2, Observation 3.1, and the construction $F_{i'} := (\{x_i, z - 1, z\})^c$ in Lemma 3.2).
- **Lean counterexample & amended statements**:
  - Counterexample on $(m, n) = (1, 2)$ ($\beta_{1,2} = 1$) and general disproof: `Papers.arxiv_2512_21755.card_hexRelocatedFacet_1_2_ne_three` and `Papers.arxiv_2512_21755.card_hexRelocatedFacet_ne_three` in `Papers/arxiv_2512_21755/CutComplexOrder.lean` verify that $|T_1| = 7 \ne 3$ on $H_{1 \times 1 \times 2}$ and that for every $m, n \ge 1$ and $i \in \mathrm{Fin}(\beta_{m,n})$, $|T_i| = 2m + 2n + 2mn - 3 \ne 3$ and $T_i \ne \mathcal{N}(c_i)$.
  - Amended statements: `Papers.arxiv_2512_21755.hexRelocatedCompl` ($T_i^c = \mathcal{N}(x_i)$, size $3$), `Papers.arxiv_2512_21755.hexRelocatedFacet` ($T_i = (T_i^c)^c$, size $2m + 2n + 2mn - 3$), and `Papers.arxiv_2512_21755.consecutive_upper_of_isRelocatedCompl` in `Papers/arxiv_2512_21755/CutComplexOrder.lean`, together with `Papers.arxiv_2512_21755.exists_lt_revLex_obstruction_of_eq_relocatedCompl` and `Papers.arxiv_2512_21755.not_isShellingOrder_revLex_of_one_le_hexBeta` in `Papers/arxiv_2512_21755/RevLexObstruction.lean`, formalize Observation 3.4 and Lemma 3.2 with $T_i = \mathcal{N}(x_i)^c$.

### 4. Top-row non-spanning pairs in Section 4 item (8) / Lemma 4.2 Type 3(c) (Section 4, `main.tex`)

- **Compiled source statement (`arXiv:2512.21755v2`)**: Item (8) of the Section 4 enumeration (and Type 3(c) in the proof of Lemma 4.2) states that for every
  $$i \in [m + n + mn + 1,\, 2m + 2n + 2mn - m - 1] \setminus \bigl(\{2n + 2mn\} \sqcup \{(m + n + mn) + t(m + 1) \mid t \in [n - 1]\}\bigr),$$
  the non-spanning pair in $C_i$ is $(i, i + m + 1)$.
- **Note**: For $m = 1$, we have $2n + 2mn = 2m + 2n + 2mn - m - 1$ and the printed rule holds verbatim. For $m \ge 2$, however, the upper sub-range $i \in [2n + 2mn + 1,\, m + 2n + 2mn - 1]$ corresponds to the neighborhoods $\mathcal{N}(u) = \{u + n + nm,\, u + m + n + mn,\, u + m + n + mn + 1\} = \{i,\, i + m,\, i + m + 1\}$ of $u = i - (n + nm) \in [n + nm + 1,\, m + n + nm - 1]$:
  1. At $i = m + 2n + 2mn - 1$, $i + m + 1 = 2m + 2n + 2mn = z$ lies outside $[2m + 2n + 2mn - 1]$.
  2. For $2n + 2mn + 1 \le i \le m + 2n + 2mn - 2$, the pair $(i, i + m + 1)$ is actually **spanning**, whereas the non-spanning pair in $C_i$ is $(i, i + m)$ (the two smallest elements of $\mathcal{N}(i - n - nm)$). Because each such $i$ still contributes one non-spanning pair $(i, i + m)$, the count $mn - 1$ for item (8) and the formula for $\psi_{m,n}$ remain unchanged.
- **Lean counterexample & repaired characterization**:
  - In `Papers/arxiv_2512_21755/SpanningFacets.lean`, for $(m, n) = (3, 1)$ ($z = 14$, $2n + 2mn = 8$, $m + 2n + 2mn - 1 = 10$) at $i = 9$, `Papers.arxiv_2512_21755.printedItem8_pair_9_13_isSpanning_3_1` exhibits the facet index for the printed pair $(9, 13) = (i, i + m + 1)$ and proves that it is **spanning** in `hexShellingOrder 3 1`, while `Papers.arxiv_2512_21755.trueTopRow_pair_9_12_not_isSpanning_3_1` exhibits the facet index for $(9, 12) = (i, i + m)$ and proves that it is **non-spanning**.
  - `Papers.arxiv_2512_21755.hexNonSpanPairs` (`SpanningFacets.lean`) and `Papers.arxiv_2512_21755.hexListedNonSpanPairs` (`NonSpanningList.lean`) establish the repaired characterization and its exact equivalence to items (1)–(8) for all $m, n \ge 1$.

### 5. Non-spanning pair total in Lemma 4.2 (Section 4, `main.tex`)

- **Compiled source statement (`arXiv:2512.21755v2`)**: Lemma 4.2 states that the total number of non-spanning pairs is $6mn + 2m + 2n - 6$.
- **Note**: Summing the counts from items (1)–(8) of Section 4 gives
  $$4(m - 1) + 3 + 5m(n - 1) + 2(n - 1) + 3(m - 1) + 2 + 1 + (mn - 1) = 6mn + 2m + 2n - 4 = (6m + 2)n + (2m - 4),$$
  with constant term $-4$ rather than $-6$. Both the earlier Section 4 summary and Theorem 2 / Theorem 5 already use $(6m + 2)n + (2m - 4)$.
- **Lean counterexample & amended theorem**:
  - `Papers.arxiv_2512_21755.nonSpanPairs_card_1_1_ne_minus_six` in `Papers/arxiv_2512_21755/SpanningFacets.lean` verifies at $(m, n) = (1, 1)$ that $|\mathrm{hexNonSpanPairs}(1, 1)| = 6 \ne 6(1)(1) + 2(1) + 2(1) - 6 = 4$.
  - `Papers.arxiv_2512_21755.card_hexNonSpanPairs` and `Papers.arxiv_2512_21755.card_hexListedNonSpanPairs` prove $|\mathrm{hexNonSpanPairs}(m, n)| = |\mathrm{hexListedNonSpanPairs}(m, n)| = 6mn + 2m + 2n - 4$ for all $m, n \ge 1$.

## Source & Attribution

- **Title**: *On Shellability of 3-Cut Complexes of Hexagonal Grid Graphs*
- **Author(s)**: Himanshu Chandrakar
- **Copyright**: Copyright © 2026 Himanshu Chandrakar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.21755 (`arXiv:2512.21755`, version `arXiv:2512.21755v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, observations, lemmas, and theorems of Sections 1–4 of `arXiv:2512.21755v2` under standard Lean axioms:

1. **Hexagonal grid graphs $H_{1 \times m \times n}$ and induced $P_3$ structure (Sections 2.1–2.2 & Section 3.1)**:
   - Explicit construction of $H_{1 \times m \times n}$ on $[2m + 2n + 2mn]$ as a `SimpleGraph (HexVertex m n)` via its bipartition $V_1 \sqcup V_2$ and four disjoint edge families $\mathcal{E}_1, \mathcal{E}_2, \mathcal{E}_3, \mathcal{E}_4$ (Definition 2.1, with the column-bottom puncture in $\mathcal{E}_4$ matching the hexagonal grid and Figure 1; see `## Formalization Notes`), exact edge count $3mn + 2m + 2n - 1$, triangle-freeness, Observations 2.1–2.3, vertex degree bounds ($2 \le \deg(v) \le 3$ with $2mn - 2$ degree-$3$ interior vertices and $2m + 2n + 2$ degree-$2$ boundary vertices), and Lemma 3.1 giving the exact induced-$P_3$ count $\delta_{m,n} = 6mn + 2m + 2n - 4$.
2. **Shellability of $\Delta_3(H_{1 \times m \times n})$ (Theorem 1 / Theorem 4, Sections 2.3 & 3.2–3.3)**:
   - Construction of the general $k$-cut complex $\Delta_k(G)$ (`kCutComplex`, Definition 2.2) and the $3$-cut complex $\Delta_3(H_{1 \times m \times n})$ (`hexThreeCutComplex`) as an `AbstractSimplicialComplex (HexVertex m n)` for all $m, n \ge 1$, together with Kozlov's shellable homotopy theorem (Theorem 3) in `PaperLib.AlgebraicTopology.SimplicialComplex.ShellableHomotopy`.
   - Formalization of the reverse-lexicographic facet order (`hexRevLexFacets`), Observations 3.1–3.4, proof of Lemma 3.2 (`exists_lt_revLex_obstruction_of_eq_relocatedCompl`, `not_isShellingOrder_revLex_of_one_le_hexBeta`) showing that keeping any relocated facet $T_i = \mathcal{N}(c_i)^c$ at its pure reverse-lexicographic position fails shellability, construction of the modified shelling order `hexShellingOrder` (Definition 3.1), and proof that $\Delta_3(H_{1 \times m \times n})$ is shellable of dimension $2m + 2n + 2mn - 4$ (`isShellingOrder_hexShellingOrder`, `isShellable_hexThreeCutComplex`).
3. **Spanning facets and homotopy type (Theorem 2 / Theorem 5, Section 4)**:
   - Proof that neither any relocated facet $T_i$ nor any facet containing $z = 2m + 2n + 2mn$ is spanning (Lemma 4.1 and the subsequent remark), both the structural characterization (`hexNonSpanPairs`) and the explicit $C_i$ coordinate enumeration (`hexListedNonSpanPairs`, items (1)–(8) of Section 4; see `## Formalization Notes`) of the $\delta_{m,n} = 6mn + 2m + 2n - 4$ non-spanning pairs in $[2m + 2n + 2mn - 1]$ (Lemmas 4.2–4.3), closed-form spanning-facet count
     $$\psi_{m,n} = \binom{2m + 2n + 2mn - 1}{2} - \bigl[(6m + 2)n + (2m - 4)\bigr],$$
     and explicit homotopy equivalence between `(hexThreeCutComplex m n hm hn).Realization` and `TopCat.sphereBouquet (hexPsi m n) (hexVertexCount m n - 4)` (`hexThreeCutComplex_realizationHomotopyEquivSphereBouquet`), together with the top $h$-vector identity (`hNumber_top_hexThreeCutComplex`) and concrete evaluations at $(1, 1)$ and $(4, 6)$.
4. **Section 5 (Future directions)**:
   - Section 5 poses an open conjecture (Conjecture 5.1) on shellability of $\Delta_k$ ($k = 4, 5, 6$) for hexagonal line tilings and asks about general $H_{r \times s \times t}$; no theorems in the paper depend on this conjecture, and neither hexagonal line tilings nor $H_{r \times s \times t}$ for $r > 1$ is formally defined in the preprint.

## Module Mapping

| Paper Section | Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2.3 (Definitions 2.3–2.4, Theorem 3: Kozlov Theorem 12.3) | `PaperLib/AlgebraicTopology/SimplicialComplex/ShellableHomotopy.lean` | `PreAbstractSimplicialComplex.isShellingOrder_iff_diff_singleton`, `PreAbstractSimplicialComplex.IsSpanningFacet`, `PreAbstractSimplicialComplex.spanningFacetCount`, `AbstractSimplicialComplex.realizationHomotopyEquivSphereBouquet` |
| Section 2.2 (Definition 2.1: $H_{1 \times m \times n}$, Figure 1) | `Papers/arxiv_2512_21755/HexagonalGrid.lean` | `HexVertex`, `hexV1`, `hexV2`, `hexEdges1`–`hexEdges4`, `hexGridGraph`, `card_edgeFinset_hexGridGraph`, `card_hexVertex_4_6`, `card_edgeFinset_hexGridGraph_4_6` |
| Section 2.2 & Section 3.1 (Observations 2.1–2.3, Lemma 3.1: $\delta_{m,n}$) | `Papers/arxiv_2512_21755/HexagonalP3.lean` | `IsHexInducedP3`, `inducedP3_endpoints_bipartition`, `inducedP3_midpoint_unique`, `card_common_neighbors_le_one`, `card_degree_eq_three_hexGridGraph`, `hexDelta`, `card_inducedP3_hexGridGraph` |
| Section 2.3 & Sections 3.1–3.2 (Definition 2.2: $\Delta_k(G)$, $T_i$, Observations 3.1–3.4) | `Papers/arxiv_2512_21755/CutComplexOrder.lean` | `kCutComplex`, `hexThreeCutComplex`, `finsetLexLT`, `hexBeta`, `hexRelocatedCenters`, `hexRelocatedCompl`, `hexRelocatedFacet`, `isIndepSet_hexRelocatedCompl`, `consecutive_upper_of_isRelocatedCompl` |
| Sections 3.1–3.2 (Reverse-lexicographic order, Lemma 3.2) | `Papers/arxiv_2512_21755/RevLexObstruction.lean` | `finsetCardLexLE`, `cardThreeEnum`, `hexRevLexComplements`, `hexRevLexFacets`, `exists_lt_revLex_obstruction_of_eq_relocatedCompl`, `not_isShellingOrder_revLex_of_one_le_hexBeta` |
| Sections 1 & 3.2–3.3 (Definition 3.1, Theorem 1 / Theorem 4) | `Papers/arxiv_2512_21755/CutComplexShelling.lean` | `hexFirstBlockComplements`, `hexShellingOrderComplements`, `hexShellingOrder`, `hexShellingOrder_eq_revLex_count`, `isShellingOrder_hexShellingOrder`, `isShellable_hexThreeCutComplex` |
| Sections 1 & 4 (Lemma 4.1, Lemmas 4.2–4.3, Theorem 2 / Theorem 5) | `Papers/arxiv_2512_21755/SpanningFacets.lean` | `not_isSpanningFacet_of_ge_firstBlock`, `hexMaxVertex_notMem_of_isSpanningFacet`, `hexNonSpanPairs`, `card_hexNonSpanPairs`, `hexPsi`, `spanningFacetCount_hexShellingOrder`, `hexThreeCutComplex_realizationHomotopyEquivSphereBouquet`, `hNumber_top_hexThreeCutComplex` |
| Section 4 (Explicit $C_i$ list items (1)–(8), Lemmas 4.2–4.3) | `Papers/arxiv_2512_21755/NonSpanningList.lean` | `hexCandidatePairsCi`, `IsExplicitNonSpanCoordPair`, `hexListedNonSpanPairsCi`, `hexListedNonSpanPairs`, `mem_hexNonSpanPairs_iff_isExplicitNonSpanCoordPair`, `card_hexListedNonSpanPairs`, `not_isSpanningFacet_of_mem_hexListedNonSpanPairs`, `exists_isSpanningFacet_of_notMem_hexListedNonSpanPairs` |
| Umbrella export | `Papers/arxiv_2512_21755.lean` | Re-exports all seven paper modules |
