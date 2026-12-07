# Lean 4 Formalization of `arXiv:2509.26135v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Maciej Demianowicz, *"Progress in the study of the (non)existence of genuinely
unextendible product bases"* (`arXiv:2509.26135v3`), inside `namespace Papers.arxiv_2509_26135`.

## Source & Attribution

- **Title**: *Progress in the study of the (non)existence of genuinely unextendible product bases*
- **Author(s)**: Maciej Demianowicz
- **Copyright**: Copyright © 2026 Maciej Demianowicz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.26135 (`arXiv:2509.26135v3`); DOI: https://doi.org/10.1007/s11128-026-05072-w; Quantum Information Processing 25, 67 (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Deductive Graph Classifications

- **Deductive graph classifications**: Rather than appealing to external `GENREG` computer tables,
  the paper's core classification results are proved deductively in Lean:
  - Every 13-vertex 4-regular simple graph (connected or disconnected) admits a `FOR(3)` if and only
    if it is isomorphic to `M_{5057}` or `D_6 ⊕g D_{7,a}` (`fourRegular_card13_hasFOR3_iff`),
    yielding the main theorem that no 13-element three-qutrit GUPB exists and every three-qutrit
    GUPB has cardinality at least `14` (`not_exists_threeQutrit_gupb_card13`,
    `not_exists_threeQutrit_gupb3_card13`, `card_threeQutrit_gupb_ge_14`,
    `card_threeQutrit_gupb3_ge_14`).
  - Every disconnected 14-vertex 4-regular simple graph admits a `FOR(3)` if and only if it is
    isomorphic to `D_6 ⊕g G_{8,6}` or `D_{7,a} ⊕g D_{7,a}`
    (`disconnected_fourRegular_card14_hasFOR3_iff`), and neither admits `HasLocalSpanning 6`.
  - Every disconnected 24-vertex 8-regular simple graph admits a `FOR(4)` if and only if it is
    isomorphic to `L_{94} ⊕g L_{94}` (`disconnected_eightRegular_card24_hasFOR4_iff`), which fails
    `HasLocalSpanning 9`.
- **Additional Section IV and Appendix results**: All named candidate graphs and constructions
  analyzed in Section IV and Appendices A–C (`L_6`, `M_{10778}`, `G_{8,1}`–`G_{8,6}`, the seven
  14-vertex 4-regular graphs `N_{2359}` through `N_{87957}`, the 11-vertex obstruction
  `\widehat{N}_{11}`, the 14-vertex regular edge-count mismatch, cubic graphs `254`, `411`, `501`,
  Heawood, `K_{3,3}`, `P_3`, `K_{3,3} ⊕g P_3`, Petersen, and ququart graphs `W_4`, `W_5`, `E_6`,
  `E_6^|`, `W_7^{||}`, `B_5`, `B_6^\circ`, `C_4^{(3)}`, `Type C`, `L_{70}`, `L_{94}`) are
  formalized. Note that census totals reported from `GENREG` for 14-vertex connected 4-regular and
  3-regular graphs (Appendices B–D) are external numerical enumerations not re-enumerated in Lean;
  each individually analyzed graph and mathematical claim from those sections is formalized.

## Formalization Notes

The following compiled-source discrepancies in `GUPB-forbidden-induced-arXiv-v3-FINAL.tex` (`arXiv:2509.26135v3`) were verified with compiling Lean 4 counterexamples and repairs under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Section IV.B, Lemma 4(a): `$W_4$` vs. `$W_5$`**
   - *Compiled statement*: *"Wheel graph $W_4$ has at least one repeated vector in a FOR(4)."*
   - *Note*: Under the paper's convention (Section III.C.1), $W_n$ has $n$ vertices, so $W_4 \cong K_4$ is the 4-clique and admits a `FOR(4)` with pairwise projectively distinct vectors (the standard basis $\{\ket{0}, \ket{1}, \ket{2}, \ket{3}\}$), proved in `Papers.arxiv_2509_26135.exists_for4_wheel4Graph_no_projEq` (`Papers/arxiv_2509_26135/QuquartObstructions.lean`). The proof of Lemma 4 and Figure 9 treat the 5-vertex wheel graph $W_5$, formalized in `Papers.arxiv_2509_26135.wheel5Graph_for4_projEq` and `Papers.arxiv_2509_26135.wheel5Graph_or4_projEq`.
2. **Section IV.B, Lemma 5(c): omitted negation for `$C_4^{(3)}$`**
   - *Compiled statement*: *"(c) $C_4^{(3)}$ does admit a FOR(4)."*
   - *Note*: The word *"not"* is omitted in the statement; the proof of Lemma 5 and caption of Figure 10 establish that $C_4^{(3)}$ does not admit a `FOR(4)`, proved in `Papers.arxiv_2509_26135.not_hasFOR_c4BlowupGraph_4` (`Papers/arxiv_2509_26135/QuquartObstructions.lean`).
3. **Appendix B.1, Graph `$N_{2359}$`: sign in `$\ket{v_{14}}$`**
   - *Compiled statement*: The displayed `FOR(3)` of $N_{2359}$ lists $\ket{v_{14}} = \ket{0} + \ket{1} - 3\ket{2}$.
   - *Note*: Vertex $v_{14}$ is adjacent to $v_{10}, v_{11}, v_{12}$ ($\ket{0} - 2\ket{1} - \ket{2}$) and $v_{13}$ ($7\ket{0} + 4\ket{1} - \ket{2}$), giving nonzero inner products $\langle v_{10} \mid v_{14} \rangle = 2$ and $\langle v_{13} \mid v_{14} \rangle = 14$ (`Papers.arxiv_2509_26135.not_isFOR_graphN2359_line2953` in `Papers/arxiv_2509_26135/FourteenQutrit.lean`). Replacing $\ket{v_{14}}$ with $-\ket{0} + \ket{1} - 3\ket{2}$ gives a valid `FOR(3)` (`Papers.arxiv_2509_26135.hasFOR_graphN2359_3`).
4. **Appendix C.1.1, Graph `$254$` (Eq. (17)): coefficient in `$\ket{v_7} = \ket{v_8}$`**
   - *Compiled statement*: Equation (17) lists $\ket{v_7} = \ket{v_8} = 2\ket{0} - 3\ket{1} - \ket{2}$.
   - *Note*: Vertices $v_7, v_8$ are adjacent to $v_4 = 2\ket{1} - 3\ket{2}$, $v_5 = \ket{0} + \ket{2}$, and $v_{11} = 4\ket{0} + 2\ket{1} + \ket{2}$, yielding inner products $-3, 1, 1 \neq 0$ (`Papers.arxiv_2509_26135.not_isFOR_cubic254_line3158` in `Papers/arxiv_2509_26135/FourteenQutritCubic.lean`). Changing the $\ket{2}$ coefficient to $-2$ ($\ket{v_7} = \ket{v_8} = 2\ket{0} - 3\ket{1} - 2\ket{2}$) yields a valid `FOR(3)` (`Papers.arxiv_2509_26135.hasFOR_cubic254_3`).
5. **Appendix C.2, Disconnected 14-Vertex 3-Regular Graph `$K_{3,3} + P_3$`**
   - *Compiled statement*: *"It immediately follows that $\ket{v_7} = \ket{v_8}$ holds for any FOR(3) of $P_3$ leading to the elimination of $K_{3,3} + P_3$ as a LOG."*
   - *Note*: For $N = 3, d = 3, k = 14$, Fact 1 (Section II.C) requires every $6$-element subset of local vectors to span $\mathbb{C}^3$ (`HasLocalSpanning 6`). While any `FOR(3)` of $K_{3,3}$ has a repeated triple (`Papers.arxiv_2509_26135.k33Graph_for3_projEq`) and any `FOR(3)` of $P_3$ has $\ket{v_7} = \ket{v_8}$ (`Papers.arxiv_2509_26135.graphP3_for3_projEq`), the combined repeating classes have size $3 + 2 = 5 < 6$. Placing the components in general position yields an explicit `FOR(3)` of `k33Graph ⊕g graphP3` satisfying `HasLocalSpanning 6` (`Papers.arxiv_2509_26135.k33_sum_graphP3_hasFOR3_with_hasLocalSpanning_6` in `Papers/arxiv_2509_26135/FourteenQutritCubic.lean`), showing that Fact 1 alone does not eliminate $K_{3,3} \oplus_g P_3$ as a candidate LOG.
6. **TikZ / Figure label clarifications**:
   - *Figure 6 caption*: Refers to `$K_3$` highlighted in `$M_{503}$`; the highlighted 5-vertex induced subgraph `{v_1, v_2, v_3, v_4, v_8}` is the kite graph `$K_5$` (`Papers.arxiv_2509_26135.kiteGraph_embeds_graphM503` in `Papers/arxiv_2509_26135/ConnectedThirteenGraphs.lean`).
   - *Figure 12 left*: The TikZ edge list has a semicolon before `(v9)--(v11) (v9)--(v12)`; including `{v_9, v_{11}}` and `{v_9, v_{12}}` gives the 8-regular 12-vertex graph `$L_{70}$` (`Papers.arxiv_2509_26135.isRegularOfDegree_graphL70` in `Papers/arxiv_2509_26135/Ququarts.lean`).

## Module Map

- `Papers/arxiv_2509_26135.lean`: Public umbrella re-exporting all modules below.
- `Papers/arxiv_2509_26135/Defs.lean`: Canonical Hilbert spaces (`QuditSpace`, `MultipartiteSpace`,
  `ThreeQuditTensor`, `PiQuditTensor`), product/biproduct/GME vectors, CES/GES, UPB/GUPB
  (`IsUPB`, `IsIndexedUPB`, `IsUPB₃`, `IsGUPB`, `IsIndexedGUPB`, `IsGUPB₃`), projective equality
  (`ProjEq`), orthogonal and faithful orthogonal representations (`IsOrthogonalRep`,
  `IsFaithfulOrthogonalRep`, `HasOR`, `HasFOR`), local orthogonality graphs, and Observation 1
  (`not_hasFOR_of_embedding`).
- `Papers/arxiv_2509_26135/TensorBridges.lean`: Canonical `LinearIsometryEquiv` and `LinearEquiv`
  bridges between `ThreeQuditTensor`, `PiQuditTensor`, and `MultipartiteSpace`; bridge
  `hasOR_iff_hasOrthogonalRep` to `PaperLib`'s `SimpleGraph.HasOrthogonalRep`; Section II.A
  19-vector three-qutrit UPB (`exampleUPB19`, Eq. 1), CES orthocomplement non-converse, and
  impossibility of qubit UPBs and GUPBs.
- `Papers/arxiv_2509_26135/GraphCharacterization.lean`: Section II.C graph-theoretic
  characterization — Fact 1 (`HasLocalSpanning`), cardinality lower bound
  Eq. (2), Fact 2, and Eq. (3) bounds
  (`13 ≤ B.ncard` for three qutrits, `24 ≤ B.ncard` for three ququarts).
- `Papers/arxiv_2509_26135/SmallObstructions.lean`: Lemma 1 (`squareGraph_or3_projEq`,
  `diamondGraph_for3_projEq`, `diamondGraph_for3_unique_up_to_unitary`), Lemma 2 (`\mathcal{O}_3 =
  \{C_4, H_5, K_5, A_6\}` non-existence of `FOR(3)`), Appendix A Lemma 6 (`L_6` and `M_{10778}`),
  and Section III.B disconnected 13-vertex 4-regular `FOR(3)` classification (`D_6`, `D_{7,a}`,
  `D_{7,b}`, `not_hasLocalSpanning_5_D6_sum_D7a`).
- `Papers/arxiv_2509_26135/ConnectedTriangleFree.lean`: Moore girth bound
  (`fourRegular_card_le_16_has_triangle_or_square`) and proof that every triangle-free 13-vertex
  4-regular graph contains an induced `A_6` (`not_exists_fourRegular_card13_triangleFree_a6Free`).
- `Papers/arxiv_2509_26135/ConnectedThirteenGraphs.lean`: Graph `M_{5057}`, explicit `FOR(3)`
  (Eq. 5–6), Lemma 3 (`graphM5057_for3_projEq`), `not_hasLocalSpanning_5_graphM5057`, and
  minimality witnesses showing no proper subset of `\mathcal{O}_3` suffices (`M_4`, `M_{9048}`,
  `W_{K5}`, `M_{5059}`, `M_{503}`).
- `Papers/arxiv_2509_26135/ConnectedThirteenCases.lean`: Elimination of triangle-containing,
  diamond-free 13-vertex 4-regular `\mathcal{O}_3`-free graphs
  (`not_diamondFree_of_triangle_fourRegular_card13_o3Free`).
- `Papers/arxiv_2509_26135/DiamondCaseReduction.lean`, `DiamondCaseElimination.lean`,
  `DiamondCaseEliminationB.lean`, `DiamondSubcaseReduction.lean`, `DiamondSubcaseD1.lean`,
  `DiamondSubcaseD.lean`: Complete case analysis of diamond-containing connected 13-vertex
  4-regular `\mathcal{O}_3`-free graphs, reducing Cases 3(A)–3(C) to Case 3(D) and establishing
  `case3d_iso_graphM5057`.
- `Papers/arxiv_2509_26135/ConnectedThirteen.lean`: Complete 13-vertex 4-regular `FOR(3)`
  classification (`connected_fourRegular_card13_hasFOR3_iff`, `fourRegular_card13_hasFOR3_iff`) and
  the paper's main result (`not_exists_threeQutrit_indexedGUPB_card13`,
  `not_exists_threeQutrit_gupb_card13`, `not_exists_threeQutrit_gupb3_card13`,
  `card_threeQutrit_gupb_ge_14`, `card_threeQutrit_gupb3_ge_14`,
  `card_threeQutrit_indexedGUPB_ge_14`).
- `Papers/arxiv_2509_26135/FourteenQutritEight.lean` & `FourteenQutritEightClass.lean`: Section
  IV.A.1 classification of 8-vertex 4-regular `FOR(3)` graphs (`G_{8,1}`–`G_{8,6}`) and
  disconnected 14-vertex 4-regular `FOR(3)` graphs (`D_6 ⊕g G_{8,6}`, `D_{7,a} ⊕g D_{7,a}`).
- `Papers/arxiv_2509_26135/FourteenQutrit.lean`: Appendix B analysis of `N_{2359}`, `N_{11743}`,
  `N_{36919}`, `N_{80015}` (via determinant non-existence of `FOR(3)` on `\widehat{N}_{11}`),
  `N_{87949}`, `N_{87956}`, and `N_{87957}`, including `HasLocalSpanning 6` admissibility for
  `N_{11743}`, `N_{36919}`, `N_{87956}`, and `N_{87957}`.
- `Papers/arxiv_2509_26135/FourteenQutritCubic.lean`: Section IV.A.2 edge-count mismatch for three
  4-regular 14-vertex LOGs (`three_fourRegular_card14_edges_lt_91`,
  `not_three_fourRegular_LOGs_card14`) and Appendix C cubic graphs (`254`, `411`, `501`, Heawood,
  `K_{3,3}`, `P_3`, `K_{3,3} ⊕g P_3`, Petersen).
- `Papers/arxiv_2509_26135/QuquartObstructions.lean` & `Ququarts.lean`: Section IV.B Lemmas 4–5
  (`W_4`, `W_5`, `E_6`, `E_6^|`, `W_7^{||}`, `B_5`, `B_6^\circ`, `C_4^{(3)}`), concrete octic
  graphs (`graphTypeC11`, `graphL70`, `graphL94`), `HasLocalSpanning 9` elimination of
  `L_{94} ⊕g L_{94}`, and complete classification of disconnected 24-vertex 8-regular `FOR(4)`
  graphs (`disconnected_eightRegular_card24_hasFOR4_iff`).
