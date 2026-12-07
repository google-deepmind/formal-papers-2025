# Formalization of `arXiv:2506.11866v1`: *Antidirected paths in oriented graphs*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies found between the compiled LaTeX source (`new_main.tex`, `arXiv:2506.11866v1`, submitted 2025-06-13, announced/updated 2025-06-16) and its Lean 4 formalization.

### 1. Claim 11 (Section 2, `new_main.tex` lines 141–147)

- **Source location**: Section 2 (*Auxiliary lemmas*), Claim 11 (`new_main.tex`, lines 141–147), appearing inside the proof of Lemma 10 (lines 132–152).
- **Source statement**: Under the standing assumptions of Lemma 10 ($\bar{\delta}^\pm(G) \ge k / 2$ and $m < k$, where $A = v_0 v_1 \dots v_m$ is a longest antipath in an oriented graph $G$ with $v_0 v_1 \in E(G)$, $E = \{v_0, v_2, \dots, v_{m-1}\}$, $O = \{v_1, v_3, \dots, v_m\}$, and flip-reachable sets $S \subseteq O$ and $P \subseteq E$), Claim 11 states:
  > *There is an edge from $v_0$ to $P$ or from $S$ to $v_m$.*
- **Note**: In the boundary case $\bar{\delta}^\pm(G) = k / 2$ with $m = k - 1$ (which is permitted by $\bar{\delta}^\pm(G) \ge k / 2$ and $m < k$), the cardinality estimate in line 146 evaluates to
  $$|S| \ge \bar{\delta}^\pm(G) - \frac{m - 1}{2} - 1 + |P| = \frac{k}{2} - \frac{k - 2}{2} - 1 + |P| = |P|,$$
  which does not give $|S| > |P|$. In fact, the conclusion of Claim 11 does not hold in this boundary case.
- **Compiled counterexample (`Papers.arxiv_2506_11866.claim11_counterexample_k22` in `Papers/arxiv_2506_11866/EndpointExpansion.lean`)**: Take $k = 4$ and let $K$ be the complete bipartite orientation of $K_{2,2}$ on `Bool × Fin 2` with arcs from `false` to `true`. Then $K$ is a finite oriented graph with $\bar{\delta}^\pm(K) = 2 = 4 / 2$, and $A = ((\mathrm{false}, 0), (\mathrm{true}, 0), (\mathrm{false}, 1), (\mathrm{true}, 1))$ is a longest antipath in $K$ of length $m = 3 < 4$. Every vertex in $E(A)$ lies in `{false} × Fin 2` and every vertex in $O(A)$ lies in `{true} × Fin 2`, so $K$ has no arc from $v_0$ to $E(A)$ (in particular none to `flipPenultSet A`) and no arc from $O(A)$ (in particular none from `flipSecondSet A`) to $v_3$.
- **Adjusted formulation and preservation of Lemma 10**:
  - Claim 11 holds under the strict pseudo-semidegree hypothesis $\bar{\delta}^\pm(G) > k / 2$, formalized as `Papers.arxiv_2506_11866.exists_flipEdge_of_antipathSeq_of_lt_minPseudoSemidegree` in `Papers/arxiv_2506_11866/EndpointExpansion.lean`.
  - **Lemma 10 itself remains true as stated** under the non-strict hypothesis $\bar{\delta}^\pm(G) \ge k / 2$ (`Papers.arxiv_2506_11866.exists_antipathSeq_inNeighbors_or_outNeighbors_ge`), because when $\bar{\delta}^\pm(G) = k / 2$, the required outside neighbor count $\bar{\delta}^\pm(G) - k / 2 = 0$ holds trivially.

## Source & Attribution

- **Title**: *Antidirected paths in oriented graphs*
- **Author(s)**: Andrzej Grzesik, Marek Skrzypczyk
- **Copyright**: Copyright © 2025 Andrzej Grzesik, Marek Skrzypczyk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.11866v1 (`arXiv:2506.11866v1`); arXiv math.CO (2025), submitted 2025-06-13, announced/updated 2025-06-16
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized statements and proofs in `Papers/arxiv_2506_11866/` are verified in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero axiomatized external theorems.

- Every definition, lemma, claim, theorem, corollary, conjecture equivalence, tightness witness, and the `k ≤ 11` concluding remark in `new_main.tex` (through Section 4) is formalized inside `namespace Papers.arxiv_2506_11866`.
- Open conjectures stated in Section 1 (Stein's oriented path conjecture, Stein's antipath and pseudo-semidegree antipath conjectures, the Addario-Berry–Havet–Linhares Sales–Reed–Thomassé antidirected tree conjecture, and Burr's oriented tree conjecture) are formalized as canonical `Prop` definitions in `PaperLib.Combinatorics.Digraph.PathTreeConjectures` rather than assumed as axioms; their equivalence and tightness properties are proved unconditionally under standard Lean axioms.
- One boundary discrepancy in **Claim 11** (`new_main.tex` lines 141–147) when $\bar{\delta}^\pm(G) = k / 2$ is documented with a compiling `K_{2,2}` counterexample (`claim11_counterexample_k22`) and sharp strict-inequality repair (`exists_flipEdge_of_antipathSeq_of_lt_minPseudoSemidegree`) in `## Formalization Notes`; **Lemma 10** itself holds unconditionally under $\bar{\delta}^\pm(G) \ge k / 2$ as stated.

## Upstream Canonical Carriers

The formalization builds directly on canonical digraph, path/cycle, blowup, tournament, and open-conjecture declarations from `PaperLib.Combinatorics.Digraph`:

- `PaperLib.Combinatorics.Digraph.Basic` (`Digraph`, `.IsOriented`, `.outDegree`, `.inDegree`, `.totalDegree`, `.arcCount`, `.minSemidegree`)
- `PaperLib.Combinatorics.Digraph.Copy` (`Digraph.Copy`, `Digraph.ContainsCopy`)
- `PaperLib.Combinatorics.Digraph.OrientedPathCycle` (`Digraph.orientedPath`, `.IsOrientedPath`, `.orientedCycle`, `.IsOrientedCycle`, `.IsAntiDirected`)
- `PaperLib.Combinatorics.Digraph.ShortCycle` (`Digraph.directedCycleBlowup`, `.isOriented_directedCycleBlowup`, `.minSemidegree_directedCycleBlowup`)
- `PaperLib.Combinatorics.Digraph.PathTreeConjectures` (`Digraph.antipath`, `.HasPseudoSemidegreeAtLeast`, `.minPseudoSemidegree`, `SteinOrientedPathConjecture`, `SteinAntipathConjecture`, `SteinPseudoSemidegreeAntipathConjecture`, `AddarioBerryAntidirectedTreeConjecture`, `BurrOrientedTreeConjecture`, `*_iff_fintype`, `directedCycleBlowup_tight_for_antipath`)
- `PaperLib.Combinatorics.Digraph.Tournament` (`Digraph.ofLinearOrder`, `.isTournament_ofLinearOrder`)

## Module Map

| Module | Mathematical Content |
|:--- |:--- |
| `Papers/arxiv_2506_11866.lean` | Root umbrella re-exporting all 12 paper modules |
| `Papers/arxiv_2506_11866/PseudoSemidegree.lean` | Minimum pseudo-semidegree API and six-copy cyclic double cover `doubleCover G` |
| `Papers/arxiv_2506_11866/EdgePeeling.lean` | Stein–Zárate-Guerén edge-peeling lemma (`exists_le_minPseudoSemidegree_gt_of_arcCount_gt`) |
| `Papers/arxiv_2506_11866/ChromaticReduction.lean` | De Bruijn–Erdős compactness and finite high-degree/arc-density induced subgraph reduction on arbitrary vertex types |
| `Papers/arxiv_2506_11866/Anticycle.lean` | Anticycle predicate `IsAnticycle`, canonical `anticycle`, parity & classification |
| `Papers/arxiv_2506_11866/Antipath.lean` | Antipath classification, `ContainsEachAntipathOfLength`, `HasLongestAntipathOfLength`, tree/bipartite bridges |
| `Papers/arxiv_2506_11866/DoubleCoverTransfer.lean` | Transfer of antipath containment, longest antipath length, and anticycle copies across `doubleCover G` |
| `Papers/arxiv_2506_11866/AntipathSeq.lean` | Concrete antipath sequences `AntipathSeq`, endpoint extensions, and prefix/suffix flip operations |
| `Papers/arxiv_2506_11866/LongestAntipathParity.lean` | Lemma 8: parity of a longest antipath shorter than `k` |
| `Papers/arxiv_2506_11866/AnticycleExtension.lean` | Lemma 9: anticycle-to-antipath extension |
| `Papers/arxiv_2506_11866/EndpointExpansion.lean` | Claim 11 `K_{2,2}` counterexample & strict repair; Lemma 10 |
| `Papers/arxiv_2506_11866/MainProof.lean` | Section 3 proof of Theorem 3 via Claims 12 and 13 |
| `Papers/arxiv_2506_11866/MainTheorem.lean` | Minimum-semidegree specialization of Theorem 3, Corollaries 5 and 7, Conjectures 1 and 2 equivalence & tightness, `k ≤ 11` remark, and witnesses |

## Theorem Correspondence (`new_main.tex`)

| Compiled Item (`new_main.tex`) | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Conjecture 1 (Section 1, lines 67–69) | `Digraph.SteinOrientedPathConjecture`, `Digraph.SteinAntipathConjecture`, `Digraph.directedCycleBlowup_tight_for_antipath` | `PathTreeConjectures` |
| Conjectures 1 & 2 equivalence and tightness (Section 1, lines 71, 76–80) | `steinAntipathConjecture_iff_steinPseudoSemidegreeAntipathConjecture`, `directedCycleBlowup_tight_for_pseudoSemidegree` | `MainTheorem` |
| Conjecture 2 (Section 1, lines 78–80) | `Digraph.SteinPseudoSemidegreeAntipathConjecture` | `PathTreeConjectures` |
| Theorem 3 (Section 1, lines 86–88; proof in Section 3, lines 202–357) | `containsEachAntipathOfLength_of_lt_minPseudoSemidegree`, `forall_isAntipathOfLength_containsCopy_of_lt_minPseudoSemidegree`, `containsEachAntipathOfLength_of_lt_minSemidegree` | `MainProof`, `MainTheorem` |
| Conjecture 4 (Section 1, lines 94–96) | `Digraph.AddarioBerryAntidirectedTreeConjecture` | `PathTreeConjectures` |
| Stein–Zárate-Guerén edge-peeling lemma (Section 1, lines 98–99) | `exists_le_minPseudoSemidegree_gt_of_arcCount_gt` | `EdgePeeling` |
| Corollary 5 (Section 1, lines 100–102) | `containsEachAntipathOfLength_of_arcCount_gt`, `forall_isAntipathOfLength_containsCopy_of_arcCount_gt` | `MainTheorem` |
| Conjecture 6 (Section 1, lines 106–108) | `Digraph.BurrOrientedTreeConjecture` | `PathTreeConjectures` |
| `m`-chromatic oriented graph & degree reduction (Section 1, lines 104, 110) | `IsChromaticOriented`, `exists_finset_induce_minDegree_ge_of_le_chromaticNumber`, `exists_finset_induce_arcCount_gt_of_chromaticNumber` | `ChromaticReduction` |
| Corollary 7 (`(2k+2√(k-3))`-chromatic, Section 1, lines 112–114) | `containsEachAntipathOfLength_of_le_chromaticNumber`, `containsEachAntipathOfLength_of_isChromaticOriented`, `containsEachAntipathOfLength_of_ceil_le_chromaticNumber`, `forall_isAntipathOfLength_containsCopy_of_le_chromaticNumber` | `MainTheorem` |
| Lemma 8 (Section 2, lines 122–124) | `odd_length_of_hasLongestAntipathOfLength` | `LongestAntipathParity` |
| Lemma 9 (Section 2, lines 126–128) | `containsSomeAntipathOfLength_succ_of_containsAnticycleOfLength` | `AnticycleExtension` |
| Lemma 10 (Section 2, lines 132–152) | `exists_antipathSeq_inNeighbors_or_outNeighbors_ge` | `EndpointExpansion` |
| Claim 11 (Section 2, lines 141–147) | `claim11_counterexample_k22` (disproof at `pd = k / 2`), `exists_flipEdge_of_antipathSeq_of_lt_minPseudoSemidegree` (adjusted formulation) | `EndpointExpansion` |
| Claim 12 (Section 3, lines 207–214) | `forbidden_pairs_of_mem_candidateFirstSet` | `MainProof` |
| Claim 13 (Section 3, lines 334–342) | `card_edges_candidateFirstSet_block_le` | `MainProof` |
| Concluding remarks (`k ≤ 11`, Section 4, line 363) | `containsEachAntipathOfLength_of_le_eleven` | `MainTheorem` |

## Non-Vacuity Witnesses

- `witness_mainTheorem_k4`: `directedCycleBlowup 3 3` (9 vertices, `minPseudoSemidegree = 3 > 2`) satisfies all hypotheses of Theorem 3 at `k = 4`.
- `witness_corAddario_k4`: `directedCycleBlowup 3 5` (15 vertices, `75 > 60` arcs) satisfies all hypotheses of Corollary 5 at `k = 4`.
- `witness_corBurr_k4`: the transitive tournament on `Fin 10` is `10`-chromatic (`10 ≥ 8 + 2√1`), witnessing Corollary 7 at `k = 4`; `exists_infinite_isChromaticOriented` constructs infinite `m`-chromatic oriented graphs on `Fin m × ℕ`.
- `directedCycleBlowup_tight_for_pseudoSemidegree`: `directedCycleBlowup ℓ b` (`ℓ ≥ 3`, `b ≥ 1`) has `minPseudoSemidegree = b` and omits antipaths of length `2 * b`.
