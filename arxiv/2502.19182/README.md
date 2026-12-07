# Erdős Conjecture and $AR$-Labeling

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results in **Arun J Manattu and Aparna Lakshmanan S**, *Erdős Conjecture and $AR$-Labeling* (`arXiv:2502.19182v1`).

## Formalization Notes

The following statement and proof discrepancies were noted while formalizing the compiled LaTeX source (`AR_Index.tex`) of Arun J Manattu and Aparna Lakshmanan S, *Erdős Conjecture and $AR$-Labeling* (`arXiv:2502.19182v1`, 2025-02-26).

### 1. Complete Bipartite Classification: $K_{6,6}$ Is an $AR$-Graph, and $K_{7,7}$ Satisfies $ES(7) < m(K_{7,7})$

- **Source location**: `arXiv:2502.19182v1`, Section 3 (`AR_Index.tex`, lines 163–176, Theorem 5 and its proof).
- **Note**:
  1. Theorem 5 states that the only complete bipartite $AR$-graphs are $K_{1,1}, K_{1,2}, K_{2,2}, K_{2,3}, K_{2,4}, K_{3,3}, K_{3,4}, K_{4,4}, K_{4,5}$, and $K_{5,5}$, and the proof (line 167) states that $K_{6,6}$ can be ruled out by checking whether $\{1, 2, \dots, 36\}$ contains six pairwise disjoint $6$-element subsets with distinct subset sums. In fact, $K_{6,6}$ **is** an $AR$-graph: assigning the $36$ edge labels $\{1, \dots, 36\}$ across `(Fin 6) × (Fin 6)` via the matrix
     $$\begin{pmatrix}
     34 & 14 & 9 & 28 & 10 & 22 \\
     1 & 7 & 18 & 36 & 5 & 27 \\
     17 & 25 & 23 & 4 & 33 & 30 \\
     15 & 19 & 29 & 6 & 24 & 12 \\
     13 & 31 & 35 & 11 & 21 & 26 \\
     8 & 3 & 16 & 20 & 32 & 2
     \end{pmatrix}$$
     makes every row (left vertex of $K_{6,6}$) and every column (right vertex of $K_{6,6}$) have distinct subset sums.
  2. In the first two sentences of the proof (line 167), the bound $ES(n) > m n$ ($m \le n$) is used to rule out all remaining pairs $(m, n)$ besides $(3, 5), (4, 6), (5, 6)$, and $(6, 6)$. At $(m, n) = (7, 7)$, however, $ES(7) = 44 < 49 = 7 \cdot 7$, so $K_{7,7}$ is not eliminated by $ES(7) > m n$ alone; instead, each of the $7$ vertices in one partite set requires an incident edge label at least $ES(7) = 44$, which is impossible because $\{44, \dots, 49\}$ contains only $6$ labels and those edges are incident to distinct left vertices.
- **Lean witnesses and amended statement**:
  - `Papers.arxiv_2502_19182.isARGraph_completeBipartite_six_six` (`Papers/arxiv_2502_19182/CompleteBipartite.lean`) certifies on `completeBipartiteGraph (Fin 6) (Fin 6)` that $K_{6,6}$ is an $AR$-graph.
  - `Papers.arxiv_2502_19182.esSeq_seven_lt_card_edgeFinset_seven_seven` and `Papers.arxiv_2502_19182.not_isARGraph_completeBipartite_seven_seven` (`Papers/arxiv_2502_19182/CompleteBipartite.lean`) verify $ES(\Delta(K_{7,7})) = 44 < 49 = m(K_{7,7})$ and prove that $K_{7,7}$ is nevertheless not an $AR$-graph.
  - `Papers.arxiv_2502_19182.isARGraph_completeBipartite_iff` (`Papers/arxiv_2502_19182/CompleteBipartite.lean`) establishes the repaired biconditional for all $m, n \ge 1$: `completeBipartiteGraph (Fin m) (Fin n)` is an $AR$-graph if and only if $(\min(m, n), \max(m, n))$ belongs to $\{(1,1), (1,2), (2,2), (2,3), (2,4), (3,3), (3,4), (4,4), (4,5), (5,5), (6,6)\}$.

### 2. Boundary Equality $m(K_{2,2,2,2}) = ES(\Delta(K_{2,2,2,2}))$ in the Complete Multipartite Proof

- **Source location**: `arXiv:2502.19182v1`, Section 3 (`AR_Index.tex`, lines 178–183, Theorem 6 and its proof).
- **Note**: Theorem 6 (lines 178–180) characterizes complete multipartite $AR$-graphs with at least three partite sets of size at least $2$ as $K_{2,2,2}$ and $K_{2,2,3}$ (excluding complete bipartite graphs, which are classified separately in Theorem 5). The first sentence of the proof (line 182) states that $m(G) < ES(\Delta(G))$ holds for all such graphs except $K_{2,2,2}$, $K_{2,2,3}$, and $K_{3,3,3}$. For the four-partite graph $K_{2,2,2,2}$, however, $\Delta(K_{2,2,2,2}) = 6$ and $m(K_{2,2,2,2}) = \binom{4}{2} \cdot 2^2 = 24 = ES(6)$, so equality holds rather than strict inequality. The theorem conclusion itself is unaffected because all $8$ vertices of $K_{2,2,2,2}$ have degree $6$ and require an incident label $\ge 24$, whereas the sole label $24 \in \{1, \dots, 24\}$ is incident to only $2 < 8$ vertices.
- **Lean witnesses and theorem**: `Papers.arxiv_2502_19182.card_edgeFinset_completeMultipartite_four_twos_eq_esSeq`, `Papers.arxiv_2502_19182.not_isARGraph_completeMultipartite_four_twos`, and `Papers.arxiv_2502_19182.isARGraph_completeMultipartiteGraphFin_iff` (`Papers/arxiv_2502_19182/CompleteMultipartite.lean`).

## Source & Attribution

- **Title**: *Erdős Conjecture and $AR$-Labeling* (`Erd\H{o}s Conjecture and AR-Labeling`)
- **Author(s)**: Arun J Manattu and Aparna Lakshmanan S (Department of Mathematics, Cochin University of Science and Technology, Cochin - 682022, Kerala, India)
- **Copyright**: Copyright © 2025 Arun J Manattu, Aparna Lakshmanan S (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.19182 (`arXiv:2502.19182v1`, submitted 2025-02-26); arXiv `math.CO` (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2502_19182.lean` and `Papers/arxiv_2502_19182/*.lean`, together with this `README.md`, are an AI-generated mathematical formalization adapted from `arXiv:2502.19182v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalized definitions, lemmas, theorems, and corollaries are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproven conjecture assumptions. Erdős's subset-sum conjecture ($ES(n) > c \cdot 2^n$) is discussed as historical background in Section 2 of `arXiv:2502.19182v1`; all graph-labeling results in Section 3 rely only on properties of the extremal Erdős subset-sum sequence $ES(n)$ (`Nat.esSeq`), the Erdős–Moser variance bound, and certified initial values $ES(1), \dots, ES(7)$.

- **Additive background (`PaperLib.Combinatorics.Additive.{SumDistinct,SumDistinctBitmask}`)**:
  - Finite subsets with distinct subset sums (`Finset.HasDistinctSubsetSums`), equivalence with `AddDissociated` over abelian groups, the extremal threshold `Nat.esSeq` ($ES(n)$), the Erdős–Moser variance identity and quadratic lower bound $4^k - 1 \le 3 \sum_{a \in A} a^2$, bitwise subset-sum certifiers (`Nat.checkListSD`, `Nat.dfsPrim`, `Nat.dfsBddPrim`), and certified exact values $ES(1) = 1, ES(2) = 2, ES(3) = 4, ES(4) = 7, ES(5) = 13, ES(6) = 24, ES(7) = 44$.
- **Paper formalization (`namespace Papers.arxiv_2502_19182`)**:
  - Core $AR$-labeling definitions (`IsARVertex`, `IsARLabeling`, `IsKBoundedARLabeling`, `IsARGraph`, `arIndex`, `IsAlmostARGraph`), isomorphism invariance, and equivalence with the vertex-labeling formulation $g : V(G) \to S(\{1, \dots, m(G)\})$ (`isARGraph_iff_vertex`).
  - General $AR$-index bounds $ES(\Delta(G)) \le ARI(G) \le ES(m(G))$ (`arIndex_bounds`), exact star index $ARI(K_{1,n}) = ES(n)$ and non-$AR$ characterization for $n > 2$ (`arIndex_completeBipartite_star`, `arIndex_starGraph`), induced-subgraph embedding of every finite graph into an $AR$-graph (`exists_isARGraph_induced_subgraph`), non-hereditarity and non-characterizability by forbidden induced subgraphs (`not_vertexHereditary_isARGraph`, `not_exists_forbidden_induced_subgraph_isARGraph`), and the degree-$3$ vertex criterion (`isARVertex_triple_iff`, `isARVertex_triple_of_lt`).
  - Symmetric bistars $B_{n,n}$ (`SimpleGraph.doubleStar n n`): $AR$-graph iff $n \le 2$ (`isARGraph_doubleStar_self_iff`), and $ARI(B_{3,3}) = 8 = m(B_{3,3}) + 1$ (`isAlmostARGraph_doubleStar_three`).
  - Complete graphs $K_n$ (`completeGraph (Fin n)` and `completeGraph V`): $AR$-graph iff $n \le 5$ (`isARGraph_completeGraph_iff`, `isARGraph_completeGraph_iff_card`).
  - Complete bipartite graphs $K_{m,n}$ (`completeBipartiteGraph (Fin m) (Fin n)`): explicit $AR$-labeling of $K_{6,6}$ (`isARGraph_completeBipartite_six_six`) and repaired classification of all $11$ unordered positive complete bipartite $AR$-graph pairs (`isARGraph_completeBipartite_iff`).
  - Complete multipartite graphs (`SimpleGraph.completeMultipartiteGraphFin p`): among complete multipartite graphs with $t \ge 3$ parts of size $\ge 2$, only $K_{2,2,2}$ and $K_{2,2,3}$ (up to part permutation) are $AR$-graphs (`isARGraph_completeMultipartiteGraphFin_iff`).
  - Wheel graphs $W_n$ (`SimpleGraph.wheelGraph (n - 1)`): $ARI(W_n) = ES(n - 1)$ for all $n > 5$ (`arIndex_wheelGraph_pred`), and $W_4, W_5$ are the only $AR$-wheels (`isARGraph_wheelGraph_pred_iff`).

## Section-to-Module Mapping

| Paper Section (`arXiv:2502.19182v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv_2502_19182.lean` | Re-exports all six paper modules below |
| §1 Introduction (edge & vertex $AR$-labelings) & §3 Definition ($AR$-Index of $G$) | `Papers/arxiv_2502_19182/Defs.lean` | `IsARVertex`, `IsARLabeling`, `IsKBoundedARLabeling`, `IsARGraph`, `arIndex`, `IsAlmostARGraph`, `IsARVertexLabeling`, `isARGraph_iff_vertex` |
| §3 General bounds (Theorem 1), star corollary, induced-subgraph theorem & corollary (Theorem 2), degree-3 lemma (Lemma 1) | `Papers/arxiv_2502_19182/Bounds.lean` | `arIndex_bounds`, `arIndex_completeBipartite_star`, `isARGraph_completeBipartite_star_iff`, `arIndex_starGraph`, `exists_isARGraph_induced_subgraph`, `not_vertexHereditary_isARGraph`, `not_exists_forbidden_induced_subgraph_isARGraph`, `isARVertex_triple_iff`, `isARVertex_triple_of_lt` |
| §3 Symmetric bistars $B_{n,n}$ (Theorem 3) & complete graphs $K_n$ (Theorem 4) | `Papers/arxiv_2502_19182/BistarsAndComplete.lean` | `isARGraph_doubleStar_self_iff`, `arIndex_doubleStar_three`, `isAlmostARGraph_doubleStar_three`, `isARGraph_completeGraph_iff`, `isARGraph_completeGraph_iff_card` |
| §3 Complete bipartite graphs $K_{m,n}$ (Theorem 5) | `Papers/arxiv_2502_19182/CompleteBipartite.lean` | `isARGraph_completeBipartite_six_six`, `not_isARGraph_completeBipartite_three_five`, `not_isARGraph_completeBipartite_four_six`, `not_isARGraph_completeBipartite_five_six`, `not_isARGraph_completeBipartite_seven_seven`, `isARGraph_completeBipartite_iff` |
| §3 Complete multipartite graphs (Theorem 6) | `Papers/arxiv_2502_19182/CompleteMultipartite.lean` | `isARGraph_completeMultipartite_two_two_two`, `isARGraph_completeMultipartite_two_two_three`, `not_isARGraph_completeMultipartite_three_three_three`, `not_isARGraph_completeMultipartite_four_twos`, `isARGraph_completeMultipartiteGraphFin_iff` |
| §3 Wheel graphs $W_n$ (Theorem 7) & $AR$-wheel corollary | `Papers/arxiv_2502_19182/Wheels.lean` | `arIndex_wheelGraph`, `arIndex_wheelGraph_pred`, `isARGraph_wheelGraph_iff`, `isARGraph_wheelGraph_pred_iff` |

See `## Formalization Notes` for statement discrepancies and formalization notes on `arXiv:2502.19182v1`.
