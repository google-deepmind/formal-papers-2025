# Graphs with Given Automorphism Group and Large Clique Number

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Graphs with given automorphism group and large clique number*
- **Author(s)**: John Haslegrave
- **Copyright**: Copyright © 2025 John Haslegrave (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.09779 (`arXiv:2501.09779v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, propositions, corollaries, and chromatic/surface-genus consequences of `main.tex` (`arXiv:2501.09779`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), zero `sorry`s, and zero extra axioms:

- **Proposition 1**: For any finite non-complete simple graph $G$, the clique-doubled graph $G'$ (`cliqueDouble G` on $V \oplus V$) is connected, non-complete, has strictly larger clique number (at least $|V|$), and satisfies $\mathrm{Aut}(G') \cong \mathrm{Aut}(G)$.
- **Iterated clique doubling, chromatic number, and surface genus**: Iterating `cliqueDouble` yields connected finite graphs with prescribed automorphism group, minimum degree at least $2$, quadratic edge density $(2^s |V|)^2 \le 2 |E|$, and arbitrarily large clique number, chromatic number, orientable combinatorial genus (`graphGenus`), orientable/nonorientable surface genus (`orientableGenus`, `nonorientableGenus`), and genus $\Phi.\mathrm{genus}$ for every closed 2-cell surface embedding $\Phi$.
- **Corollary 2 (finite and arbitrary-cardinality)**: For any simple graph $G$ and any $k \in \mathbb{N}$, there exists a connected graph $H$ with $\mathrm{Aut}(H) \cong \mathrm{Aut}(G)$, containing a $k$-clique (and hence clique number $\ge k$ in the finite case), and chromatic number $\ge k$. For finite graphs, complete graphs $K_n$ are handled via $K_n^c$ ($n \ge 2$) and the $6$-vertex path $P_6$ with chord $\{1,3\}$ ($n \le 1$), preserving finiteness and yielding unbounded chromatic number and surface genus. An explicit well-ordered Cayley–anchor–clique construction extends Corollary 2 and group realization to arbitrary (possibly infinite) graphs and groups.
- **Frucht consequence**: Every finite group $\Gamma$ is realized as the automorphism group of connected finite graphs with arbitrarily large clique number, chromatic number, and surface genus; likewise every arbitrary group $\Gamma$ is realized as the automorphism group of a connected graph containing a $k$-clique and having chromatic number $\ge k$.

## Module Structure

| Module / File | Paper Correspondence | Key Formalized Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2501_09779.lean`](Papers/arxiv_2501_09779/) | Umbrella re-export | Re-exports `ArbitraryGroup`, `CliqueDouble`, `Main` |
| [`Papers/arxiv_2501_09779/CliqueDouble.lean`](Papers/arxiv_2501_09779/CliqueDouble.lean) | Proposition 1 (`\label{prop}`, line 20) & genus/chromatic growth | `cliqueDouble`, `iteratedCliqueDouble`, `cliqueDouble_connected`, `cliqueDouble_ne_top`, `cliqueNum_lt_cliqueNum_cliqueDouble`, `cliqueDoubleAutMulEquiv`, `proposition_one`, `card_edgeSet_add_six_le_of_surfaceEmbedding`, `exists_iteratedCliqueDouble_all_ge` |
| [`Papers/arxiv_2501_09779/Main.lean`](Papers/arxiv_2501_09779/Main.lean) | Corollary 2 (finite, lines 25–27), Frucht & genus bounds (lines 16, 19, 29) | `pathSixChord`, `pathSixChordIsoRigidSix`, `pathSixChord_aut_subsingleton`, `exists_connected_cliqueNum_ge_and_autEquiv`, `exists_connected_chromatic_and_genus_ge_of_graph`, `exists_connected_cliqueNum_ge_of_finite_group`, `exists_connected_chromatic_and_genus_ge_of_finite_group`, concrete witnesses |
| [`Papers/arxiv_2501_09779/ArbitraryGroup.lean`](Papers/arxiv_2501_09779/ArbitraryGroup.lean) | Arbitrary-cardinality extension of Corollary 2 & group realization | `AnchorCliqueVert`, `anchorCliqueGraph`, `anchorCliqueGraph_connected`, `isNClique_clique_anchorCliqueGraph`, `anchorCliqueAutMulEquiv`, `exists_connected_clique_ge_of_group`, `exists_connected_clique_ge_and_autEquiv_of_graph`, `witness_perm_nat_clique_ge` |

## Source Notes

- In `main.tex` line 23 (the closing clause of the proof of Proposition 1), the printed source reads `$\aut( G ')\cong\aut( G ')$`, an obvious typographical slip for `$\aut( G ')\cong\aut( G )$` matching the statement of Proposition 1 (line 20). The mathematical claim and proof are unaffected.
- See `## Formalization Notes` (`None.`).
