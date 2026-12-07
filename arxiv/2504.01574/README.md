# Cutwidth Bounds via Vertex Partitions (`arXiv:2504.01574`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Antoine Amarilli and Benoît Groz, *Cutwidth Bounds via Vertex Partitions* (`arXiv:2504.01574`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Cutwidth Bounds via Vertex Partitions*
- **Author(s)**: Antoine Amarilli, Benoît Groz
- **Copyright**: Copyright © 2025 Antoine Amarilli, Benoît Groz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.01574 (`arXiv:2504.01574`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Given a finite loopless undirected multigraph $G = (V, E)$ and a vertex partition $P$ of $V$, let $x$ be the cutwidth of the quotient multigraph $G / P$ and let $y$ be an upper bound on the cutwidth of every subgraph induced by a class of $P$. This package formalizes every result in `arXiv:2504.01574`:

1. **Multiedge-subdivision invariance** (Proposition 2.1): replacing $m$ parallel occurrences of an edge $\{u, v\}$ by $m$ length-$2$ paths through a fresh vertex preserves cutwidth.
2. **Upper bounds via vertex partitions** (Section 3): a simple compatible ordering gives $\mathrm{cw}(G) \le 2x + y$; choosing each class's orientation (either $<_C$ or its reverse $>_C$) via Claim 3.2 yields the tight bound $\mathrm{cw}(G) \le 1.5x + y$ (Theorem 3.1), specializing immediately to the strongly connected component (SCC) condensation multigraph of any directed multigraph (Corollary).
3. **Tightness of $1.5x + y$** (Section 4): for every even $x \ge 2$ and integer $y \ge 1.5x$, an explicit simple oriented directed graph $H$ (constructed from the 5-vertex multigraph $G$ of Claim 4.2 via full edge subdivision and orientation) has condensation cutwidth $x$, maximum SCC cutwidth $y$, and overall cutwidth $1.5x + y$ (Proposition 4.1, including the Figure 2 example at $x = 2, y = 3$ with cutwidth $6 > x + y = 5$).
4. **No lower bound from condensation cutwidth** (Proposition 4.3): while every SCC cutwidth is bounded above by $\mathrm{cw}(G)$, for every $n \ge 3$ the two-cycle ladder graph $G_n$ has condensation cutwidth $n$, every SCC of cutwidth $2$, and overall cutwidth at most $5$.

## Module Structure

- [Papers/arxiv_2504_01574.lean](Papers/arxiv_2504_01574/): umbrella re-export.
- [Defs.lean](Papers/arxiv_2504_01574/Defs.lean): loopless undirected and directed multigraphs (`UndirectedMultigraph`, `DirectedMultigraph`, with bridges to Mathlib's `SimpleGraph` and `Digraph`), cuts, linear orderings, `orderCutwidth`, `cutwidth`, vertex partitions (`Finpartition`), quotient multigraphs, directed reachability, SCCs, and acyclic condensation multigraphs.
- [Subdivision.lean](Papers/arxiv_2504_01574/Subdivision.lean): multiedge-subdivision invariance (`prp:subdiv`) and full edge-by-edge subdivision into simple undirected graphs.
- [UpperBound.lean](Papers/arxiv_2504_01574/UpperBound.lean): simple $2x + y$ bound, orientation-choice lemma (`clm:choice`), main $1.5x + y$ upper bound (`thm:upper`), and SCC condensation corollary.
- [LowerBound.lean](Papers/arxiv_2504_01574/LowerBound.lean): 5-vertex lower-bound multigraph $G$ and 4-vertex reduction $K$ (`clm:cwlow`), directed graph family $H$ (`prp:lower-bound-condensation`), and the Figure 2 example.
- [NoLowerBound.lean](Papers/arxiv_2504_01574/NoLowerBound.lean): undirected $n$-cycle cutwidth, two-cycle ladder family $G_n$ (`prp:nolow`), and concrete unconditional non-degenerate witnesses.

## Main Results

All public declarations live in `namespace Papers.arxiv_2504_01574`.

| Paper item (`main.tex`) | Lean declaration(s) | Statement summary |
| :--- | :--- | :--- |
| Proposition (`prp:subdiv`, `main.tex:309-313`) | `cutwidth_subdivide_eq`, `cutwidth_fullSubdivision_eq` | Multiedge-subdivision and full edge subdivision preserve cutwidth |
| Simple bound (`main.tex:492-534`) | `cutwidth_le_two_mul_add_of_partition` | $\mathrm{cw}(G) \le 2x + y$ for any vertex partition $P$ |
| Claim (`clm:choice`, `main.tex:586-599`) | `exists_orientation_external_cut_le` | Either $<_C$ or its reverse bounds external crossing edges by $1.5x$ |
| Theorem (`thm:upper`, `main.tex:459-468`) | `two_mul_cutwidth_le_of_partition`, `cutwidth_le_of_partition`, `cutwidth_le_of_partition_real`, `cutwidth_le_div_two_add_of_partition` | $\mathrm{cw}(G) \le 1.5x + y$ (integer, rational, real, and floor forms) |
| Corollary (`main.tex:474-478`) | `two_mul_cutwidth_le_of_condensation`, `cutwidth_le_of_condensation`, `cutwidth_le_of_condensation_real` | $\mathrm{cw}(D) \le 1.5x + y$ via SCCs and condensation multigraph |
| Claim (`clm:cwlow`, `main.tex:864-867`) | `cutwidth_lowerMultigraph`, `cutwidth_quotient_lowerMultigraph`, `cutwidth_induce_mid_lowerMultigraph` | $\mathrm{cw}(G) = \min(1.5x + y, \max(2y, x))$ for 5-vertex $G$ with $x = 2k$ |
| Proposition (`prp:lower-bound-condensation`, `main.tex:834-840`) | `exists_digraph_lower_bound_condensation`, `figure_two_example` | Simple oriented digraph $H$ with $\mathrm{cw}(H') = x$, $\max\mathrm{cw}(\mathrm{SCC}) = y$, $\mathrm{cw}(H) = 1.5x + y$ |
| Subgraph monotonicity (`main.tex:1072-1075`) | `UndirectedMultigraph.cutwidth_mono`, `DirectedMultigraph.cutwidth_induce_le`, `DirectedMultigraph.maxSccCutwidth_le_cutwidth` | Every SCC has cutwidth at most $\mathrm{cw}(D)$ |
| Proposition (`prp:nolow`, `main.tex:1078-1083`) | `exists_digraph_condensation_cutwidth_unbounded`, `cutwidth_undirectedCycle`, `cutwidth_condensation_twoCycleLadderGraph`, `maxSccCutwidth_twoCycleLadderGraph`, `cutwidth_twoCycleLadderGraph_le_five` | Simple oriented digraph $G_n$ ($n \ge 3$) with $\mathrm{cw}(G_n') = n$, all SCCs of cutwidth $2$, and $\mathrm{cw}(G_n) \le 5$ |

## Mathematical Conventions

- **Multigraphs**: Undirected multigraphs are modeled directly as loopless multisets over `Sym2 V` (`UndirectedMultigraph V`) and directed multigraphs as loopless multisets over `V × V` (`DirectedMultigraph V`), matching Section 2 (`main.tex:211-240`). Simple multigraphs (`edges.Nodup`) correspond canonically to Mathlib's `SimpleGraph` and irreflexive `Digraph` (`ofSimpleGraph`, `ofDigraph`, `toDigraph`, `ofDigraph_toDigraph`).
- **Vertex partitions and quotients**: Finite vertex partitions are represented by Mathlib's `Finpartition (Finset.univ : Finset V)`. In both undirected and directed quotient multigraphs `G / P`, edges whose endpoints lie in the same class are omitted so that quotients remain loopless and the SCC condensation multigraph is a DAG (`DirectedMultigraph.condensation_isAcyclic`).
- **Upper-bound hypotheses**: Theorem 3.1 and its SCC corollary assume `(G.quotient P).cutwidth ≤ x` (slightly generalizing `= x`) and state the $1.5x + y$ bound in exact rational (`ℚ`), real (`ℝ`), division-free natural (`2 * cw ≤ 3 * x + 2 * y`), and natural floor (`cw ≤ 3 * x / 2 + y`) forms.
