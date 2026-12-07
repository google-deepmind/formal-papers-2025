# Formalization of arXiv:2512.08554

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Paper**: *Extended formulations for induced tree and path polytopes of chordal graphs*  
**Author**: Alexandre Dupont-Bouillard  
**Source**: `arXiv:2512.08554` (https://arxiv.org/abs/2512.08554)

## Scope Summary

This package formalizes the sound results of Alexandre Dupont-Bouillard's preprint `arXiv:2512.08554` in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with formal refutations of Theorem 2.16 and the `(x, y)`-space bound of Corollary 2.17:

- **Section 1 (Induced trees of chordal graphs)**: Hilbert basis of the induced tree cone (Theorem 1.1), Integer Decomposition Property (Corollary 1.2), binary characterization of $\mathcal{T}(G)$ (Theorem 1.3), equality with the induced tree polytope and sharp $O(|V|^2)$ system size plus $K_n$ counterexample to $O(|V||\mathcal{K}|)$ (Corollary 1.4), $C_4$ unboundedness remark, and unconditional multi-tape Turing machine polynomial-time membership `MaxWeightedInducedTreeChordal ∈ P` (Corollary 1.5).
- **Section 2 (Induced paths of chordal graphs)**: closure of chordal graphs under edge contraction (Lemma 2.1), chordal path union property (Claim 2.2), validity of the path-cone inequalities (Observation 2.3), technical decomposition lemmas (Lemmas 2.5–2.10, including the sharp $\Delta_{uv} = 0$ repair and counterexample for Lemma 2.7), Hilbert basis of the induced path cone (Theorem 2.11 / Conjecture 2.4), IDP (Corollary 2.12), binary characterization and equality with $\mathcal{P}(G)$ (Theorem 2.13, Corollary 2.14), full facet characterization of the path-cone inequalities (Theorem 2.15), Figure 6 orbit-defining non-facet example, formal refutation of Theorem 2.16 and `(x, y)`-space Corollary 2.17, and unconditional multi-tape Turing machine polynomial-time membership `MaxWeightedInducedPathChordal ∈ P` (Corollary 2.18).
- **Non-vacuity witnesses**: Concrete finite-graph witnesses (`diamondGraph`, `splitCounterexampleGraph 4`, `clawWeightedInstance`) verify joint satisfiability of hypotheses across all headline theorems without degenerate or empty structures.

## Source & Attribution

- **Title**: *Extended formulations for induced tree and path polytopes of chordal graphs*
- **Author(s)**: Alexandre Dupont-Bouillard
- **Copyright**: Copyright © 2025 Alexandre Dupont-Bouillard (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.08554 (`arXiv:2512.08554`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

1. **Corollary 1.4 (`main.tex:429-431`, `arXiv:2512.08554`) — system-size bound $O(|V||\mathcal{K}|)$ vs. $O(|V|^2)$**:
   The preprint states that $\mathcal{T}(G)$ is described by a linear system of size $O(|V||\mathcal{K}|)$, where $\mathcal{K}$ is the set of maximal cliques of $G$. The number of non-trivial clique inequalities (1) is indeed bounded by $|V||\mathcal{K}| \le |V|^2$ (`treeCone_nonTrivialInequalities_card_le`, `treeCone_nonTrivialInequalities_card_le_sq`), and $\mathcal{T}(G)$ admits a linear description of size $O(|V|^2)$ (`treePolytopeSystem_exists_quadratic_linearSystem_of_isChordal`). However, the complete graph $K_n$ is chordal with $|\mathcal{K}| = 1$ (so $|V||\mathcal{K}| = n$), while the induced tree polytope of $K_n$ has dimension $n + \binom{n}{2} - 1$ and requires at least $\binom{n}{2} + 1$ inequalities in any linear description (the non-negativity constraints $y_e \ge 0$ alone already number $\binom{n}{2}$). This is proved in `Papers.arxiv_2512_08554.refute_treePolytope_linearSystem_O_V_K`.

2. **Lemma 2.7 (`lem:psiuI1complete`, `main.tex:640-641`, `arXiv:2512.08554`) — missing $\Delta_{uv} = 0$ disjunct**:
   Lemma 2.7 states that under the minimality conditions (i)–(iii) of Section 2.1, every path in $\Psi_u$ is complete to every path in $\Psi_{I_1}^u$. When $\Delta_{uv} = 0$, the edge-reduction step that drives the contradiction does not apply: on the 3-vertex chordal path graph $P_3$ ($0\text{--}1\text{--}2$), an explicit minimal decomposition satisfies conditions (i)–(iii) with $\Delta_{uv} = 0$ while $\Psi_u$ and $\Psi_{I_1}^u$ are non-empty and not complete to each other (`Papers.arxiv_2512_08554.lemma_psiuI1complete_counterexample`). Adding the disjunct $\Delta_{uv} = 0$ yields the sharp statement `Papers.arxiv_2512_08554.delta_eq_zero_or_psiI1_complete`, which discharges every use of Lemma 2.7 in the proof of Theorem 2.11 (`hilbertBasis_pathCone`).

3. **Theorem 2.16 (`the:polyorbit`, `main.tex:885-902`, `arXiv:2512.08554`) and Corollary 2.17 (`cor:polyinducedpath`, `main.tex:906-908`) — exponential number of facet-defining orbit-defining inequalities**:
   Theorem 2.16 (`main.tex:885`) claimed that for every chordal graph $G$, the set of non-dominated inequalities (6) has size $O(|V|^2)$, and Corollary 2.17 (`main.tex:906`) claimed an $O(|V|^2)$-size formulation in the $(x, y)$ space of $\mathcal{P}(G)$. In the proof of Theorem 2.16, the auxiliary graph $H$ obtained from $G[N(w)]$ by adding a clique $W$ of true twins (`main.tex:890`) has maximal cliques in exact bijection with the orbit-defining cliques of $G[N(w)]$ (`Papers.arxiv_2512_08554.orbitDefiningClique_equiv_auxGraph_maximalClique`). However, the claim (`main.tex:894`) that placing a PEO of $G[N(w)]$ before $W$ yields a PEO of $H$ fails whenever $G[N(w)]$ contains an induced $P_4$: on the 5-vertex chordal fan graph `fanGraph4`, $H$ contains an induced 4-cycle and is not chordal (`Papers.arxiv_2512_08554.auxGraph_fanGraph4_not_isChordal`). More strongly, for every $k \ge 3$, the $(2k+1)$-vertex chordal split graph `splitCounterexampleGraph k` (a universal vertex $w$, a $k$-clique $Q$, an independent set $S$ of size $k$, and all edges between $Q$ and $S$ except a perfect matching; standing-hypothesis non-vacuity witnessed at $k = 3$ by `Papers.arxiv_2512_08554.splitCounterexampleGraph_three_witness`) has at least $\sum_{r=3}^k \binom{k}{r} = 2^k - 1 - k - \binom{k}{2}$ distinct facet-defining (and orbit-defining) inequalities at $w$ (`Papers.arxiv_2512_08554.splitCounterexampleGraph_facet_count_ge`). Consequently, under all standing hypotheses on standard Lean axioms, neither Theorem 2.16 (`Papers.arxiv_2512_08554.refute_polyorbit_polynomial_bound`, `Papers.arxiv_2512_08554.refute_polyorbit_quadratic_bound`) nor the $(x, y)$-space formulation of Corollary 2.17 (`Papers.arxiv_2512_08554.refute_pathPolytope_xy_space_polynomial_size`, `Papers.arxiv_2512_08554.refute_pathPolytope_xy_space_quadratic_size`) holds for any polynomial or quadratic bound.

   Downstream results not formalized (depend on Theorem 2.16): Corollary 2.17 (`cor:polyinducedpath`, `main.tex:906`) for arbitrary-extra-variables extended formulations.

   Note that **Corollary 2.18** (`main.tex:910-912`, polynomial-time solvability of maximum-weight induced path on chordal graphs) is true independently of Theorem 2.16 and Corollary 2.17, and is proved unconditionally via dynamic programming on a chordal elimination forest (`Papers.arxiv_2512_08554.maxWeightedInducedPathChordal_mem_P`).

4. **Section 1.2 boundedness observation on $C_4$ (`main.tex:408-422`)**:
   In `TreeSizeAndRemarks.lean`, we record the complementary observation `cycleGraph4_treePolytopeSystem_unbounded_and_binary_extremePoints`: for the 4-cycle $C_4$, $\mathcal{T}(C_4) = \mathcal{P}(C_4)$ is unbounded (hence not a binary polytope), even though all of its extreme points are binary.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Core graph, polyhedral, Hilbert basis, IDP, binary polytope, tree/path cone and polytope, orbit-defining clique, and edge contraction definitions |
| `PolyhedralTools.lean` | Polyhedral cones, Farkas/Minkowski-Weyl tools, affine dimension, facet equivalence, and IDP transfer from Hilbert bases |
| `InducedTrees.lean` | Theorem 1.1 (`hilbertBasis_treeCone`), Corollary 1.2 (`hasIDP_inducedTreePolytope`), Theorem 1.3 (`isChordal_iff_isBinaryPolytope_treePolytopeSystem`), Corollary 1.4 equality |
| `TreeSizeAndRemarks.lean` | Corollary 1.4 inequality count & $O(|V|^2)$ system size, $K_n$ refutation of $O(|V|\|\mathcal{K}\|)$, and $C_4$ unboundedness remark |
| `ChordalContraction.lean` | Lemma 2.1 (`isChordal_contractEdges`) |
| `ChordalPathPrelims.lean` | Claim 2.2 (`adj_or_isInducedPath_union`), Observation 2.3 (`extIncidence_mem_pathCone`), and induced-path decomposition API |
| `ChordalPathLemmas.lean` | Lemmas 2.5–2.10, including Lemma 2.7 counterexample and sharp $\Delta_{uv} = 0$ repair |
| `ChordalPaths.lean` | Theorem 2.11 / Conjecture 2.4 (`hilbertBasis_pathCone`) |
| `InducedPathsPolytope.lean` | Corollary 2.12 (`hasIDP_inducedPathPolytope`), Theorem 2.13 (`isChordal_iff_isBinaryPolytope_pathPolytopeSystem`), Corollary 2.14, affine dimension of $\mathcal{P}(G)$ |
| `InducedPathsFacets.lean` | Theorem 2.15 (`pathInequality_isFacet_iff_pathPolytopeSystem`, `pathInequality_isFacet_iff_inducedPathPolytope`) |
| `InducedPathsRefutation.lean` | Auxiliary graph $H$ bijection, `fanGraph4` non-chordality, split-graph family, formal refutations of Theorem 2.16 and $(x, y)$-space Corollary 2.17, Figure 6 example |
| `ChordalPEO.lean` | `WeightedGraphInstance`, `encWeightedGraph`, decision languages `MaxWeightedInducedTreeChordal` and `MaxWeightedInducedPathChordal`, greedy PEO finder `findPEO`, reindexing |
| `ChordalElimForest.lean` | Chordal elimination forest, minimal-separator decomposition, tree/path characterization across child subtrees |
| `ChordalTreeDP.lean` | Bottom-up dynamic program `maxWeightInducedTreeOpt` and exactness specification (`maxWeightInducedTreeOpt_spec`) |
| `ChordalPathOpt.lean` | Path DP option-table primitives, `degIn`, and `PathDPInv` invariant |
| `ChordalPathFold.lean` | Correctness of single-interface and pair-interface child folds (`pathFoldSingle_spec`, `pathFoldPair_spec`) |
| `ChordalPathDP.lean` | Bottom-up path DP `maxWeightInducedPathOpt` and exactness specification (`maxWeightInducedPathOpt_spec`) |
| `PolyTimeTree.lean` | Multi-tape TM `ComputableInPolyTime` for PEO, reindexing, and `maxWeightInducedTreeOpt`; Corollary 1.5 (`maxWeightedInducedTreeChordal_mem_P`) |
| `PolyTimePath.lean` | Multi-tape TM `ComputableInPolyTime` for `maxWeightInducedPathOpt`; Corollary 2.18 (`maxWeightedInducedPathChordal_mem_P`) |
| `NonVacuityWitnesses.lean` | Unconditional non-degenerate witnesses on `diamondGraph`, `splitCounterexampleGraph 4`, and `clawWeightedInstance` |

## Fidelity Mapping

| Paper Item | Source Location | Status | Lean Declaration (`Papers.arxiv_2512_08554.*`) | Module | Notes |
| :--- | :--- | :--- | :--- | :--- | :--- |
| Definitions (cones, polytopes, IDP, Hilbert basis, contraction) | `main.tex:165-240` | Formalized | `IsInducedTree`, `IsInducedPath`, `treeCone`, `treePolytopeSystem`, `inducedTreePolytope`, `pathCone`, `pathPolytopeSystem`, `inducedPathPolytope`, `IsHilbertBasisOf`, `HasIDP`, `IsBinaryPolytope`, `contractEdges` | `Defs.lean` | Canonical `Mathlib` / `TauCeti` / `PaperLib` carriers |
| Theorem 1.1 (`the:Hilbertbasistree`) | `main.tex:298-355` | Proved | `hilbertBasis_treeCone` | `InducedTrees.lean` | Unconditional on all finite chordal graphs |
| Corollary 1.2 (`the:IDPtree`) | `main.tex:361-363` | Proved | `hasIDP_inducedTreePolytope` | `InducedTrees.lean` | Derived via `hasIDP_convexHull_of_hilbertBasis` |
| Theorem 1.3 (`the:inducedPathChordal`) | `main.tex:408-422` | Proved | `isChordal_iff_isBinaryPolytope_treePolytopeSystem` | `InducedTrees.lean` | Full `↔` characterization; see also `cycleGraph4_treePolytopeSystem_unbounded_and_binary_extremePoints` |
| Corollary 1.4 (equality + size) | `main.tex:429-431` | Proved (with size-bound note) | `inducedTreePolytope_eq_treePolytopeSystem_iff`, `treeCone_nonTrivialInequalities_card_le`, `treePolytopeSystem_exists_quadratic_linearSystem_of_isChordal`, `refute_treePolytope_linearSystem_O_V_K` | `InducedTrees.lean`, `TreeSizeAndRemarks.lean` | Exact `↔` + $O(|V|^2)$ system; $K_n$ refutes $O(|V|\|\mathcal{K}\|)$ |
| Corollary 1.5 (`cor:inducedpathchordal`) | `main.tex:435-437` | Proved | `maxWeightedInducedTreeChordal_mem_P`, `computableInPolyTime_maxWeightInducedTreeOpt` | `PolyTimeTree.lean` | Multi-tape TM `∈ P encWeightedGraph` |
| Lemma 2.1 (`lemma:chordalcontract`) | `main.tex:453-455` | Proved | `isChordal_contractEdges` | `ChordalContraction.lean` | Arbitrary vertex type and contracted edge set $F$ |
| Claim 2.2 (`claim:adjacentorinducepaths`) | `main.tex:460-470` | Proved | `adj_or_isInducedPath_union` | `ChordalPathPrelims.lean` | Union of two induced paths meeting at an extremity |
| Observation 2.3 (`obs:belongcpg`) | `main.tex:523-525` | Proved | `extIncidence_mem_pathCone` | `ChordalPathPrelims.lean` | Validity of inequalities (6)–(8) |
| Conjecture 2.4 (`conj:hbPath`) / Theorem 2.11 (`the:Hilbertbasisinducedpath`) | `main.tex:537-539`, `683-781` | Proved | `hilbertBasis_pathCone` | `ChordalPaths.lean` | Unconditional on all finite chordal graphs |
| Lemma 2.5 (`lem:psiuemptyR`) | `main.tex:620-622` | Proved | `delta_eq_zero_or_psiU_empty` | `ChordalPathLemmas.lean` | Sharp $\Delta_{uv} = 0$ disjunct |
| Lemma 2.6 (`lem:psiuI1nonempty`) | `main.tex:632-634` | Proved | `delta_eq_zero_or_psiI1_nonempty` | `ChordalPathLemmas.lean` | Sharp $\Delta_{uv} = 0$ disjunct |
| Lemma 2.7 (`lem:psiuI1complete`) | `main.tex:640-641` | Repaired + Counterexample | `lemma_psiuI1complete_counterexample`, `delta_eq_zero_or_psiI1_complete` | `ChordalPathLemmas.lean` | $P_3$ counterexample at $\Delta_{uv} = 0$; sharp repair proved |
| Lemma 2.8 (`lem:lambdauvzero`) | `main.tex:650-652` | Proved | `delta_eq_zero_or_lambda_uv_zero` | `ChordalPathLemmas.lean` | Sharp $\Delta_{uv} = 0$ disjunct |
| Lemma 2.9 (`main.tex:661`) | `main.tex:661-663` | Proved | `delta_eq_zero_or_K2u_nonempty` | `ChordalPathLemmas.lean` | Sharp $\Delta_{uv} = 0$ disjunct |
| Lemma 2.10 (`lem:psiuvcomplete`) | `main.tex:672-674` | Proved | `delta_eq_zero_or_psiUV_complete` | `ChordalPathLemmas.lean` | Sharp $\Delta_{uv} = 0$ disjunct |
| Corollary 2.12 (`cor:inducedpathidp`) | `main.tex:787-789` | Proved | `hasIDP_inducedPathPolytope`, `hasIDP_inducedPathCone` | `InducedPathsPolytope.lean` | Derived from `hilbertBasis_pathCone` |
| Theorem 2.13 (`the:inducedpathchordalinteger`) | `main.tex:797-799` | Proved | `isChordal_iff_isBinaryPolytope_pathPolytopeSystem` | `InducedPathsPolytope.lean` | Full `↔` characterization |
| Corollary 2.14 (`main.tex:810`) | `main.tex:810-812` | Proved | `inducedPathPolytope_eq_pathPolytopeSystem_iff` | `InducedPathsPolytope.lean` | Exact `↔` characterization |
| Theorem 2.15 (`the:facetorbit`) | `main.tex:816-871` | Proved | `pathInequality_isFacet_iff_pathPolytopeSystem`, `pathInequality_isFacet_iff_inducedPathPolytope` | `InducedPathsFacets.lean` | Exact facet characterization via non-bipartite complement components |
| Theorem 2.16 (`the:polyorbit`) | `main.tex:885-902` | **Refuted** | `refute_polyorbit_polynomial_bound`, `refute_polyorbit_quadratic_bound`, `auxGraph_fanGraph4_not_isChordal`, `orbitDefiningClique_equiv_auxGraph_maximalClique`, `splitCounterexampleGraph_three_witness` | `InducedPathsRefutation.lean` | Exponentially many facet-defining orbit-defining cliques on split graphs |
| Corollary 2.17 (`cor:polyinducedpath`) | `main.tex:906-908` | **Refuted in $(x,y)$-space; general EF omitted** | `refute_pathPolytope_xy_space_polynomial_size`, `refute_pathPolytope_xy_space_quadratic_size` | `InducedPathsRefutation.lean` | Arbitrary-extra-variable EF omitted (depends on refuted Theorem 2.16) |
| Corollary 2.18 (`main.tex:910-912`) | `main.tex:910-912` | Proved | `maxWeightedInducedPathChordal_mem_P`, `computableInPolyTime_maxWeightInducedPathOpt` | `PolyTimePath.lean` | Multi-tape TM `∈ P encWeightedGraph`, independent of Theorem 2.16 |
| Figure 6 (`fig:orbitnotfacet`) | `main.tex:915-951` | Proved | `figure6Graph_isChordal`, `figure6_orbitDefining_not_facet` | `InducedPathsRefutation.lean` | Orbit-defining clique whose inequality is not facet-defining |
| Non-vacuity witnesses | — | Proved | `diamondGraph_polytope_witness`, `diamondGraph_contraction_witness`, `diamondGraph_path_union_witness`, `theorem215_nonempty_clique_facet_witness`, `claw_corollaries_15_218_witness` | `NonVacuityWitnesses.lean` | Concrete non-degenerate witnesses on `Fin 4` and `Fin 9` |

## Upstream Dependencies Reused

- **`Mathlib`**: `SimpleGraph`, `SimpleGraph.IsTree`, `SimpleGraph.Connected`, `SimpleGraph.IsClique`, `SimpleGraph.quotientGraph`, `convexHull`, `Set.extremePoints`, `AffineIndependent`, `Matrix.mulVec`, `Finset`, `Fintype`, `Nat.size`.
- **`TauCeti`**: `SimpleGraph.IsChordal` and chordal-graph preliminaries.
- **`PaperLib`**: `PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination` (`SimpleGraph.IsPerfectElimination`, `SimpleGraph.isChordal_iff_exists_isPerfectElimination`, `SimpleGraph.IsSimplicial`, maximal clique bounds), `PaperLib.Analysis.Convex.PolyhedralCone`.
- **`Cslib` & `CslibFrontier`**: `Cslib.Complexity.P`, `Cslib.Complexity.mem_P`, `Cslib.Complexity.UGraphInstance`, `Cslib.Complexity.encUGraph`, `Cslib.tabulateTable`, `Cslib.rowEntry`, `Cslib.encIntTable`, `Turing.MultiTapeTM.ComputableInPolyTime` (and binary integer / unary / list / option / loop combinators and `fun_prop` rules).
