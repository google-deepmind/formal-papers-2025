# Ideally Connected Cographs and Chordal Graphs (`arXiv:2509.14393`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Richter Jordaan, *Ideally connected cographs and chordal graphs* (`arXiv:2509.14393`, *Discrete Mathematics*, 2026), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using `Mathlib`, `TauCeti`, and `PaperLib` canonical `SimpleGraph` carriers (`namespace Papers.arxiv_2509_14393`).

## Formalization Notes

This file records statements in the compiled LaTeX source of Richter Jordaan, *Ideally connected cographs and chordal graphs* (`arXiv:2509.14393`), that do not hold as stated under the paper's standing hypotheses, together with compiling Lean counterexamples and adjusted formulations in `Papers/arxiv_2509_14393/`.

1. **Lemma 3.3 (`kcliquecut.tex`, lines 70–71)**
   - **Literal compiled claim**: Under the assumptions that $G$ has a $\kappa$-clique cut $S$ and $s_1, s_2 \in S$ are distinct with $\deg_G(s_1) \le \deg_G(s_2)$, every $S$-subgraph $H$ satisfies $\min\{\deg_H(s_1), \deg_H(s_2)\} = \deg_H(s_1)$ and $\kappa_H(u, v) = \deg_H(s_1)$.
   - **Discrepancies**:
     1. The lemma statement omits the hypothesis that $G$ is ideally connected (stated in the prose at line 68 and used on line 73 of the proof). Without ideal connectedness of $G$, $\deg_H(s_1) \le \deg_H(s_2)$ can fail.
     2. The conclusion writes $\kappa_H(u, v)$ (unbound variables $u, v$) in place of $\kappa_H(s_1, s_2)$ (as written on line 73 of the proof).
   - **Counterexample and formalization**: `Papers.arxiv_2509_14393.cutDegreeOrderCounterexampleGraph_refutes_unguarded` (`Papers/arxiv_2509_14393/KappaCliqueCuts.lean`) constructs a $6$-vertex $2$-connected chorded $6$-cycle (`cutDegreeOrderCounterexampleGraph`) with $\kappa$-clique cut $S = \{0, 1\}$ where $\deg_G(0) = 4 \le 4 = \deg_G(1)$, yet on the $\{2, 3\}$ $S$-subgraph $H_1$ we have $\deg_{H_1}(0) = 3 > 2 = \deg_{H_1}(1)$. Adding `IsIdeallyConnected G` and writing `localConnectivity (sSubgraph G S C) s₁' s₂'` yields the sharp theorem `sSubgraph_min_degree_and_localConnectivity_of_mem`.

2. **Theorem 4.1 / Dirac's Theorem (`chordal.tex`, lines 2–3)**
   - **Literal compiled claim**: Let $G$ be a graph not isomorphic to a complete graph. Then $G$ is chordal if and only if every minimum vertex cutset in $G$ is a $\kappa$-clique cut.
   - **Note**: The forward direction requires $G$ to be connected (or applied to each connected component), and the converse fails even for connected non-complete graphs: requiring every minimum vertex cutset of size $\kappa(G)$ to be a clique only constrains separators of global size $\kappa(G)$, whereas Dirac's characterization requires every minimal $u$–$v$ vertex separator (equivalently, every minimum vertex cutset of every connected non-complete induced subgraph of $G$) to be a clique.
   - **Counterexample and formalization**: `Papers.arxiv_2509_14393.diracConverseCounterexampleGraph_refutes_dirac_converse` (`Papers/arxiv_2509_14393/Chordal.lean`) exhibits the $5$-vertex connected non-complete graph consisting of an induced $4$-cycle `0 - 1 - 2 - 3 - 0` plus a pendant leaf `4` adjacent to `0` (`diracConverseCounterexampleGraph`): it has $\kappa(G) = 1$, its unique minimum vertex cutset $\{0\}$ is a $1$-clique (hence a $\kappa$-clique cut), yet it is not chordal. The forward implication is proved in `IsChordal.isKappaCliqueCut_of_isMinCardVertexCut`, and the sharp hereditary equivalence is proved in `isChordal_iff_forall_induce_minCardVertexCut_isKappaCliqueCut`.

3. **Lemma 4.1 (`chordal.tex`, lines 7–12)**
   - **Literal compiled claim**: For a chordal graph $G \not\cong K_n$ with $\kappa$-clique cut $S$ of size $t = |S|$, $G$ is ideally connected if and only if the $S$-subgraphs $H_1, \ldots, H_m$ of $G$ satisfy: (4.1.1) $H_1$ is ideally connected, $t$-connected, and chordal; and (4.1.2) for each $i \in \{2, \ldots, m\}$, $H_i$ consists of $G[S]$ plus a single vertex $v_i$ simplicial to $S$.
   - **Note**: The reverse direction fails because Properties (4.1.1) and (4.1.2) omit the degree-domination condition from Theorem 3.1 / Condition (3.1.2) requiring $\deg_{H_1}(u) \le \deg_{H_1}(s)$ for every $u \in V(H_1) \setminus S$ and $s \in S$.
   - **Counterexample and formalization**: `Papers.arxiv_2509_14393.chordalLemmaConverseCounterexample` (`Papers/arxiv_2509_14393/Chordal.lean`) shows that $G = P_4$ (`pathGraph 4`, `0 - 1 - 2 - 3`) with $\kappa$-clique cut $S = \{1\}$ ($t = 1$) is chordal and non-complete, with $H_1 \cong P_3$ ($1$-connected, ideally connected, chordal) and $H_2 \cong K_2$ (vertex `0` simplicial to $S$), yet $P_4$ is not ideally connected ($\kappa_{P_4}(1, 2) = 1 < 2 = \min\{\deg(1), \deg(2)\}$). The forward direction is proved in `IsChordal.exists_principal_component_of_isKappaCliqueCut`, and adding the omitted degree-domination condition yields the sharp equivalence `isIdeallyConnected_iff_exists_principal_component_of_isChordal`.

## Source & Attribution

- **Title**: *Ideally connected cographs and chordal graphs*
- **Author(s)**: Richter Jordaan
- **Copyright**: Copyright © 2026 Richter Jordaan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.14393 (`arXiv:2509.14393v1`); DOI: https://doi.org/10.1016/j.disc.2025.114819; *Discrete Mathematics*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, theorems, lemmas, corollaries, and proofs of `arXiv:2509.14393` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external `megatheorem` axioms or open-conjecture hypotheses. Where the compiled preprint omits hypotheses in a statement or states an overly strong converse, the Lean modules include both explicit counterexamples refuting the literal unguarded statement and sharp amended theorems; see `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2509_14393.lean` — Root umbrella module exporting the entire formalization.
- `Papers/arxiv_2509_14393/Defs.lean` — Core Section 1 definitions and foundational bridges: `HasInternallyDisjointPaths`, `Saturates`, `localConnectivity`, Menger's connectivity identity, `IsIdeallyConnected`, `IsMaximallyConnected`, `IsStronglyMengerConnected`, `GluesAlong`, `IsCliqueCut`, `IsKappaCliqueCut`, `sSubgraph`, and `HasNestedNeighborhoods` split-partition characterizations of threshold graphs.
- `Papers/arxiv_2509_14393/Cographs.lean` — Section 2 (`cograph.tex`) and Theorem 1.1 (`intro.tex`): join and disjoint-union lemmas (`isIdeallyConnected_join_iff`, Lemma 2.1; `isIdeallyConnected_sum_iff`), `isIdeallyConnected_iff_twoK2_free_of_isCograph` (Theorem 1.1), cotree characterization (`isCograph_and_isIdeallyConnected_iff_isSafeCotree`), trivially perfect complement relation, and Corollary 2.1 (`isIdeallyConnected_of_isThresholdGraph`).
- `Papers/arxiv_2509_14393/KappaCliqueCuts.lean` — Section 3 (`kcliquecut.tex`): component degree exclusion (Lemma 3.1), `u`–`s` local connectivity and degree bounds (Lemma 3.2), uniqueness of `κ`-clique cuts and maximum degree formula (Corollary 3.1), `S`-subgraph degree monotonicity (Lemma 3.3 repaired + `cutDegreeOrderCounterexampleGraph_refutes_unguarded`), hereditary ideal connectedness and `t`-connectivity of `S`-subgraphs (Lemma 3.4), full gluing characterization (Theorem 3.1), and 5-vertex non-vacuity witness (`kappaCliqueCutWitnessGraph_nonvacuous`).
- `Papers/arxiv_2509_14393/Chordal.lean` — Section 4 (`chordal.tex`) and Theorem 1.2 (`intro.tex`): Dirac's theorem (Theorem 4.1: `IsChordal.isKappaCliqueCut_of_isMinCardVertexCut` + `diracConverseCounterexampleGraph` + repaired hereditary iff), chordal `S`-subgraph decomposition (Lemma 4.1 + `pathGraph 4` converse counterexample + repaired iff), Theorem 1.2 (`isIdeallyConnected_iff_isThresholdGraph_of_isChordal`), neighborhood domination, and length-`≤ 2` internally disjoint path realization.
- `Papers/arxiv_2509_14393/CliqueTrees.lean` — Section 5 (`cliquetrees.tex`): subtree intersection graphs (reusing canonical `SimpleGraph.intersectionGraph`), clique tree pairs, Gavril's theorem (`tfae_isChordal_cliqueTree`, Theorem 5.1), nested subtree characterization of clique trees of threshold graphs (`isCliqueTreePair_iff_nested_subtrees`, Theorem 5.2), `IsCliqueTreeUniversal`, `isCliqueTreeUniversal_of_isThresholdGraph` (Corollary 5.1), the 6-vertex split non-universal witness (`threeSunSplitGraph`, Figure 4), and the edge-deleted non-threshold clique-tree-universal split graph (`edgeDeletedSplitGraph`).
- `## Formalization Notes` — Documented discrepancies between literal compiled statements in `arXiv:2509.14393` and their true mathematical scope, with compiling Lean counterexamples.
