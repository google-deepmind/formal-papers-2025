# Marcello's Completion of Graphs (`arXiv:2507.02015`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Johan Kok, *Marcello's completion of graphs* (`arXiv:2507.02015`, compiled source `Rev5-Marcello_s_completion_of_Graph_Revised.tex`).

### 1. Pendant-Vertex Lower Bound (Section 2, Claim 2.8, lines 261–263)

#### Source Statement
Claim 2.8 (lines 261–263) states that if a graph $G$ of order $n$ has four or more pendant vertices, then $\varpi(G) \ge 2$, with the motivation that on the first global iteration $t \ge 4$ pendant vertices can at best yield a cycle $C_t$.

#### Discrepancy and Counterexample
For $G = K_2 \cup K_2$ (`(⊤ : SimpleGraph (Fin 2)) ⊕g (⊤ : SimpleGraph (Fin 2))`, order $n = 4$), all four vertices have degree $1$ and are therefore pendant vertices (`SimpleGraph.IsPendant`), yet $K_2 \cup K_2$ completes in a single Marcello global iteration (by Theorem 2.9 with $n = m = 2$, adding the two cross-edges $v_1^+ u_1$ and $v_2^+ u_2$ completes $K_4$). Thus $\varpi(K_2 \cup K_2) = 1$, contradicting $\varpi(G) \ge 2$. In the author's motivation, four degree-$1$ vertices can add up to $4$ edges—which on $n = 4$ vertices forms a $4$-cycle $C_4$ that *is* the complement $\overline{K_2 \cup K_2}$.

#### Amended Formulations
In `Papers/arxiv_2507_02015/BasicTheory.lean`:
- `claim5_counterexample` proves that $K_2 \cup K_2$ has four pendant vertices and satisfies `marcelloNumber (⊤ ⊕g ⊤) = 1`.
- `claim5_repaired_sharp` proves that any graph $G$ with $\varpi(G) = 1$ and $t$ pendant vertices satisfies $\binom{t}{2} \le t$, i.e., $t \le 3$ or $t = 4$ (with $n = 4$ in the $t = 4$ case).
- `claim5_repaired_five_pendants` proves that if $G$ has five or more pendant vertices, then `2 ≤ marcelloNumber G`.
- `claim5_repaired_connected` proves that if $G$ is connected and has four or more pendant vertices, then `2 ≤ marcelloNumber G` (since any connected graph with four pendant vertices has at least five vertices, where four pendant vertices can add at most $4 < \binom{4}{2} = 6$ edges among themselves).

---

### 2. Marcello Index on Graphs with $\varpi(G) = 1$ (Section 4, Problem 2, lines 490 vs. 492)

#### Source Statements
Line 490 defines the Marcello index $\varpi_i(G)$ by considering *all possible minimal Marcello sequences* of $G$ and counting, up to isomorphism, the distinct intermediate graphs whose Marcello numbers are revealed by those minimal sequences (and notes $\varpi_i(G) \ge \varpi(G) - 1$). At the end of the worked example on line 492, the text adds: *"Intuitively one might think that if $\varpi(G) = 1$ then $\varpi_i(G) = 0$. The latter is not correct as can be seen from Figures 1, 2 and 3."*

#### Discrepancy and Formalization Note
Under the minimal-sequence definition of line 490, any graph $G$ with $\varpi(G) = 1$ has minimal Marcello sequences of length $k = 1$ ($G_0 = G, G_1 = K_n$), which have no proper intermediate indices $0 < i < 1$ and therefore satisfy $\varpi_i(G) = 0$. In particular, for $P_6$ ($\varpi(P_6) = 1$), the non-complete graph shown in Figure 3 arises from a *non-minimal* Marcello sequence of length $2$ rather than a minimal sequence of length $1$ (consistent with the $P_2 \cup 3K_1$ computation in line 492, which counts only minimal $3$-step sequences to obtain $\varpi_i(P_2 \cup 3K_1) = 5$).

In `Papers/arxiv_2507_02015/ResearchAvenues.lean` and `Papers/arxiv_2507_02015/ActiveDegrees.lean`:
- `marcelloIndex` formalizes the line 490 minimal-sequence definition, under which `p2SumBot3_marcelloIndex` proves `marcelloIndex p2SumBot3 = 5` and `marcelloIndex_pathGraph_six` proves `marcelloIndex (pathGraph 6) = 0`.
- `fig3_pathGraph_six_step_ne_top` formalizes the non-minimal first global iteration on $P_6$ from Figure 3 referenced in line 492.

---

### 3. Degree-Sum Conjecture Part (a) (Section 5, Conjecture 5.1, lines 518–522)

#### Source Statement
Part (a) of Conjecture 5.1 in Section 5 (lines 518–522) proposes that every non-complete, connected graph $G$ of order $n$ with at most one pendant vertex satisfying
$$\sum_{0 < \deg_G(v_i) < n-1} \deg_G(v_i) + |E(G)| > \frac{n(n-1)}{2}$$
has $\varpi(G) = 1$.

#### Discrepancy and Counterexample
Consider the complete bipartite graph $G = K_{2,6} = \mathfrak{N}_2 + \mathfrak{N}_6$ (`SimpleGraph.join (⊥ : SimpleGraph (Fin 2)) (⊥ : SimpleGraph (Fin 6))`) on $n = 8$ vertices:
- $K_{2,6}$ is connected (`SimpleGraph.Connected`) and non-complete ($K_{2,6} \neq \top$).
- Every vertex in $K_{2,6}$ has degree $6$ or $2$, so $K_{2,6}$ has $0 \le 1$ pendant vertices and every vertex is active ($0 < \deg(v) < 7$).
- Its active-degree sum plus edge count is
  $$\sum_{0 < \deg(v) < 7} \deg(v) + |E(K_{2,6})| = (2 \cdot 6 + 6 \cdot 2) + 12 = 36 > 28 = \frac{8 \cdot 7}{2}.$$
- However, by Proposition 2.11 (lines 314–316, where $6 > 2 \cdot 2 + 1 = 5$), $\varpi(K_{2,6}) = 2 \neq 1$ (the six vertices in the larger part can receive at most $6 \cdot 2 = 12 < \binom{6}{2} = 15$ internal edges in the first global step).

#### Formalization
In `Papers/arxiv_2507_02015/ResearchAvenues.lean`:
- `MarcelloConjectureA` and `MarcelloConjectureB` state parts (a) and (b) faithfully as universe-polymorphic `Prop` definitions (with `marcelloConjectureA_iff` and `marcelloConjectureB_iff`).
- `not_marcelloConjectureA` proves `¬ MarcelloConjectureA.{u}` across every universe `u` by lifting $G = K_{2,6}$ via `ULift.{u}`.

## Source & Attribution

- **Title**: *Marcello's completion of graphs*
- **Author(s)**: Johan Kok
- **Copyright**: Copyright © 2025 Johan Kok (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.02015 (`arXiv:2507.02015v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory contains a complete Lean 4 formalization of Johan Kok, *Marcello's completion of graphs* (`arXiv:2507.02015`, compiled from `Rev5-Marcello_s_completion_of_Graph_Revised.tex`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All definitions, theorems, propositions, lemmas, corollaries, claims, worked examples/figures, and conjecture statements across Sections 2–5 are formalized on Mathlib's `SimpleGraph V` (with `ℕ∞` for the Marcello number $\varpi(G)$) and existing graph-product/named-graph definitions (`SimpleGraph.join`, `SimpleGraph.petersenGraph`, `SimpleGraph.wheelGraph`, `SimpleGraph.IsPendant`).

## Module Organization

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2507_02015.lean` | Root re-export | Re-exports all seven submodules below |
| `Papers/arxiv_2507_02015/Defs.lean` | Section 2, Definition 2.1 | `activeVertices`, `addStarEdges`, `MarcelloGlobalFrom`, `MarcelloGlobalStep`, `MarcelloReachable`, `IsMarcelloSequence`, `marcelloNumber`, edge-budget characterization, `MarcelloGlobalStep.lt_of_ne_top_of_ne_bot` |
| `Papers/arxiv_2507_02015/Sequences.lean` | Section 2, $\varpi(K_n)=0$, $\varpi(\mathfrak{N}_n)=\infty$ | `marcelloNumber_top`, `marcelloNumber_bot`, `marcelloNumber_ne_top_of_ne_bot`, `marcelloNumber_mono`, `Iso.marcelloNumber_eq` |
| `Papers/arxiv_2507_02015/ActiveDegrees.lean` | Section 2, Figs. 1–6, Note 2.2, Theorem 2.3, Corollary 2.4 | `theorem1_active_degree_sum`, `corollary1_two_le_of_lt`, `obs_three_times_edges`, `fig1_pathGraph_six_marcelloNumber`, `fig2_pathGraph_six_step_top`, `fig3_pathGraph_six_step_ne_top`, `fig4_pathThree_sum_bot_one` |
| `Papers/arxiv_2507_02015/BasicTheory.lean` | Section 2, Claims 2.1 and 2.5–2.8 | `claim1_sequence`, `claim1_nonunique`, `claim2_spanning_subgraph`, `claim3_deleteUniversalVerts`, `claim4_two_isolated`, `claim5_counterexample`, `claim5_repaired_five_pendants`, `claim5_repaired_connected` |
| `Papers/arxiv_2507_02015/ExtremalGraphs.lean` | Section 2.1, Theorem 2.9, Corollary 2.10, Proposition 2.11, Corollary 2.12, Theorems 2.13–2.14 | `theorem2_top_sum_top`, `corollary2_sum`, `proposition2_bot_join_bot`, `corollary3_join`, `theorem3_exists_min_join_bot`, `theorem4_exists_min_sum_bot` |
| `Papers/arxiv_2507_02015/ClassicalGraphs.lean` | Section 3, Claim 3.1 ($\mathcal{P}$-procedure), Lemma 3.2, Corollary 3.3, Proposition 3.4, Lemma 3.5, Claim 3.6 | `exists_dyadic_bracket`, `claim_pairwise_procedure`, `lemma1_pathGraph`, `corollary4_pearled_complete`, `proposition4_pathGraph`, `lemma2_cycleGraph`, `claim_hamiltonian`, `claim_wheelGraph`, `claim_starGraph`, `claim_petersenGraph` |
| `Papers/arxiv_2507_02015/ResearchAvenues.lean` | Sections 4–5, Marcello index, Lemma 4.1, Limit & Conjecture 5.1 | `marcelloIndex`, `marcelloIndex_ge`, `marcelloIndex_pathGraph_six`, `p2SumBot3_marcelloIndex`, `lemma3_connected`, `lemma3_starGraph`, `conclusion_tendsto_top`, `MarcelloConjectureA`, `MarcelloConjectureB`, `not_marcelloConjectureA` |
