# The Avoider–Enforcer Game on Hypergraphs of Rank 3 (`arXiv:2503.21672v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Florian Galliot, Valentin Gledel, and Aline Parreau, *"The Avoider-Enforcer
game on hypergraphs of rank 3"* (`arXiv:2503.21672v1`), proved entirely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with no external axiomatized theorems.

## Source & Attribution

- **Title**: *The Avoider-Enforcer game on hypergraphs of rank 3*
- **Author(s)**: Florian Galliot, Valentin Gledel, Aline Parreau
- **Copyright**: Copyright © 2025 Florian Galliot, Valentin Gledel, Aline Parreau (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.21672 (`arXiv:2503.21672v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Papers.arxiv_2503_21672.RankThreeMinDegreeConjecture` (open conjecture from the Conclusion of `arXiv:2503.21672v1`, defined as an unassumed `Prop` statement and refuted for `d = 3` by `Papers.arxiv_2503_21672.not_rankThreeMinDegree_three`).

## Formalization Notes

- **Empty-vertex hypergraph with an empty edge in Theorem 4.7 (`theo_3unif_A`)**: In `Mathlib`'s `Hypergraph V`, the empty-vertex hypergraph containing the empty hyperedge ($V(H) = \varnothing$, $E(H) = \{\varnothing\}$) has no connected components, yet Enforcer wins by convention. Accordingly, `theo_3unif_A` (and `theo_3unif_A_outcome`) adds the explicit condition `∅ ∉ E(H)` to the component characterization, while `theo_3unif_A_of_nonempty` recovers the literal component-only equivalence under `V(H).Nonempty` (and `theo_3unif_A_of_not_empty_mem` under `∅ ∉ E(H)`).
- **Minimum-degree convention in the Conclusion conjecture (`RankThreeMinDegreeConjecture`)**: The open conjecture in the Conclusion of `arXiv:2503.21672v1` asks whether there exists $d$ such that Enforcer wins as last player on every connected 3-uniform linear hypergraph of minimum degree $d$; `RankThreeMinDegreeConjecture` formalizes "minimum degree $d$" as `d ≤ H.minDegree` (minimum degree at least $d$).

## Scope & Overview

All declarations live in `namespace Papers.arxiv_2503_21672` and build directly on `Mathlib` and
`PaperLib` carriers (`Hypergraph`, `SimpleGraph`, `Computability.ComputableInPolyTime`,
`Computability.InP`). Every compiled definition, observation, lemma, proposition, theorem, corollary,
and constructive example/counterexample in `arXiv:2503.21672v1`
is formalized and proved under standard Lean axioms:

1. **General Avoider–Enforcer game theory (Section 2)**:
   - Hypergraph operations (`hypergraphDual` $H^T$, `contractVertex` $H^{+x}$, `deleteVertex` $H^{-y}$,
     `hypergraphUnion` $H_1 \cup H_2$, `hypergraphSum`), indistinguishability, cut vertices, and
     rank-2/`SimpleGraph` bridges.
   - Recursive winning predicates (`EnforcerWins`, `AvoiderWins`), determinacy, Observation 2.1
     (`obs_dual`), and last-move vs. second-to-last-move outcomes (Theorem 2.2, Propositions 2.3–2.4,
     `Outcome`/`outcome`).
   - Disjoint union outcome table (Lemma 2.5, Theorem 2.6, the union remark on $\mathcal{E}$,
     Corollary 2.7), Monotonicity Principle (Proposition 2.8), Pairing Principle (Proposition 2.9),
     Super Lemma (Proposition 2.11), and all six small examples and counterexamples from Figures 1
     and 2.

2. **Hypergraphs of rank 2 (Section 3)**:
   - Elementary graph outcomes (Proposition 3.1: $P_1, P_2$, bull, $C_5$, pseudo-stars, $2P_3, C_4$,
     3-sunlet) and forbidden-subgraph characterization of $P_3$-free and $\{2P_3, C_4, \text{3-sunlet}\}$-free
     graphs (Lemma 3.5, Propositions 3.4 and 3.6, Theorem 3.2), extended to arbitrary
     rank-2 hypergraphs (`outcome_rank2_eq_avoider_iff`, `outcome_rank2_eq_secondLast_iff`,
     `outcome_rank2_eq_enforcer_iff`).
   - Polynomial-time outcome computation (Corollary 3.3: `coro_graphs_computableInPolyTime`,
     `coro_graphs_inP_avoider`, `coro_graphs_inP_secondLast`, `coro_graphs_inP_enforcer`).

3. **Linear hypergraphs of rank 3 (Section 4) and conclusion**:
   - Linear trees, leaf-edges, and leaf-edge reduction (Proposition 4.1, `reducedHypergraph`,
     Observation 4.3, `reducedHypergraph_outcome_eq`).
   - Chains, nunchakus, hypergraph cycles, and prisms (Lemma 4.5, Proposition 4.6),
     non-cut vertex existence and structure (Lemmas 4.10–4.11, Claims 1–2, Lemma 4.14).
   - Complete characterization of $\mathcal{A}$-winning linear hypergraphs of rank at most `3`
     (Proposition 4.9, Corollary 4.12, Proposition 4.13, Corollary 4.15, Theorem 4.7).
   - Polynomial-time recognition of outcome $\mathcal{A}$ on linear rank-3 hypergraphs (Corollary 4.8:
     `coro_3unif_A_inP`, `coro_3unif_A_inP_subtype`, via degree characterizations of cycles/prisms,
     iterated leaf-edge reduction, and BFS component extraction).
   - Conclusion results: `theo_minDegree_four_cutVertex` ($d = 4$ with a cut vertex implies Enforcer
     wins as last player), `counterexampleMinDegreeThree` (the 13-vertex minimum-degree-3
     counterexample with a cut vertex from Figure 9), and the open
     minimum-degree conjecture `RankThreeMinDegreeConjecture` (defined as an unassumed `Prop`
     statement alongside its $d = 3$ refutation `not_rankThreeMinDegree_three`).

## Module Map

| Module | Source Correspondence | Summary |
| :--- | :--- | :--- |
| `Papers/arxiv_2503_21672.lean` | Full paper | Public root module re-exporting all submodules |
| `Papers/arxiv_2503_21672/HypergraphOps.lean` | §2.1 | $H^T$, $H^{+x}$, $H^{-y}$, $H_1 \cup H_2$, indistinguishability, cut vertices, rank-2 bridges |
| `Papers/arxiv_2503_21672/GameTheory.lean` | §2.1 (Obs. 2.1) | `EnforcerWins`, `AvoiderWins`, determinacy, duality, isomorphism invariance |
| `Papers/arxiv_2503_21672/GameOutcome.lean` | §2.2, §2.4 (Thm. 2.2, Prop. 2.9) | Last/second-to-last outcomes, `Outcome`, Pairing Principle |
| `Papers/arxiv_2503_21672/DisjointUnion.lean` | §2.2–2.3 (Props. 2.3–2.4, Lem. 2.5, Thm. 2.6, Cor. 2.7) | Last-move propositions, `1`-edge reductions, disjoint union table, isolated vertices |
| `Papers/arxiv_2503_21672/RankTwoStructure.lean` | §3.2 (Lem. 3.5) | $2P_3$, bull, $C_5$, 3-sunlet, pseudo-stars, forbidden-subgraph structure |
| `Papers/arxiv_2503_21672/StrategicPrinciples.lean` | §2.2, §2.4 (Props. 2.8, 2.11; Figs. 1–2) | Monotonicity, Super Lemma, second-player-win examples and counterexamples |
| `Papers/arxiv_2503_21672/RankThreeTrees.lean` | §4.1 (Prop. 4.1) | Linear simple walks, linear trees, leaf-edge properties |
| `Papers/arxiv_2503_21672/RankThreeReduced.lean` | §4.1 (Obs. 4.3) | Reduced hypergraphs, single-step and iterated leaf-edge reduction |
| `Papers/arxiv_2503_21672/RankThreeChains.lean` | §4.2 (Lem. 4.5) | `ab`-chains, nunchakus, cycles, prisms, shortest-chain distance bridge |
| `Papers/arxiv_2503_21672/RankTwo.lean` | §3.1–3.2 (Props. 3.1, 3.4, 3.6; Thm. 3.2) | Complete outcome classification for graphs and rank-2 hypergraphs |
| `Papers/arxiv_2503_21672/RankThreeNonCut.lean` | §4.3 (Lems. 4.10–4.11, 4.14; Claims 1–2) | Non-cut vertex existence, component claims, cycle/prism extraction |
| `Papers/arxiv_2503_21672/RankThreeOutcomes.lean` | §4.1–4.3 (Props. 4.6, 4.9; Cor. 4.12) | Reduction outcome invariance, elementary rank-3 outcomes, odd case |
| `Papers/arxiv_2503_21672/RankTwoComplexity.lean` | §3.2 (Cor. 3.3) | `FinHypergraph`, encodings, polynomial-time rank-2 outcome decision |
| `Papers/arxiv_2503_21672/RankThreeMain.lean` | §4.3, Conclusion (Prop. 4.13, Cor. 4.15, Thm. 4.7, Fig. 9) | Even case, full rank-3 outcome-$\mathcal{A}$ theorem, $d=4$ cut-vertex theorem, $d=3$ counterexample, open conjecture |
| `Papers/arxiv_2503_21672/RankThreeDegChar.lean` | §4.3 (Cor. 4.8 helpers) | Degree characterizations of cycles, prisms, isolated `2`-edges/vertices, and reducedness |
| `Papers/arxiv_2503_21672/Complexity.lean` | §4.3 (Cor. 4.8) | Polynomial-time leaf-edge reduction, BFS components, and `InP` decision for linear rank-3 hypergraphs |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2503_21672
lake exe axioms --module Papers.arxiv_2503_21672
```
