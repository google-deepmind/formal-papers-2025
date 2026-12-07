# Structural properties and characterizations of $\mathbf{W}_{p}$ class (`arXiv:2509.03847`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following four boundary conditions are omitted in the compiled preprint (`WpGraphs_Sep_03.tex`, `arXiv:2509.03847v1`, submitted 2025-09-04) and are made explicit in the formalized statements, accompanied by Lean counterexamples on concrete finite simple graphs.

### 1. Theorem 2.5 (`WpGraphs_Sep_03.tex:212–229`): Independence number bound for condition `(e)`

- **Source statement**: For a well-covered graph $G$ without isolated vertices, Theorem 2.5 asserts the equivalence of `(a)` $G \in \mathbf{W}_2$ and `(e)` $G_v \in \mathbf{W}_2$ for every $v \in V(G)$.
- **Note**: When $\alpha(G) = 1$, a well-covered graph without isolated vertices is a complete graph $K_n$ with $n \ge 2$ (such as $G = K_2$). For $G = K_2$, $G \in \mathbf{W}_2$ holds, yet for every $v \in V(K_2)$ the closed neighborhood $N_{K_2}[v]$ equals $V(K_2)$, so the localized graph $G_v$ has $0$ vertices and cannot satisfy $G_v \in \mathbf{W}_2$ (which requires $|V(G_v)| \ge 2$).
- **Counterexample and formalization**:
  - Counterexample: `not_forall_localizeVertex_isWpGraph_two_top_fin_two` in `Papers/arxiv_2509_03847/StructuralProperties.lean` proves all four conjuncts for `G = completeGraph (Fin 2)`: `G.IsWellCovered`, `∀ v, ¬ G.IsIsolated v`, `G.IsWpGraph 2`, and `¬ ∀ v, (G.localizeVertex v).IsWpGraph 2`.
  - Amended statements: `theorem_th12` in `Papers/arxiv_2509_03847/StructuralProperties.lean` proves `(a) ↔ (b) ↔ (c) ↔ (d)` without an independence-number lower bound, and `theorem_th12_a_iff_e` proves `(a) ↔ (e)` under the explicit hypothesis `1 < G.indepNum` ($\alpha(G) > 1$).

### 2. Theorem 4.4 (lines 579–583) and Corollaries 4.5–4.6 (lines 631–671): Connectedness hypothesis for all $p \ge 2$

- **Source statement**: For $p \ge 2$ and a graph $G$ with $\alpha(G) > 1$, Theorem 4.4 states that if $G_{ab} \in \mathbf{W}_{p-1}$ and $\alpha(G_{ab}) = \alpha(G) - 1$ for every edge $ab \in E(G)$, then $G \in \mathbf{W}_p$ and $G$ is $\alpha$-critical; Corollaries 4.5 and 4.6 assert the corresponding equivalences for locally triangle-free and triangle-free graphs with $\alpha(G) > 1$.
- **Note**: The component-reduction step in the proof of Theorem 4.4 (`WpGraphs_Sep_03.tex`, lines 586–588) fails on disconnected graphs for **every** $p \ge 2$: for $G = H_1 \sqcup H_2$ and an edge $ab \in E(H_1)$, the condition $G_{ab} = (H_1)_{ab} \sqcup H_2 \in \mathbf{W}_{p-1}$ only constrains $H_2 \in \mathbf{W}_{p-1}$ rather than $H_2 \in \mathbf{W}_p$ (and when $G$ has no edges at all, every universal implication over $ab \in E(G)$ holds vacuously). Specifically:
  - For every $p \ge 2$, the disconnected graph $G = K_p \sqcup K_{p-1}$ (which has edges for all $p \ge 2$ and no isolated vertices for all $p \ge 3$) has $\alpha(G) = 2 > 1$ and satisfies $G_{ab} \in \mathbf{W}_{p-1}$ (namely $K_{p-1}$ or $K_p$) and $\alpha(G_{ab}) = 1 = \alpha(G) - 1$ for every edge $ab \in E(G)$, yet $G \notin \mathbf{W}_p$ because $|V(K_{p-1})| = p - 1 < p$.
  - For every $p \ge 2$, the disconnected edgeless graph $G = \overline{K_2}$ (`⊥ : SimpleGraph (Fin 2)`) is triangle-free (hence locally triangle-free) with $\alpha(G) = 2 > 1$ and vacuously satisfies the edge-localization hypothesis for every $p \ge 2$, yet $G \notin \mathbf{W}_p$ (and at $p = 2$, $G = K_2 \sqcup K_1$ is triangle-free and locally triangle-free with an edge, yet $G \notin \mathbf{W}_2$), giving a counterexample to Theorem 4.4 and Corollaries 4.5–4.6 in the disconnected case.
- **Counterexample and formalization**:
  - Counterexamples in `Papers/arxiv_2509_03847/AlphaCriticalWp.lean`:
    - `not_theorem_mthm1_disconnected`: $G = K_2 \sqcup K_1$ on `Fin 3` at $p = 2$, certifying `G.CliqueFree 3`, `LocallyTriangleFree G`, `1 < G.indepNum`, `∀ a b, G.Adj a b → (G.edgeLocalize a b).IsWpGraph 1 ∧ (G.edgeLocalize a b).indepNum = G.indepNum - 1`, and `¬ G.IsWpGraph 2`.
    - `not_theorem_mthm1_disconnected_complete_disj`: $G = K_p \sqcup K_{p-1}$ for arbitrary $p \ge 2$, certifying `(∃ a b, G.Adj a b)`, `1 < G.indepNum`, the $\mathbf{W}_{p-1}$ and $\alpha$-drop hypotheses on every edge, and `¬ G.IsWpGraph p`.
    - `not_theorem_mthm1_disconnected_bot`: $G = \overline{K_2}$ on `Fin 2` for arbitrary $p \ge 2$, certifying `G.CliqueFree 3`, `LocallyTriangleFree G`, `1 < G.indepNum`, the edge-localization hypotheses, and `¬ G.IsWpGraph p`.
  - Amended statements: `theorem_mthm1`, `corollary_locally_triangleFree`, and `corollary_triangleFree` in `Papers/arxiv_2509_03847/AlphaCriticalWp.lean` each include `(hconn : G.Connected)`.

### 3. Example 4.7(b) (line 677): Non-edgeless hypothesis on $G$ in $G \circ K_p$

- **Source statement**: Example 4.7(b) states that for every $p \ge 1$, the clique corona $G \circ K_p$ belongs to $\mathbf{W}_p$ but is not $\alpha$-critical whenever $n(G) > 1$.
- **Note**: When $G = \overline{K_2}$ is the edgeless graph on $2$ vertices ($n(G) = 2 > 1$) and $p \ge 1$, the clique corona $\overline{K_2} \circ K_p$ is isomorphic to the disjoint union $K_{p+1} \sqcup K_{p+1}$ of two cliques of order $p + 1$, which is $\alpha$-critical (deleting any edge within one clique raises the independence number from $2$ to $3$).
- **Counterexample and formalization**:
  - Counterexample: `isAlphaCritical_cliqueCorona_bot_fin_two` in `Papers/arxiv_2509_03847/Examples.lean` proves `IsAlphaCritical (cliqueCorona (⊥ : SimpleGraph (Fin 2)) p)` for every $p \ge 1$.
  - Amended statements: `not_isAlphaCritical_cliqueCorona_of_exists_adj` in `Papers/arxiv_2509_03847/Examples.lean` proves `¬ IsAlphaCritical (cliqueCorona G p)` for every $p \ge 1$ whenever $G$ contains at least one edge (`∃ u v, G.Adj u v`), and `not_isAlphaCritical_cliqueCorona_of_connected` specializes this to every connected graph $G$ with $n(G) > 1$.

### 4. Theorem 2.6(b) (lines 234–245): Minimum vertex count $n(G) \ge p - 1$

- **Source statement**: For $p \ge 2$, Theorem 2.6(b) states that $G \in \mathbf{W}_p$ if and only if for every subset $A \subseteq V(G)$ with $|A| = p - 1$, $G - A$ is well-covered with $\alpha(G - A) = \alpha(G)$.
- **Note**: When $n(G) < p - 1$, there exist no subsets $A \subseteq V(G)$ of cardinality $p - 1$, so the right-hand side holds vacuously while $G \notin \mathbf{W}_p$ (since $G \in \mathbf{W}_p$ requires $n(G) \ge p$). Conversely, $n(G) \ge p - 1$ is sharp for the stated biconditional: when $n(G) = p - 1$ (since $p \ge 2$, $V(G) \ne \emptyset$ and $\alpha(G) \ge 1$), taking $A = V(G)$ gives the empty graph $G - V(G)$ with $\alpha(G - V(G)) = 0 \ne \alpha(G)$, so both sides of the equivalence are false.
- **Counterexample and formalization**:
  - Counterexample: `not_theorem_lem_equiv_b_card_lt_sub_one` in `Papers/arxiv_2509_03847/StructuralProperties.lean` proves for $G = K_2$ (`⊤ : SimpleGraph (Fin 2)`) at $p = 4$ that every $3$-element subset condition `(∀ A : Finset (Fin 2), A.card = 3 → ...)` holds vacuously while `¬ G.IsWpGraph 4`.
  - Amended statements: `isWpGraph_iff_forall_deleteVertices_card` (`PaperLib/Combinatorics/SimpleGraph/WpClass.lean`) and `theorem_lem_equiv_b`, `theorem_lem_equiv` (`Papers/arxiv_2509_03847/StructuralProperties.lean`) state the equivalence under the sharp hypothesis `p - 1 ≤ Nat.card V` (which also supplies `Nonempty V` for `p ≥ 2` in `theorem_lem_equiv`).

## Source & Attribution

- **Title**: *Structural properties and characterizations of $\mathbf{W}_{p}$ class*
- **Author(s)**: Do Trong Hoang, Vadim E. Levit, Eugen Mandrescu
- **Copyright**: Copyright © 2025 Do Trong Hoang, Vadim E. Levit, Eugen Mandrescu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.03847 (`arXiv:2509.03847v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, lemmas, theorems, corollaries, and examples in the compiled TeX source (`WpGraphs_Sep_03.tex`, `arXiv:2509.03847v1`, submitted 2025-09-04) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), stated on canonical `SimpleGraph` carriers (`Mathlib` and `PaperLib.Combinatorics.SimpleGraph`).

Every statement and proof is verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including self-contained proofs of cited classical characterizations (Lemmas 2.1–2.2, Theorems 2.4–2.6, Lemma 2.7, Theorem 2.8, Lemma 2.9, Lemma 3.1, Lemmas 4.2–4.3, and Staples' theorem on triangle-free $\mathbf{W}_2$ graphs). Example 4.7(a) cites external Figure 1 of `[HT18]` and is witnessed concretely via `cycleGraph_five_intended_witness` ($C_5$). Four boundary hypotheses omitted in the preprint statements (Theorem 2.5(e) requiring $\alpha(G) > 1$, Theorem 2.6(b) requiring $|V(G)| \ge p - 1$, Theorem 4.4 and Corollaries 4.5–4.6 requiring connectedness for every $p \ge 2$, and Example 4.7(b) requiring $G$ to contain at least one edge) are documented with explicit counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

| Source Section | Paper Results | Lean Module | Key Declarations (`Papers.arxiv_2509_03847`) |
|:--- |:--- |:--- |:--- |
| §1–2 Structural properties | Lemmas 2.1–2.3, Theorems 2.4–2.6, Lemma 2.7, Theorem 2.8, Lemma 2.9 | `Papers/arxiv_2509_03847/StructuralProperties.lean` | `IsCriticalEdge`, `IsAlphaCritical`, `LocallyTriangleFree`, `IsMonotoneDifferential`, `lemma_CP88a`, `lemma_CP88b`, `lemmaCommutativity`, `theorem_G_minus_v`, `theorem_th12`, `theorem_th12_a_iff_e`, `theorem_lem_equiv`, `not_theorem_lem_equiv_b_card_lt_sub_one`, `lemma_lem_key_a_le`, `lemma_lem_key_a_eq`, `lemma_lem_key_b`, `theorem_th1`, `lemma_key2_a`, `lemma_key2_b` |
| §3 Characterizing $\mathbf{W}_{p}$ graphs | Lemma 3.1, Theorems 3.2–3.3 | `Papers/arxiv_2509_03847/WpCharacterizations.lean` | `lemma_disconnected`, `theorem_mth1`, `theorem_mainthm` |
| §4 $\alpha$-critical graphs in $\mathbf{W}_{p}$ | Lemmas 4.1–4.3, Theorem 4.4, Corollaries 4.5–4.6 | `Papers/arxiv_2509_03847/AlphaCriticalWp.lean` | `lemma_disconnected1`, `lemma_HoangTrung_lem1`, `lemma_Gab_critical`, `theorem_mthm1`, `not_theorem_mthm1_disconnected`, `not_theorem_mthm1_disconnected_complete_disj`, `not_theorem_mthm1_disconnected_bot`, `corollary_locally_triangleFree`, `corollary_triangleFree` |
| §4 Examples & witnesses | Example 4.7(a)–(c), $C_5$ witness | `Papers/arxiv_2509_03847/Examples.lean` | `cycleGraph_five_intended_witness`, `cliqueCorona`, `cliqueCorona_indepNum`, `cliqueCorona_isWpGraph`, `not_isAlphaCritical_cliqueCorona_of_exists_adj`, `not_isAlphaCritical_cliqueCorona_of_connected`, `isAlphaCritical_cliqueCorona_bot_fin_two`, `example47cGraph`, `example47cGraph_indepNum`, `example47cGraph_isWpGraph`, `not_isAlphaCritical_example47cGraph`, `locallyTriangleFree_example47cGraph` |

Reusable library definitions (`SimpleGraph.IsWellCovered`, `SimpleGraph.IsShedding`, `SimpleGraph.differential`, `SimpleGraph.IsWpGraph` for Definition 1.1, localization operations, and foundational characterizations) reside in `PaperLib/Combinatorics/SimpleGraph/{WellCovered,WellCoveredLocalization,WpClass,WpOperations}.lean`.
