# Persistent Homology of Morse Decomposition in Markov Chains Based on Combinatorial Multivector Fields

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Donald Woukeng, *"Persistent homology of Morse decomposition in Markov chains based on combinatorial multivector fields"* (`arXiv:2503.22308v1`), carried out strictly inside `namespace Papers.arxiv_2503_22308` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Donald Woukeng, *"Persistent homology of Morse decomposition in Markov chains based on combinatorial multivector fields"* (`arXiv:2503.22308v1`, `main.tex`), together with formal counterexamples and amended theorems proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

### Summary

The unguarded stability claims in Section 1.2 (`Theorem 1`) and Section 4.2.3 (`Theorem 4`, `Lemma 1`, and `Step 1` / `Step 2` of the proof) omit necessary invariance conditions on the off-diagonal transition graph and threshold preorder, and `Step 1` assumes single-entry intermediate transition matrices can remain row-stochastic. Adding off-diagonal support preservation, threshold-order preservation (or a half-gap perturbation bound with tie preservation), and allowing non-stochastic intermediate coordinate matrices yields sound local and global stability theorems. In addition, the literal pseudocode of `Algorithm 1` (`main.tex:488–516`) omits reverse-only edges `P_{ij} = 0 < P_{ji}` (`i < j`) and omits positivity guards on reverse threshold checks (`0 < P_{ji} ≤ γ`), and the proof remark of `Theorem 3` (`main.tex:644`) incorrectly claims "$G_{\gamma_1}$ is a subgraph of $G_{\gamma_2}$" despite strictly shrinking multivector vertex counts under coarsening.

---

### 1. `Step 1` (`main.tex:833–839`): Single-Entry Row-Stochastic Decomposition

- **Compiled statement**: `Step 1` decomposes a perturbation between two transition matrices $P$ and $P'$ into a sequence $P = P_0 \to P_1 \to \dots \to P_l = P'$ where consecutive matrices differ in at most one transition probability, and applies `Lemma 1` iteratively.
- **Note**: Every row of a row-stochastic matrix sums to $1$. Consequently, if two row-stochastic matrices agree on all entries outside a single coordinate $(i_0, j_0)$, they agree at $(i_0, j_0)$ as well and must be identical. Thus no nontrivial perturbation between row-stochastic Markov matrices can be factored through single-entry steps while keeping the intermediate matrices $P_k$ row-stochastic.
- **Formal disproof ([`StabilityCounterexamples.lean`](Papers/arxiv_2503_22308/StabilityCounterexamples.lean))**:
  - `rowStochastic_eq_of_differ_at_most_one`: two matrices in `Matrix.rowStochastic ℝ S` differing in at most one coordinate are equal.
  - `not_exists_stochastic_single_entry_step`: explicit `Fin 2` pair of distinct row-stochastic matrices admitting no nontrivial single-entry row-stochastic step.
- **Formal repair ([`StabilityTheorem.lean`](Papers/arxiv_2503_22308/StabilityTheorem.lean))**:
  - `stepMatrix` and `diffCoords`: decompose $P \to P'$ entry-by-entry through `Matrix S S ℝ` (preserving non-negativity and positive off-diagonal support at every intermediate step rather than unit row sums), paired with `bottleneckDist_morsePersistenceDiagram_stepwise_le`, which establishes `Lemma 1` for general real matrices.

---

### 2. `Lemma 1` (`main.tex:770–824`): Local Stability Under Single Transition Change

- **Compiled statement**: If $P$ and $P'$ differ in at most one entry $(i, j)$ with $p'_{ij} = p_{ij} + \delta$ and $|\delta| < \varepsilon$, then $d_B(D(P), D(P')) < \varepsilon$.
- **Note**: Without requiring off-diagonal support preservation ($p_{ij} > 0 \iff p'_{ij} > 0$) and weak-order preservation across positive off-diagonal thresholds, a single-entry perturbation of arbitrarily small magnitude $|\delta| < \varepsilon$ can jump $d_B(D(P), D(P'))$ independently of $\varepsilon$ in two ways:
  1. **Zero-to-positive edge creation**: Increasing an off-diagonal entry from $0$ to $\eta > 0$ inserts a new 1-cell into the state complex, merging two essential Morse sets into one and yielding $d_B(D(P), D(P')) = \top$.
  2. **Support-preserving threshold crossing**: Even when $P$ and $P'$ have identical nonzero support, moving a positive off-diagonal entry across another positive off-diagonal value alters the filtration order and can transfer an essential `(1, 1)` feature's elder-rule birth from $\gamma_1$ to an earlier threshold $\gamma_0$, yielding a fixed gap $d_B \ge \gamma_1 - \gamma_0$.
- **Lean 4 counterexample and formalization**:
  - Zero-to-positive (`Fin 2`, [`StabilityCounterexamples.lean`](Papers/arxiv_2503_22308/StabilityCounterexamples.lean)): `bottleneckDist_zeroPerturbSingleBase_zeroPerturbSingle` and `exists_single_entry_bottleneckDist_eq_top` show that for every $\varepsilon > 0$, modifying entry $(1, 0)$ of `zeroPerturbSingleBase` from $0$ to $\eta = \min(1/8, \varepsilon/2)$ yields $d_B = \top$.
  - Support-preserving (`Fin 4`, [`ThresholdComplex.lean`](Papers/arxiv_2503_22308/ThresholdComplex.lean) & [`ThresholdCounterexamples.lean`](Papers/arxiv_2503_22308/ThresholdCounterexamples.lean)): `bottleneckDist_crossPerturbBase_single` proves $d_B \ge 3/20$ between `crossPerturbBase η` and `crossPerturbSingle η` (identical support, differing only at $(0, 3)$ by $2\eta$) for all $0 < \eta \le 1/10$; `counterexample_lemma1_and_thm4_concrete` specializes $\eta = 1/1000$, giving $|P'_{03} - P_{03}| = 1/500 < 1/100$ yet $d_B \ge 3/20 > 1/100$.
- **Formal repair ([`StabilityTheorem.lean`](Papers/arxiv_2503_22308/StabilityTheorem.lean))**:
  - `local_stability_single_entry`: under off-diagonal support preservation and weak threshold-order preservation, $d_B(D(P), D(P')) \le |P'_{i_0 j_0} - P_{i_0 j_0}| < \varepsilon$.
  - `local_stability_single_entry_of_lt_gap` and `local_stability_single_entry_of_distinct`: guarantee order preservation whenever $(i_0, j_0)$ is diagonal (by `local_stability_diag_entry`) or satisfies $|P'_{i_0 j_0} - P_{i_0 j_0}| < \mathrm{minOffDiagThresholdGap}(P)$ with no collision on existing equal off-diagonal entries (automatic under `HasDistinctPosOffDiag P`).

---

### 3. `Theorem 1` (`main.tex:226–240`), `Theorem 4` (`main.tex:752–766`), and `Step 2` (`main.tex:840–854`)

- **Compiled statements**: `Theorem 1` and `Theorem 4` assert that for all $n$-state Markov transition matrices $P, P'$ with $\|P - P'\|_\infty < \delta$, the bottleneck distance satisfies $d_B(D(P), D(P')) < C \delta$ where $C$ depends only on the Markov process (`Step 2` gives $d_B < l \delta$ with $l \le n^2$).
- **Note**: Both mechanisms from Item 2 persist for genuine row-stochastic matrices:
  1. **Zero-to-positive perturbation**: Arbitrarily small $\delta$-perturbations of row-stochastic matrices can create new 1-cells and change the number of essential persistence points, yielding $d_B(D(P), D(P')) = \top$.
  2. **Support-preserving threshold crossing**: Even when restricted to row-stochastic matrices with identical nonzero entry support, there is no constant $C \in \mathbb{R}$ bounding $d_B(D(P), D(P')) < C \delta$ uniformly as $\delta \to 0$.
  3. **Trivial-perturbation boundary (`P = P'`)**: In `Step 2` (`main.tex:850`), $l$ denotes the number of nonzero entries of $P - P'$; when $P = P'$, $l = 0$ and the strict bound $d_B < l\delta = 0$ cannot hold ($0 < 0$), which requires either $P \ne P'$ or $C = \max(1, n^2)$.
- **Lean 4 counterexample and formalization**:
  - Zero-to-positive (`Fin 2`, [`StabilityCounterexamples.lean`](Papers/arxiv_2503_22308/StabilityCounterexamples.lean)): `exists_rowStochastic_bottleneckDist_eq_top` constructs for every $\delta > 0$ row-stochastic matrices `zeroPerturbBase` and `zeroPerturbStoch η` with $\|P - P'\|_\infty < \delta$ and $d_B = \top$.
  - Support-preserving (`Fin 4`, [`ThresholdCounterexamples.lean`](Papers/arxiv_2503_22308/ThresholdCounterexamples.lean)): `not_stability_theorem_1_support_preserving` proves that for every $C : \mathbb{R}$ there exist $4 \times 4$ row-stochastic matrices `crossPerturbBase η` and `crossPerturbStoch η` with identical nonzero support and $\delta > 0$ satisfying $\|P - P'\|_\infty < \delta$ and $\neg (d_B < C\delta)$; `counterexample_lemma1_and_thm4_concrete` ($\eta = 1/1000$, $\delta = 1/400$) refutes $d_B < n^2 \delta = 16 / 400$ with $d_B \ge 3 / 20$.
- **Formal repairs & non-vacuity witnesses ([`StabilityTheorem.lean`](Papers/arxiv_2503_22308/StabilityTheorem.lean))**:
  - `stability_of_stepwise_decomposition` (global bound with $C = \max(1, n^2)$ via `stepMatrix`) and `stability_of_stepwise_decomposition_of_distinct` ($d_B < l\delta \le n^2\delta$ for $P \ne P'$ under `HasDistinctPosOffDiag P`): faithful stepwise repairs under matching off-diagonal support, $\|P - P'\|_\infty < \mathrm{minOffDiagThresholdGap}(P) / 2$, and no split off-diagonal ties.
  - `stability_of_generic_perturbation` and `stability_of_generic_perturbation_of_distinct`: sharper direct stability theorem giving $d_B(D(P), D(P')) \le \|P - P'\|_\infty < \delta$ (constant $C = 1$) via `bottleneckDist_morsePersistenceDiagram_le_of_orderPreserving`.
  - `stability_witness_prelim` and `stability_witness_generic`: concrete `Fin 3` row-stochastic pairs jointly inhabiting every hypothesis of both the stepwise and $C = 1$ repaired stability theorems.

---

### 4. `Algorithm 1` (`main.tex:480–520`): Directed-Edge & Zero-Reverse-Check Discrepancies

- **Compiled pseudocode**: Line 488 defines $E$ as the set of directed edges $(N_i, N_j)$ with $P(N_i \to N_j) > 0$, lines 494 and 499 iterate only over $(N_i, N_j) \in E$ with $i < j$, line 504 checks $P(N_j \to N_i) \le \gamma$ without requiring $0 < P(N_j \to N_i)$ (alongside repeated deletion at lines 502/506 and unguarded $V_k, V_m$ pairs at line 511).
- **Discrepancies**:
  1. **Omitted reverse-only undirected edges (`main.tex:488, 494, 499`)**: When $i < j$, $P_{ij} = 0$, and $P_{ji} > 0$, the edge $\{N_i, N_j\}$ belongs to the undirected state complex of `main.tex:547`, yet $(N_i, N_j) \notin E$ and $(N_j, N_i)$ fails $i < j$, so literal Step 1–2 skips it completely.
  2. **Unguarded zero-probability reverse merge (`main.tex:504`)**: Whenever $P_{ij} > 0$, $i < j$, and $P_{ji} = 0 \le \gamma$ (for any $\gamma \ge 0$), literal line 504 merges $N_j$ with $\{N_i, N_j\}$ despite zero transition probability $P(N_j \to N_i) = 0$.
- **Formal disproofs ([`MarkovMultivector.lean`](Papers/arxiv_2503_22308/MarkovMultivector.lean))**:
  - `alg1Literal_omits_reverse_edge` on `alg1MissingEdgeCounterexample` (`Fin 2`, `!![1, 0; 1/2, 1/2]`): `{edgeCell ...}` belongs to `algStep1Init P` and the valid `1/2`-multivector of state `1`, yet `∀ i j, i < j → ¬ alg1LiteralEdge P i j`.
  - `alg1Literal_unguarded_zero_reverse_merge` on `alg1UnguardedZeroMergeCounterexample` (`Fin 2`, `!![1/2, 1/2; 0, 1]`): `(0 : Fin 2) < 1`, `alg1LiteralEdge P 0 1`, and `P 1 0 ≤ 0` trigger literal line 504 at `γ = 0`, whereas `(markovMultivectorField P 0).block (vertexCell P 1) = {vertexCell P 1}`.
- **Formal repair ([`MarkovMultivector.lean`](Papers/arxiv_2503_22308/MarkovMultivector.lean))**:
  - `markovSupportGraph`, `algStep1Init`, `algStep2Candidates` (requiring `0 < P i j ∧ P i j ≤ γ` over unordered pairs `0 < P i j ∨ 0 < P j i`), `OverlapMergeStep` (`A ≠ B`), and `algStep3_strata_eq_markovMultivectorField`, matching `main.tex:547`.

---

### 5. `Theorem 3` Proof Remark (`main.tex:644`): "$G_{\gamma_1}$ is a subgraph of $G_{\gamma_2}$"

- **Compiled remark**: The proof of `Theorem 3` (`main.tex:644`) asserts that for $\gamma_1 < \gamma_2$, "$G_{\gamma_1}$ is actually a subgraph of $G_{\gamma_2}$".
- **Note**: Increasing $\gamma$ merges multivectors in $\mathcal{V}_{\gamma_1}$ into larger strata in $\mathcal{V}_{\gamma_2}$, removing individual multivectors from `strata` and strictly reducing the number of vertices of the $M$-graph. Hence $G_{\gamma_1}$ is neither a vertex subset nor an isomorphic subgraph of $G_{\gamma_2}$ in general.
- **Formal disproof ([`MorsePersistence.lean`](Papers/arxiv_2503_22308/MorsePersistence.lean))**:
  - `mGraph_not_subgraph_of_lt`: on `alg1UnguardedZeroMergeCounterexample` with `γ₁ = 0 < 1 / 2 = γ₂`, `{vertexCell P 0} ∈ (markovMultivectorField P 0).strata` yet `{vertexCell P 0} ∉ (markovMultivectorField P (1 / 2)).strata`, and `Nat.card (markovMultivectorField P (1 / 2)).Multivector < Nat.card (markovMultivectorField P 0).Multivector` (`2 < 3`).
- **Formal repair (`MultivectorField.lean` & [`MorsePersistence.lean`](Papers/arxiv_2503_22308/MorsePersistence.lean))**:
  - `TopologicalSpace.CombinatorialMultivectorField.coarsenMap` and `coarsenMap_hom` construct the canonical surjection and quiver homomorphism $G_{\gamma_1} \to G_{\gamma_2}$, yielding `exists_sccUnion_subset_of_coarsens` and `exists_morseSet_subset_of_lt` without assuming $G_{\gamma_1} \subseteq G_{\gamma_2}$.

## Source & Attribution

- **Title**: *Persistent homology of Morse decomposition in Markov chains based on combinatorial multivector fields*
- **Author(s)**: Donald Woukeng
- **Copyright**: Copyright © 2025 Donald Woukeng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.22308 (`arXiv:2503.22308v1`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Conventions

- **Verification status**: Every module compiles without `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized theorems or open-conjecture hypotheses.
- **Coverage**: Formalizes all compiled definitions, constructions, topological/poset preliminaries, algorithms, theorems, lemmas, and worked numerical examples in `main.tex` (`arXiv:2503.22308v1`).
- **Stability statements, Algorithm 1, and formalization notes**: As detailed in `## Formalization Notes`, the unguarded statements of `Theorem 1`, `Theorem 4`, `Lemma 1`, and `Step 1` in `arXiv:2503.22308v1` do not hold without off-diagonal support preservation, threshold-order preservation (or a half-gap perturbation bound with tie preservation), and non-stochastic intermediate coordinate steps; in addition, literal `Algorithm 1` (`main.tex:488–516`) omits reverse-only edges and zero-probability checks and `main.tex:644` inaccurately writes "$G_{\gamma_1}$ is a subgraph of $G_{\gamma_2}$". Both formal counterexamples on genuine Markov matrices (`MarkovMultivector.lean`, `MorsePersistence.lean`, `StabilityCounterexamples.lean`, `ThresholdCounterexamples.lean`) and sharp amended theorems with `Fin 3` joint-satisfiability witnesses (`StabilityTheorem.lean`) are formalized.
- **Undirected edge convention in Algorithm 1**: Following the paper's proof (`main.tex:547`) and worked examples (`main.tex:575, 878–914`), edges in the Markov cell complex are indexed by unordered pairs $\{i, j\}$ ($i \neq j$) with $P_{ij} > 0$ or $P_{ji} > 0$, merged via both directional threshold checks $0 < P_{ij} \le \gamma$ and $0 < P_{ji} \le \gamma$.
- **Conley homology coefficients & persistence diagram figure**: The homological Conley index (`ConleyHomology`) and 1D topological index (`morseTopologicalIndex`) are formalized using relative simplicial homology over `ℚ` (`RelativeSimplicialHomology`), matching the paper's 1-dimensional Betti-number computations in Sections 2.3, 4.1, and 5. Figure `persis.png` (`main.tex:941`) plots the 7-point persistence diagram on `[0, 0.5] × [0, 0.5]`, placing the six `(0, 0)` and `(0, 1)` points at `(0, 0.15)`, `(0, 0.17)`, and `(0, 0.23)` and the immortal `(1, 1)` point at `(0.23, 0.5)` (representing `p_7 = (0.23, ∞, (1, 1))`), matching the diagram proved formally in `morsePersistenceDiagram_exampleMarkovMatrix`.

## Module Map

### Paper Modules (`Papers/arxiv-2503.22308`)
- `Papers/arxiv_2503_22308.lean`: Root export module for `Papers.arxiv_2503_22308`.
- [`MarkovMultivector.lean`](Papers/arxiv_2503_22308/MarkovMultivector.lean): Engelking locally closed equivalences, finite poset / Alexandroff upper-topology duality, discrete-time Markov chains, `MarkovCell`, `markovMultivectorField`, `Algorithm 1` (plus literal pseudocode discrepancy witnesses `alg1Literal_omits_reverse_edge`, `alg1Literal_unguarded_zero_reverse_merge`), overlap merging, and coarsening filtration (`Theorem 2`).
- [`MorsePersistence.lean`](Papers/arxiv_2503_22308/MorsePersistence.lean): `ConleyHomology`, critical/regular cell sets, `morseTopologicalIndex`, 1D Betti-number index formulas, `morseSets` coarsening/no-splitting (`Theorem 3`, plus `mGraph_not_subgraph_of_lt`), elder-rule `morsePersistenceDiagram`, and order-preserving bottleneck stability.
- [`StabilityTheorem.lean`](Papers/arxiv_2503_22308/StabilityTheorem.lean): Entrywise sup-norm bridges, `minOffDiagThresholdGap`, diagonal-entry invariance, repaired `Lemma 1` (`local_stability_single_entry*`), stepwise decomposition (`stepMatrix`, `diffCoords`), repaired `Theorem 1` / `Theorem 4`, improved `C = 1` bound (`stability_of_generic_perturbation*`), and `Fin 3` witnesses (`stability_witness_prelim`, `stability_witness_generic`).
- [`ExamplesAndCounterexamples.lean`](Papers/arxiv_2503_22308/ExamplesAndCounterexamples.lean): Worked 3-state `exampleMarkovMatrix` (`Example 1` and Section 5), explicit threshold multivector fields and Morse sets, topological indices `(1, 1)` and `(0, 1)`, and the 7-point diagram `morsePersistenceDiagram_exampleMarkovMatrix`.
- [`StabilityCounterexamples.lean`](Papers/arxiv_2503_22308/StabilityCounterexamples.lean): Lower bounds for essential points, impossibility of single-entry row-stochastic steps (`Step 1` refutation), and `Fin 2` zero-to-positive counterexamples yielding `d_B = ⊤`.
- [`ThresholdComplex.lean`](Papers/arxiv_2503_22308/ThresholdComplex.lean): Parametric 4-state threshold-crossing complex `crossMatrix`, support-preserving perturbations `(crossPerturbBase η, crossPerturbStoch η, crossPerturbSingle η)`, and explicit `(H_1, Ind_1)` cluster indices.
- [`ThresholdCounterexamples.lean`](Papers/arxiv_2503_22308/ThresholdCounterexamples.lean): Support-preserving `Fin 4` threshold-crossing counterexamples showing `d_B ≥ 3 / 20` for arbitrarily small row-stochastic and single-entry perturbations.

### Shared Mathematical Infrastructure (`PaperLib/`)
- `PaperLib.Topology.Sets.AlexandroffConvexity`: Locally closed sets (`mouth`), Engelking characterizations, finite Alexandroff $T_0$/poset duality, and order-convexity characterization.
- `PaperLib.Dynamics.Topological.MultivectorField`: Combinatorial multivector fields, M-graph quiver, strongly connected component Morse decomposition, and coarsening/no-splitting hierarchy.
- `PaperLib.AlgebraicTopology.SimplicialComplex.RelativeHomology`: Relative simplicial chain complexes over a commutative ring and simplicial Betti numbers for pairs `(K, A)`.
- `PaperLib.AlgebraicTopology.PersistentHomology.ExtendedBottleneck`: Index-tagged persistence points with extended (`WithTop ℝ`) death times, multiset persistence diagrams, partial matchings, and `bottleneckDist` triangle inequality / metric bounds.

## Source Correspondence

| Source (`main.tex`) | Description | Primary Lean Declarations |
|:--- |:--- |:--- |
| Section 1.2 (`226–240`) | `Theorem 1` (global stability overview; repaired + disproved unguarded) | `stability_of_stepwise_decomposition`, `stability_of_generic_perturbation`, `exists_rowStochastic_bottleneckDist_eq_top`, `not_stability_theorem_1_support_preserving` |
| Section 2.2 (`263–287`) | Engelking locally closed `Proposition` & finite poset Alexandroff `Theorem` | `engelking_locallyClosed_equivalences`, `engelking_locallyClosed_biInter`, `finite_poset_alexandroff_duality`, `poset_closure_eq`, `poset_boundary_eq`, `poset_isLocallyClosed_iff_ordConnected` |
| Section 2.3 (`300–351`) | Multivector fields, Conley homology, criticality, M-graph & Morse sets | `CombinatorialMultivectorField`, `ConleyHomology`, `isCriticalCellSet`, `isRegularCellSet`, `morseSets` |
| Section 2.4 (`377–458`) | Markov chains, distribution law, transition diagram, 3-state example | `markovDistribution`, `markovDistribution_succ`, `hasTransition`, `prelimMarkovMatrix` |
| Section 3.1 (`480–553`) | `Algorithm 1` & `Theorem 2` (multivector validity & coarsening filtration) | `algStep1Init`, `algStep2Candidates`, `OverlapMergeStep`, `algStep3_exists_terminal`, `algStep3_strata_eq_markovMultivectorField`, `markovMultivectorField_valid`, `markovMultivectorField_coarsens_of_le`, `alg1Literal_omits_reverse_edge`, `alg1Literal_unguarded_zero_reverse_merge` |
| Section 3.1 (`555–599`) | `Example 1` (3-state multivector construction at $\gamma = 0.2$) | `exampleMarkovMatrix`, `strata_exampleMarkovMatrix_one_fifth` |
| Section 3.2 (`602–652`) | `Theorem 3` (Morse set coarsening, nesting, and no-splitting) | `exists_morseSet_subset_of_lt`, `morseSet_eq_sUnion_of_le`, `morseSets_interleaving`, `mGraph_not_subgraph_of_lt` |
| Sections 4.1–4.2 (`670–748`) | Topological index `(H_1, Ind_1)`, persistence diagram & bottleneck distance | `morseTopologicalIndex`, `posOffDiagThresholds`, `morsePersistenceDiagram`, `Metric.bottleneckDist` |
| Section 4.2.3 (`752–854`) | `Theorem 4`, `Lemma 1`, `Step 1`, `Step 2` (repaired + disproved unguarded) | `local_stability_single_entry*`, `stepMatrix`, `diffCoords`, `stability_of_stepwise_decomposition_of_distinct`, `rowStochastic_eq_of_differ_at_most_one`, `counterexample_lemma1_and_thm4_concrete` |
| Section 5 (`858–944`) | Worked 3-state persistence computation (`7` persistence points) & diagonal invariance | `local_stability_diag_entry`, `morseTopologicalIndex_exampleCluster01`, `morseTopologicalIndex_exampleCluster2`, `morsePersistenceDiagram_exampleMarkovMatrix` |
