# On the independent set polynomial of graphs and claw-free graphs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following discrepancies were identified in the compiled LaTeX source of
`arXiv:2505.22766v2` (`Lat18.tex`) during formalization. Each entry
below cites the exact compiled location, gives a compiling Lean counterexample on genuine
`SimpleGraph` carriers, and points to the formalized adjusted formulation.

---

### 1. Closed zero-free disk in Theorem 2.2 when `Φ = 0`

- **Location**: `arXiv:2505.22766v2`, `Lat18.tex`, Theorem 2.2 (eq. (2.5),
  lines 502–506).
- **Note**: Equation (2.5) asserts that for every claw-free graph `G` with maximum
  degree `Δ` and maximum neighborhood independent-pair count `Φ`, the univariate independence
  polynomial `Z_G(z)` has no zeros in the closed disk `|z| ≤ 1 / (Δ + 1 + 2√Φ)`. When `Φ = 0`,
  the optimization in the proof (lines 517–520) sends `μ → +∞` rather than attaining a finite
  maximum at `μ = 1 / √Φ`, so the boundary circle `|z| = 1 / (Δ + 1)` can contain a root. In
  particular, for the complete graph `K₂`, one has `Δ = 1`, `Φ = 0`, and
  `Z_{K₂}(z) = 1 + 2z`, which vanishes at `z = -1/2` with `|-1/2| = 1 / (1 + 1 + 2√0)`.
- **Lean counterexample**:
  `Papers.arxiv_2505_22766.top_fin_two_clawFree_closed_disk_counterexample`
  in `Papers/arxiv_2505_22766/ClawFreeBounds.lean`.
- **Amended statements**:
  - `clawFree_zero_free_closed`: the closed disk `‖z‖ ≤ 1 / (Δ + 1 + 2√Φ)` is zero-free whenever
    `0 < Φ`.
  - `clawFree_zero_free_open`: the open disk `‖z‖ < 1 / (Δ + 1 + 2√Φ)` is zero-free for every
    finite claw-free graph (including `Φ = 0`).
  - `clawFree_smallestRealIndepRoot_le`: equation (2.6),
    `λ₁(G) ≤ -1 / (Δ + 1 + 2√Φ)`, holds as stated for every finite nonempty claw-free graph.

---

### 2. Evaluation of `Z_G(1)` in terms of `m`-invariant forests

- **Location**: `arXiv:2505.22766v2`, `Lat18.tex`, Section 3, display equation after eq. (3.3)
  (lines 767–769).
- **Note**: Substituting `z = 1` into Theorem 3.2 (eq. (3.2)), the paper states
  `Z_G(1) = 2^{|V|} ∑_{F ∈ 𝔉_{G,m}} (-1)^{‖F‖}`. In fact, setting `z = 1` in eq. (3.2)
  yields `z / (1 + z) = 1/2` (without alternating signs on `|V_F|`), so the summand carries
  `(-1)^{|F|} (1/2)^{|V_F|}` rather than `(-1)^{‖F‖}`. On `K₂` with any partition scheme `m`,
  the two `m`-invariant forests are `∅` (`‖∅‖ = 0`) and `{e}` (`‖{e}‖ = 1`), giving
  `2² ((-1)⁰ + (-1)¹) = 0`, whereas `Z_{K₂}(1) = 3`.
- **Lean counterexample**:
  `Papers.arxiv_2505_22766.top_fin_two_eval_one_counterexample`
  in `Papers/arxiv_2505_22766/PolymerRepresentation.lean`.
- **Amended statements**:
  - `aeval_one_eq_sum_invForests`:
    `Z_G(1) = 2^{|V|} ∑_{F ∈ m.invForests} (-1)^{|F|} (1/2)^{|V_F|}` over `ℂ`.
  - `eval_one_eq_sum_invForests`:
    `Z_G(1) = ∑_{F ∈ m.invForests} (-1)^{|F|} 2^{|V| - |V_F|}` over `ℤ`.

---

### 3. Connectedness and componentwise simpliciality in Propositions 2.4 and 2.5

- **Location**: `arXiv:2505.22766v2`, `Lat18.tex`, Proposition 2.4 (eq. (2.8), lines
  555–560) and the prose/statement of Proposition 2.5 (eq. (2.9), lines 562–573).
- **Note**: When quoting Leake–Ryder Proposition 5.3 and Corollary 4.9, Proposition 2.4
  omits the hypothesis that `G` is connected (or that `δ` is taken componentwise), and the
  informal characterization of simplicial graphs on line 562 ("those containing a simplicial
  clique") requires only a single simplicial clique rather than one in every connected component.
  For the disconnected claw-free graph `G_sch ⊕g K₂` (disjoint union of the Schläfli graph and an
  edge), we have `ω = 6`, `δ = 1`, and the `K₂` component is a simplicial clique, so
  `max(ω - 1, δ) = ω - 1 = 5` and `-1 / (4 · 5) = -1/20 = -0.05`. However,
  `λ₁(G_sch ⊕g K₂) = λ₁(G_sch) > -0.048706 > -1/20`, contradicting both unguarded statements.
- **Lean counterexamples**:
  `Papers.arxiv_2505_22766.schlafliDisjointK2_counterexample_proplery` and
  `Papers.arxiv_2505_22766.schlafliDisjointK2_counterexample_corolery2`
  in `Papers/arxiv_2505_22766/SchlafliGraph.lean`.
- **Amended statements**:
  - `clawFree_connected_smallestRealIndepRoot_lt` (Proposition 2.4 for finite connected claw-free
    graphs on at least two vertices) in `Papers/arxiv_2505_22766/LeakeRyder.lean`.
  - `simplicial_smallestRealIndepRoot_lt` (Proposition 2.5 under `IsSimplicialGraph`, requiring a
    simplicial clique in each connected component) in `Papers/arxiv_2505_22766/LeakeRyder.lean`.

---

### 4. Linear coefficient of `φ_v(μ)` for the Schläfli graph

- **Location**: `arXiv:2505.22766v2`, `Lat18.tex`, Section 2, Schläfli graph example (line 547;
  matching the shift in eq. (2.4) on line 464).
- **Note**: In lines 361 and 424, `φ_v(μ)` is defined as the sum over independent subsets of
  the open neighborhood `Γ_G(v)`, while the denominator in Theorem 1.1 and Corollary 2.1 is
  `μ + φ_v(μ)`. On line 547, the paper writes `φ_v(μ) = 1 + 17μ + 40μ²` for the 16-regular Schläfli
  graph `G_sch`. Because each vertex has degree `16` and `40` independent pairs in its open
  neighborhood, the exact open-neighborhood sum is `φ_v(μ) = 1 + 16μ + 40μ²`, whereas
  `1 + 17μ + 40μ²` is the denominator `μ + φ_v(μ)` (so the resulting numerical bound on line 548,
  `λ₁(G_sch) ≤ -1 / (17 + 2√40) ≈ -0.03373`, is unaffected).
- **Lean witness**:
  `Papers.arxiv_2505_22766.schlafliGraph_fpNeighborhoodSum_eq`
  (`schlafliGraph.fpNeighborhoodSum (fun _ ↦ μ) v = 1 + 16 * μ + 40 * μ ^ 2`) and
  `Papers.arxiv_2505_22766.schlafliGraph_add_fpNeighborhoodSum_eq`
  (`μ + schlafliGraph.fpNeighborhoodSum (fun _ ↦ μ) v = 1 + 17 * μ + 40 * μ ^ 2`)
  in `Papers/arxiv_2505_22766/SchlafliGraph.lean`.

## Source & Attribution

- **Title**: *On the independent set polynomial of graphs and claw-free graphs*
- **Author(s)**: Paula M. S. Fialho, Aldo Procacci
- **Copyright**: Copyright © 2025 Paula M. S. Fialho, Aldo Procacci (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.22766 (`arXiv:2505.22766v2`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
- **Entrypoint**: `Papers/arxiv_2505_22766.lean` (`namespace Papers.arxiv_2505_22766`)
- **Axioms**: All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope

This formalization covers every compiled definition, lemma, proposition, theorem, corollary,
example, and numerical bound in `arXiv:2505.22766v2` (`Lat18.tex`), including self-contained
proofs of the cited background theorems used by the paper (the Fernández–Procacci zero-free
criterion, Mantel's theorem, Leake–Ryder Proposition 5.3 and Corollary 4.9, the Penrose identity,
and existence of Kruskal minimal-tree partition schemes) on canonical `SimpleGraph` carriers.
Minor discrepancies found during formalization (each accompanied by a compiling Lean
counterexample and sharp amended statement) are documented in `## Formalization Notes`.

## Module Structure

| Module | Paper Sections & Content |
|:--- |:--- |
| `PaperLib/Combinatorics/SimpleGraph/FernandezProcacci.lean` | Reusable library module: multivariate independence polynomial (`SimpleGraph.mvIndependenceEval`), smallest real root (`SimpleGraph.smallestRealIndepRoot`), Fernández–Procacci neighborhood sum and radius (`SimpleGraph.fpNeighborhoodSum`, `SimpleGraph.fpRadius`), and full inductive proof of the Fernández–Procacci theorem (`SimpleGraph.mvIndependenceEval_ne_zero_of_norm_le_fpRadius`). |
| `Papers/arxiv_2505_22766/ClawFreeBounds.lean` | Section 1 (Theorem 1.1) and Section 2 (Corollary 2.1, triangle-free comparison with Shearer's radius, neighborhood bound, Theorem 2.2, Mantel bound, Corollary 2.3, parameter comparison with Leake–Ryder, and `Φ = 0` boundary counterexample on `K₂`). |
| `Papers/arxiv_2505_22766/LeakeRyder.lean` | Section 2 (Propositions 2.4 and 2.5): simplicial cliques and simplicial graphs (including all finite line graphs), multivariate independence polynomial expansions, and complete proofs of Leake–Ryder Proposition 5.3 (connected claw-free graphs) and Corollary 4.9 (simplicial graphs). |
| `Papers/arxiv_2505_22766/SchlafliGraph.lean` | Section 2 (Schläfli graph example and Table 1): explicit 27-vertex 16-regular Schläfli graph, vertex-transitivity via three explicit automorphisms, claw-freeness, `Φ = 40`, `ω = 6`, non-simpliciality, exact polynomial `1 + 27x + 135x² + 45x³`, root bracket `-0.048706 < λ₁ < -0.048705`, Table 1 bounds, and disconnected counterexample `G_sch ⊕g K₂`. |
| `Papers/arxiv_2505_22766/PartitionScheme.lean` | Section 3 (Definition 3.1) and Section 3.1 (Lemma 3.3): edge-induced subgraphs, unique connected edge-component decomposition, trees and forests, Euler's formula `|V_F| = |F| + ‖F‖`, `PartitionScheme`, the Penrose identity over `ℤ`, arbitrary commutative rings, and `ℂ`, and Kruskal minimal-tree partition scheme existence (`nonempty_partitionScheme`). |
| `Papers/arxiv_2505_22766/PolymerRepresentation.lean` | Section 3 (Theorem 3.2 and special evaluations) and Section 3.1 (proof of Theorem 3.2): occupation-number lattice gas, Mayer edge expansion, polymer gas factorization, partition-scheme forest representation of `Z_G(z)`, evaluations at `z = -1`, `z = -1/2`, and repaired `z = 1`, and `K₂` counterexample for the unscaled `z = 1` formula. |
| `Papers/arxiv_2505_22766.lean` | Umbrella module re-exporting all five paper modules. |

## Theorem Index

| Paper Result (`arXiv:2505.22766v2`) | Lean Declaration |
|:--- |:--- |
| Theorem 1.1 (Fernández–Procacci) | `SimpleGraph.mvIndependenceEval_ne_zero_of_norm_le_fpRadius`, `Papers.arxiv_2505_22766.fernandez_procacci` |
| Corollary 2.1 (eqs. (2.1)–(2.2)) | `Papers.arxiv_2505_22766.univariate_zero_free_of_fp`, `univariate_zero_free_of_fp_inf'` |
| Triangle-free comparison (`Lat18.tex:428–445`) | `fpNeighborhoodSum_const_of_cliqueFree_three`, `univariate_zero_free_triangleFree` |
| Claw-free neighborhood identity / bound (eq. (2.4)) | `fpNeighborhoodSum_const_eq_of_isClawFree`, `fpNeighborhoodSum_const_le_of_isClawFree`, `add_fpNeighborhoodSum_const_le_of_isClawFree` |
| Theorem 2.2 (eqs. (2.5)–(2.6)) | `clawFree_zero_free_closed` (`0 < Φ`), `clawFree_zero_free_open` (all claw-free graphs), `clawFree_smallestRealIndepRoot_le`, `clawFree_smallestRealIndepRoot_lt` |
| Mantel bound `Φ ≤ Δ² / 4` (`Lat18.tex:527–528`) | `indepPairCount_le_sq_div_four`, `maxNeighborIndepPairs_le_sq_div_four` |
| Corollary 2.3 (eq. (2.7)) | `clawFree_smallestRealIndepRoot_le_inv_two_mul_maxDegree_add_one` |
| Proposition 2.4 (eq. (2.8), Leake–Ryder Prop. 5.3) | `clawFree_connected_smallestRealIndepRoot_lt`, `clawFree_connected_smallestRealIndepRoot_le` |
| Proposition 2.5 (eq. (2.9), Leake–Ryder Cor. 4.9) | `simplicial_smallestRealIndepRoot_lt`, `simplicial_smallestRealIndepRoot_le`, `isSimplicialGraph_lineGraph`, `lineGraph_smallestRealIndepRoot_lt` |
| Comparison of eqs. (2.7) and (2.8) (`Lat18.tex:579`) | `bdelta_gt_lery_iff` |
| Schläfli graph example & Table 1 | `schlafliGraph`, `schlafliGraph_isClawFree`, `schlafliGraph_maxNeighborIndepPairs`, `schlafliGraph_cliqueNum`, `schlafliGraph_not_isSimplicialGraph`, `schlafliGraph_independencePolynomial`, `schlafliGraph_smallestRealIndepRoot_bounds`, `schlafliGraph_theorem_clawteo_bound`, `schlafliGraph_corollary_clawcoro_bound`, `schlafliGraph_proposition_proplery_bound` |
| Definition 3.1 (partition scheme) | `PartitionScheme`, `minimalTreePartitionScheme`, `nonempty_partitionScheme` |
| Theorem 3.2 (eq. (3.2)) | `independencePolynomial_eq_partitionScheme`, `independencePolynomial_eq_partitionScheme_poly`, `independencePolynomial_eq_partitionScheme_polynomial` |
| Special evaluations (eq. (3.3), `z = -1/2`, `z = 1`) | `eval_neg_one_eq_sum_spanning_invForests`, `aeval_neg_half_eq_sum_invForests`, `aeval_one_eq_sum_invForests`, `eval_one_eq_sum_invForests` |
| Polymer gas factorization (eqs. (3.8) and (3.10)) | `independencePolynomial_eq_sum_occupation`, `independencePolynomial_eq_polymerPartitionFunction`, `polymerActivity_eq_invSpanningTrees`, `polymerPartitionFunction_eq_sum_invForests` |
| Lemma 3.3 (eq. (3.9), Penrose identity) | `penrose_identity`, `penrose_identity_ring`, `penrose_identity_complex` |
