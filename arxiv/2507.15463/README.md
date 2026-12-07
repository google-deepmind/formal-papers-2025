# Paired Many-to-Many 2-Disjoint Path Cover of Johnson Graphs (`arXiv:2507.15463v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies identified while formalizing
Jinhao Liu and Huazhong Lü, *"Paired many-to-many 2-disjoint path cover of Johnson graphs"*,
`arXiv:2507.15463v1`.

### 1. Lemma 8 — Omitted Lower Bound $n \ge 4$

- **Source location**: `Paired_many-to-many_2-disjoint_path_cover_of_Johnson_graphs.tex`, Section 2,
  Lemma 8, lines 172–174 (`arXiv:2507.15463v1`).
- **Source statement**:
  > Let $A = \{a_1, a_2, \cdots, a_m\}$, $1 \le a_1 < \cdots < a_m \le n - 1$. Then $QJ(n, A)$ is
  > paired 2-coverable.
- **Note**: Unlike Lemmas 5 and 6 (lines 140, 142, 157) and Theorem 9 (line 286), which
  explicitly assume $n \ge 4$ (and $|V(QJ(n, A))| \ge 4$ in Theorem 9), the statement of Lemma 8
  omits $n \ge 4$, even though Case 1 of its proof (line 178) invokes Theorem 4 ($n \ge 4$) and
  Cases 2–4 invoke Lemmas 5 and 6 ($n \ge 4$). When $n = 3$ and $A = \{1\}$ (so $m = 1$ and
  $1 \le a_1 = 1 \le 2 = n - 1$, satisfying Section 1's standing convention that $A$ is a nonempty
  subset of $[n]$), $QJ(3, \{1\}) \cong J(3, 1) \cong K_3$ has $\binom{3}{1} = 3 < 4$ vertices and
  therefore admits no pair of disjoint 2-element terminal sets $S = \{u, x\}$ and $T = \{v, y\}$.
  The same holds for $n = 3, A = \{2\}$ and for $n = 2, A = \{1\}$.
- **Lean counterexample**:
  - `Papers.arxiv_2507_15463.card_quasiJohnsonVertex_fin_three_singleton_one` and
    `Papers.arxiv_2507_15463.not_isPairedTwoCoverable_quasiJohnsonGraph_fin_three_singleton_one`
    (`Papers/arxiv_2507_15463/QuasiJohnsonThree.lean`) verify on `Fin 3` with `A = {1}` that
    `Fintype.card (QuasiJohnsonVertex (Fin 3) {1}) = 3` and
    `¬ IsPairedTwoCoverable (quasiJohnsonGraph (Fin 3) {1})`.
  - `Papers.arxiv_2507_15463.exists_counterexample_lemma_eight`
    (`Papers/arxiv_2507_15463/QuasiJohnsonThree.lean`) packages the explicit witness `n = 3, A = {1}`
    satisfying `1 ≤ n`, `A.Nonempty`, and `∀ a ∈ A, 1 ≤ a ∧ a ≤ n - 1`.
- **Amended statements**:
  - `Papers.arxiv_2507_15463.isPairedTwoCoverable_quasiJohnsonGraph_of_lt` and
    `Papers.arxiv_2507_15463.isPairedTwoCoverable_quasiJohnsonGraph_fin_of_lt`
    (`Papers/arxiv_2507_15463/QuasiJohnsonCover.lean`) prove Lemma 8 under the intended assumption
    `4 ≤ n` (`4 ≤ Fintype.card V`), which suffices for Theorem 9 (since Theorem 9 explicitly
    assumes `n ≥ 4`).
  - `Papers.arxiv_2507_15463.isPairedTwoCoverable_quasiJohnsonGraph_of_lt_iff` and
    `Papers.arxiv_2507_15463.isPairedTwoCoverable_quasiJohnsonGraph_fin_of_lt_iff`
    (`Papers/arxiv_2507_15463/QuasiJohnsonCover.lean`) establish the exact necessary-and-sufficient
    characterization across all $n$: for any nonempty $A \subseteq [1, n - 1]$, $QJ(n, A)$ is paired
    2-coverable if and only if $4 \le n$ or $(n = 3 \land A = \{1, 2\})$.

## Source & Attribution

- **Title**: *Paired many-to-many 2-disjoint path cover of Johnson graphs*
- **Author(s)**: Jinhao Liu, Huazhong Lü
- **Copyright**: Copyright © 2025 Jinhao Liu, Huazhong Lü (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.15463 (`arXiv:2507.15463v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory provides a complete formalization of `arXiv:2507.15463v1` in Lean with standard
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external
axioms. All definitions, intermediate lemmas, examples, and main theorems of Sections 1 and 2 are
formalized inside `namespace Papers.arxiv_2507_15463` on general finite ground types `V` as well
as specialized to `Fin n`:

1. **Paired 2-disjoint path covers and Hamilton-connectedness**:
   - Every paired 2-coverable simple graph has at least four vertices, is finite, and is
     Hamilton-connected (`IsPairedTwoCoverable.isHamiltonConnected`).
   - Conversely, the 8-vertex graph `augmentedCubeGraph` obtained from the 3-dimensional hypercube
     `SimpleGraph.hypercubeGraph 3` by adding the two face-diagonal edges `{000, 011}` and
     `{100, 111}` (Section 1, Fig. 1) is Hamilton-connected
     (`isHamiltonConnected_augmentedCubeGraph`) yet admits no paired 2-disjoint path cover for
     `(u = 000, v = 101; x = 100, y = 001)` (`not_hasP2C_augmentedCubeGraph`,
     `not_isPairedTwoCoverable_augmentedCubeGraph`).
   - The complete graph `completeGraph (Fin n)` is paired 2-coverable if and only if `4 ≤ n`
     (Theorem 3, `isPairedTwoCoverable_completeGraph`, `isPairedTwoCoverable_completeGraph_iff`).
2. **Johnson graphs $J(n, k)$**:
   - Alspach's Hamilton-connectedness theorem for finite Johnson graphs `SimpleGraph.johnsonGraph V k`
     with `k ≤ Fintype.card V` (Lemma 1, `isHamiltonConnected_johnsonGraph`,
     `isHamiltonConnected_johnsonGraph_fin`).
   - Explicit paired 2-disjoint path covers for the octahedral base case $J(4, 2)$ (Table 1,
     `isPairedTwoCoverable_johnsonGraph_fin_four_two`).
   - Double-induction proof across vertex-pivot decompositions and complement duality showing that
     `SimpleGraph.johnsonGraph V k` is paired 2-coverable if and only if
     `4 ≤ Fintype.card V ∧ 1 ≤ k ∧ k < Fintype.card V` (Theorem 4,
     `isPairedTwoCoverable_johnsonGraph`, `isPairedTwoCoverable_johnsonGraph_iff`,
     `isPairedTwoCoverable_johnsonGraph_fin_iff`).
3. **Quasi-Johnson graphs $QJ(n, A)$**:
   - Construction of `quasiJohnsonGraph V A` on `{s : Finset V // s.card ∈ A}`, level indexing,
     order-convex and threshold embeddings, functoriality, and complement duality.
   - Inter-level neighbor existence avoiding two prescribed vertices (Lemma 5, including the
     two-level `A = {1, n - 1}` case) and avoiding one prescribed vertex (Lemma 6).
   - Alspach's Hamilton-connectedness theorem for `quasiJohnsonGraph V A` (Lemma 2, proved both with
     `3 ≤ Fintype.card V` and unconditionally across all finite `V`, strengthened with
     boundary-level intra-level edges at `A.min'` and `A.max'`) together with the `EP2C`
     local-to-global path-cover expansion combinators.
   - Paired 2-coverability of `quasiJohnsonGraph V A` across all multi-level endpoint configurations:
     amended Lemma 8 for `4 ≤ Fintype.card V` (`isPairedTwoCoverable_quasiJohnsonGraph_of_lt`) plus
     its sharp `iff` characterization (`isPairedTwoCoverable_quasiJohnsonGraph_of_lt_iff`),
     unconditional top-element insertion Lemma 7
     (`isPairedTwoCoverable_quasiJohnsonGraph_insert_card`), and Theorem 9
     (`isPairedTwoCoverable_quasiJohnsonGraph`, `isPairedTwoCoverable_quasiJohnsonGraph_iff`).

## Section-to-Module Mapping

| Source section / result (`arXiv:2507.15463v1`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 1: Definitions, implication `P2C → Hamilton-connected`, and Theorem 3 ($K_n$) | `Papers/arxiv_2507_15463/Defs.lean` | `IsHamiltonConnected`, `IsP2CPaths`, `HasP2C`, `IsPairedTwoCoverable`, `IsPairedTwoCoverable.isHamiltonConnected`, `isPairedTwoCoverable_completeGraph`, `quasiJohnsonGraph` |
| Section 1, Fig. 1: Augmented 3-cube counterexample | `Papers/arxiv_2507_15463/Counterexample.lean` | `augmentedCubeGraph`, `isHamiltonConnected_augmentedCubeGraph`, `not_hasP2C_augmentedCubeGraph`, `not_isPairedTwoCoverable_augmentedCubeGraph` |
| Section 2, Lemma 1, Table 1, and Theorem 4 ($J(n, k)$) | `Papers/arxiv_2507_15463/Johnson.lean` | `isHamiltonConnected_johnsonGraph`, `isPairedTwoCoverable_johnsonGraph_fin_four_two`, `isPairedTwoCoverable_johnsonGraph`, `isPairedTwoCoverable_johnsonGraph_fin_iff` |
| Section 2, Lemmas 5 and 6: Inter-level neighbors in $QJ(n, A)$ | `Papers/arxiv_2507_15463/QuasiJohnsonNeighbors.lean` | `exists_adj_quasiJohnsonGraph_succ_ne_pair`, `exists_adj_quasiJohnsonGraph_pred_ne_pair`, `exists_adj_quasiJohnsonGraph_one_sub_one_ne_pair`, `exists_adj_quasiJohnsonGraph_succ_ne`, `exists_adj_quasiJohnsonGraph_pred_ne` |
| Section 2, Lemma 2 and `EP2C` expansion method | `Papers/arxiv_2507_15463/QuasiJohnsonHamilton.lean` | `exists_isHamiltonian_hasStepIn_min_max_quasiJohnsonGraph`, `isHamiltonConnected_quasiJohnsonGraph_of_three_le`, `isHamiltonConnected_quasiJohnsonGraph`, `exists_isP2CPaths_ep2c_quasiJohnsonGraph` |
| Section 2, Small-order analysis ($n \le 3$) and Lemma 8 boundary counterexample | `Papers/arxiv_2507_15463/QuasiJohnsonThree.lean` | `quasiJohnsonGraphPairIsoJohnson`, `not_isPairedTwoCoverable_quasiJohnsonGraph_fin_three_singleton_one`, `exists_counterexample_lemma_eight`, `isPairedTwoCoverable_quasiJohnsonGraph_of_card_eq_three_iff` |
| Section 2, Proof of Lemma 8 (Cases 2, 3, and 4 local `P2C` covers) | `Papers/arxiv_2507_15463/QuasiJohnsonLocal.lean` | `HasBoundaryP2C`, `hasBoundaryP2C_two_levels`, `hasBoundaryP2C_three_levels`, `hasBoundaryP2C_four_levels`, `hasBoundaryP2C_of_min_lt_max` |
| Section 2, Lemmas 7 and 8 and Theorem 9 ($QJ(n, A)$) | `Papers/arxiv_2507_15463/QuasiJohnsonCover.lean` | `isPairedTwoCoverable_quasiJohnsonGraph_of_lt`, `isPairedTwoCoverable_quasiJohnsonGraph_of_lt_iff`, `isPairedTwoCoverable_quasiJohnsonGraph_insert_card`, `isPairedTwoCoverable_quasiJohnsonGraph`, `isPairedTwoCoverable_quasiJohnsonGraph_iff` |

See `## Formalization Notes` for the statement discrepancy note on Lemma 8 ($n \ge 4$).
