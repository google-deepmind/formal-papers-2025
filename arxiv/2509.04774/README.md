# Associated Primes of Powers of Edge Ideals of Edge-Weighted Trees (`arXiv:2509.04774v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jiaxin Li, Tran Nam Trung, and Guangjun Zhu, *Associated primes of powers
of edge ideals of edge-weighted trees*, `arXiv:2509.04774v1` (2025-09-05).

All definitions, intermediate lemmas, theorems, corollaries, examples, and discrepancy repairs in
this paper are proved completely in Lean 4 under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s, no extra axioms, and all Macaulay2
computations (`Example 2.5`) replaced by algebraic proofs. Two minor statement omissions identified
in the preprint are documented with explicit standard-axiom counterexamples and sharp repairs in
[Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Associated primes of powers of edge ideals of edge-weighted trees*
- **Author(s)**: Jiaxin Li, Tran Nam Trung, Guangjun Zhu
- **Copyright**: Copyright © 2025 Jiaxin Li, Tran Nam Trung, Guangjun Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.04774 (`arXiv:2509.04774v1`); arXiv math.AC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Key Results

Every formalizable result from `main.tex` (up to `\end{document}`) is
formalized inside `namespace Papers.arxiv_2509_04774` on canonical `SimpleGraph` and
`MvPolynomial` carriers over any field `K` and finite vertex type `V`:

- **Main Theorem** —
  `Papers.arxiv_2509_04774.coordVarIdeal_mem_associatedPrimes_weightedGraphEdgeIdeal_pow_iff`:
  for an increasing weighted tree `(G, ω)`, a vertex cover `C` of `G`, and `1 ≤ t`,
  `coordVarIdeal K C ∈ (weightedGraphEdgeIdeal K G ω ^ t).associatedPrimes` if and only if
  `IsStrongVertexCover G ω C` and `sCover G ω C + 1 ≤ t`.
- **Asymptotic Associated Primes & Stability Index** —
  `Papers.arxiv_2509_04774.assInfty_weightedGraphEdgeIdeal` and
  `Papers.arxiv_2509_04774.astab_weightedGraphEdgeIdeal`:
  `assInfty (weightedGraphEdgeIdeal K G ω)` is the image of strong vertex covers under
  `coordVarIdeal K`, and `astab (weightedGraphEdgeIdeal K G ω)` equals
  `sSup {sCover G ω C + 1 | IsStrongVertexCover G ω C}`.
- **Weighted Path Example (`main.tex:653–661`)** —
  `Papers.arxiv_2509_04774.astab_weightedPath`:
  on `SimpleGraph.pathGraph n` (`4 ≤ n`) with weights `1, …, 1, 2`,
  `astab (weightedGraphEdgeIdeal K (SimpleGraph.pathGraph n) (weightedPathWeight n)) = n - 2`.
- **Non-Maximality Counterexample** —
  `Papers.arxiv_2509_04774.not_isIncreasingWeightedTree_nonIncPath5` and
  `Papers.arxiv_2509_04774.idealOfVars_mem_associatedPrimes_nonIncPath5_pow_five`:
  replaces the preprint's Macaulay2 check on the `5`-vertex non-increasing path `(3, 2, 2, 3)` with
  a direct algebraic proof in Lean 4 that `(X_0, …, X_4) ∈ Ass(I(G_ω)^5)`.
- **Boundary Cases & Statement Repairs (`README.md#formalization-notes`)**:
  - Trivial trees (`|V(G)| = 1`) and `C = Set.univ` are handled directly in
    `coordVarIdeal_mem_associatedPrimes_weightedGraphEdgeIdeal_pow_iff`.
  - `\label{path}` part (3) (`main.tex:220`) requires `3 ≤ p.length ∨ ¬ G.IsLeaf v` for the exact
    singleton non-leaf neighbor equality; see `counterexample_path_part3_leaf_predecessor` and
    `nonLeaf_neighborSet_penultimate_eq_singleton` (`IncreasingTrees.lean`).
  - `\label{associated-primes}` (`main.tex:583`, citing `[HQ, Theorem 4.1]`) requires nonzero
    ideals `I ≠ ⊥` and `J ≠ ⊥`; see `counterexample_associatedPrimes_sup_pow_bot` and
    `associatedPrimes_sup_pow` (`MonomialLocalization.lean`).

## Module Map

| Module | Contents |
| :--- | :--- |
| `MonomialLocalization.lean` | `astab`, `assInfty`, colon power reduction, disjoint-support power sums (`\label{associated-primes}` + counterexample) |
| `VariableLocalization.lean` | Variable localization `varLocalizedIdeal`, subtype `MvPolynomial.rename` transport |
| `IncreasingTreeDefs.lean` | `IsIncreasingWalk`, `IsRootedIncreasingWeightedTree`, `IsIncreasingWeightedTree`, `setNeighbor` (via `SimpleGraph.setNeighborSet`), `nuS`, `graphS`, `IsStrongVertexCover`, `sCover`, `sRoot` (reusing `SimpleGraph.IsLeaf` and `SimpleGraph.leafNeighbors`) |
| `IncreasingTrees.lean` | `\label{inc}`, repaired `\label{path}` + counterexample `counterexample_path_part3_leaf_predecessor` |
| `StrongVertexCovers.lean` | Connected components of `G_S`, strong vertex cover equivalence, `sCover_eq_sum_sRoot` |
| `EdgeIdealBase.lean` | `weightedGraphEdgeIdeal`, radical & cover primes, algebraic `\label{maxIdealIn}` example |
| `RootedEdgeIdeal.lean` | `muWeight`, `rootedWeightedEdgeIdeal`, `sRoot` deletion, persistence, star base case |
| `RootedSufficiency.lean` | Sufficiency direction `sRoot G ω v + 1 ≤ t → idealOfVars V K ∈ Ass((v^m, I(G_ω))^t)` |
| `RootedAssociatedPrimes.lean` | Full rooted characterization `idealOfVars V K ∈ Ass((v^m, I(G_ω))^t) ↔ sRoot G ω v + 1 ≤ t` |
| `LocalDecomposition.lean` | Injectivity rename transport, `componentIdeal`, decomposition `I[S] = ⨆ c, componentIdeal` |
| `MainTheorem.lean` | Main theorem, `assInfty_weightedGraphEdgeIdeal`, `astab_weightedGraphEdgeIdeal` |
| `WeightedPathExample.lean` | Weighted path example (`main.tex:653–661`): `weightedPathWeight`, `astab_weightedPath` |
| `Papers/arxiv_2509_04774.lean` | Root umbrella module re-exporting all 12 submodules |

## Formalization Notes

This document records two minor statement omissions observed while formalizing Jiaxin Li, Tran Nam
Trung, and Guangjun Zhu, *Associated primes of powers of edge ideals of edge-weighted trees*
(`main.tex`, `arXiv:2509.04774v1`), together with explicit
counterexamples and sharp repaired theorems proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

### 1. Lemma `\label{path}` Part (3): Root-is-a-Leaf Boundary on Length-`2` Paths

- **Source location**: `main.tex:220` (`Lemma \ref{path}`, part (3)).
- **Source statement**: For an increasing weighted tree `(G_ω, v)` where `G` is not a star graph
  with root `v`, there is a longest path `v = v_0 → v_1 → ⋯ → v_k` from `v` such that (3)
  *"$N_G(v_{k-1})$ has only one non-leaf $v_{k-2}$"*.
- **Discrepancy**: When `v` itself is a leaf of `G` and the longest path from `v` has length `k = 2`
  (so `G` is the `3`-vertex path `0 - 1 - 2`), we have `v_{k-2} = v_0 = v`, which is a leaf of `G`.
  Hence `N_G(v_{k-1}) = {v_0, v_2}` contains **zero** non-leaves rather than `{v_{k-2}}`.
- **Lean counterexample**:
  `Papers.arxiv_2509_04774.counterexample_path_part3_leaf_predecessor` in
  [IncreasingTrees.lean](Papers/arxiv_2509_04774/IncreasingTrees.lean) constructs the `3`-vertex path
  `SimpleGraph.pathGraph 3` rooted at leaf `v = 0` with edge weights `ω(0, 1) = 2`, `ω(1, 2) = 1`,
  verifying that `(G, ω, 0)` is a rooted increasing weighted tree, `G` is not a star centered at
  `0`, and `{w ∈ G.neighborSet 1 | ¬ G.IsLeaf w} = ∅ ≠ {0}`.
- **Sharp repair**:
  - `Papers.arxiv_2509_04774.exists_longest_path_from_root` proves the sharp unconditional
    condition `∀ w ∈ G.neighborSet (p.getVert (p.length - 1)), w ≠ p.getVert (p.length - 2) →
    G.IsLeaf w ∧ w ≠ v`, which suffices for all downstream uses in Section 2 (including
    `\label{sG1}` and `\label{sG2}`).
  - `Papers.arxiv_2509_04774.nonLeaf_neighborSet_penultimate_eq_singleton` proves the exact
    singleton equality `{w ∈ G.neighborSet (p.getVert (p.length - 1)) | ¬ G.IsLeaf w} =
    {p.getVert (p.length - 2)}` under the sharp additional hypothesis `3 ≤ p.length ∨ ¬ G.IsLeaf v`.

### 2. Lemma `\label{associated-primes}`: Missing Nonzero Hypotheses `I ≠ ⊥` and `J ≠ ⊥`

- **Source location**: `main.tex:583` (`Lemma \ref{associated-primes}`,
  citing `[HQ, Theorem 4.1]`, Nguyen–Tran *Pacific J. Math.* 2022).
- **Source statement**: Let `I` and `J` be monomial ideals with `supp(I) ∩ supp(J) = ∅`. Then for
  every `t ≥ 1`, `Ass((I + J)^t) = ⋃_{i=1}^t {p + q | p ∈ Ass(I^i) and q ∈ Ass(J^{t-i+1})}`.
- **Discrepancy**: In `[HQ, Theorem 4.1]`, both `I` and `J` are standingly assumed to be nonzero
  proper ideals (`(0) ⊊ I, J`). When the nonzero hypotheses `I ≠ ⊥` and `J ≠ ⊥` are omitted (e.g.,
  `I = ⊥` and `J` has non-persistent associated primes, so `Ass(J) ⊈ Ass(J^2)`), taking `t = 2`
  and `i = 2` gives `⊥ ∈ Ass(⊥^2)` and places `⊥ + P = P` for every `P ∈ Ass(J)` in the
  right-hand union, even when `P ∉ Ass(J^2) = Ass((⊥ + J)^2)`.
- **Lean counterexample**:
  `Papers.arxiv_2509_04774.nonPersistIdeal` and
  `Papers.arxiv_2509_04774.counterexample_associatedPrimes_sup_pow_bot` in
  [MonomialLocalization.lean](Papers/arxiv_2509_04774/MonomialLocalization.lean) take `I = ⊥` and
  `J = (X_0^4, X_0^3 X_1, X_0 X_1^3, X_1^4, X_0^2 X_1^2 X_2)` over any field `K` in
  `MvPolynomial (Fin 3) K`, proving `idealOfVars (Fin 3) K ∈ Ass(J^1)` and `⊥ ∈ Ass(⊥^2)`, while
  `idealOfVars (Fin 3) K ∉ Ass((⊥ ⊔ J)^2)`.
- **Sharp repair**:
  `Papers.arxiv_2509_04774.associatedPrimes_sup_pow` proves the formula sharply under `I ≠ ⊥`
  and `J ≠ ⊥` (also covering the unit-ideal boundary `I = ⊤` or `J = ⊤`, where both sides are
  empty), and `Papers.arxiv_2509_04774.coordVarIdeal_mem_associatedPrimes_finsetSup_pow_iff`
  extends this to finite families of nonzero pairwise-disjoint monomial ideals, matching the
  nonzero component filtering in `Papers.arxiv_2509_04774.MainTheorem`.
