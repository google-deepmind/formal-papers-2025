# A Computational Proof of the Highest-Scoring Boggle Board (`arXiv:2507.02117`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical foundations, algorithms, complexity reduction, and worked
examples from Dan Vanderkam, *"A Computational Proof of the Highest-Scoring Boggle Board"*
(`arXiv:2507.02117v1`). All declarations are exported in `namespace Papers.arxiv_2507_02117` via
[Papers/arxiv_2507_02117.lean](Papers/arxiv_2507_02117/) and verified unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Computational Proof of the Highest-Scoring Boggle Board*
- **Author(s)**: Dan Vanderkam
- **Copyright**: Copyright © 2025 Dan Vanderkam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.02117 (`arXiv:2507.02117v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Representation Notes

- **Complete mathematical formalization:** Every mathematical definition, algorithm listing
  (Listings 0 and 2–7), lemma, theorem (including Theorem 1, Theorem 2 on NP-hardness, and
  Theorem 3 on `orderly_bound`), de-duplicated Multiboggle bound, symmetry reduction (`D_2` / `D_4`),
  and worked example from the arXiv preprint (`arXiv:2507.02117v1`) is formalized with `sorry`-free
  proofs.
- **External empirical computation boundary:** The paper's large-scale hardware runs (~23,000 CPU
  hours in C++ over the external 173,528-word ENABLE2K, OSPD5, and NASPA2023 dictionaries, reported
  in Tables 1, 3, 7–10, 14–19, 22, 23, and 25) are empirical computations on external wordlists and
  are not re-executed inside the Lean kernel. The mathematical optimality-certificate theorem
  justifying those runs (`globalOptimum_of_symmetrySearch`) is proved in full generality and
  instantiated end-to-end on a `2 × 2` Boggle instance with genuine `D_4` symmetry reduction
  (`example_2x2_global_optimum`).
- **Threshold convention:** Following Listing 2, Listing 7, Theorem 3, and the Final Branch and
  Bound Algorithm section of the preprint, search prunes strictly below `S_high` (`U < S_high`) and
  recovers all boards achieving score `≥ S_high`.
- **Inconsistent-choice worked example dictionary:** The formalized witness
  `example_2x2_inconsistent_choice_overcount` uses the 8 explicitly named words from the preprint's
  `2 × 2` inconsistent-choice example (yielding `U = 6 > 5, 3`) rather than the full external
  ENABLE2K dictionary (which yields `10 > 8` in the paper).
- **Upstream library reuse:** Graph adjacency, simple paths, and board symmetries build directly on
  Mathlib's `SimpleGraph`, `SimpleGraph.Walk.IsPath`, and `SimpleGraph.Iso`; the NP-hardness
  reduction (Theorem 2) reduces directly from `Cslib.Complexity.ThreeSAT` using
  `Cslib.Complexity.ThreeSAT_npHard`, `Cslib.Complexity.PolyTimeReducible`,
  `Cslib.Complexity.NPHard`, and `Turing.MultiTapeTM.ComputableInPolyTime` from `CslibFrontier`.

## Module Structure

| Module | Contents |
| --- | --- |
| [Papers/arxiv_2507_02117/Boggle.lean](Papers/arxiv_2507_02117/Boggle.lean) | Grid graph `boggleGrid`, simple paths, board classes & partitions, letter buckets, scoring schedules, `S ≤ D ≤ M`, Listing 0 `scoreDFS`, `D_2`/`D_4` symmetries |
| [Papers/arxiv_2507_02117/SumChoiceTree.lean](Papers/arxiv_2507_02117/SumChoiceTree.lean) | `SumNode`/`ChoiceNode`, `pathCompat` & Lemma 2, `F` & `U` (`F ≤ U`, Lemma 3), Listing 3 `addWord` & Lemma 1, dominance, `OrderlyFrom`, Table 11 `4 × 4` order |
| [Papers/arxiv_2507_02117/BuildTree.lean](Papers/arxiv_2507_02117/BuildTree.lean) | Trie-pruned board-class path DFS, Listing 4 `buildTree` (Lemma 4, Theorem 1), `buildTreeDedup` (`F = D`, `S ≤ U(BuildTreeDedup) ≤ U(BuildTree)`) |
| [Papers/arxiv_2507_02117/MergeBranch.lean](Papers/arxiv_2507_02117/MergeBranch.lean) | Listing 5 `mergeSum`/`mergeChoice` (`F` additivity, Lemma 6; `U` subadditivity; orderliness) and Listing 6 `branchOne`/`branch` |
| [Papers/arxiv_2507_02117/OrderlyBound.lean](Papers/arxiv_2507_02117/OrderlyBound.lean) | Listing 2 `abstractBranchAndBound`, Listing 7 `orderlyBound` (Lemma 7, Theorem 3), `hybridBranchAndBound`, `globalOptimum_of_symmetrySearch`, worked examples |
| [Papers/arxiv_2507_02117/NPHardness.lean](Papers/arxiv_2507_02117/NPHardness.lean) | Framed binary tree encodings, 3-CNF clause gadgets, polynomial-time reduction, Theorem 2 (`sumChoiceSat_npHard`, `sumChoiceSatBoggle_npHard`), witnesses |

## Fidelity Mapping

All Lean names below live in `namespace Papers.arxiv_2507_02117`.

| Source ref (`arXiv:2507.02117v1`) | Paper definition / claim | Lean declaration | Carrier & upstream reuse | Hypotheses parity | Status | Witness / verification |
| --- | --- | --- | --- | --- | --- | --- |
| §Terminology and Conventions, Table 2 | `m × n` Boggle grid, 8-connectivity, simple paths | `boggleGrid`, `rowMajorEquiv`, `IsValidPath`, `isValidPath_iff_exists_walk_isPath` | `SimpleGraph (Fin m × Fin n)`, `SimpleGraph.Walk.IsPath` | Exact | Proved | `example_2x3_scores` |
| §Terminology and Conventions, Table 1, Scoring Schedules & Qu Tile Length | Scoring schedules (standard, word count, `2^{L-3}`, `Qu` tile) | `standardBoggleScore`, `wordCountScore`, `powersOfTwoScore`, `boggleWordLength`, `powersOfTwoScore_seventeen` | `BoggleLetter := Fin 26`, `ℕ` | Exact | Proved | `powersOfTwoScore_seventeen` |
| §Terminology and Conventions, Listing 0 | Board score `S(B)` and Trie-pruned DFS `score` | `boggleScore`, `Trie`, `scoreDFS`, `scoreDFS_eq_boggleScore` | `Finset (List α)`, inductive `Trie` | Exact (`∀ i, i ∈ cells`, trie ↔ dict) | Proved | `example_2x3_scores`, `example_2x2_global_optimum` |
| §Branch and Bound, Listing 2 | Board classes, splitting, bucket partitions, generic B&B | `BoardClass`, `splitCell`, `bucketClasses_cover`, `letterBuckets2`/`3`/`4`, `abstractBranchAndBound`, `mem_abstractBranchAndBound_iff` | `ι → Finset α`, `Finset.pi` | Exact (`≥ S_high` per Listing 2) | Proved | `letterBuckets2`/`3`/`4_isPartition` |
| §Symmetries | Score invariance under grid symmetries (`D_2`, `D_4`) | `boggleScore_comp_iso`, `multiboggleScore_comp_iso`, `dedupMultiboggleScore_comp_iso`, `rectSymmetries`, `squareSymmetries` | `SimpleGraph.Iso` (`G ≃g G`) | Exact (`m, n ≥ 2` for `rectSymmetries_nodup`; `n ≥ 2` for `squareSymmetries_nodup`) | Proved | `example_2x2_global_optimum` |
| §Multiboggle | Multiboggle `M(B)`, Lemma `M(B) ≥ S(B)`, equality on distinct letters | `multiboggleScore`, `boggleScore_le_multiboggleScore`, `boggleScore_eq_multiboggleScore_of_injective` | `Finset` sum over `validWordPaths` | Exact | Proved | `example_2x3_scores` |
| §Sum/Choice Trees, Listing 3, Lemmas 1–3 | `SumNode`, `ChoiceNode`, `F`, `U`, `addWord`, Lemma 1, Lemma 2, Lemma 3 | `SumNode`, `ChoiceNode`, `forceSum`, `upperBoundSum`, `addWord`, `forceSum_addWord`, `pathCompat_perm`, `forceSum_le_upperBoundSum` | Universe-polymorphic mutual inductives | Exact | Proved | `example_2x2_inconsistent_choice_overcount` |
| §BuildTree, Listing 4, Lemma 4, Theorem 1 | `BuildTree`, Lemma 4 (`F(BuildTree(C), B) = M(B)`), order independence, Theorem 1 (`S(B) ≤ U`) | `buildTree`, `forceSum_buildTree_eq_multiboggleScore`, `forceSum_buildTree_independent`, `boggleScore_le_upperBound_buildTree` | `Trie α`, `Equiv` cell ordering `Fin N ≃ ι` | Exact (`B ∈ L`, `Nodup` cell/class lists for `M`) | Proved | `example_2x3_scores`, `example_2x3_dedup_strictly_tighter` |
| §Orderly Trees, Table 11 | Orderly trees, `4 × 4` center-first order, inconsistent-choice overcounting | `OrderlyFrom`, `orderlyFrom_buildTree`, `canonicalOrder4x4`, `example_2x2_inconsistent_choice_overcount` | `Fin 16 ≃ Fin 4 × Fin 4` | Exact (witness uses the 8 explicitly named words) | Proved | `example_2x2_inconsistent_choice_overcount` (`U = 6 > 5, 3` on the 8 named words; cf. `10 > 8` on full ENABLE2K) |
| §Sum/Choice Satisfiability is NP-Hard, Theorem 2 | **Theorem 2:** Sum/Choice Satisfiability (`F(T, B) ≥ S_high` and `= m`) is NP-Hard | `SumChoiceSat`, `SumChoiceSatExact`, `threeSATToSumChoice`, `polyTimeReducible_threeSAT_sumChoiceSat`, `sumChoiceSat_npHard`, `sumChoiceSatExact_npHard`, `sumChoiceSatBoggle_npHard` | `Cslib.Complexity.ThreeSAT`, `ThreeSAT_npHard`, `NPHard`, `Turing.MultiTapeTM.ComputableInPolyTime` | Exact (1-, 2-, 3-layer gadgets; arbitrary `α` with `aFalse ≠ aTrue`) | Proved | `example_3sat_reduction_sat`, `example_3sat_reduction_unsat` |
| §Merge & Branch, Listings 5–6, Lemma 6 | `merge`, Lemma 6 (`F(merge(a,b), B) = F(a, B) + F(b, B)`), `branchOne`/`branch` | `mergeSum`, `mergeChoice`, `forceSum_mergeSum`, `upperBoundSum_mergeSum_le`, `orderlyFrom_mergeSum`, `branchOne`, `forceSum_branchOne`, `upperBoundSum_branchOne_le`, `orderlyFrom_branchOne` | Mutual recursion with lex termination | Exact | Proved | Used in `hybridSearchStep` |
| §Orderly Bound, Listing 7, Lemma 7, Theorem 3 | `orderly_bound`, Lemma 7 (stack invariant), Theorem 3 (exactness & completeness) | `orderlyBoundStep`, `orderlyBound`, `orderlyBoundStep_step_invariant`, `mem_orderlyBound_iff`, `orderlyBound_buildTree_complete`, `mem_orderlyBound_buildTreeDedup_iff` | Stack of `OrderlyFrom` `ChoiceNode`s | Exact (`OrderlyFrom order 0 root`) | Proved | Used in `example_2x3_dedup_strictly_tighter`, `example_2x2_global_optimum` |
| §De-duplicated Multiboggle | `D(B)`, `S ≤ D ≤ M`, `buildTreeDedup`, `U(BuildTreeDedup) ≤ U(BuildTree)`, `2 × 3` example | `dedupMultiboggleScore`, `boggleScore_le_dedupMultiboggleScore`, `dedupMultiboggleScore_le_multiboggleScore`, `buildTreeDedup`, `forceSum_buildTreeDedup_eq_dedupMultiboggleScore`, `upperBound_buildTreeDedup_le_buildTree` | Lookup-based tree dominance `SumDom` | Exact | Proved | `example_2x3_scores` (`S=3, D=6, M=12`), `example_2x3_dedup_strictly_tighter` (`U: 12 → 6`) |
| §Final Branch and Bound Algorithm | Hybrid `branch` + `orderly_bound` search (`paperSwitchover`) and symmetry-reduced global optimum certificate | `paperSwitchover`, `hybridSearchStep`, `hybridBranchAndBound`, `mem_hybridBranchAndBound_iff`, `globalOptimum_of_symmetrySearch` | `scoreDFS` candidate filter + `SimpleGraph.Iso` | Exact | Proved | `example_2x2_global_optimum` |
