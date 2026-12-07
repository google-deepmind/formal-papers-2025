# Sum-of-Max Chain Partition of a Tree (`arXiv:2503.11526`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization of **Sum-of-Max Chain Partition of a Tree** by Ruixi Luo, Taikun Zhu, and Kai Jin (`arXiv:2503.11526`), verified unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms. Every compiled definition, dynamic-programming equation, structural lemma, binomial-heap lazy-tag operation, disjoint-set amortized analysis, heap invariant (Propositions 1–4), phase time bound (Lemmas 3–4, Remark 3), and main algorithmic result (Theorems 1–2) is formalized and proved in full (with Lemma 6's missing window hypothesis documented with a compiling counterexample and sharp repair in `## Formalization Notes`).

## Source & Attribution

- **Title**: *Sum-of-Max Chain Partition of a Tree*
- **Author(s)**: Ruixi Luo, Taikun Zhu, Kai Jin
- **Copyright**: Copyright © 2025 Ruixi Luo, Taikun Zhu, Kai Jin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.11526 (`arXiv:2503.11526v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

The formalization builds directly on canonical upstream libraries without duplicating them:

- `PaperLib.Combinatorics.SimpleGraph.RootedTree`: rooted-tree ancestry (`IsAncestor`), child relation (`IsChild`), parent pointers (`treeParent`), vertex depth (`vertexLength`), and unique paths (`uniquePath`).
- `Cslib.Algorithms.Lean.TimeM`: timed computation monad `TimeM ℕ α` for exact executable step-count accounting.
- `Cslib.Algorithms.Lean.MergeSort.MergeSort`: verified `O(n log n)` merge sort (`TimeM.mergeSort`, `mergeSort_sorted`, `mergeSort_perm`, `mergeSort_time`) used for rank compression in Theorem 2 over an arbitrary `[LinearOrder R]`.
- `CslibFrontier.DataStructure.DisjointSet.{Spec,UnionFind,Tarjan}` and `CslibFrontier.Foundations.Data.Nat.InverseAckermann`: Tarjan's `O(α(n))` amortized disjoint-set potential analysis used to prove Remark 3 (`rem:next`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2503_11526.lean](Papers/arxiv_2503_11526/) | Package entrypoint re-exporting all submodules |
| [Defs.lean](Papers/arxiv_2503_11526/Defs.lean) | Tree geometry, `ChainPartition`, Problem 1 & 2 objectives, `window`, `IsRankMaximal`, `winStar`, `winMinus`, `nextRankMax` |
| [DPOptimality.lean](Papers/arxiv_2503_11526/DPOptimality.lean) | `dpVal` (`F[v]`), `dpCost` (`cost(v, i)`), `chainsum`, exact DP optimality equations |
| [StructuralLemmas.lean](Papers/arxiv_2503_11526/StructuralLemmas.lean) | Lemma 1 (`lem:cost substract`), Lemma 2 (`lem:findmin`), Lemma 5 (`lem:once`), Lemma 6 (`lem:s_v geq s_x`) + literal counterexample |
| [BinomialHeapDefs.lean](Papers/arxiv_2503_11526/BinomialHeapDefs.lean) | Slot-based binomial heap forest with Appendix A lazy tags and structural invariants |
| [BinomialHeapMerge.lean](Papers/arxiv_2503_11526/BinomialHeapMerge.lean) | Negative-pushdown `link`, `mergeRoots`, `recomputeMinRoot` |
| [BinomialHeapOps.lean](Papers/arxiv_2503_11526/BinomialHeapOps.lean) | Table 1 operations `findMin`, `keyValue`, `addAll`, `meld`, `insert` |
| [BinomialHeapBubble.lean](Papers/arxiv_2503_11526/BinomialHeapBubble.lean) | Appendix A key-adjusted `swapWithParent` and `bubbleUp` |
| [BinomialHeapDelete.lean](Papers/arxiv_2503_11526/BinomialHeapDelete.lean) | `deleteVertex` and `MaxHeapForest` with all 6 Table 1 specifications |
| [DisjointSetRep.lean](Papers/arxiv_2503_11526/DisjointSetRep.lean) | Representative-tracking disjoint-set `RepDS` with Tarjan `O(α(n))` amortized potential |
| [AlgorithmDefs.lean](Papers/arxiv_2503_11526/AlgorithmDefs.lean) | `RootedTreeRepr`, `TimeBreakdown`, `AlgState`, `StateSpec`, `SubtreePost`, `SubtreeTimeBounds` |
| [AlgorithmOverWeight.lean](Papers/arxiv_2503_11526/AlgorithmOverWeight.lean) | Executable Algorithm 2 (`overWeight`) and `overWeight_spec` |
| [AlgorithmUpdateMaximal.lean](Papers/arxiv_2503_11526/AlgorithmUpdateMaximal.lean) | Executable Algorithm 3 (`updateMaximal`) and `updateMaximal_spec` |
| [AlgorithmProcess.lean](Papers/arxiv_2503_11526/AlgorithmProcess.lean) | Child-processing loop `processChildren` of Algorithm 1 and bridge to `UpdateMaximalInv` |
| [AlgorithmFinalize.lean](Papers/arxiv_2503_11526/AlgorithmFinalize.lean) | Steps 5–7 finalization of Algorithm 1 (`updateMaximalDone_to_subtreePost`) |
| [Algorithm.lean](Papers/arxiv_2503_11526/Algorithm.lean) | Executable Algorithm 1 (`computeF`), `computeF_spec`, `computeF_root_spec`, Propositions 1–4 |
| [Complexity.lean](Papers/arxiv_2503_11526/Complexity.lean) | Lemmas 3–4, Remark 3, Theorems 1–2 (`IsLeast` + explicit & `IsBigO` bounds), non-degenerate 5-vertex witness |

## Source-to-Lean Mapping

All declarations below live in `namespace Papers.arxiv_2503_11526`.

| Paper item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Problem 1 (`main.tex:100-105`) | `ChainPartition`, `maxChainCost`, `partitionMaxCost`, `isLeast_dpVal_max` |
| Definition 1 (`def:preliminary`, `main.tex:179-188`) | `window`, `IsRankMaximal`, `winStar`, `winMinus`, `nextRankMax` |
| Equations (`eqn:F-cost`, `eq:F_pre`, `eq:cost`, `eq:chainsum`, `main.tex:199-236`) | `dpVal`, `dpCost`, `chainsum`, `dpVal_eq_inf_dpCost`, `dpCost_of_mem_winStar`, `dpCost_of_mem_winMinus`, `dpCost_self` |
| Lemma 1 (`lem:cost substract`, `main.tex:280-291`) | `mem_winMinus_and_nextRankMax_eq_self`, `InBucket`, `dpCost_sub_eq_of_inBucket` |
| Table 1 & Appendix A (`table:operation`, `app:lazy_tag`, `main.tex:342-359`, `682-705`) | `BinomialHeap.{findMin,keyValue,addAll,meld,insert,deleteVertex}_spec`, `BinomialHeap.MaxHeapForest.*_spec` |
| Lemma 2 (`lem:findmin`, `main.tex:396-399`) | `dpVal_eq_min_bucket_mins` |
| Algorithm 1 (`alg:compute_F(v)`, `main.tex:505-526`) | `computeF`, `computeF_spec`, `computeF_root_spec`, `computeF_dp_eq_dpVal` |
| Lemma 3 (`lemma:time_Pm`, `main.tex:559-561`) | `lemma_time_overWeight` (`≤ 92 * n * (Nat.log 2 n + 1)`) |
| Lemma 4 (`lemma:time_Ps`, `main.tex:567-569`) | `lemma_time_updateMaximal` (`≤ 64 * n * (Nat.log 2 n + 1)`) |
| **Theorem 1** (`thm:alg`, `main.tex:575-577`) | `solveSumOfMax`, `thm_sumOfMax_chain_partition` (`≤ 212 * n * (Nat.log 2 n + 1)`), `thm_sumOfMax_isBigO` |
| Remark 3 (`rem:next`, `main.tex:592-600`) | `DisjointSetRep.RepDS`, `remark_disjointSet_time` (`≤ n * (15 * α(n) + 9)` and `≤ 24 * n * (Nat.log 2 n + 1)`), `isBigO_mul_inverseAckermann` |
| Problem 2 & Definition 2 (`def:gen`, `main.tex:606-625`) | `dominantVertex`, `dominantChainCost`, `partitionDominantCost`, `isLeast_dpVal_dominant` |
| **Theorem 2** (`thm:generalization`, `main.tex:637-639`) | `solveGeneralized`, `thm_generalized_chain_partition`, `compressRanks`, `solveGeneralizedLinearOrder`, `thm_generalized_chain_partition_linearOrder` (`≤ 216 * n * (Nat.log 2 n + 1)`), `thm_generalized_isBigO` |
| Lemma 5 (`lem:once`, `main.tex:710-719`) | `notMem_window_of_notMem_window_descendant`, `notMem_winStar_of_notMem_winStar_descendant`, `sum_card_exitingWindow_le`, `sum_card_losingMaximal_le` |
| Lemma 6 (`lem:s_v geq s_x`, `main.tex:773-776`) | `not_literal_lemma_s_v_geq_s_x` (counterexample), `rk_le_of_mem_winStar_inter_window_sdiff` (sharp repair), `nextRankMax_eq_parent_of_lost_maximal`, `dpCost_updateMaximal_shift` |
| Proposition 1 (`prop:cor-W`, `main.tex:827-829`) | `proposition_cor_W` |
| Proposition 2 (`prop:cor-S`, `main.tex:835-837`) | `proposition_cor_S` |
| Proposition 3 (`prop:cor-H`, `main.tex:851-853`) | `proposition_cor_H` |
| Proposition 4 (`prop:cor-bH`, `main.tex:869-871`) | `proposition_cor_bH` |
| Algorithm 2 (`alg:weight`, `main.tex:889-906`) | `overWeight`, `overWeight_spec` |
| Algorithm 3 (`alg:phase 2`, `main.tex:908-923`) | `updateMaximal`, `updateMaximal_spec` |
| Non-degenerate intended-domain joint witness | `witnessTree`, `witnessRepr_valid`, `nondegenerate_joint_witness` |

## Formalization Notes

1. **Missing window-membership hypothesis in Lemma 6 (`lem:s_v geq s_x`, `main.tex:773-776`, `arXiv:2503.11526`)**:
   The statement of Lemma 6 asserts that if $x \in \mathsf{win}^*_c \setminus \mathsf{win}^*_v$ for a child $c \in \mathsf{Child}(v)$, then $s_v \ge s_x$. As literally stated without the condition $x \in \mathsf{win}_v$ (which holds in context after `Over-weight` has run, `main.tex:769`), the implication does not hold: a vertex $x \in \mathsf{win}^*_c$ can leave $\mathsf{win}^*_v$ simply because its weight exceeds $w_0$, even when $s_x > s_v$. The theorem `Papers.arxiv_2503_11526.not_literal_lemma_s_v_geq_s_x` proves a concrete counterexample under all standing hypotheses ($0 \le w_i \le w_0$) on the 2-vertex tree `⊤ : SimpleGraph (Fin 2)` rooted at `0` with child `1`, $w_0 = 5$, $w(0) = w(1) = 3$, $s(0) = 1$, and $s(1) = 10$. Adding the intended hypothesis $x \in \mathsf{win}_v$ yields the sharp result `Papers.arxiv_2503_11526.rk_le_of_mem_winStar_inter_window_sdiff`, and all downstream results (`updateMaximal_spec`, Propositions 1–4, Lemmas 3–4, and Theorems 1–2) hold unconditionally.

## Implementation Notes

- **Executable algorithm realization**: `computeF`, `overWeight`, and `updateMaximal` follow the paper's prose descriptions (`main.tex:528-550`, `732-822`) and Table 1's `(if exists)` deletion semantics (`main.tex:350`), shifting and melding $W^{(c)}$ into $W^{(v)}$ (`main.tex:536`), checking bucket-representative membership in $\mathbb{H}^{(c)}$ and guarding replacement insertion by non-emptiness of $H_{\mathsf{next}_c(x)}$ (`main.tex:744`), and tracking each bucket's active representative in `AlgState.repBH` in $O(1)$ space and time so representative identity stays tie-stable under equal-cost vertices.
