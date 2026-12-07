# Southwest Tree: A Low-Memory Data Structure for Partial Accumulations by Non-Commutative Invertible Operations

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Nicholas J. C. Papadopoulos,
*Southwest Tree: A Low-Memory Data Structure for Partial Accumulations by Non-Commutative Invertible Operations* (`arXiv:2502.01603`).

All definitions, algorithms, correctness proofs (Lemma 2, Theorem 3, Theorem 4, and the traversal-path derivations of Section 4.1 and Appendices A–C), complexity bounds (Section 5), and concrete witnesses are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`.

## Source & Attribution

- **Title**: *Southwest Tree: A Low-Memory Data Structure for Partial Accumulations by Non-Commutative Invertible Operations*
- **Author(s)**: Nicholas J. C. Papadopoulos
- **Copyright**: \Copyright{Nicholas J.C. Papadopoulos}
- **Source**: https://arxiv.org/abs/2502.01603 (`arXiv:2502.01603v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Upstream Reuse

All declarations live in `namespace Papers.arxiv_2502_01603` and reuse canonical upstream interfaces directly:

- `Cslib.DataStructure.PrefixSums.addAt`, `Op`, `Op.Result` (`CslibFrontier.DataStructure.PrefixSums.Spec`) for the point-increment operation and typed operation signature of Definition 1 (Partial Sums), generalized here from `[AddCommMonoid α]` to any non-commutative `[AddMonoid α]` / `[AddGroup α]`.
- `Cslib.DataStructure.StateTransitionSpec.ofFn`, `StateTransitionImpl.ofFn`, and `Bound` (`CslibFrontier.DataStructure.StateTransition{,.Impl,.Resource}`) to certify `SouthwestTree α` as a sound, total, `O(log₂ N)`-bounded dynamic implementation of non-commutative Partial Sums for arbitrary adaptive clients.
- `Cslib.Algorithms.Lean.TimeM` (`Cslib.Algorithms.Lean.TimeM`) for step-count instrumentation of `build`, `accumulate`, and `update`.
- Mathlib `AddMonoid`, `AddGroup`, `List.sum`, `Nat.log`, `Asymptotics.IsBigO`, `Real.log`, `Additive`, and `Matrix.GeneralLinearGroup (Fin 2) ℤ` for the algebraic carriers, asymptotic bounds, and non-commutative invertible matrix witness.

## Modules

- `Papers/arxiv_2502_01603.lean`: root umbrella module re-exporting `Defs`, `Correctness`, and `Complexity`.
- `Papers/arxiv_2502_01603/Defs.lean`: non-commutative Partial Sums specification (`partialSumsSpec`), Southwest Tree geometry (`treeHeight`, `rootLeft`, `rootIndex1`, `rootIndex0`, `nodeHeight`, `leftChild1`, `rightChild1`, `ValidSubtree`), in-place `SouthwestTree` carrier and `Valid` invariant, faithful formalizations of Listings 1–4 (`combineChildren`, `buildRec`, `build`, `getChild`, `accRec`, `accumulate0`, `accumulate`, `invertChildren`, `updateRec`, `update0`, `update`), Eq. (3) (`SouthwestTree.Valid.node_equation`), and array-size preservation (`build_size`, `update0_size`, `update_size`).
- `Papers/arxiv_2502_01603/Correctness.lean`: proofs of Lemma 2 (`build_valid`, `values_of_array`), Theorem 3 (`accumulate0_eq`, `accumulate_eq`, `accumulate_build`) plus no-phantom-access (`accReadIndices_le`, `accRec_eq_of_eq_le`), the traversal-path equations of Section 4.1 and Appendices A–C (Eqs. (8)–(14): `pathIndex_spec`, `rightSibling1_pathIndex_eq_pathBase`, `appendixA_first_operand`, `appendixB_mth_operand`, `appendixC_final_operand`, `appendixC_final_operand_no_right`, `path_telescoping_sum`), Theorem 4 (`invertChildren_recovers_entry`, `update0_valid`, `update_valid`, `update_build_valid`, `accumulate_update`), and `StateTransitionImpl` refinement (`southwestImpl`, `southwestImpl_correct_client`).
- `Papers/arxiv_2502_01603/Complexity.lean`: `TimeM ℕ`-instrumented operations (`buildM`, `accumulateM`, `updateM`), Section 5.1.1 `O(log₂ N)` bounds (`accumulateM_time_le`, `updateM_time_le`, `southwestTimedImpl_bound`, `treeHeight_isBigO_log2`), Section 5.1.2 exact best/worst-case node and phantom counts and `O(N)` build bound (`buildM_time`, `rootIndex1_best_case`, `phantomCount_best_case`, `rootIndex1_worst_case`, `phantomCount_worst_case`, `rootIndex1_le_two_mul_sub_one`, `phantomCount_le_sub_one`, `buildM_time_le`, `build_time_isBigO`), Section 5.2 recursion stack-depth bounds (`buildDepth_eq`, `accDepth_le`, `updateDepth_le`), verification of the Section 3 ongoing example (`[1, 3, 5, 7, 9, 11, 13, 15, 17]`), and an unconditional witness on non-commutative invertible `2 × 2` integer matrices (`shear_noncommutative`, `noncommutative_matrix_joint_witness`).

## Paper-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2502_01603` |
| :--- | :--- |
| Definition 1 (Partial Sums, `main.tex:96-102`) | `partialSumsStep`, `partialSumsSpec`, `length_partialSumsStep` |
| Eqs. (1)–(2) (`eq:left-child`, `eq:right-child`, `main.tex:188-189`) | `nodeHeight`, `leftChild1`, `rightChild1`, `leftChild1_lt_rightChild1`, `rightChild1_lt_self`, `nodeHeight_leftChild1`, `nodeHeight_rightChild1` |
| Eq. (3) (`eq:node-values`, `main.tex:207`) | `sliceSum_internal`, `SouthwestTree.Valid.node_equation` |
| Listing 1 (`lst:build`, `main.tex:237-252`) | `combineChildren`, `buildRec`, `build`, `build_size` |
| Lemma 2 (`lem:arr-val`, `main.tex:259-306`) | `build_valid`, `values_of_array`, `sliceSum_height_one`, `sliceSum_height_two`, `sliceSum_height_three` |
| Listing 2 (`lst:getchild`, `main.tex:319-321`) | `getChild` |
| Listing 3 (`lst:accumulate`, `main.tex:337-344`) | `accRec`, `accumulate0`, `accumulate`, `accReadIndices_le`, `accRec_eq_of_eq_le` |
| Theorem 3 (`thrm:accumulation`, `main.tex:348-408`) | `accumulate0_eq`, `accumulate_eq`, `accumulate_build` |
| Eqs. (8)–(14) & Appendices A–C (`main.tex:357-406, 566-658`) | `pathDirections1`, `pathIndex`, `rightParent1`, `rightSibling1`, `rightStepPositions`, `pathIndex_spec`, `rightSibling1_pathIndex_eq_pathBase`, `appendixA_first_operand`, `appendixB_mth_operand`, `appendixC_final_operand`, `appendixC_final_operand_no_right`, `path_telescoping_sum` |
| Listing 4 (`lst:update`, `main.tex:420-433`) | `invertChildren`, `updateRec`, `update0`, `update`, `update0_size`, `update_size` |
| Theorem 4 (Update, `main.tex:437-464`) | `invertChildren_recovers_entry`, `update0_valid`, `update_valid`, `update_build_valid`, `accumulate_update`, `southwestImpl`, `southwestImpl_correct_client` |
| Section 5.1.1 (Update & Accumulate time, `main.tex:474-477`) | `accumulateM_time_le`, `updateM_time_le`, `southwestTimedImpl`, `southwestTimedImpl_bound`, `treeHeight_isBigO_log2` |
| Section 5.1.2 (Build time & phantom nodes, `main.tex:479-486`) | `buildM_time`, `rootIndex1_best_case`, `phantomCount_best_case`, `rootIndex1_worst_case`, `phantomCount_worst_case`, `rootIndex1_le_two_mul_sub_one`, `phantomCount_le_sub_one`, `buildM_time_le`, `build_time_isBigO` |
| Section 5.2 (Space complexity, `main.tex:488-491`) | `build_size`, `update_size`, `buildDepth_eq`, `accDepth_le`, `updateDepth_le` |
| Section 3 ongoing example & non-commutative matrix model (`main.tex:114, 154, 162-218, 354`) | `ongoingExample_children_seven`, `ongoingExample_build`, `ongoingExample_path_and_accumulate_five`, `shear_noncommutative`, `noncommutative_matrix_joint_witness` |

## Formalization Notes

- **Algebraic structure**: The source paper writes the accumulation operation additively (`+`, `∑`, `inv`) while explicitly allowing non-commutative invertible operations such as multiplication of invertible matrices (`main.tex:114, 154-155`). In Lean 4 this corresponds directly to Mathlib's non-commutative `[AddMonoid α]` (sufficient for `build`, Lemma 2, `accumulate`, and Theorem 3, where inverses are not needed) and non-commutative `[AddGroup α]` (for `invertChildren`, `update`, and Theorem 4). Any multiplicative group `G` (such as `Matrix.GeneralLinearGroup (Fin 2) ℤ`) embeds canonically via `Additive G`.
- **Indexing and boundary conventions**: Following Section 3 (`main.tex:153, 158`), core recursive algorithms (`buildRec`, `accRec`, `updateRec`, `accumulate0`, `update0`) use `0`-based indexing matching Listings 1–4, while `1`-based interfaces (`nodeHeight`, `leftChild1`, `rightChild1`, `values_of_array`, `accumulate`, `update`) match the prose and proofs (`1 ≤ i ≤ N`). Out-of-range inputs (`N = 0`, `i = 0`, or `i > N`) are handled totally (`accumulate` returns `(I.take i).sum` and `update` leaves `t` unchanged, matching `Cslib.DataStructure.PrefixSums.addAt`). In Section 5.1.2 (`main.tex:481`), the best case `N = 2 ^ x - 1` uses the convention `x ≥ 1` (`N ≥ 1`, positive natural numbers) so `⌊log₂ N⌋` is defined.
- **Recursion parameterization**: Listings 1, 3, and 4 pass the power-of-two offset `left = 2 ^ (h - 1)` and halve it via `left >> 1` until `left == 1`. The Lean implementations parameterize recursion structurally by the subtree height `h` (`left = 2 ^ (h - 1)`), eliminating termination-proof overhead while preserving identical index arithmetic and exact recursion depth.
- **No source discrepancies**: Every formal theorem and equation in `main.tex` (Lemma 2, Theorem 3, Theorem 4, Eqs. (1)–(3) and (8)–(14), and the complexity bounds of Section 5) holds as stated under the standing hypotheses; minor prose/typographical slips in the informal derivations (e.g., an extra `, δ` in the prose reference to `accumulate` at `main.tex:361` and an omitted outer minus sign in the intermediate scratch identity at `main.tex:587`) do not affect any theorem statement.
