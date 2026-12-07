# Abstraction-Based Proof Production in Formal Verification of Neural Networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Abstraction-Based Proof Production in Formal Verification of Neural Networks*
- **Author(s)**: Yizhak Yisrael Elboher, Omri Isac, Guy Katz, Tobias Ladner, Haoze Wu
- **Copyright**: Copyright © 2025 Yizhak Yisrael Elboher, Omri Isac, Guy Katz, Tobias Ladner, Haoze Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.09455 (`arXiv:2506.09455v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This Lean 4 (`v4.36.0`) package formalizes the mathematical framework, soundness results, Marabou encodings, CORA proof calculus, CEGAR proof-production algorithm, and running example from *Abstraction-Based Proof Production in Formal Verification of Neural Networks* (`arXiv:2506.09455`). All theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Module Structure

All declarations live in `namespace Papers.arxiv_2506_09455` and are re-exported by `Papers/arxiv_2506_09455.lean`:

- **`Papers/arxiv_2506_09455/Box.lean`**: Nonempty interval hyperrectangles (`Box n`) with `SetLike`, Minkowski addition (`Box.add`, `Box.coe_add`), lexicographic coordinate/row/column restriction (`restrictVec`, `restrictRows`, `restrictCols`, `mulVec_split_bucket`), tight interval-bound propagation (IBP) for matrix multiplication and monotone activations (`Box.ibpMul`, `Box.ibpAffine`, `Box.mapMonotone`), and `TauCeti` ReLU equivalence (`applyAct_relu_eq_tauCeti`).
- **`Papers/arxiv_2506_09455/Network.lean`**: Concrete layered DNNs (`DNN`), exact and IBP reachable sets (`exactHiddenSet`, `ibpHiddenBox`, `exactHiddenSet_subset_ibpHiddenBox`), `TauCeti.Neuromanifold.MLPSpec` bridge (`DNN.ofMLPSpec`, `DNN.eval_ofMLPSpec`), concrete and abstract verification queries (`DNN.Sat`/`Unsat`, `AbstractDNN.Sat`/`Unsat`), spurious counterexamples (`AbstractDNN.IsSpuriousCounterexample`), abstract neural networks (`AbstractDNN`, `BoxAbstractDNN`), trivial abstraction (`DNN.toAbstract`, `eq:corabasecase`), and modular `abs-proof` soundness (`abs_proof_sound`).
- **`Papers/arxiv_2506_09455/NeuronMerging.lean`**: Adjacent-layer neuron merging (`mergeLayerFirst`, `mergeLayerSecond`, `mergeLayerSecondAccum`, and hyperrectangle IBP variants), Proposition 1 (`prop_neuron_merging`, `prop_neuron_merging_ibp`), repaired Corollary 1 (`cor_abstraction_correctness_fresh`, `cor_abstraction_correctness_accum`), end-to-end containment under original-network exact bounds (`sequential_merge_end_to_end_exactBounds`), and automated multi-layer sequential IBP CORA abstraction (`coraSequentialIBP`, `coraSequentialIBP_subset`, `coraSequentialIBP_overApprox`).
- **`Papers/arxiv_2506_09455/Counterexamples.lean`**: Concrete intended-domain ReLU DNN counterexamples (`counterexample_cor1_repeated_merge_overwrite` and `counterexample_cor1_exact_vs_abstract_bound`) clarifying the two boundary conditions in literal Corollary 1 (`lem:abstraction-correctnes-conditions`).
- **`Papers/arxiv_2506_09455/MarabouEncoding.lean`**: Exact soundness and completeness equivalences between abstract-network verification and both Marabou encodings from Section 5.1: linear inequality constraints (`IneqTrace`, `IneqUnsat`, `unsat_iff_ineqUnsat`) and skip-connection auxiliary bias inputs (`SkipInput`, `skipNetworkEval`, `extendedInputBox`, `coe_extendedInputBox`, `unsat_iff_skipUnsat`, `ineqUnsat_iff_skipUnsat`).
- **`Papers/arxiv_2506_09455/ProofRules.lean`**: Inductive CORA + `abs-proof` proof calculus (`CoraJudgment`, `CoraProof`, `CoraProof.sound`), repaired `base-abs` rules (`baseAbs_of_zero_mem`, `baseAbs_inputBox`) and literal counterexample (`counterexample_baseAbs_literal`), proof-chain constructors (`CoraChain`, `coraProof_of_mergeAtIBP`, `coraProof_of_sequentialIBP`), and Algorithm 1 (`verifyThenProveOnce`, `verifyThenProveOnce_sound`, `verifyThenProveOnce_terminates_of_exact_refinement`).
- **`Papers/arxiv_2506_09455/Examples.lean`**: Complete formalization of the `4 → 5 → 1` running example (`exampleDNN`, `exampleInputBox`, `exampleOutputProp`, `exampleMerged`, `exampleRefined`), exact hidden IBP bounds (`exampleDNN_ibpHiddenBox_eq`), merged bias error `[-0.55, -0.45]` (`exampleMerged_errBox_eq`), exact correlated vs. uncorrelated IBP output ranges (`exampleMerged_output_range`, `exampleMerged_uncorrelated_ibp_eq`), spurious counterexample (`exampleMerged_spurious_counterexample`), end-to-end `CoraProof` (`exampleRefined_end_to_end_proof`), Marabou encodings (`exampleRefined_marabou_encodings`), 2-iteration CEGAR run of Algorithm 1 (`example_alg1_cegar_run`), and 3-layer sequential CORA witness (`witness_three_layer_sequential_cora`).

## Source-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2506_09455.*`) |
|---|---|
| Concrete DNN (`eq:dnn`, L251–258) | `Layer`, `DNN`, `DNN.eval`, `DNN.evalLayer` |
| Verification query & `unsat` (`eq:dnn-verification`, `eq:unsat-dnn_vericiation`, L266–275) | `DNN.Sat`, `DNN.Unsat`, `DNN.unsat_iff_not_sat` |
| Spurious counterexample & over-approximation (§2.3, L281–291) | `AbstractDNN.IsSpuriousCounterexample`, `AbstractDNN.OverApprox` |
| Modular proof rule `abs-proof` (`fig:absproofrule`, L323–337) | `abs_proof_sound`, `CoraProof.absProof` |
| Algorithm 1 (`alg:verify-then-prove-once`, L353–374) | `verifyThenProveOnce`, `verifyThenProveOnce_sound`, `verifyThenProveOnce_terminates_of_exact_refinement` |
| Exact set propagation (`eq:dnn-set-propagation-exact`, L391–394) | `DNN.exactHiddenSet`, `DNN.exactOutputSet`, `DNN.exactHiddenSet_eq_image` |
| Interval bound propagation (`eq:bounds-computation`, L399–410) | `Box.ibpMul`, `Box.ibpAffine`, `Box.mapMonotone`, `DNN.ibpHiddenBox`, `DNN.exactHiddenSet_subset_ibpHiddenBox` |
| Proposition 1: Neuron Merging (`prop:neuron-merging`, L419–436) | `prop_neuron_merging`, `prop_neuron_merging_ibp` |
| Abstract neural network & Minkowski sum (`eq:rednn`, L443–449) | `AbstractLayer`, `AbstractDNN`, `BoxAbstractLayer`, `BoxAbstractDNN` |
| Trivial abstraction base case (`eq:corabasecase`, L452–455) | `DNN.toAbstract`, `DNN.toAbstract_eval`, `DNN.eval_mem_toAbstract` |
| Abstract query `unsat` (`eq:unsat-rednn_vericiation`, L457–460) | `AbstractDNN.Unsat`, `AbstractDNN.unsat_iff_disjoint_evalSet` |
| Corollary 1 (`lem:abstraction-correctnes-conditions`, L462–488) | `cor_abstraction_correctness_fresh`, `cor_abstraction_correctness_accum`, `sequential_merge_end_to_end_exactBounds`, `coraSequentialIBP_subset`, `coraSequentialIBP_overApprox` |
| Running example (`4 → 5 → 1`, L277, L491, L641–679) | `exampleDNN`, `exampleMerged`, `exampleRefined`, `exampleDNN_ibpHiddenBox_eq`, `exampleMerged_errBox_eq`, `exampleMerged_output_range`, `exampleMerged_spurious_counterexample`, `exampleRefined_unsat`, `exampleRefined_end_to_end_proof` |
| Marabou encoding 1: bias inequalities (§5.1, L516–535) | `IneqTrace`, `IneqSat`, `IneqUnsat`, `unsat_iff_ineqUnsat` |
| Marabou encoding 2: skip-connection inputs (§5.1, L536–539) | `SkipInput`, `skipNetworkEval`, `extendedInputSet`, `extendedInputBox`, `coe_extendedInputBox`, `unsat_iff_skipUnsat`, `ineqUnsat_iff_skipUnsat` |
| CORA proof calculus (`fig:CORArule`, L563–640) | `CoraJudgment`, `CoraProof`, `CoraProof.sound`, `baseAbs_of_zero_mem`, `baseAbs_inputBox`, `coraProof_of_chain`, `coraProof_of_mergeAtIBP`, `coraProof_of_sequentialIBP` |

## Upstream Library Reuse

- **Mathlib**: `Matrix`, `Matrix.mulVec`, `Matrix.submatrix`, `Finset.orderEmbOfFin`, `Set.Icc`, pointwise set addition (`Pointwise`), `finSumFinEquiv`, and `Monotone`.
- **TauCeti**: `TauCeti.Geometry.Neuromanifold.Activation` (`reluActivation`, bridged via `applyAct_relu_eq_tauCeti`) and `TauCeti.Geometry.Neuromanifold.MLP.Basic` (`MLPSpec`, bridged via `DNN.ofMLPSpec` and `DNN.eval_ofMLPSpec`).

## Formalization Notes

During formalization of `arXiv:2506.09455`, three technical edge cases in the stated hypotheses of Corollary 1 and the Figure 2 `base-abs` / `l_k-abs` proof rules were identified, verified with compiling counterexamples on standard Lean axioms, and paired with sharp repaired theorems:

1. **Repeated merging on the same layer (`k' ≤ k`) and hidden-layer index range (`k ∈ [L]`) in Corollary 1 (`main.tex:462–476`, `arXiv:2506.09455`)**:
   - The statement of Corollary 1 quantifies over `k' ≤ k ∈ [L]` and applies Proposition 1 (`\widehat{\mathcal{I}}'_{k+1} = \widehat{\mathbf{W}}_{k+1(\cdot,\mathcal{B})}\mathcal{I}_{k(\mathcal{B})}`) at layer `k`. First, layer `k` must be a hidden layer (`k ∈ [L - 1]`) so that layer `k + 1` exists. Second, when `k' = k` has already been merged, `\widehat{\mathcal{I}}_{k+1}` is already nonzero, and overwriting it with Proposition 1's single-step formula can break both `\widehat{f}(x) ⊆ \widehat{f}'(x)` and `unsat(\widehat{f}') → unsat(\widehat{f})`.
   - **Witness**: `Papers.arxiv_2506_09455.counterexample_cor1_repeated_merge_overwrite` (a 2-layer ReLU DNN on `[1, 2]`).
   - **Repairs**: Restrict to strictly earlier merges `k' < k` so `\widehat{\mathcal{I}}_{k+1} = \{0\}` (`Papers.arxiv_2506_09455.cor_abstraction_correctness_fresh`), or accumulate the new error via Minkowski sum `\widehat{\mathcal{I}}'_{k+1} = \widehat{\mathcal{I}}_{k+1} ⊕ \widehat{\mathbf{W}}_{k+1(\cdot,\mathcal{B})}\mathcal{I}_{k(\mathcal{B})}` (`Papers.arxiv_2506_09455.cor_abstraction_correctness_accum`).

2. **Original vs. abstract hidden-layer bounds in Corollary 1 (`main.tex:462–476`, `arXiv:2506.09455`)**:
   - Even with strictly sequential merging (`k' = 1 < k = 2`, so `\widehat{\mathcal{I}}_3 = \{0\}`) and exact IBP at layer 1, if the merge bound `\mathcal{I}_2` only encloses the *original* network's exact hidden reachable set `\mathcal{H}^*_2` rather than the *abstract* network's reachable set `\widehat{\mathcal{H}}_2(\mathcal{P})`, then step-by-step inclusion `\widehat{f}_1(x) ⊆ \widehat{f}_2(x)` and `unsat(\widehat{f}_2) → unsat(\widehat{f}_1)` can fail due to lost inter-neuron correlation.
   - **Witness**: `Papers.arxiv_2506_09455.counterexample_cor1_exact_vs_abstract_bound` (a 3-layer ReLU DNN on `[1, 2]` where layer 2 computes `x - x + 2 = 2` concretely but reaches `3` in `\widehat{f}_1`).
   - **Repairs**: Require `\widehat{\mathcal{H}}_k(\mathcal{P}) ⊆ \mathcal{I}_k` (automatically satisfied by abstract IBP in `coraSequentialIBP_subset`), which establishes step-by-step inclusion (`cor_abstraction_correctness_fresh`, `cor_abstraction_correctness_accum`). In addition, `Papers.arxiv_2506_09455.sequential_merge_end_to_end_exactBounds` proves that end-to-end concrete containment `f(x) ∈ \widehat{f}(x)` and `OverApprox f \widehat{f} P Q` still hold unconditionally under original-network exact bounds `\mathcal{H}^*_k ⊆ \mathcal{I}_k` alone.

3. **Premise of `base-abs` and index range of `l_k-abs` in Figure 2 (`fig:CORArule`, `main.tex:578–595`, `arXiv:2506.09455`)**:
   - In `main.tex:556`, `\widehat{f}_1(x)` adds `\widehat{\mathcal{I}}_1` to the layer-1 pre-activation bias (`\mathbf{W}_1 x + \mathbf{b}_1 ⊕ \widehat{\mathcal{I}}_1`), while `base-abs` (`main.tex:578–588`) writes the premise `x ∈ \mathcal{P} ⊆ \widehat{\mathcal{I}}_1`. When `0 ∉ \widehat{\mathcal{I}}_1` (for instance, `\widehat{\mathcal{I}}_1 = \mathcal{P} = [1, 2]`), `\widehat{f}_0(x) ⊆ \widehat{f}_1(x)` fails for every `x ∈ \mathcal{P}`.
   - **Witness**: `Papers.arxiv_2506_09455.counterexample_baseAbs_literal`.
   - **Repairs**: `Papers.arxiv_2506_09455.baseAbs_of_zero_mem` (`0 ∈ \widehat{\mathcal{I}}_1 → \widehat{f}_0(x) ⊆ \widehat{f}_1(x)`) and `Papers.arxiv_2506_09455.baseAbs_inputBox` (`\mathcal{P} ⊆ \mathcal{I}_0 → \widehat{f}_0(x) ⊆ \widehat{f}_0(\mathcal{I}_0)`). Likewise, `l_k-abs` in `main.tex:595` writes `k ∈ \{2, \dots, L - 1\}` whereas `k = 1` is needed for the first hidden layer (and used in `fig:proofexample` for `L = 2`); `CoraProof.layerMergeAbs` covers all hidden layers `k ∈ \{1, \dots, L - 1\}`.

4. **Informal prose note on the running example (`main.tex:491, 534, 538`, `arXiv:2506.09455`)**:
   - In `main.tex:491`, uncorrelated interval arithmetic `-5 · [0.18, 0.22] + 1 · [1.4, 2] + [-0.55, -0.45]` evaluates to `[-0.25, 0.65]` (`Papers.arxiv_2506_09455.exampleMerged_uncorrelated_ibp_eq`), whereas `[-0.05, 0.45]` is the exact correlated output range of `\widehat{\mathtt{f}}` on `\mathcal{P}_1` (`Papers.arxiv_2506_09455.exampleMerged_output_range`); `main.tex:534, 538` also display the output range `[-0.05, 0.45]` in the bias-bound slots where the merged bias error `[-0.55, -0.45]` (`exampleMerged_errBox_eq`) appears.
