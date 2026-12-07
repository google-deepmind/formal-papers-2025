# Security Evaluation of Quantum Circuit Split Compilation under an Oracle-Guided Attack (`arXiv:2511.04842`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Security Evaluation of Quantum Circuit Split Compilation under an Oracle-Guided Attack*
- **Author(s)**: Hongyu Zhang, Yuntao Liu
- **Copyright**: Copyright © 2025 Hongyu Zhang, Yuntao Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.04842 (`arXiv:2511.04842v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes the mathematical model, quantum circuit factorization and sensitization theory, hierarchical connection-recovery algorithm (Algorithm 1), noise-robustness analysis, and combinatorial search-space and ordering theorems of `arXiv:2511.04842` in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All definitions are built directly on the canonical quantum circuit, unitary operator, bipartite product-state, density-matrix, partial-trace, Uhlmann root-fidelity, trace-distance, and Fuchs–van de Graaf infrastructure of `CslibFrontier` and `Mathlib` (`Cslib.Quantum.Qubits`, `Cslib.Quantum.Gate`, `Cslib.Quantum.PlacedGate`, `Cslib.Quantum.Circuit`, `Cslib.Quantum.pureState`, `Cslib.Quantum.partialTraceLeft`, `Cslib.Quantum.partialTraceRight`, `Cslib.Quantum.rootFidelity`, `Cslib.Quantum.traceDistance`, `SimpleGraph`).

Section 5 of `arXiv:2511.04842` (`main.tex:407–449`) reports empirical IBM Qiskit Aer / FakeValencia simulator measurements on the RevLib benchmark suite; those experimental simulation plots are outside formal theorem proving, while the mathematical split-depth definition (`split1Layers`, `split2Layers`, `main.tex:420`), noise threshold (`ε = 0.03`, `main.tex:424`), and depth-monotonicity mechanism (`main.tex:432–433`) are formalized in full.

## Module Structure

- [Papers/arxiv_2511_04842.lean](Papers/arxiv_2511_04842/): top-level re-export module.
- [Defs.lean](Papers/arxiv_2511_04842/Defs.lean): quantum circuit reversal (`circuitInverse`), wire-permutation unitaries (`wirePermMatrix`, `wirePermEval`), two-part split-compiled circuit model (`SplitCircuit`, `oracle`, `reconstruct`, `FunctionallyEquivalent`), `m`-qubit product states (`productState`), subsystem bipartition (`subsetSplitEquiv`), pure/reduced-state fidelity (`pureFidelity`, `mixedFidelity`, `reducedStateCompl`, `reducedStateOn`), and the Split-2 entanglement graph and qubit-block partition (`entanglementGraph`, `qubitBlocks`, `blockCount`, `IsBlockClosed`).
- [Factorization.lean](Papers/arxiv_2511_04842/Factorization.lean): Kronecker factorization of block-closed Split-2 circuits (`blockClosed_matrix_kronecker`), exact sensitization fidelity (`sensitization_fidelity_eq`), completeness and soundness (`sensitization_complete`, `sensitization_sound_iff`, `sensitization_orthogonal_eq_zero_of_ne`), quantitative noise-robustness bounds (`noisy_sensitization_accept`, `noisy_sensitization_reject`, `paper_noise_threshold_window`), and within-block single-probe uniqueness (`blockPerm_unique_of_separating_probe`, `canonicalProbe_separating`).
- [Complexity.lean](Papers/arxiv_2511_04842/Complexity.lean): single-cut (`m!`) and multi-cut (`∏ m_r!`) candidate-space cardinalities (`card_singleCut_perms`, `card_multiCut_perms`), hierarchical block-permutation complexity bound `∑ n_b b! ≤ m!` and strict reduction `< m!` for `m ≥ 3` (`circuitBlockComplexity_le_factorial`, `circuitBlockComplexity_lt_factorial_of_not_connected`), global optimality of ascending block-size ordering (`phase1Candidates_sorted_le`, `phase1Queries_sorted_le`), Split-2 depth monotonicity (`circuitBlockComplexity_mono_splitDepth`), and Phase-1 + Phase-2 total query comparisons (`totalWorstCaseQueries_singletons_lt_factorial`).
- [Algorithm.lean](Papers/arxiv_2511_04842/Algorithm.lean): executable formalization of Algorithm 1 (`findBlockPreimage`, `findBlockBijection`, `hierarchicalRecover`), soundness and worst-case query bounds (`hierarchicalRecover_sound_and_bounded`, `hierarchicalRecover_exact`), non-degenerate 4-qubit ideal and noisy witnesses (`exampleSplitCircuit_witness`, `exampleSplitCircuit_noisy_witness`), and compiled-source formalization-notes counterexamples.

## Source Correspondence

| Source location (`main.tex`) | Mathematical content | Lean declaration(s) in `Papers.arxiv_2511_04842` |
| :--- | :--- | :--- |
| §2.1 (`main.tex:182`) | Circuit reversal `(C ++ D)⁻¹ = D⁻¹ ++ C⁻¹` and unitary inversion | `circuitInverse`, `circuitInverse_append`, `circuitInverse_matrix`, `eval_circuitInverse_left` |
| §2.2 (`main.tex:185`) | Single-cut `m!` and multi-cut `∏ m_r!` permutation spaces | `card_singleCut_perms`, `card_multiCut_perms` |
| §3–§4.1 (`main.tex:208–229`) | Two-part split compilation, oracle `S₂ ∘ P_π ∘ S₁`, functional equivalence | `SplitCircuit`, `SplitCircuit.oracle`, `SplitCircuit.reconstruct`, `SplitCircuit.functionallyEquivalent_iff_eq` |
| §4.2.1 (`main.tex:246–248`) | Split-2 entanglement blocks `B^b_i`, partition `∑ n_b b = m`, Kronecker factorization | `entanglementGraph`, `qubitBlocks`, `sum_blockCount_mul`, `isBlockClosed_of_mem_qubitBlocks`, `blockClosed_matrix_kronecker` |
| §4.2.2 (`main.tex:250–264`) | Block-level sensitization completeness/soundness; ascending block-size optimality | `sensitization_fidelity_eq`, `sensitization_complete`, `sensitization_sound_iff`, `phase1Queries_sorted_le` |
| §4.2.3 (`main.tex:266–269`) | Within-block permutation locality and single-probe uniqueness | `reducedStateOn_reconstruct_eq_of_eqOn`, `blockPerm_fidelity_eq`, `blockPerm_unique_of_separating_probe`, `canonicalProbe_separating` |
| §4.2.4 & §5.2 (`main.tex:272, 424`) | Fidelity `F(|O⟩, |O'⟩) = |⟨O|O'⟩|²` and noisy threshold `ε = 0.03` robustness | `pureFidelity`, `mixedFidelity_pureState`, `noisy_sensitization_accept`, `noisy_sensitization_reject`, `paper_noise_threshold_window` |
| Alg. 1 (`main.tex:330–366`) | Hierarchical Connection Recovery soundness and query bounds | `hierarchicalRecover`, `hierarchicalRecover_sound_and_bounded`, `hierarchicalRecover_exact` |
| §4.3 (`main.tex:384–388`) | Block-permutation complexity `∑ n_b b! ≤ m!` and strict reduction for `m ≥ 3` | `circuitBlockComplexity_le_factorial`, `circuitBlockComplexity_lt_factorial_of_not_connected`, `circuitBlockPermProduct_le_factorial` |
| §5.2–§5.3 (`main.tex:420, 432–433`) | Layer-depth split `L - n` / `n` and monotonicity in Split-2 depth | `split1Layers_append_split2Layers`, `graphBlockComplexity_mono`, `circuitBlockComplexity_mono_splitDepth` |

## Formalization Notes

During formalization of `arXiv:2511.04842`, four minor statement discrepancies and precision requirements in the compiled source (`main.tex`) were identified and verified with compiling witnesses under standard Lean axioms:

1. **Oracle input in Algorithm 1, Line 345 (`main.tex:344–345`):** Line 344 computes the inverted input states `|I⟩ = S₁⁻¹(|Φ⟩)` and `|I'⟩ = S₁⁻¹(|Φ'⟩)`, matching the prose in §4.2.2 (`main.tex:260–262`), but Line 345 writes `|O⟩ = O(|Φ⟩), |O'⟩ = O(|Φ'⟩)` instead of `O(|I⟩), O(|I'⟩)`. Applying `O` directly to `|Φ⟩, |Φ'⟩` fails when `S₁` entangles qubits across the target block: `Papers.arxiv_2511_04842.alg1_line345_counterexample` exhibits a 2-qubit circuit (`S₁ = [CNOT(0, 1)]`, `S₂ = []`, `π = id`) where the corrected call `O(S₁⁻¹|Φ⟩)` yields fidelity `1` on the true preimage `A = {0}`, whereas the literal call `O(|Φ⟩)` yields fidelity `0` (falsely rejecting `A = {0}` for every `ε < 1`). The formalized `hierarchicalRecover` follows the intended §4.2.2 specification `O(|I⟩), O(|I'⟩)`.
2. **Vector inequality vs. non-collinear sensitization (`main.tex:260, 343`):** The text requires `|φⱼ⟩ ≠ |φ'ⱼ⟩` for qubits `qⱼ ∈ A^b_i`. As vectors in `ℂ²`, states differing only by a global phase (e.g. `|0⟩` and `-|0⟩`) satisfy `|φⱼ⟩ ≠ |φ'ⱼ⟩` yet have fidelity `1`, allowing incorrect subsets `A ≠ π⁻¹(B)` to pass the fidelity test (`Papers.arxiv_2511_04842.sensitization_global_phase_counterexample`). The sharp sufficient and necessary condition proved in `sensitization_sound_iff` is `pureFidelity (φ j) (φ' j) < 1 - ε` (attained with maximum separation `0` by orthogonal sensitization `|0⟩, |1⟩`).
3. **Scope of `∑_{b=1}^m n_b b!` and `m = 2` boundary (`main.tex:387–388`):**
   - For `m = 2` with two unentangled single-qubit blocks (`n₁ = 2`), not all qubits entangle in Split 2, yet `∑_{b=1}^2 n_b b! = 2 · 1! = 2!` (equality rather than strict reduction; witnessed by `Papers.arxiv_2511_04842.blockPermComplexity_eq_factorial_two_singletons`). Strict reduction `< m!` holds universally for all `m ≥ 3` whenever Split 2 is disconnected (`circuitBlockComplexity_lt_factorial_of_not_connected`).
   - The expression `∑_{b=1}^m n_b b!` counts the Phase-2 within-block permutation search space, excluding the Phase-1 subset-sensitization queries `2 ∑_j C(r_j, b_j)`. At `m = 3` with three singleton blocks, Phase-2 complexity is `3 < 3! = 6` while total Phase-1 + Phase-2 worst-case queries are `15 > 6` (`Papers.arxiv_2511_04842.phase1_plus_phase2_exceeds_factorial_m3`); for `m ≥ 5` singletons, even the full Phase-1 + Phase-2 total `m(m + 1) + m` is strictly below `m!` (`totalWorstCaseQueries_singletons_lt_factorial`).
4. **Probe selection in Algorithm 1, Line 352 (`main.tex:352–355`):** Testing a single arbitrary input `|I''⟩` can fail to distinguish permutations within a block (e.g. `|00⟩` is invariant under swapping the two wires of a 2-qubit CNOT block, witnessed by `Papers.arxiv_2511_04842.single_probe_ambiguity_counterexample`). `blockPerm_unique_of_separating_probe` and `canonicalProbe_separating` prove that a single product intermediate state `|I''⟩ = S₁⁻¹ ⨂ⱼ (cos θⱼ |0⟩ + sin θⱼ |1⟩)` with distinct angles `θⱼ = (π / 2) · j / m` uniquely identifies `π|_A` among all `|B|!` permutations.
