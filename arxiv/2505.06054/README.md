# Formalization of *"Sublinear Classical-to-Quantum Data Encoding using $n$-Toffoli Gates"* (`arXiv:2505.06054`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Sublinear Classical-to-Quantum Data Encoding using $n$-Toffoli Gates*
- **Author(s)**: Vittorio Pagni, Gary Schmiedinghoff, Kevin Lively, Michael Epping, Michael Felderer
- **Copyright**: Copyright © 2025 Vittorio Pagni, Gary Schmiedinghoff, Kevin Lively, Michael Epping, Michael Felderer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.06054 (`arXiv:2505.06054v1`); DOI: https://doi.org/10.1109/QCE65121.2025.00034
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes in Lean 4 (`v4.36.0`) the mathematical definitions, quantum circuits, algebraic and hypercube equivalences, tree decomposition algorithms, and worked examples of Sections 2–5 of `arXiv:2505.06054` under standard Lean axioms. All declarations live in `namespace Papers.arxiv_2505_06054` and are exported through `Papers/arxiv_2505_06054.lean`.

**Scope note:** All mathematical claims, algorithms (Algorithms 1–2 and Subroutines 1–2), identities, bounds, and concrete worked examples in Sections 2–5 are formalized and proved with zero `sorry`s. Section 6 (`s:results`, Figs. 8–9) reports empirical Qiskit simulations and curve fits on real-world and random datasets, which are numerical experiments outside the scope of formal proof; the paper's theoretical post-selection trial bound $1/\rho \in [1, 2^n]$ (`main.tex:437-445`) is formally proved in `Papers.arxiv_2505_06054.inv_dataDensity_mem_Icc`.

## Upstream Carriers Reused

Rather than duplicating standard quantum circuit or graph infrastructure, this formalization builds directly on canonical upstream libraries:

- **`CslibFrontier` / `Cslib` (`Cslib.Quantum`)**: `Qubits`, `Gate`, `PlacedGate`, `Circuit`, `Circuit.run`, `unitaryEquiv`, `place`, `hadamardCodes`, `eval_hadamardCodes_ket`, `Gate.controlled`, `Gate.ofInvolutive`, `pauliX`, `ket`, `measureProb`, `condState`, `postMeasure`, `prodState` (from `CslibFrontier.Computability.Circuit.Quantum.{Basic,HadamardLayer,PhaseGates,GateMatrix,Controlled}` and `CslibFrontier.Foundations.Quantum.{Measurement,Bipartite,Pauli}`).
- **`PaperLib`**: `SimpleGraph.hypercubeGraph` (from `PaperLib.Combinatorics.SimpleGraph.HammingGraph`) for the Section 4.2 sub-hypercube graph isomorphism.
- **`Mathlib`**: `Matrix.kroneckerMap`, `Matrix.unitaryGroup`, `Matrix.IsHermitian`, `Real.arcsin`, `EuclideanSpace`, `Equiv.Perm`, `ZMod 2`, and `Finset` / `Fintype` combinatorics.

## Module Structure & Paper-to-Lean Map

| Paper section / item (`main.tex`) | Module | Principal Lean declarations (`Papers.arxiv_2505_06054.*`) |
| :--- | :--- | :--- |
| Sec. 2, Alg. 1: Classical pre-processing & error bounds (`main.tex:195-272`) | `Preprocessing.lean` | `rescaledAngle`, `signedBinaryValue`, `classicalPreprocess`, `abs_rescaledAngle_sub_classicalPreprocess_le`, `reconstructedAmplitude`, `abs_reconstructed_sub_normalized_le` |
| Sec. 2.1: Worked 8-entry, 5-bit example (`main.tex:275-299`) | `Preprocessing.lean` | `exampleVec`, `sum_sq_exampleVec`, `norm_exampleVec`, `dataDensity_exampleVec`, `exampleB`, `signedBinaryValue_exampleB` |
| Sec. 3.1: Single-element $R_y$ encoder (`main.tex:314-350`) | `Preprocessing.lean` | `phiAngle`, `rowAngleSum`, `rotYGate`, `singleElementEncoderCircuit`, `run_singleElementEncoderCircuit`, `run_singleElementEncoderCircuit_exact` |
| Eq. `density`: Data density $\rho \in [2^{-n}, 1]$ & expected trials (`main.tex:430-445`) | `Preprocessing.lean` | `dataDensity`, `dataDensity_mem_Icc`, `inv_dataDensity_mem_Icc`, `dataDensity_oneHot`, `dataDensity_const_one` |
| Sec. 4.1: Control strings, Kronecker vectors, counting (`main.tex:625-664`) | `ControlStrings.lean` | `ControlSymbol`, `ControlString`, `ControlString.kroneckerVec`, `ControlString.kroneckerVec_snoc_eq_kronecker`, `hammingWeight_kroneckerVec`, `card_controlStrings_withControlCount`, `card_controlStrings_withIdCount`, `sum_two_pow_mul_choose` |
| Sec. 4.3: Projectors, MCX, $\mathcal{W}_{\mathbf{b}}$, join laws, optimality (`main.tex:730-816`) | `ControlStrings.lean` | `subspaceProjector`, `example_projector_00I`, `mcxMatrix`, `mcxGate`, `shiftGate`, `shiftGate_kroneckerVec`, `shiftGate_mul`, `mcxGate_comm`, `mcxGate_join_zero_one`, `mcxGate_join_zero_id`, `mcxGate_join_one_id`, `listProd_mcxGate_eq_shiftGate_iff`, `finsetProd_mcxGate_eq_shiftGate_iff`, `directDecomposition`, `mcxCost`, `mcxCost_add_le`, `nodup_of_minimal_mcxList`, `fig5_mcxCost_eq_one` |
| Sec. 4.2 & Fig. 6: Sub-hypercube isomorphism & overlap optimality (`main.tex:666-728`) | `Hypercube.lean` | `ControlString.subcubeVertices`, `ControlString.subcubeIso`, `subcubeVertices_join_partition`, `fig6Vec`, `fig6_efficient_decomp`, `fig6_overlap_eq`, `fig6_no_contained_decomposition_le_two`, `fig6_mcxCost_eq_two` |
| Sec. 3.2 & Alg. 2: Full $(n+2)$-qubit circuit, TSP optimization, disentanglement & measurement (`main.tex:352-624`) | `EncoderCircuit.lean` | `psiState`, `encodedSuperposition`, `hadamardLayerCircuit`, `run_hadamardLayerCircuit`, `eval_shiftPlacedGate_encodedSuperposition`, `eval_controlledRotY_encodedSuperposition`, `pathMatrix`, `pathDelta`, `IsPathPerm`, `mcxAmplitudeEncoderCircuit`, `run_mcxAmplitudeEncoderCircuit`, `tspCost`, `length_mcxAmplitudeEncoderCircuit`, `exists_optimal_tsp_perm`, `encodedDensity`, `goodState`, `badState`, `measureProb_flag_true_targetState`, `measureProb_target_true_targetState`, `targetState_decomp`, `postMeasure_flag_true_targetState`, `exact_representation_density_and_goodState` |
| Sec. 5: Subroutines 1 & 2, fullness, complementary cuts, greedy MIS, cycle-guarded `constructW` (`main.tex:818-908`) | `TreeAlgorithm.lean` | `matchCount`, `fullness`, `fullness_mem_Icc`, `IsFullNode`, `IsSemiFullNode`, `IsComplementaryCut`, `xor_complementaryCut_invariant`, `bitsToNat`, `isComplementaryCut_iff_strideShift`, `AreDisjointStrings`, `IsIndependentStrings`, `hammingWeight_add_independent_semiFull_lt`, `findNextControlStrings`, `findNextControlStrings_spec`, `greedyIndependentSet`, `greedyIndependentSet_spec`, `constructW`, `constructW_sound`, `constructW_nodup` |
| Fig. 7(b) & End-to-End Pipeline (`main.tex:777,818-908`) | `EndToEnd.lean` | `fig7b_three_gate_decomp`, `encodedDensity_pos_of_classicalPreprocess`, `end_to_end_mcx_amplitude_encoding`, `example_end_to_end_nonvacuous` |

## Formalization Notes

During formalization of the compiled source (`main.tex`, `arXiv:2505.06054`), seven localized discrepancies were identified and verified with explicit compiling counterexample theorems under standard Lean axioms; in each case, the corrected mathematical statement is proved in full and used throughout all downstream results.

1. **Parenthesization of the sign factor in the single-element encoder (`main.tex:343`, Section 3.1):**
   The display writes $\operatorname{sign}(v_0)\bigl(\sqrt{1 - (v_0/v_\infty)^2}\,|0\rangle + (v_0/v_\infty)|1\rangle\bigr)$, which flips the sign of the $|1\rangle$ amplitude whenever $v_0 < 0$. The actual circuit output from $R_y(\sum_j b_j \phi_j)|0\rangle$ has the sign factor only on the $|0\rangle$ component: $\operatorname{sign}(v_0)\sqrt{1 - (v_0/v_\infty)^2}\,|0\rangle + (v_0/v_\infty)|1\rangle$.
   - Counterexample: `Papers.arxiv_2505_06054.source_note_eq_343_counterexample` (using $v = (-\sqrt{2}/2, 1)$ with exact 2-bit row `![true, true]`).
   - Repaired statement: `Papers.arxiv_2505_06054.run_singleElementEncoderCircuit_exact`.

2. **Missing factor of $1/2$ in intermediate expansion of $CR_y(\phi_j)$ (`main.tex:412`, Section 3.2):**
   Line 412 expands $R_y(b_i \phi_j)|0\rangle$ as $\cos(b_i \phi_j)|0\rangle + \sin(b_i \phi_j)|1\rangle$, omitting the factor of $1/2$ present in the definition of $R_y(\theta)$ (`main.tex:333`) and in the very next line (`main.tex:413`).
   - Counterexample: `Papers.arxiv_2505_06054.source_note_eq_412_counterexample` (at $\phi_0 = 2\pi$, where $\cos(\pi) = -1 \ne 1 = \cos(2\pi)$).
   - Repaired statement: `Papers.arxiv_2505_06054.eval_controlledRotY_encodedSuperposition`.

3. **Rotation-angle indexing under non-identity column permutations in Algorithm 2 (`main.tex:474,478,492,584`, Section 3.2 & Algorithm 2):**
   Alongside minor index-shift typos in the prose ($\mathbf{\Delta}_{L-1,L}$ vs. $\mathbf{\Delta}_{L,L+1}$ and $\mathbf{B}_{:,L}$ vs. $\mathbf{B}_{:,L-1}$), line 584 of Algorithm 2 specifies applying $CR_y(\Phi_{\sigma(l+1)})$ with $\Phi_{\sigma(l+1)} = \phi_l$. That equality holds only when $\sigma$ is the identity permutation; for a general valid path permutation $\sigma$ (fixing $0$ and $L+1$), the column active in TARGET at step $l$ is $\mathbf{P}_{:,\sigma(l+1)} = \mathbf{B}_{:,\sigma(l+1)-1}$, so the required rotation angle is $\Phi_{\sigma(l+1)} = \phi_{\sigma(l+1)-1}$.
   - Counterexample: `Papers.arxiv_2505_06054.source_note_alg2_line584_counterexample` (for $n = 1, L = 2$ and the swap permutation $1 \leftrightarrow 2$, where applying $\phi_l$ instead of $\phi_{\sigma(l+1)-1}$ produces a strictly different final state).
   - Repaired statement: `Papers.arxiv_2505_06054.run_mcxAmplitudeEncoderCircuit`.

4. **Binomial exponent in control-string count (`main.tex:651`, Section 4.1):**
   Line 651 states that there are $2^{n-m}\binom{n}{m}$ control strings with $m$ active control bits (`0` or `1`). Because each active control bit has 2 choices and each of the $n - m$ identity positions has 1 choice, the exact count for $m$ control bits is $2^m\binom{n}{m}$ (while $2^{n-m}\binom{n}{m}$ counts control strings with $m$ identity symbols). The total count $\sum_{m=0}^n 2^m\binom{n}{m} = 3^n$ at `main.tex:656` is unchanged.
   - Counterexample: `Papers.arxiv_2505_06054.source_note_eq_651_counterexample` (at $n = 1, m = 0$: there is $1$ string with $0$ control bits, whereas $2^{1-0}\binom{1}{0} = 2$).
   - Repaired statements: `Papers.arxiv_2505_06054.card_controlStrings_withControlCount`, `Papers.arxiv_2505_06054.card_controlStrings_withIdCount`, and `Papers.arxiv_2505_06054.sum_two_pow_mul_choose`.

5. **Sub-hypercube dimension formula (`main.tex:690`, Section 4.2):**
   Line 690 writes that the sub-hypercube corresponding to $\mathbf{c}$ has dimension $n - \#_{\mathrm{I}}$, whereas the immediately surrounding lines (`main.tex:688,689,691`) correctly state that it has $2^{\#_{\mathrm{I}}}$ vertices and is isomorphic to $Q_{\#_{\mathrm{I}}}$ (dimension $\#_{\mathrm{I}} = n - \#_{\mathrm{ctrl}}$).
   - Counterexample: `Papers.arxiv_2505_06054.source_note_line_690_counterexample` (for $n = 3$ and $\mathbf{c} = 000$, where $\#_{\mathrm{I}} = 0$ and the sub-hypercube has $2^0 = 1$ vertex rather than $2^{3-0} = 8$).
   - Repaired statement: `Papers.arxiv_2505_06054.ControlString.subcubeIso`.

6. **Bit-shift offset in the complementary-cut test (`main.tex:905`, Section 5):**
   Line 905 expresses the complementary-cut condition via a shift by the tree layer number $l$ (`≪ l`). In big-endian bit-vector indexing, flipping coordinate $k \in \{0, \dots, n - 1\}$ from $0$ to $1$ shifts the index by the coordinate stride $2^{n - 1 - k}$, which depends on the cut coordinate $k$ rather than the layer depth $l$.
   - Counterexample: `Papers.arxiv_2505_06054.source_note_line_905_counterexample` (on Fig. 7(b)'s vector `10010110` at $n = 3$, layer $l = 1$, cut coordinate $k = 0$: `III` has a valid complementary cut along $k = 0$ with stride $2^2 = 4$, whereas shifting by $l = 1$ fails at bitstring `001`).
   - Repaired statement: `Papers.arxiv_2505_06054.isComplementaryCut_iff_strideShift`.

7. **Potential 2-cycle in unguarded complementary-cut selection in Subroutine 1 (`main.tex:823-852`, Section 5):**
   In the literal `while b ≠ 0` loop of Subroutine 1 (`al_sub:W_implementation`), selecting a complementary-cut half $\mathbf{c}_0$ does not necessarily decrease the Hamming weight $\#_1(\mathbf{b})$, and no cycle guard or termination measure bounds consecutive complementary-cut steps (moreover, recording selected strings with set union $\cup$ rather than symmetric difference would drop cancellation if a string is toggled twice). For $n = 4$ and `cycleVec4` (`0000011010010110`), both $\mathbf{b}$ and $\mathbf{b}' = \mathbf{b} \oplus \mathbf{b}_{00\mathrm{I}\mathrm{I}}$ have no full or semi-full nodes in layers 1–2, no complementary cuts in layer 1, and have `[00II]` as a valid maximum independent set of layer-2 complementary-cut candidates (since every layer-2 complementary-cut candidate matches `0000`), yielding an infinite 2-cycle $\mathbf{b} \leftrightarrow \mathbf{b}'$.
   - Counterexample: `Papers.arxiv_2505_06054.source_note_subroutine1_cycle`.
   - Repaired algorithm and proofs: `Papers.arxiv_2505_06054.constructW` (which bounds complementary-cut iterations with a finite budget before falling back to full/semi-full nodes and accumulates via mod-2 symmetric difference `toggleList`), `Papers.arxiv_2505_06054.constructW_sound`, and `Papers.arxiv_2505_06054.constructW_nodup`.
