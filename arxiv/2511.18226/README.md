# Utilizing Circulant Structure to Optimize the Implementations of Linear Layers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Buji Xu and Xiaoming Sun, *Utilizing Circulant Structure to
Optimize the Implementations of Linear Layers* (`arXiv:2511.18226`).

All definitions, theorems, algorithms, and concrete cryptographic circuit verifications live in
`namespace Papers.arxiv_2511_18226`, exported via `Papers/arxiv_2511_18226.lean`, with zero
`sorry`, zero `admit`, and zero `native_decide`.

## Source & Attribution

- **Title**: *Utilizing Circulant Structure to Optimize the Implementations of Linear Layers*
- **Author(s)**: Buji Xu, Xiaoming Sun
- **Copyright**: Copyright © 2025 Buji Xu, Xiaoming Sun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.18226 (`arXiv:2511.18226`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure & Upstream Reuse

The formalization builds directly on canonical upstream libraries rather than duplicating standard
definitions:

- **`Mathlib`**: `Matrix.circulant`, `Matrix.transvection`, `Matrix.swap`, `Matrix.rowScale`,
  `Equiv.Perm.permMatrix`, `Matrix.fromBlocks`, `Matrix.BlockTriangular`, `Polynomial` over
  `ZMod 2`.
- **`TauCeti`**: `Matrix.BlockUnitriangular` (`TauCeti.LinearAlgebra.Matrix.LDU`).
- **`Cslib`**: `Cslib.Circuits.Signature`, `Cslib.Circuits.Program`, `Cslib.Circuits.Circuit`,
  `Cslib.Circuits.ecomplexity`, `Cslib.Circuits.Circuit.depth` (`Cslib.Computability.Circuit.*`).
- **`CslibFrontier`**: `Cslib.Quantum.Gate.cnot`, `Cslib.Quantum.PlacedGate`,
  `Cslib.Quantum.Circuit`, `Cslib.Quantum.ket` (`CslibFrontier.Computability.Circuit.Quantum.Basic`).

Modules in `Papers/arxiv_2511_18226/`:

| Module | Contents |
| --- | --- |
| `Elementary.lean` | Elementary row operations, Theorem 1, swap decomposition, Equations (1)–(5), Theorem 2, CNOT/quantum circuit semantics bridge, and Section 3 move/exchange equivalence. |
| `XorComplexity.lean` | Definitions of g-XOR, s-XOR, circuit depth, Property 1, parallel layered CNOT circuits and ASAP quantum depth, and Section 3 cost functions (Equations (6)–(12)). |
| `CirculantTriangular.lean` | Dyadic circulant block triangularization over characteristic-2 rings and $\mathbb{F}_2[x]$, Equations (14) and (20)–(22), Theorem 3, and Improvement 1 case counts. |
| `Algorithms.lean` | Algorithms 1, 2, and 3, soundness/termination proofs, and counterexample witnesses for pseudocode order discrepancies. |
| `Applications.lean` | Sound `BitVec` binary matrix simulator, AES MixColumn Appendix A Equations (24)–(26) and Table 3 depth-10 / 105-CNOT implementation, and Whirlwind $M_0$ Appendices B–C Tables 4–5 (depth-17 / 200-CNOT and 159-XOR implementations). |

## Source-to-Lean Correspondence

Every mathematical definition, equation, property, theorem, algorithm, and circuit table in
`main.tex` maps 1-to-1 to declarations under
`Papers.arxiv_2511_18226`:

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2511_18226`) | Module |
| --- | --- | --- |
| Elementary row operations (`main.tex:89-98`) | `ElemRowOp`, `ElemRowOp.toMatrix` | `Elementary` |
| Theorem 1 (`main.tex:99-107`) | `exists_elemRowOp_list_mul_eq_one`, `exists_elemRowOp_list_eq_gl` | `Elementary` |
| Remark: type-2 over $\mathbb{F}_2$ (`main.tex:109`) | `rowScale_zmod2_eq_one` | `Elementary` |
| Swap decomposition (`main.tex:111`) | `swap_eq_mul_transvection_zmod2` | `Elementary` |
| Equations (1)–(3) (`main.tex:115-126`) | `transvection_mul_swap`, `swap_mul_transvection`, `permMatrix_mul_transvection` | `Elementary` |
| Theorem 2 & Equations (4)–(5) (`main.tex:128-139`) | `gl_zmod2_decomp`, `gl_zmod2_reduce_to_perm`, `exists_cnot_circuit_eq_gl` | `Elementary` |
| CNOT involution & row/col ops (`main.tex:140-142`) | `CNOTGate`, `CNOTGate.toMatrix_mul_self`, `CNOTGate.toMatrix_mul_apply_target`, `CNOTGate.mul_toMatrix_apply_control`, `CNOTGate.toQuantumCircuit_run_ket` | `Elementary` |
| g-XOR definition (`main.tex:146-151`) | `XorOp`, `xorSignature`, `IsGXorImpl`, `gXorECount`, `gXorCount`, `exists_isGXorImpl_size_eq_gXorCount` | `XorComplexity` |
| s-XOR definition & g-XOR ≤ s-XOR (`main.tex:153-158`) | `IsSXorImpl`, `IsSXorImplUpToPerm`, `sXorCount`, `sXorCountUpToPerm`, `gXorCount_le_sXorCountUpToPerm`, `gXorCount_le_sXorCount` | `XorComplexity` |
| Depth definition & Property 1 (`main.tex:160-168`) | `wireDepths_input_eq_zero`, `circuit_depth_eq_sup`, `xorLine_depth_eq_max_add_one`, `xorProgram_wireDepths_gate_last` | `XorComplexity` |
| Parallel layers & ASAP quantum depth (`main.tex:160-168, 195-204`) | `IsParallelLayer`, `IsValidLayered`, `layeredGateCount`, `asapQuantumDepth`, `asapQuantumDepth_flatten_le` | `XorComplexity` |
| Cost functions Eqs. (6)–(12) (`main.tex:185-190, 208-215`) | `rowWeight`, `hSum`, `hSumTotal`, `hProd`, `hProdTotal`, `hSq`, `hProdHat`, `hSqHat` | `XorComplexity` |
| Move- & exchange-equivalence (`main.tex:195-198`) | `CNOTGate.MoveEquiv`, `CNOTGate.ExchangeEquiv`, `CNOTGate.commute_toMatrix_iff`, `CNOTGate.toQuantumCircuit_comm_of_exchangeEquiv` | `Elementary` |
| Circulant definition (`main.tex:317`) | `IsCirculant`, `isCirculant_iff_exists_circulant` | `CirculantTriangular` |
| Block eliminations Eqs. (14), (20)–(21) (`main.tex:277-390`) | `circulant_reindex_powTwoSplitEquiv`, `circulant_half_add_eq_circulant`, `block_elim_M'`, `block_elim_M''`, `block_elim_M'''`, `block_elim_M''''`, `perm_equiv_M'_M'''`, `perm_equiv_M''_M''''` | `CirculantTriangular` |
| Theorem 3 (`\label{thm:circ_tri}`, `main.tex:246-248`) | `circulant_to_upperTriangular_charTwo`, `thm_circ_tri`, `det_circulant_pow_two_charTwo` | `CirculantTriangular` |
| Improvement 1 counting Eq. (22) (`main.tex:391-397`) | `prod_four_pow_two_pow`, `half_four_pow_two_pow`, `improvement1_case_counts` | `CirculantTriangular` |
| Algorithm 1 (`\label{alg:circ_tri}`, `main.tex:401-451`) | `dyadicLayerGates`, `dyadicLayerGates_isParallel`, `CirculantCandidate`, `processCirculantRun`, `processCirculantRun_spec` | `Algorithms` |
| Algorithm 2 (`\label{alg:circ_full}`, `main.tex:468-497`) | `colApplyMatrix`, `assembleCirculantCircuit`, `assembleCirculantCircuit_sound`, `CNOTSynthesizer`, `synthesizeCirculant`, `synthesizeCirculant_sound` | `Algorithms` |
| Algorithm 3 (`\label{alg:upper_tri}`, `main.tex:744-767`) | `offDiagWeight`, `isUnitRow`, `alg3Step`, `alg3Step_spec`, `synthUnitUpperTriangular`, `synthUnitUpperTriangular_spec` | `Algorithms` |
| Appendix A Eqs. (24)–(26) & Table 3 (`main.tex:613-634, 708-742`) | `aesByte01`, `aesByte02`, `aesByte03`, `aesMixColumnMatrix`, `aesUpperTriMatrix`, `aesUpperTriMatrix_unitUpperTriangular`, `offDiagWeight_aesUpperTriMatrix`, `aesMixColumn_processCirculantRun`, `aesMixColumn_to_upperTri`, `aesUpperTri_depth_7_gates_41`, `aesMixColumn_depth_10_gates_105`, `aesMixColumn_complexity_bounds` | `Applications` |
| Appendix B Table 4 Whirlwind $M_0$ (`main.tex:530, 769-824`) | `whirlwindM0Matrix`, `whirlwindM0_blockSymmetric`, `whirlwindDepth17Layers`, `whirlwindDepth17Perm`, `whirlwindDepth17_spec` | `Applications` |
| Appendix C Table 5 Whirlwind $M_0$ (`main.tex:665, 827-901`) | `whirlwind159Gates`, `whirlwind159Perm`, `whirlwind159_spec`, `whirlwindM0_complexity_bounds` | `Applications` |

## Formalization Notes

During formalization of `arXiv:2511.18226`, three arithmetic or pseudocode-order discrepancies in
the source manuscript were identified and verified with compiling witnesses under standard Lean
axioms:

1. **Improvement 1 case count at $k = 3$ (`main.tex:396`, `arXiv:2511.18226`)**: After deriving
   the exact bound $2^{2^{k+1}-3}$ (Equation (22), proved in `half_four_pow_two_pow`), the prose
   lists the values for $k = 1, 2, 3$ as $2, 32, 32768$. In fact $2^{2^{3+1}-3} = 2^{13} = 8192 \neq
   32768$ (while $k = 1 \mapsto 2$, $k = 2 \mapsto 32$, and $k = 4 \mapsto 2^{29} = 536{,}870{,}912
   > 5 \times 10^8$ match). This is proved in
   `Papers.arxiv_2511_18226.improvement1_case_counts`.
2. **Algorithm 1 & Algorithm 2 gate-list concatenation order (`main.tex:443-444, 484-491`,
   `arXiv:2511.18226`)**: Algorithm 1 concatenates inner layers before outer layers
   (`C''_r.extend(C'_r)` and `C''_c.extend(C'_c)` at `main.tex:444`), whereas Algorithm 2 reverses
   `C_r` and keeps `C_c` unreversed in `concat(C_c, C, C_r)` (`main.tex:486-488`). Because depth-1
   and depth-2 dyadic layers need not commute when depth-2 bit choices differ across the two halves,
   reversing inner-before-outer `C''_r ++ C'_r` does not invert the row operations applied to $M$.
   We prove this on a concrete $4 \times 4$ matrix in
   `Papers.arxiv_2511_18226.alg1_alg2_literal_order_counterexample`, and formalize Algorithm 1
   with the sound outer-before-inner order `C'_r ++ C''_r` and `C'_c ++ C''_c`, under which
   Algorithm 2 is unconditionally sound (`processCirculantRun_spec`,
   `assembleCirculantCircuit_sound`, `synthesizeCirculant_sound`). We also correct the two minor
   pseudocode typos `A'`/`A''` (for `M'`/`M''`, `main.tex:443`) and `C ← bestC` (for `bestC ← C`,
   `main.tex:491`).
3. **Algorithm 3 output gate order (`main.tex:759`, `arXiv:2511.18226`)**: Algorithm 3 reduces a
   unit upper-triangular matrix $M$ to $I$ by left-multiplying with row-addition operations
   $E_k \cdots E_1 M = I$ (`main.tex:758-759`). Executing the collected gates in forward order
   therefore implements $M^{-1}$ rather than $M$, whereas executing the layers in reverse order
   implements $M$ identically (`synthUnitUpperTriangular_spec`). A concrete $3 \times 3$ witness
   showing $M^{-1} \neq M$ under forward execution is proved in
   `Papers.arxiv_2511_18226.alg3_forward_order_counterexample`.
