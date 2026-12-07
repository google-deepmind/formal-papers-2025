# Measurement-Assisted Clifford Synthesis

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Sowmitra Das, *"Measurement-Assisted Clifford Synthesis"*
(`arXiv:2511.19732`). All definitions and theorems are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2511_19732`,
building on canonical quantum information and quantum circuit carriers from `CslibFrontier`
(`Cslib.Quantum.{pauliX, pauliY, pauliZ, pauliXPow, pauliZPow, pauliString, IsDensityMatrix,
pureState, partialTraceLeft, ket, prodState, condState, postMeasure, measure, hadamardTransform,
Qubits, Gate, PlacedGate, Circuit, place, unitaryEquiv}`) and `Mathlib` (`Matrix.unitaryGroup`,
`Matrix.symplecticGroup`).

## Source & Attribution

- **Title**: *Measurement-Assisted Clifford Synthesis*
- **Author(s)**: Sowmitra Das
- **Copyright**: Copyright © 2025 Sowmitra Das (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.19732 (`arXiv:2511.19732v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

The entry point `Papers/arxiv_2511_19732.lean` re-exports seven modules under
`Papers/arxiv_2511_19732/`:

- **`PauliClifford.lean`** (Section 2, `main.tex:117-136`): Single-qubit Paulis `(I, Z, X, Y)`,
  Hermitian involutive multi-qubit Pauli strings `hermPauliString` with exact tensor-product
  factorization `hermPauliString_apply_eq_prod`, Hilbert-Schmidt orthogonality and operator-basis
  expansion (`eq_sum_pauliCoeff`, `pauliCoeff_unique`), the Parseval identity
  `sum_normSq_pauliCoeff`, the Clifford group `IsClifford` (closed under identity, product, and
  inverse), sign-only conjugation `IsClifford.conj_hermPauliString` (`main.tex:451-452`), and
  uniqueness of a Clifford unitary up to global unit-modulus phase from all Pauli conjugations
  (`eq_smul_of_conj_pauli_eq`) and from the `2n` generator conjugations
  (`eq_smul_of_conj_generators_eq`).
- **`TableauInversion.lean`** (Appendix A, `main.tex:443-481`, Eqs. (1)–(4)): Bipartite binary
  vectors `bipartiteVec`, the `2n × (2n + 1)` `StabilizerTableau` structure and its `2n × 2n`
  binary block matrix `fromBlocks zZ xZ zX xX`, proof of symplecticity in
  `Matrix.symplecticGroup` (`tableauOfClifford_binaryMatrix_mem_symplecticGroup`), explicit
  block-transposition inversion (`inv_eq_symplecticInvBlocks`, `tableauOfClifford_inv_binaryMatrix`,
  `tableauOfClifford_inv_blocks`), exact inverse sign recovery (`tableauOfClifford_inv_zSign_recovery`,
  `tableauOfClifford_inv_xSign_recovery`), and forward-tableau conjugation computation
  (`conj_hermPauliString_eq_prod_tableau`).
- **`QuantumFilter.lean`** (Appendix B, `main.tex:482-576`, Fig. 3, Eqs. (5)–(13)): The
  `2|ι|`-ancilla Hadamard transform `ancillaHadamard` (shown equivalent to
  `Cslib.Quantum.hadamardTransform`), controlled-operator conjugation `ctrlOp_conj`, the `n`-qubit
  and 1-qubit quantum filter unitaries, exact Pauli detection
  (`filterUnitary_hermPauliString_ketZero`, `singleQubit_filter_pauli`), linearity on Kraus
  operators (`filterUnitary_apply_ketZero`), post-recovery product state
  (`recoveryChannel_filterOutputDensity`), and the exact identity-channel theorem for arbitrary
  trace-preserving Kraus channels and mixed states (`quantumFilterChannel_eq_id`,
  `quantumFilter_unitary_eq_id`).
- **`Synthesis.lean`** (Sections 3–4, `main.tex:137-436`, Figs. 1–2): The exact sequential
  `A - CP_n - CP_1 - M_A - P_1` synthesis circuit (`stageCPn`, `stageCPnOfTableau`, `stageCP1`,
  `synthesisPreMeasureUnitary`), controlled-conjugation telescoping
  (`stageCPn_eq_conj_stageFilterPre`, `synthesisPreMeasureUnitary_eq_filterUnitary_mul`,
  `twoQubit_equiv_circuit`), mixed-state Clifford synthesis (`synthesisJointChannel_eq`,
  `synthesisChannel_eq_conj`, `synthesisChannelOfTableau_eq_conj`), and pure-state measurement
  outcome distribution and post-measurement recovery (`synthesis_condState_corrected`,
  `synthesis_measure_ancilla_prob`, `synthesis_postMeasure_corrected`).
- **`CircuitResources.lean`** (Abstract `main.tex:42`, Introduction `main.tex:56`, Construction
  `main.tex:147-148`, Outlook `main.tex:438`): Explicit `Cslib.Quantum.Circuit (2 * n + n)`
  gate-level realizations (`cpnCircuit`, `cp1Circuit`) proved unitarily equal to
  `stageCPnOfTableau` and `stageCP1` (`cpnCircuit_matrix_eq`, `cp1Circuit_matrix_eq`), exact
  two-qubit gate counts (`cpnCircuit_twoQubitCount_eq_weight`, `cp1Circuit_twoQubitCount`,
  `total_twoQubitCount`, `total_twoQubitCount_gt_weight`), and exact ancilla-to-data bipartite
  connectivity (`synthesisCircuit_twoQubit_bipartite`).
- **`ParallelDepth.lean`** (Abstract `main.tex:42`, Construction `main.tex:148`, Outlook
  `main.tex:438`): Disjoint-wire parallel circuit layering (`IsParallelLayer`,
  `IsValidLayeredCircuit`, `wireGateCount_le_depth`), depth-2 parallel `CP_1` realization and
  depth-1 impossibility (`cp1Layered_valid`, `cp1Layered_matrix_eq`,
  `cp1Circuit_not_single_parallel_layer`), a diagonal pipelined schedule realizing `CP_n ++ CP_1`
  in linear depth `3n + 3` (`pipelinedCPnCP1Layers_valid`, `pipelinedCPnCP1Layers_matrix_eq`,
  `pipelinedCPnCP1Layers_depth`), and exact active-wire gate counts
  (`wireGateCount_cpnCircuit_add_cp1Circuit_of_all_active`).
- **`DepthWitnesses.lean`** (Introduction `main.tex:56`, Outlook `main.tex:438`): The dense-wire
  `n`-qubit Clifford family `denseWireClifford` proving the depth lower bound `2n + 2 > n + 2`
  (`exists_clifford_twoQubit_depth_gt_n_add_two`), together with concrete non-degenerate 1- and
  2-qubit Clifford witnesses (`hadamardClifford1`, `phaseSClifford1`, `bellClifford2`) and the
  unconditional joint non-vacuity witness (`joint_nonvacuity_witness`).

## Paper-to-Lean Correspondence

| Source Reference (`main.tex`, `arXiv:2511.19732`) | Lean Declaration(s) (`Papers.arxiv_2511_19732.*`) |
| :--- | :--- |
| §2 Pauli matrices & `𝒫_n` (`L119-127`) | `singlePauli`, `hermPauliString`, `hermPauliString_apply_eq_prod`, `IsPauliOp` |
| §2 Pauli basis & Clifford uniqueness (`L129-130`) | `eq_sum_pauliCoeff`, `pauliCoeff_unique`, `IsClifford`, `eq_smul_of_conj_pauli_eq`, `eq_smul_of_conj_generators_eq` |
| §3 Construction & Fig. 1 (`L60-115`, `L137-153`) | `invConjZ`, `invConjX`, `stageCPn`, `stageCPnOfTableau`, `stageCP1`, `synthesisChannel` |
| §4 Controlled conjugation & Fig. 2 (`L251-375`) | `ctrlOp_conj`, `stageCPn_eq_conj_stageFilterPre`, `synthesisPreMeasureUnitary_eq_filterUnitary_mul`, `twoQubit_equiv_circuit` |
| §4 Main synthesis theorem (`L144`, `L435`) | `synthesisJointChannel_eq`, `synthesisChannel_eq_conj`, `synthesisChannelOfTableau_eq_conj`, `synthesis_postMeasure_corrected` |
| App. A Bipartite vectors & `±1` signs (`L447-455`) | `bipartiteVec`, `IsClifford.conj_hermPauliString`, `StabilizerTableau`, `tableauOfClifford` |
| App. A Eq. (1)–(2) Symplectic inversion (`L456-472`) | `tableauOfClifford_binaryMatrix_mem_symplecticGroup`, `inv_eq_symplecticInvBlocks`, `tableauOfClifford_inv_binaryMatrix`, `tableauOfClifford_inv_blocks` |
| App. A Eq. (3)–(4) Sign recovery (`L473-480`) | `tableauOfClifford_inv_zSign_recovery`, `tableauOfClifford_inv_xSign_recovery`, `conj_hermPauliString_eq_prod_tableau` |
| App. B Fig. 3 & Eq. (5) Pauli filter (`L487-549`) | `filterUnitary`, `filterUnitary_hermPauliString_ketZero`, `singleQubit_filter_pauli` |
| App. B Eq. (6)–(13) Channel filter (`L550-575`) | `filterUnitary_apply_ketZero`, `filterUnitary_conj_zero_kronecker`, `recoveryChannel_filterOutputDensity`, `quantumFilterChannel_eq_id` |
| Abstract / Intro / §3 / §5 Resource bounds (`L42`, `L56`, `L148`, `L438`) | `cpnCircuit_twoQubitCount_eq_weight`, `total_twoQubitCount`, `synthesisCircuit_twoQubit_bipartite`, `cp1Layered_matrix_eq`, `pipelinedCPnCP1Layers_matrix_eq` |

## Formalization Notes

The main synthesis construction, circuit-equivalence reduction, stabilizer tableau inversion, and
multi-qubit quantum filter identity of `arXiv:2511.19732` hold in full generality and are
formalized verbatim. Four minor statement discrepancies in the prose resource remarks and display
formulas of `main.tex` were identified and verified with compiling
witnesses under standard Lean axioms:

1. **Two-qubit gate count (`main.tex:42`, `main.tex:56`, `arXiv:2511.19732`)**: The abstract and
   introduction state that the number of two-qubit gates equals the weight of the stabilizer
   tableau. This exact equality holds for Stage `CP_n` alone
   (`Papers.arxiv_2511_19732.cpnCircuit_twoQubitCount_eq_weight`, where `-1` signs are realized
   by single-qubit ancilla `Z` gates). Including the `2n` controlled single-qubit gates of Stage
   `CP_1` yields a total of `T.weight + 2n` two-qubit gates
   (`Papers.arxiv_2511_19732.total_twoQubitCount`), strictly greater than `T.weight` for every
   `n ≥ 1` (`Papers.arxiv_2511_19732.total_twoQubitCount_gt_weight`).
2. **Parallel depth of Stage `CP_1` (`main.tex:148`, `arXiv:2511.19732`)**: Section 3 notes that
   Stage `CP_1` can be applied in parallel as a single layer. Because both `Ctrl_{a_{ix}}(X_i)` and
   `Ctrl_{a_{iz}}(Z_i)` act on the same data wire `s_i`, Stage `CP_1` cannot form one disjoint-wire
   parallel layer for any `n ≥ 1` (`Papers.arxiv_2511_19732.cp1Circuit_not_single_parallel_layer`);
   instead it has exact parallel depth `2`, consisting of one parallel layer of `n` CNOT gates
   followed by one parallel layer of `n` CZ gates (`Papers.arxiv_2511_19732.cp1Layered_valid`,
   `Papers.arxiv_2511_19732.cp1Layered_matrix_eq`).
3. **Linear circuit depth vs. `n + 2` (`main.tex:42`, `main.tex:56`, `main.tex:438`,
   `arXiv:2511.19732`)**: The abstract's claim of linear-in-`n` depth holds constructively: the
   diagonal pipelined schedule `Papers.arxiv_2511_19732.pipelinedCPnCP1Layers` realizes
   `CP_n ++ CP_1` exactly in depth `3n + 3` (`Papers.arxiv_2511_19732.pipelinedCPnCP1Layers_valid`,
   `Papers.arxiv_2511_19732.pipelinedCPnCP1Layers_matrix_eq`,
   `Papers.arxiv_2511_19732.pipelinedCPnCP1Layers_depth`). However, the tighter constant `n + 2`
   stated in the introduction and outlook does not hold in general under disjoint-wire layering:
   for every `n ≥ 1`, the explicit `n`-qubit Clifford `Papers.arxiv_2511_19732.denseWireClifford`
   has a non-identity entry on data qubit `0` in all `2n` rows of its inverse tableau, forcing
   `2n + 2` two-qubit gates on data wire `0` and hence parallel depth strictly exceeding `n + 2`
   (`Papers.arxiv_2511_19732.exists_clifford_twoQubit_depth_gt_n_add_two`).
4. **Pauli group generators and minor display typos (`main.tex:129`, `main.tex:543`, `main.tex:550`,
   `arXiv:2511.19732`)**: At `main.tex:129`, the single-qubit operators `{Z_i, X_i}` generate the
   real Pauli subgroup (phases `±1`) rather than the full `i^k`-phased Pauli group `𝒫_n`, since
   `i · I` cannot be obtained as a product of real matrices
   (`Papers.arxiv_2511_19732.smul_I_notMem_submonoid_siteGenerators`); the stated uniqueness
   consequence (`eq_smul_of_conj_generators_eq`) holds unconditionally by `ℂ`-linearity. At
   `main.tex:543`, the first line of the display omits `P_u` before `main.tex:544` and Eq. (5)
   (`main.tex:548`) write the exact output `|u⟩ ⊗ P_u |ψ⟩`. At `main.tex:550`, the Kraus formula
   omits the adjoint `†` on the second `E_k`, which is restored in Eqs. (9)–(11)
   (`main.tex:562-568`).
