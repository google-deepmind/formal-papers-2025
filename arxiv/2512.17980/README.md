# A Polylogarithmic-Time Quantum Algorithm for the Laplace Transform (`arXiv:2512.17980`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Akash Kumar Singh, Ashish Kumar Patra, Anurag K. S. V., Sai Shankar P., Ruchika Bhat, and Jaiganesh G, *A Polylogarithmic-Time Quantum Algorithm for the Laplace Transform* (`arXiv:2512.17980`).

All mathematical definitions, lemmas, corollaries, explicit quantum circuits, block-encoding theorems, asymptotic width and gate complexity bounds, and counterexample witnesses are formalized inside `namespace Papers.arxiv_2512_17980` on canonical `Mathlib` and `CslibFrontier` (`Cslib.Quantum`, `Cslib.BitString`) carriers, and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero new axioms. Three minor discrepancies in displayed equations of the source preprint are formally witnessed by compiling counterexamples and replaced by exact sharp repairs documented in [Formalization Notes](#formalization-notes). Cited continuous Lap-LCHS quadrature truncation/error bounds from An et al. (Section 2.4) and empirical Qiskit/PennyLane simulation plots (Section 5) are outside the proved theorem scope of the paper.

## Source & Attribution

- **Title**: *A Polylogarithmic-Time Quantum Algorithm for the Laplace Transform*
- **Author(s)**: Akash Kumar Singh, Ashish Kumar Patra, Anurag K. S. V., Sai Shankar P., Ruchika Bhat, Jaiganesh G
- **Copyright**: Copyright © 2025 Akash Kumar Singh, Ashish Kumar Patra, Anurag K. S. V., Sai Shankar P., Ruchika Bhat, Jaiganesh G (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.17980 (`arXiv:2512.17980v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules and Main Results

The root module `Papers.arxiv_2512_17980` (`Papers/arxiv_2512_17980.lean`) re-exports four submodules:

| Module | Source sections | Main definitions & theorems (`Papers.arxiv_2512_17980.*`) |
| :--- | :--- | :--- |
| `Defs` | §1.2, §2.1, §2.4, §3.1, §4.5, §5.2 | `laplaceTransform`, `qltMatrix`, `diagLaplaceMatrix`, `cartesianRealPart`, `cartesianImagPart`, `cartesian_decomp`, `cartesianRealPart_isHermitian`, `cartesianImagPart_isHermitian`, `cartesianRealPart_posSemidef_of_re_nonneg`, `commute_cartesian_diagonal`, `apSeq`, `apDiagMatrix`, `apLaplaceVar`, `lapLchsKernel`, `gridK`, `gridT`, `lapLchsUnitary`, `lapLchsUnitary_mem_unitaryGroup`, `lapLchsUnitary_diagonal`, `discretizedLapLchs`, `topLeftBlock`, `IsBlockEncoding`, `selectOp`, `selectOp_mem_unitaryGroup`, `gateP`, `gateRZ`, `gateRZ_eq_exp`, `gateRY`, `gateRY_transpose`, `gateRX`, `ctrlGateP`, `ctrlGateRZ`, `ccGateRZ` |
| `PauliDecomp` | §4.4 (Lemma 2), §4.5 (Corollary) | `PauliLetter`, `singlePauli`, `pauliTensor`, `trace_pauliTensor_mul`, `eq_sum_pauliCoeff_smul_pauliTensor`, `pauliTensor_eq_pauliZPow`, `unifExpect_zSign`, `unifExpect_bit_mul_zSign`, `pauliCoeff_apDiag_id`, `pauliCoeff_apDiag_singleZ`, `pauliCoeff_apDiag_eq_zero_of_card_ge_two`, `lemma2_pauli_support`, `apDiagMatrix_eq_pauli_sum`, `apDiagMatrix_one_qubit`, `apDiagMatrix_one_qubit_unit`, `commute_pauliTensor_singleZ`, `exp_singleZ_eq_place_gateRZ`, `exp_apDiagMatrix_eq_single_step_trotter` |
| `SelectCircuit` | §4.1–§4.3 (Lemma 1), §4.5 | `regEquiv`, `selectOp_eq_controlled_prod`, `lemma1_controlled_unitary_count`, `lemma1_controlled_unitary_isBigO`, `paperSelProduct_eq_selectOp_of_d_eq_one`, `paperSelProduct_ne_selectOp_counterexample`, `selectCircuit`, `selectCircuit_matrix_eq_selectOp`, `selectCircuit_length`, `selectCircuit_max_arity`, `ccRZToTwoQubit_matrix`, `selectTwoQubitCircuit`, `selectTwoQubitCircuit_matrix_eq_selectOp`, `selectTwoQubitCircuit_length`, `selectTwoQubitCircuit_max_arity`, `qlt_circuit_width_isBigO`, `qlt_select_gate_complexity_isBigO`, `qlt_select_twoQubit_gate_complexity_isBigO` |
| `LCUAndQLT` | §1.2, §2.2, §2.4, §3.1, §5.2 | `matrixLaplaceTransform`, `integrableOn_exp_mul_of_re_nonneg`, `matrixLaplaceTransform_diagonal`, `transpose_mem_unitaryGroup`, `l1Norm`, `IsCoeffPrep`, `exists_coeffPrep`, `lcuUnitary`, `lcu_topLeftBlock`, `lcu_isBlockEncoding`, `hadamardLayer`, `equalSuperposition`, `hadamardLayer_eval_ket_zero`, `qlt_main_theorem`, `oneQubitSelect`, `oneQubitLCU`, `gateRY_two_arccos`, `realLCU_topLeftBlock`, `realLCU_paper_angle_counterexample`, `complexPrep`, `complexUnprep`, `complexUnprep_eq_transpose`, `complexLCU_topLeftBlock`, `complexLCU_paper_angle_counterexample`, `qlt_joint_nonvacuity` |

### Summary of Formalized Source Claims

1. **Matrix Encoding of the Laplace Transform (`main.tex:153-163`, `main.tex:229-239`)**:
   - `cartesian_decomp`, `cartesianRealPart_diagonal`, `cartesianImagPart_diagonal`, `cartesianRealPart_posSemidef_of_re_nonneg`, and `commute_cartesian_diagonal` establish that any diagonal Laplace-variable matrix `A = diag(s)` with `Re(s_x) ≥ 0` decomposes as `A = L + i H` with commuting Hermitian `L, H` and `L ⪰ 0`.
   - `integrableOn_exp_mul_of_re_nonneg` and `matrixLaplaceTransform_diagonal` establish that for `g ∈ L¹([0, ∞))` and `Re(s_x) ≥ 0`, the matrix Laplace integral `∫_{t ≥ 0} g(t) e^{-t A} dt` exists and equals `diag(𝓛{g}(s_x))`.
2. **Lemma 2 (`main.tex:554-874`, `eq:D-def`–`eq:Pauli-expansion`)**:
   - `lemma2_pauli_support` and `apDiagMatrix_eq_pauli_sum` prove that every `2^n × 2^n` arithmetic-progression diagonal matrix `D = diag(a₀ + δ x)` has Pauli expansion supported solely on `I^{⊗ n}` and the `n` single-qubit `Z_k` strings:
     `D = (a₀ + δ (2^n - 1) / 2) I - ∑_{k=0}^{n-1} (δ 2^k / 2) Z_k`.
   - `apDiagMatrix_one_qubit` and `apDiagMatrix_one_qubit_unit` specialize to `n = 1` (`main.tex:880-895`).
3. **Exact Single-Step Trotterization Corollary (`main.tex:899-901`)**:
   - `exp_apDiagMatrix_eq_single_step_trotter` proves that since all terms in the Pauli expansion of `D` commute pairwise, `exp(-i θ D)` equals a global phase times the product of `n` single-qubit `R_Z` gates with zero Trotter error.
4. **Lemma 1, Explicit `SELECT` Circuits, and Polylogarithmic Complexity (`main.tex:487-550`, `main.tex:903-949`)**:
   - `selectOp_eq_controlled_prod`, `lemma1_controlled_unitary_count`, and `lemma1_controlled_unitary_isBigO` factor the two-register `SELECT` operator into `d' + d * d'` controlled unitaries (each controlled on at most 2 ancilla qubits), scaling as `O((log N)^2)` for `N = 2^n` with `d = d' = n` (`main.tex:549`).
   - `selectCircuit_matrix_eq_selectOp` constructs an explicit `Cslib.Quantum.Circuit (d + d' + n)` realizing `SELECT` using `P`, `C-P`, `C-R_Z`, and `CC-R_Z` gates of arity `≤ 3` and length `(d' + d * d') * (n + 1)`.
   - `selectTwoQubitCircuit_matrix_eq_selectOp` decomposes every `CC-R_Z` into 5 two-qubit gates (`C-R_Z` and `CNOT`, verified by `ccRZToTwoQubit_matrix`), giving a 1- and 2-qubit circuit (`arity ≤ 2`) of length `d' * (n + 1) + d * d' * (5 * n + 1)`.
   - `qlt_circuit_width_isBigO`, `qlt_select_gate_complexity_isBigO`, and `qlt_select_twoQubit_gate_complexity_isBigO` prove `O(log N)` circuit width and `O((log N)^3)` gate complexity for `N = 2^n` with `d = d' = n`.
5. **Two-Register Complex LCU, End-to-End QLT, 1-Qubit Circuits, and Joint Non-Vacuity (`main.tex:278-286`, `main.tex:422-461`, `main.tex:972-1025`)**:
   - `exists_coeffPrep` proves unconditionally (via a Householder reflection) that every nonzero complex coefficient vector `c : BitString d → ℂ` admits a unitary state-preparation matrix `U` with `(U_{j, 0})² = c_j / ‖c‖₁`.
   - `lcu_topLeftBlock` and `lcu_isBlockEncoding` prove that `(Ucᵀ ⊗ UcHatᵀ ⊗ I) · SELECT · (Uc ⊗ UcHat ⊗ I)` is an exact `(‖c‖₁ ‖ĉ‖₁, d + d', 0)`-block encoding of `discretizedLapLchs`.
   - `hadamardLayer_eval_ket_zero` and `qlt_main_theorem` combine the Hadamard input state `H^{⊗ n}|0^n⟩`, state preparation, `selectCircuit`, and transpose unpreparation into the end-to-end QLT block-encoding and readout amplitude identity; `qlt_joint_nonvacuity` exhibits an unconditional 6-qubit (`d = d' = n = 2`, `N = 4`) non-degenerate instance jointly satisfying all hypotheses.

## Formalization Notes

Three displayed formulas in `arXiv:2512.17980` require minor corrections relative to the literal TeX expression; in each case the asymptotic scaling and qualitative conclusions of the paper are unaffected, and both a compiling counterexample to the literal formula and a proof of the sharp repair are included under standard Lean axioms.

1. **Nested `l_b`-only factor in the `SELECT` binary expansion (`main.tex:536-546`, `eqn: sel_op_no_reduction`; repeated at `main.tex:446-456`, `main.tex:911-934`, `main.tex:1077-1082`)**:
   - The displayed double product places the factor `exp(-i h_t (-K + 1) L 2^b)` inside the outer product `∏_{a=0}^{d-1}` over the `j`-register bits, which applies that `l_b`-only term `d` times rather than once (assuming `L = H`).
   - `Papers.arxiv_2512_17980.paperSelProduct_eq_selectOp_of_d_eq_one` confirms exact agreement when `d = 1`, while `Papers.arxiv_2512_17980.paperSelProduct_ne_selectOp_counterexample` exhibits a concrete counterexample at `d = 2, d' = 1, n = 1` with `L = H = diag(1, 2) ⪰ 0`, `K = 0`, `h_k = h_t = 1` (satisfying all standing hypotheses).
   - **Sharp repair**: Separating the `d'` singly controlled `l_b` factors from the `d * d'` doubly controlled `(j_a, l_b)` factors (`Papers.arxiv_2512_17980.selectOp_eq_controlled_prod`, `Papers.arxiv_2512_17980.selectCircuit_matrix_eq_selectOp`) restores exact equality with `SELECT` for all `d, d', n` and general commuting Hermitian `L, H` (not only `L = H`), using `d' + d * d' = O((log N)^2)` controlled unitaries.
2. **Real-weighted 1-qubit LCU rotation angle (`main.tex:996`, and matrix-entry typo at `main.tex:990`)**:
   - The displayed formula `γ = 2 arccos(√(c₁ / √(c₁ + c₂)))` includes an extra square root in the denominator; at `c₁ = c₂ = 2`, this evaluates to `γ = 0` and prepares `U₀` instead of `(1 / 2)(U₀ + U₁)`, formally witnessed by `Papers.arxiv_2512_17980.realLCU_paper_angle_counterexample`.
   - **Sharp repair**: Removing the inner square root gives `γ = 2 arccos(√(c₁ / (c₁ + c₂)))`, proved exact in `Papers.arxiv_2512_17980.realLCU_topLeftBlock` (with `gateRY_two_arccos` verifying the underlying `R_Y` matrix identity with corrected second-row entries (`sin(γ/2), cos(γ/2)` instead of `cos(γ/2), sin(γ/2)`)).
3. **Complex-weighted 1-qubit LCU rotation and phase angles (`main.tex:1010-1015`)**:
   - The displayed formulas `θ = 2 arccos(((a² + b²) / (a² + b² + c² + d²))^(1/4))`, `θ₁ = 2 arccos(√(a / √(a² + b²)))`, and `θ₂ = 2 arccos(√(c / √(c² + d²)))` contain extra powers/factors of `2`: on the paper's benchmark `c₁ = 1 + i, c₂ = 2 + 2i` (`main.tex:1008`), the top-left `U₀`-weight modulus becomes `1 / √3` instead of `1 / 3 = ‖c₁‖ / (‖c₁‖ + ‖c₂‖)`, formally witnessed by `Papers.arxiv_2512_17980.complexLCU_paper_angle_counterexample`.
   - **Sharp repair**: Setting `θ = 2 arccos(√((a² + b²) / (a² + b² + c² + d²)))`, `θ₁ = arccos(a / √(a² + b²))`, and `θ₂ = arccos(c / √(c² + d²))` while keeping the paper's exact circuit `PREP = X P(θ₁) X P(θ₂) R_Y(θ)` and `UNPREP = PREPᵀ = R_Y(-θ) P(θ₂) X P(θ₁) X` (`Papers.arxiv_2512_17980.complexUnprep_eq_transpose`) yields the exact complex LCU block `(‖c₁‖ + ‖c₂‖)⁻¹ (c₁ U₀ + c₂ U₁)` (`Papers.arxiv_2512_17980.complexLCU_topLeftBlock`).
