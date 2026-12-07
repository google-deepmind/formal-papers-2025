# Quantum Algorithms for Matrix Operations Based on Unitary Transformations and Ancillary State Measurements

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Quantum Algorithms for Matrix Operations Based on Unitary Transformations and Ancillary State Measurements* by Yu-Hang Liu, Yuan-Hong Tao, Jing-Run Lan, and Shao-Ming Fei (`arXiv:2501.15137v2`; LaTeX title in source: *Quantum Algorithms for Matrix Operations of Row Addition, Row Swapping, Trace Calculation and Transpose*).

## Source & Attribution

- **Title**: *Quantum Algorithms for Matrix Operations Based on Unitary Transformations and Ancillary State Measurements*
- **Author(s)**: Yu-Hang Liu, Yuan-Hong Tao, Jing-Run Lan, Shao-Ming Fei
- **Copyright**: Copyright © 2025 Yu-Hang Liu, Yuan-Hong Tao, Jing-Run Lan, Shao-Ming Fei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.15137 (`arXiv:2501.15137v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live in `namespace Papers.arxiv_2501_15137` and are exported via `Papers/arxiv_2501_15137.lean`. The formalization builds directly on `CslibFrontier.Foundations.Data.BitString.Basic`, `CslibFrontier.Foundations.Quantum.{Measurement,Bipartite,Pauli}`, and `CslibFrontier.Computability.Circuit.Quantum.{Basic,Code,Classical,HadamardLayer}`.

| Module | Paper Section | Main Formalized Results |
| :--- | :--- | :--- |
| `Defs.lean` | Preliminaries | `IsNormalizedMatrix`, `encodeMatrix`, `projCtrlNot`, `swapRegUnitary`, `cswapRegUnitary`, `hadamardTensorUnitary`, `ancillaCondState`, `ancillaMeasureProb`, `ancillaPostMeasure` |
| `CircuitCompiler.lean` | Gate complexity (§2–§3) | Elementary `{H, NOT, CNOT, Toffoli}` gate set (`elementaryGateSet`), unconditional linear-size Kitaev–Shen–Vyalyi multi-controlled NOT (`mcxCodes`, `≤ 4k + 1` gates), `swapRegCodes` (`3 len` CNOTs), `cswapRegCodes` (`3 len` gates), and general Hadamard layers (`eval_hadamardCodes_apply_zero`) |
| `RowAdd.lean` | Section 2.1 (Row Addition) | Exact Steps 1–7 unitaries `rowAddW1`–`rowAddW5`, uniform positivity `one_div_three_le_rowAddNorm_sq` (`G^2 ≥ 1/3 > 0`), measurement probability `rowAdd_measureProb` (`G^2 / 8`), post-measurement state `rowAdd_postMeasure`, and `≤ 11n + 17` elementary circuit (`rowAdd_circuit_complexity`, `rowAdd_circuit_correct`) |
| `RowSwap.lean` | Section 2.2 (Row Swapping) & Appendix 1 | Exact Steps 1–7 unitaries `rowSwapW1`–`rowSwapW5`, constant measurement probability `rowSwap_measureProb` (`1 / 24`), post-measurement state `rowSwap_postMeasure`, and Appendix 1 worked `4 × 4` example (`appendixMatrix`, `appendixMatrixNormalized`) |
| `RowSwapCircuit.lean` | Section 2.2 (Circuit Complexity) | Explicit `≤ 30n + 45` (`O(n)`) elementary circuit (`rowSwapCodes`, `rowSwap_circuit_complexity`, `rowSwap_circuit_correct`) |
| `Trace.lean` | Section 3.1 (Matrix Trace) | Exact Steps 1–6 unitaries `traceW1`–`traceW4`, amplitude `tracePhi3_apply_target` (`2^{-3n/2} Tr(S)`), measurement probability `trace_measureProb` (`‖Tr(S)‖^2 / 2^{3n}`), post-measurement state `trace_postMeasure` (when `Tr(S) ≠ 0`), and `≤ 37n + 6` elementary circuit (`trace_circuit_complexity`, `trace_circuit_correct`) |
| `Transpose.lean` | Section 3.2 (Transpose & Remark) | Exact probability-`1` transposition (`transpose_step2`, `transpose_measureProb`, `transpose_postMeasure`) in `3m` CNOT gates (`transpose_circuit_complexity`, `transpose_circuit_correct`); zero-padded square transposition Remark (`padSquareMatrix`, `squareTranspose_pad_correct`, `squareTranspose_circuit_complexity`, `squareTranspose_circuit_correct`); and non-degenerate joint witnesses (`joint_algorithms_witness`) |

## Formalization Notes

- **Appendix 1 normalization (`main.tex:719-728, 734-740, 929`, `arXiv:2501.15137v2`)**: The explicit `4 × 4` example matrix displayed in Appendix 1 has row squared norms `35/256`, `72/256`, `65/256`, and `86/256`, summing to `258/256 = 129/128 ≠ 1` rather than unit Frobenius norm. Consequently, applying the Section 2.2 unitaries directly to the unnormalized matrix yields a `|0001⟩_{B₁ B₂ B₃}` slice squared norm of `(129/128) / 24 = 43/1024 ≠ 1/24`. Both the exact evaluation of the literal matrix (`Papers.arxiv_2501_15137.appendixMatrix_norm_sq`, `Papers.arxiv_2501_15137.not_isNormalizedMatrix_appendixMatrix`, `Papers.arxiv_2501_15137.appendixMatrix_unnormalized_measureProb`, `Papers.arxiv_2501_15137.appendixMatrix_unnormalized_measureProb_ne`) and the sharp normalization repair rescaling `A` by `√(128/129)` (`Papers.arxiv_2501_15137.appendixMatrixNormalized`, `Papers.arxiv_2501_15137.isNormalizedMatrix_appendixMatrixNormalized`, `Papers.arxiv_2501_15137.appendixMatrixNormalized_measureProb`, `Papers.arxiv_2501_15137.appendixMatrixNormalized_postMeasure`) are proved under standard Lean axioms, confirming exact measurement probability `1 / 24` and the swapped row structure once normalized.
