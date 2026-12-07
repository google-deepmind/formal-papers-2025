# Quantum Binary Field Multiplication with Subquadratic Toffoli Gate Count and Low Space-Time Cost

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Vivien Vandaele, *"Quantum binary field multiplication with subquadratic Toffoli gate count and low space-time cost"* (`arXiv:2501.16136v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Quantum binary field multiplication with subquadratic Toffoli gate count and low space-time cost*
- **Author(s)**: Vivien Vandaele
- **Copyright**: Copyright © 2025 Vivien Vandaele (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.16136 (`arXiv:2501.16136v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live inside `namespace Papers.arxiv_2501_16136`, re-exported by `Papers/arxiv_2501_16136.lean`, and build directly on Mathlib's `Polynomial (ZMod 2)`, `AdjoinRoot`, `GaloisField`, `Matrix`, and `Asymptotics.IsBigO` together with `CslibFrontier.Computability.Circuit.Quantum` (`Cslib.Quantum.Qubits`, `Gate`, `PlacedGate`, `Circuit`, `ket`) and `CslibFrontier.Foundations.Data.BitString.ZModTwo` (`bitEquiv`).

| Module | Scope |
| --- | --- |
| `Papers/arxiv_2501_16136/Gates.lean` | Section 2.1–2.2: `{H, CNOT, CCZ, Toffoli}` gates, `H · CCZ · H = Toffoli`, cubic phase polynomials, 4-qubit CNOT-conjugation example. |
| `Papers/arxiv_2501_16136/LayeredCircuit.lean` | Parallel wire-disjoint gate layers, exact circuit depth & CCZ/Toffoli counts, reversal, parallel composition, `CCZ`-to-`Toffoli` translation, Hadamard conjugation. |
| `Papers/arxiv_2501_16136/BinaryField.lean` | Section 2.3, Section 3.1, Appendices A–B: `GF(2^n)` via `AdjoinRoot P ≃ₐ[ZMod 2] GaloisField 2 n`, Mastrovito matrices `L`, `U`, `Q`, phase polynomials `g`, `h`, Theorems 1 & 2, `GF(2^7)` example, `Qᵀ` vs. `Q⁻¹` counterexample. |
| `Papers/arxiv_2501_16136/Subquadratic.lean` | Section 3.1: depth-`n` ancilla-free linear-map CNOT circuit and zero-ancilla `3n`-qubit multiplier with `≤ 3 ^ Nat.clog 2 n` CCZ/Toffoli gates. |
| `Papers/arxiv_2501_16136/MultiplierWrapper.lean` | Shared Hadamard-conjugation multiplier wrapper, contiguous wire-slice embeddings, and Table 1 `O(n^{log₂ 3})` Toffoli asymptotics. |
| `Papers/arxiv_2501_16136/LinearDepth.lean` | Section 3.2 & Appendix C: linear-depth multiplier (`O(n)` depth, `O(n log₂ n)` qubits, `O(n^{log₂ 3})` Toffoli gates, `O(n^2 log₂ n)` space-time) and `GF(2^4)` witness. |
| `Papers/arxiv_2501_16136/LogPhase.lean` | Section 4: fully-parallel logarithmic-depth recursive phase circuit (`6k + 1` depth, `3^k` CCZ gates, `4(3^k - 2^k)` ancillas). |
| `Papers/arxiv_2501_16136/Ladder.lean` | Section 4: ancilla-free logarithmic-depth pure-CNOT prefix-sum and adjacent-XOR ladders (`depth ≤ 2 ⌈log₂ m⌉`) and 3-qubit witness. |
| `Papers/arxiv_2501_16136/Trinomial.lean` | Section 4.1: logarithmic-depth trinomial multiplier (`O(log₂ n)` depth, `O(n^{log₂ 3})` qubits/Toffoli, `O(n^{log₂ 3} log₂ n)` space-time), `x^9 + x^7 + 1` matrix, `GF(2^4)` witness. |
| `Papers/arxiv_2501_16136/EquallySpaced.lean` | Section 4.2: logarithmic-depth equally spaced polynomial multiplier (`O(log₂(nk))` depth, `O((nk)^{log₂ 3})` qubits/Toffoli, `O((nk)^{log₂ 3} log₂(nk))` space-time), `n=4, k=2` matrix & reducibility witness, `GF(2^6)` irreducible ESP witness. |

## Paper-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2501_16136.*`) | Notes |
| --- | --- | --- |
| Sec. 2.1, Eq. (5) | `cczGate`, `hadamard_ccz_hadamard_eq_toffoli` | Exact matrix/operator equality `H · CCZ · H = Toffoli` on `Qubits 3`. |
| Sec. 2.2, Eqs. (6)–(10) | `cubicPhasePoly`, `eval_cczCircuit_ket`, `fourQubit_ccz_opt_example` | Diagonal cubic phase polynomial of CCZ circuits and 4-qubit CNOT optimization. |
| Sec. 2.3, Eqs. (14)–(18) | `vecMulMod`, `vecToAdjoinRoot_vecMulMod`, `adjoinRootEquivGaloisField`, `lowerMat`, `upperMat`, `reductionMat`, `reductionMat_spec`, `reductionMat_col_zero`, `vecMulMod_eq_vecD_add_reductionMat_mulVec_vecE` | Polynomial multiplication in `AdjoinRoot P ≃ₐ[ZMod 2] GaloisField 2 n` via `L b + Q (U b)`. |
| Sec. 2.3, Eqs. (19)–(23) | `example7Poly`, `reductionMat_example7`, `example7_gf_mult` | Worked `GF(2^7)` example with `P(x) = x^7 + x^5 + x^3 + x + 1`. |
| Sec. 3.1, Eqs. (25)–(27) | `polyG`, `polyH`, `reductionTransposeVec`, `polyG_add_polyH_transpose_eq_dotProduct_mul`, `gf4_no_inv_extension_matches_phase` | Sharp phase identity `g(a,b,c) + h(a,b,Qᵀ c) = c · (a · b mod P)`; see Formalization Notes. |
| Sec. 3.1, Theorem 1 (Eq. (28)) & App. A | `gf_mult_even`, `polyG_split_even`, `polyH_split_even` | Recursive 3-call identity for even `n = 2m` and Appendix A split identities. |
| Sec. 3.1, Eq. (29) | `gf_mult_one` | Base case `n = 1`: `g(a,b,c) + h(a,b,c') = a₀ b₀ c₀`. |
| Sec. 3.1, Theorem 2 & App. B | `gf_mult_succ`, `gf_mult_padTo` | Odd-length and power-of-two zero-gate padding identities. |
| Sec. 3.1 Zero-Ancilla Multiplier | `linearMapCnotCircuit`, `zeroAncillaMultiplier`, `zeroAncillaMultiplierToffoli`, `eval_zeroAncillaMultiplier_ket`, `cczCount_zeroAncillaMultiplier_le` | `3n` qubits, exact multiplication semantics, `≤ 3 ^ Nat.clog 2 n` CCZ/Toffoli gates. |
| Sec. 3.2 Linear-Depth Multiplier & App. C Fig. 4 | `linPhaseAncillas`, `prepTwoCallsCircuit`, `prepThirdCallCircuit`, `linearDepthPhaseCircuit`, `linearDepthMultiplier`, `linearDepthMultiplierToffoli`, `eval_linearDepthMultiplier_ket`, `depth_linearDepthMultiplier`, `cczCount_linearDepthMultiplier`, `gf4_linearDepth_witness` | Exact depth `2n + 9 · 2^k - 6`, exact CCZ/Toffoli count `3^k`, `GF(2^4)` witness. |
| Sec. 4 Parallel Phase Core & CNOT Ladders (Eq. (38)) | `logPhaseAncillas`, `prepThreeCallsCircuit`, `logDepthPhaseCircuit`, `eval_logDepthPhaseCircuit_ket`, `depth_logDepthPhaseCircuit`, `prefixSumLadder`, `adjacentXorLadder`, `depth_prefixSumLadder_le`, `depth_adjacentXorLadder_le`, `eval_prefixSumLadder_ket`, `eval_adjacentXorLadder_ket`, `ladder_discrepancy_witness` | Depth `6k + 1` phase core (`3^k` CCZs) and ancilla-free `≤ 2 ⌈log₂ m⌉`-depth CNOT ladders. |
| Sec. 4.1 Trinomial Multiplier | `trinomialPoly`, `trinomialPoly_modByMonic_base`, `trinomialPoly_modByMonic_step`, `trinomialPoly_modByMonic_closed`, `reductionTransposeVec_trinomial`, `trinomialReductionCnotCircuit`, `trinomialLogDepthMultiplier`, `trinomialLogDepthMultiplierToffoli`, `eval_trinomialLogDepthMultiplier_ket`, `depth_trinomialLogDepthMultiplier_le`, `cczCount_trinomialLogDepthMultiplier`, `reductionMat_trinomial_9_7`, `irreducible_trinomial_4_1`, `gf4_trinomial_witness` | Depth `≤ 10 ⌈log₂ n⌉ + 7`, `3 ^ ⌈log₂ n⌉` CCZs/Toffolis, `x^9 + x^7 + 1` matrix and `GF(2^4)` witness. |
| Sec. 4.2 Equally Spaced Polynomial Multiplier | `equallySpacedPoly`, `equallySpacedPoly_modByMonic_lt`, `equallySpacedPoly_modByMonic_ge`, `reductionTransposeVec_equallySpaced`, `equallySpacedReductionCnotCircuit`, `equallySpacedLogDepthMultiplier`, `equallySpacedLogDepthMultiplierToffoli`, `eval_equallySpacedLogDepthMultiplier_ket`, `depth_equallySpacedLogDepthMultiplier_le`, `cczCount_equallySpacedLogDepthMultiplier`, `reductionMat_esp_4_2`, `esp_4_2_eq_sq`, `not_irreducible_esp_4_2`, `irreducible_esp_2_3`, `gf64_esp_witness` | Depth `≤ 14 ⌈log₂(nk)⌉ + 9`, `3 ^ ⌈log₂(nk)⌉` CCZs/Toffolis, `n=4, k=2` matrix & reducibility witness, `GF(2^6)` witness. |
| Table 1 Asymptotic Costs | `isBigO_subquadratic_toffoli`, `isBigO_linearDepth_qubits`, `isBigO_linearDepth_depth`, `isBigO_linearDepth_spacetime`, `isBigO_logDepth_qubits`, `isBigO_trinomialLogDepth_depth`, `isBigO_trinomialLogDepth_spacetime`, `isBigO_equallySpacedLogDepth_depth`, `isBigO_equallySpacedLogDepth_qubits`, `isBigO_equallySpacedLogDepth_spacetime` | Formal `Asymptotics.IsBigO` complexity theorems for Toffoli count, qubits, depth, and space-time cost. |

## Formalization Notes

Three minor mathematical discrepancies in `main.tex` (`arXiv:2501.16136v1`) were encountered and resolved with compiling counterexample/witness theorems and sharp repairs:

1. **Transpose vs. inverse of the reduction matrix (Section 3.1, Eq. (25) and Section 3.2, Eq. (32))**: The preprint writes `c' = Q⁻¹ c` when introducing the phase polynomial `g(a, b, c) ⊕ h(a, b, c')`, whereas `Q` is an `n × (n - 1)` (non-square) matrix and Hadamard conjugation of `|a, b, c⟩ ↦ |a, b, c ⊕ L b ⊕ Q (U b)⟩` produces `cᵀ (L b ⊕ Q U b) = cᵀ L b ⊕ (Qᵀ c)ᵀ (U b)`. In `BinaryField.lean`, `Papers.arxiv_2501_16136.gf4_no_inv_extension_matches_phase` proves on `GF(2^4)` with `P(x) = x^4 + x + 1` that no invertible `4 × 4` extension `Q̃` of `Q` satisfies `g(a, b, c) + h(a, b, Q̃⁻¹ c) = c · (a · b mod P)`. The sharp repair `c' = Qᵀ c` is proved in `Papers.arxiv_2501_16136.polyG_add_polyH_transpose_eq_dotProduct_mul` and carried through every multiplier construction.
2. **CNOT ladder direction (Section 4, Eq. (38))**: Equation (38) states the adjacent-XOR operator `L_1^{(n)} |x⟩ = |x_0⟩ ⊗_{i=1}^n |x_i ⊕ x_{i-1}⟩`, whereas the Section 4.1–4.2 reduction circuits also rely on its exact inverse, the prefix-sum ladder `|x⟩ ↦ ⊗_{i=0}^n |⨁_{t=0}^i x_t⟩`. In `Ladder.lean`, `Papers.arxiv_2501_16136.ladder_discrepancy_witness` distinguishes the two operators on 3 qubits (`|100⟩ ↦ |110⟩` vs. `|111⟩`), and both `prefixSumLadder` and `adjacentXorLadder := (prefixSumLadder m).reverse` are constructed ancilla-free in depth `≤ 2 * Nat.clog 2 m` and proved mutually inverse (`adjacentXorVec_prefixSumVec`, `prefixSumVec_adjacentXorVec`).
3. **Reducibility of the Section 4.2 worked example**: The worked example `n = 4, k = 2`, `P(x) = x^8 + x^6 + x^4 + x^2 + 1`, is reducible over `GF(2)`: `Papers.arxiv_2501_16136.esp_4_2_eq_sq` and `Papers.arxiv_2501_16136.not_irreducible_esp_4_2` (`EquallySpaced.lean`) prove `equallySpacedPoly 4 2 = (X^4 + X^3 + X^2 + X + 1)^2` (and more generally `(x^k + 1) P(x) = x^{(n+1)k} + 1` by `equallySpacedPoly_mul_X_pow_add_one`). The polynomial-quotient reduction matrix `Q` in Section 4.2 remains exact modulo `P` (`reductionMat_esp_4_2`), and `irreducible_esp_2_3` / `gf64_esp_witness` supply a genuine irreducible equally spaced polynomial witness `P(x) = x^6 + x^3 + 1` defining `GF(2^6)`.

A few typographical slips in `main.tex` also affect only display prose and do not alter any theorem: entry `(6, 5)` of `L` in the `GF(2^7)` display (Eq. (21)) is printed as `1` instead of `a₁ = 0` (`example7_gf_mult`); Section 3.1 step 3 writes `|d ⊕ Q e⟩ ↦ |d ⊕ M e⟩`; Section 4.2 writes `0 ≤ i < k` for the column index `j`; and Section 4.2 writes `n(k - 1) - 1` instead of `(n - 1)k - 1` for the remaining columns of `Q`.
