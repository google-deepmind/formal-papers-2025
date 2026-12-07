# High-Memory Masked Convolutional Codes for Post-Quantum Cryptography (`arXiv:2510.15515`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Meir Ariel, *"High-Memory Masked Convolutional Codes for Post-Quantum Cryptography"*
(`arXiv:2510.15515`), proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *High-Memory Masked Convolutional Codes for Post-Quantum Cryptography*
- **Author(s)**: Meir Ariel
- **Copyright**: Copyright © 2025 AIRCC Publishing Corporation (licensed under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.15515 (`arXiv:2510.15515v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors is implied.

## Overview & Module Map

All declarations live under `namespace Papers.arxiv_2510_15515` and are exported through the
top-level umbrella `Papers/arxiv_2510_15515.lean`:

| Module | Scope |
| --- | --- |
| `Papers/arxiv_2510_15515/Defs.lean` | Interleaving/deinterleaving (`Equiv`, `LinearEquiv`, Hamming additivity), polynomial/scalar convolutional generator matrices (Eqs. 1–9), periodic masking sets and spans (Eqs. 10–11), `MCCPrivateKey`/`MCCPublicKey` (Eqs. 12–14), CRC operations, and encryption/decryption pipeline (Eqs. 15–26). |
| `Papers/arxiv_2510_15515/Viterbi.lean` | Shift-register trellis equivalence, computable `2^p`-state ACS Viterbi decoder and optimality theorem (`TauCeti.hammingDistInf`, `TauCeti.LinearCode.IsCosetLeader`), CRC soundness & burst detection, end-to-end decryption correctness (Section 4, Eqs. 18–31), and the Eq. (23) mask-span analysis. |
| `Papers/arxiv_2510_15515/Security.lean` | Section 5 rank preservation, `GL_K(ZMod 2)` linear-test column randomness (`2^(K - 1) / (2^K - 1)`), left-kernel/dual suppression, masking entropy (`2^4643 < 5^2000 < 2^4644`), Section 6 polynomial-division error spread `α` (Eqs. 32–35), and Gilbert binary-entropy covering-radius bounds at rates `1/2`, `1/3`, `1/4`. |
| `Papers/arxiv_2510_15515/WorkedExample.lean` | Bit-exact verification of Section 7's `6 × 30` MCC example (base codeword, run-length increase, `S(G_PQ + G_tilde)`, full rank, `c_e`, `c_tilde`, polynomial divisions, Figure 2 `d_3`, live kernel Viterbi decoding, plaintext recovery), exact free/minimum distance `5`, and unconditional non-degenerate joint-hypothesis non-vacuity witness. |
| `Papers/arxiv_2510_15515/Cryptanalysis.lean` | Section 8 parity-check matrix existence (`G H^T = 0`, Eq. 36) and syndrome invariance (Eq. 37), classical ISD & quantum QISD complexity bounds for Goppa `(4096, 3556, 45)` and MCC `(5600, 2400, 400)` (Eqs. 38–41), Eq. (42) octal CC free-distance analysis, window failure/success probabilities, and parallel Viterbi ACS complexity (`2^(l + p)`). |

## Upstream Libraries Reused

- **Mathlib**: `hammingNorm` / `hammingDist` (`Mathlib.InformationTheory.Hamming`),
  `Equiv.Perm.permMatrix` (`Mathlib.LinearAlgebra.Matrix.Permutation`),
  `Real.binEntropy` (`Mathlib.Analysis.SpecialFunctions.BinaryEntropy`),
  `Polynomial` over `ZMod 2`, `Matrix.GeneralLinearGroup`, and `Submodule`.
- **TauCeti**: `TauCeti.LinearCode`, `Matrix.generatedBy`, `IsGeneratorMatrix`,
  `IsParityCheckMatrix`, `TauCeti.LinearCode.exists_isParityCheckMatrix`, `Set.hammingMinDist`,
  and `Matrix.rank_add_le`.
- **CslibFrontier**: `Cslib.Code.syndrome`, `Cslib.Code.parityCheckCode`, and
  `Cslib.Code.mem_parityCheckCode` (`CslibFrontier.Foundations.Data.Code.ParityCheck`).
- **PaperLib**: `TauCeti.hammingBallVolume`, `TauCeti.hammingDistInf`, `TauCeti.coveringRadius`,
  `TauCeti.LinearCode.IsCosetLeader`,
  `TauCeti.eq_of_mem_hammingBall_of_two_mul_add_one_le_hammingMinDist`, and
  `TauCeti.pow_le_natCard_mul_hammingBallVolume_of_coveringRadius_le`
  (`PaperLib.InformationTheory.Coding.SpherePacking`).

## Paper-to-Lean Correspondence

| Paper Reference (`paper.md`) | Lean Declaration (`Papers.arxiv_2510_15515.*`) |
| --- | --- |
| §2, Eqs. (1)–(2) (interleaving / deinterleaving) | `interleaveIdxEquiv`, `interleave`, `deinterleave`, `interleaveLinearEquiv`, `hammingNorm_interleave`, `hammingDist_interleave` |
| §2, Eqs. (3)–(9) (CC encoding, scalar matrix `G_P`, high-memory `G_PQ`) | `convGenMatrix`, `convGenMatrix_row_shift`, `deinterleave_vecMul_convGenMatrix`, `vecMul_convGenMatrix_eq_interleave`, `highMemPolyGen`, `convFreeDist`, `runLength` |
| §2, Eqs. (10)–(11) (periodic masking sets & linear span `LS(L)`) | `periodicMask`, `maskSetEq10`, `maskSetEq11`, `maskSpan`, `vecMul_mask_mem_maskSpan` |
| §3, Eqs. (12)–(17) (keys, CRC, encryption) | `MCCPrivateKey`, `MCCPublicKey`, `crcAppendPoly`, `crcEncodeVec`, `crcStripVec`, `crcCheck`, `encryptCodeword`, `encryptCiphertext` |
| §4, Eqs. (18)–(22) (inverse permutation & unmasking) | `MCCPrivateKey.permMatrix_mul_transpose`, `invPermute_error_eq_sub`, `hammingNorm_invPermute_error`, `invPermute_encryptCiphertext`, `true_unmasked_mem_unmaskCandidates`, `card_maskSpan_le` |
| §4, Eq. (23) (4-bit periodic mask span) | `block0_parity_eq_zero_of_mem_maskSpan_eq11`, `periodicMask_1000_notMem_maskSpan_eq11`, `card_maskSpan_eq11`, `card_maskSpan_eq11_repaired` |
| §4, Eqs. (24)–(28) (polynomial division & quotient noise) | `poly_mul_add_div_eq`, `quotientPoly_true_unmasked`, `postDivErrorVec`, `interleavedQuotient_true_unmasked` |
| §4, Eqs. (29)–(31) (Viterbi decoding, `S⁻¹`, CRC check) | `trellisBranchOut_eq_vecMul_convGenMatrix`, `hammingDist_vecMul_convGenMatrix_eq_sum_trellis`, `viterbiDecode`, `viterbiDecode_optimal`, `crcCheck_crcEncodeVec`, `crcStripVec_crcEncodeVec`, `not_crcCheck_add_of_natDegree_lt`, `recover_with_inv_S`, `decrypt_correct_of_bounded_error`, `decrypt_correct_noiseless`, `parallel_viterbi_strict_minimum` |
| §5 (rank preservation & dual suppression) | `rank_convGenMatrix_eq_iff`, `MCCPrivateKey.rank_highMemGenMatrix_eq`, `MCCPrivateKey.rank_add_mask_ge`, `MCCPrivateKey.rank_publicGenMatrix_eq`, `vecMul_add_mask_eq_zero_iff`, `vecMul_highMem_mem_maskSpan_of_left_ker`, `MCCPrivateKey.rank_publicGenMatrix_eq_full_of_disjoint` |
| §5 (column randomness & masking entropy) | `exists_gl_mulVec_eq`, `card_gl_mulVec_eq_eq`, `card_gl_linear_test_eq_one`, `card_maskingMatrices`, `masking_entropy_2000_5` |
| §6, Eqs. (32)–(35) (error spread `α` & Gilbert entropy bounds) | `polyDivExtraErrors`, `sum_quotient_weight_eq_add_alpha`, `card_support_div_X_pow_le`, `polyDivExtraErrors_monomial_nonpos`, `X_pow_div_one_add_X_pow`, `card_support_div_one_add_X_pow_le`, `binEntropy2`, `hammingBallVolume_le_two_rpow_binEntropy2`, `one_sub_rate_le_binEntropy2_coveringRadius`, `binEntropy2_rate_half_bracket`, `binEntropy2_rate_third_bracket`, `binEntropy2_rate_quarter_bracket` |
| §7 (full `6 × 30` worked example & non-vacuity) | `convFreeDist_exGenP`, `ex_baseCodeword_eq`, `ex_runLength_increase`, `ex_S_mul_masked_rows`, `ex_publicGenMatrix_rank`, `ex_ciphertext_and_invPermute`, `ex_step2_step3_divisions`, `exD3_eq_fig2`, `ex_step5_step6_viterbi_and_recovery`, `exBaseCode_hammingMinDist`, `mcc_nonvacuity_witness` |
| §8, Eqs. (36)–(37) (parity-check matrix & syndrome decoding) | `exists_parityCheckMatrix_mcc`, `syndrome_encryptCiphertext`, `syndrome_eq_iff_sub_mem_code`, `eq_of_syndrome_eq_encryptCiphertext` |
| §8, Eqs. (38)–(41) & §9 (ISD / QISD complexity & security gain) | `isdComplexity`, `qisdComplexity`, `isdComplexity_eq_prod`, `isdComplexity_mono_t`, `isdComplexity_goppa_bounds`, `isdComplexity_mcc_bounds`, `isd_security_gain_bounds`, `qisd_security_gain_bounds`, `mcc_5600_params` |
| §8, Eq. (42) (rate-`1/4`, memory-`10` octal CC) | `natToPolyLSB`, `natToPolyMSB`, `eq42GenPLSB`, `eq42GenPMSB`, `convFreeDist_eq42_le_28`, `eq42_repaired_weight_one` |
| §8 (window decoding failure & ACS complexity) | `windowFailProb`, `multiWindowSuccessProb`, `effective_error_rate_section8`, `windowFailProb_section8_bounds`, `multiWindowSuccessProb_section8_bounds`, `totalACSPerBit`, `totalACS`, `totalACSPerBit_eq`, `totalACS_add`, `totalACSPerBit_section8` |

## Formalization Notes

During formal verification of `arXiv:2510.15515`, three
localized mathematical discrepancies in concrete examples and numeric estimates were identified and
verified directly in Lean under standard Lean axioms; none affects the core MCC cryptosystem
construction, decryption correctness, or headline security bounds:

1. **Mask-span cardinality in Equation (23) (`paper.md:252-258`)**: For `n = 4` with the six
   weight-2 periodic masking vectors of Equation (11) (`maskSetEq11`), the text lists `(1000...)`
   and `(0100...)` as elements of `LS(L)` and states `|LS(L)| = 16`. Every generator in Equation
   (11) has even Hamming weight in each 4-bit block, so every vector in `LS(L)` preserves even
   block parity (`Papers.arxiv_2510_15515.block0_parity_eq_zero_of_mem_maskSpan_eq11`).
   Consequently, `(1000...) ∉ LS(L)`
   (`Papers.arxiv_2510_15515.periodicMask_1000_notMem_maskSpan_eq11`) and the true cardinality is
   `|LS(L)| = 8` (`Papers.arxiv_2510_15515.card_maskSpan_eq11`). Adjoining a single odd-weight
   periodic generator such as `(1000...)` repairs the span to all `16` period-4 vectors
   (`Papers.arxiv_2510_15515.card_maskSpan_eq11_repaired`).
2. **Free distance of the Equation (42) octal convolutional code (`paper.md:738-741`)**: For the
   rate-`1/4`, memory-`10` convolutional code `G_P(x) = [2327, 2313, 2671, 3175]` (octal), the
   paper states `d_free = 29`. Evaluating at the impulse message `m(x) = 1` produces binary
   weights `7 + 6 + 7 + 8 = 28 < 29` under both LSB-first and MSB-first octal bit-order
   conventions, proving `d_free ≤ 28` (`Papers.arxiv_2510_15515.convFreeDist_eq42_le_28`).
   Replacing `2313` with `2353` raises the weight at `m(x) = 1` to `29`
   (`Papers.arxiv_2510_15515.eq42_repaired_weight_one`).
3. **Quantum ISD (QISD) improvement prefactor (`paper.md:733`)**: From Equations (40)–(41), the
   paper quotes a classical ISD security ratio `≈ 7.35 × 10^61 ≈ 0.7 × 2^206` (exact ratio
   `> 0.72 × 2^206 > 2^200`, `Papers.arxiv_2510_15515.isd_security_gain_bounds`) and then
   writes the quantum QISD ratio as `0.35 × 2^103` (halving `0.7` rather than taking `√0.7`).
   Because `C_QISD = √(C_ISD)`, the exact quantum improvement lies strictly in
   `(0.85 × 2^103, 0.86 × 2^103)` (`Papers.arxiv_2510_15515.qisd_security_gain_bounds`), which
   is even stronger than `0.35 × 2^103` and exceeds the headline `2^100` bound.

In addition, several displayed rows in Section 7 of the converted Markdown source
(`paper.md:475, 497, 537, 550, 558, 635–643`) exhibit minor PDF-to-Markdown OCR digit omissions,
whereas the defining algebraic formulas, all six rows of `S(G_PQ + G_tilde)`, `π`, `π⁻¹`, the
transmitted ciphertext `c_e`, the inverse-permuted vector `c_tilde`, all four polynomial divisions
and remainders, Figure 2's candidate `d_3`, and the recovered plaintext `m` match bit-for-bit in
`Papers/arxiv_2510_15515/WorkedExample.lean`.
