# Decryption Through Polynomial Ambiguity: Noise-Enhanced High-Memory Convolutional Codes for Post-Quantum Cryptography

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Meir Ariel, *"Decryption Through Polynomial Ambiguity: Noise-Enhanced High-Memory Convolutional Codes for Post-Quantum Cryptography"* (`arXiv:2512.02822v1`), built on `Mathlib`, `TauCeti`, `CslibFrontier`, and `PaperLib` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Decryption Through Polynomial Ambiguity: Noise-Enhanced High-Memory Convolutional Codes for Post-Quantum Cryptography*
- **Author(s)**: Meir Ariel
- **Copyright**: Copyright © 2025 Meir Ariel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.02822 (`arXiv:2512.02822v1`); DOI: https://doi.org/10.5121/ijcis.2025.15401
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the Masked Convolutional Code (MCC) post-quantum public-key cryptosystem and its mathematical analysis across Sections 2–9 (Equations (1)–(42)) of `arXiv:2512.02822v1`, with all declarations isolated under `namespace Papers.arxiv_2512_02822`:

- **Algebraic & coding-theoretic foundations (`Defs.lean`)**: binary vector–polynomial isomorphism over `𝔽₂[X]`, `n`-way interleaving and deinterleaving (`interleave`, `deinterleave`, `interleaveEquiv`; Equations (1)–(2)), convolutional and high-memory generator matrices `G_P` and `G_{PQ}` (`convGeneratorMatrix`, `highMemoryPolys`, full-rank/injectivity theorems, `rowRunLength`; Equations (3)–(9)), CRC encoding and single-bit/burst error detection (`crcEncode`, `crcStrip`, `crcValid`, `crc_detects_burst_error`, `crc_detects_single_bit_error`), and the MCC key and public-key structures (`MCCKey`, `MCCPublicKey`, `baseCode`, `publicCode`, `maskSpan`; Equations (10)–(13)).
- **Encryption & six-step decryption (`EncryptionDecryption.lean`)**: ciphertext generation `c_e = m_r G + e` (Equations (14)–(15)), inverse permutation `c̃ = c_e Rᵀ` and Hamming weight preservation (Equations (17)–(19)), unmasking candidate set `ℳ` of size at most `2^l` (Equations (20)–(21)), exact Euclidean quotient recovery and message-independent remainder invariance (Equations (22)–(25)), effective Viterbi error weight `dist(d_{l*}, (m_r S) G_P) = wt(e) + α` (Equations (29), (32)), exact noiseless decryption (`noiseless_decryption_exact`), and unique noisy bounded-distance parallel decryption (`noisy_bounded_distance_recovery`; Equations (26)–(28)).
- **Trellis & Viterbi dynamic programming (`TrellisViterbi.lean`)**: shift-register trellis states (`TrellisState p`, cardinality `2^p`), zero-tail termination (`trellisStateAfter_zeroPad`), exact trellis–matrix encoding equivalence (`trellisEncode_eq_vecMul_convGeneratorMatrix`), forward Viterbi dynamic programming with inductive maximum-likelihood optimality (`viterbiDP`, `viterbiDecode`, `viterbiDecode_exact_ml_optimality`), end-to-end parallel Viterbi recovery (`parallel_viterbi_recovers_plaintext`), and parallel ACS complexity `2^{l + p}` per bit / `K · 2^{l + p}` total (`parallelViterbiACSPerBit_eq`, `parallelViterbiTotalACS_eq`, `parallelViterbiACSPerBit_section9_example`).
- **Structural security & error propagation (`SecurityAndErrorAnalysis.lean`)**: rank preservation under `S` and `R`, left-kernel masking condition (`leftKernel_masked_iff`), full-rank criterion under subspace disjointness (`rank_publicGenMatrix_eq_of_disjoint`), exact linear-test cardinality over `GL(K, 𝔽₂)` (`gl_linearTest_exact_count`), masking-matrix space cardinality `2^{lK} ≥ l^K` and certified entropy bound `2^{4643} < 5^{2000} < 2^{4644}` (`masking_entropy_2000_5`), polynomial division additivity and explicit error-propagation bounds for `q(x) = x^q` (zero amplification, `polyWeight_div_X_pow_le`) and `q(x) = 1 + x^q` (`polyWeight_div_one_add_X_pow_le`; Equations (30)–(31)), ML coset-leader equivalence (`ml_decoding_isCosetLeader`), binary Hamming ball volume bounds, covering-radius lower bound (`coveringRadius_volume_lower_bound`), and Gilbert–Varshamov rate–distance existence/uniqueness (`exists_binary_code_gilbert_bound`, `existsUnique_gilbert_ratio`; Equations (33)–(35)).
- **Syndrome decoding & ISD complexity (`ISDComplexity.lean`)**: parity-check matrix existence `G Hᵀ = 0` and syndrome identity `H c_eᵀ = H eᵀ` (`exists_parityCheckMatrix_publicCode`, `syndrome_ciphertext_eq_syndrome_error`; Equations (36)–(37)), classical and quantum ISD complexity models `C_ISD` and `C_QISD` (Equations (38)–(39)), strict monotonicity in error weight `t` (`isdComplexity_strictMono_t`), and certified rational bounds for Goppa `(4096, 3556, 45)` vs. MCC `(5600, 2600, 392)` (Equations (40)–(41)) and Goppa `(8192, 6528, 128)` vs. MCC `(10800, 5000, 648)` (`isdComplexity_goppa_4096_bounds`, `isdComplexity_mcc_5600_bounds`, `isdComplexity_ratio_5600_gt`, `isdComplexity_ratio_10800_bounds`).
- **Section 9 decoding-performance & Eq. (42) analysis (`Section9DecodingAnalysis.lean`)**: Section 9 Equation (42) free-distance counterexample (`eq42_free_distance_le_28`), and certified 44-bit window failure / 228-window success probability bounds (`windowFailProb_section9_bounds`, `windowSuccessProb_228_bounds`).
- **Section 8 worked example & non-vacuity (`WorkedExample.lean`)**: bit-for-bit verification of the entire Section 8 example (`K = 6, n = 2, p = 2, q = 7, l = 2, N = 30`), and unconditional non-degenerate joint-hypothesis non-vacuity witness with CRC-3 (`mcc_noisy_recovery_nonvacuity`).

## Module Structure

| Module | Coverage |
| --- | --- |
| `Papers/arxiv_2512_02822.lean` | Package re-export entry point |
| `Papers/arxiv_2512_02822/Defs.lean` | Sections 2–3, Equations (1)–(13), CRC & `MCCKey` |
| `Papers/arxiv_2512_02822/EncryptionDecryption.lean` | Sections 4–5, Equations (14)–(29), (32) |
| `Papers/arxiv_2512_02822/TrellisViterbi.lean` | Sections 2, 5 & 9: Trellis, Viterbi DP & ACS complexity |
| `Papers/arxiv_2512_02822/SecurityAndErrorAnalysis.lean` | Sections 6–7, Equations (29)–(35) |
| `Papers/arxiv_2512_02822/ISDComplexity.lean` | Section 9, Equations (36)–(41) |
| `Papers/arxiv_2512_02822/Section9DecodingAnalysis.lean` | Section 9, Equation (42) & window probability bounds |
| `Papers/arxiv_2512_02822/WorkedExample.lean` | Section 8 worked example & CRC-3 non-vacuity witness |

## Main Results Mapping

| Paper Reference | Formalized Declaration (`Papers.arxiv_2512_02822.*`) |
| --- | --- |
| Sec. 2, Eqs. (1)–(2) | `interleave`, `deinterleave`, `interleaveEquiv`, `hammingDist_interleave` |
| Sec. 2, Eqs. (3)–(9) | `convGeneratorMatrix`, `highMemoryPolys`, `vecMul_convGeneratorMatrix`, `convGeneratorMatrix_rank`, `rowRunLength` |
| Sec. 3, Eqs. (10)–(13) | `MCCKey`, `MCCPublicKey`, `MCCKey.natCard_maskSpan_eq`, `MCCKey.rank_maskMatrix_le`, `crc_detects_burst_error`, `crc_detects_single_bit_error` |
| Sec. 4, Eqs. (14)–(15) | `encryptCodeword`, `encryptWithError`, `encryptPlaintext` |
| Sec. 5, Eqs. (17)–(21) | `unpermute`, `unpermute_error_eq`, `hammingNorm_unpermute_error`, `unpermute_eq_noisy`, `unpermute_eq_noiseless`, `natCard_unmaskedCandidates_le` |
| Sec. 5, Eqs. (22)–(25), (29), (32) | `quotientPoly_trueMask_eq`, `remainderPoly_trueMask_eq`, `interleavedQuotient_trueMask_eq`, `natCard_quotientCandidates_le`, `hammingDist_trueMask_eq_weight_add_delta` |
| Sec. 5, Eqs. (26)–(28) | `noiseless_decryption_exact`, `noisy_bounded_distance_recovery`, `viterbiDecode_exact_ml_optimality`, `parallel_viterbi_recovers_plaintext` |
| Sec. 6 | `rank_publicGenMatrix_eq`, `leftKernel_masked_iff`, `rank_publicGenMatrix_eq_of_disjoint`, `gl_linearTest_exact_count`, `card_maskMatrices_from_maskSpan`, `masking_entropy_2000_5` |
| Sec. 7, Eqs. (30)–(35) | `poly_add_div`, `polyWeight_div_X_pow_le`, `polyWeight_div_one_add_X_pow_le`, `ml_decoding_isCosetLeader`, `binary_hammingBallVolume_bounds`, `coveringRadius_volume_lower_bound`, `exists_binary_code_gilbert_bound`, `existsUnique_gilbert_ratio` |
| Sec. 8 | `exKey`, `exKey_base_codeword`, `exKey_rowRunLength_increase`, `exKey_publicGenMatrix_eq`, `exKey_publicGenMatrix_rank`, `exKey_encrypt_and_unpermute`, `exKey_steps234_exact`, `exKey_baseCode_hammingMinDist`, `exKey_steps56_viterbi_and_recovery`, `mcc_noisy_recovery_nonvacuity` |
| Sec. 9, Eqs. (36)–(41) | `exists_parityCheckMatrix_publicCode`, `syndrome_ciphertext_eq_syndrome_error`, `isdComplexity`, `qisdComplexity`, `isdComplexity_strictMono_t`, `isdComplexity_goppa_4096_bounds`, `isdComplexity_mcc_5600_bounds`, `isdComplexity_ratio_5600_gt`, `isdComplexity_ratio_10800_bounds` |
| Sec. 9, Eq. (42) & ACS | `eq42_free_distance_le_28`, `windowFailProb_section9_bounds`, `windowSuccessProb_228_bounds`, `parallelViterbiACSPerBit_eq`, `parallelViterbiTotalACS_eq`, `parallelViterbiACSPerBit_section9_example` |

## Upstream Reuse

The formalization directly builds on canonical coding-theoretic and information-theoretic definitions from:

- `TauCeti.InformationTheory.Coding.{Basic,Matrix,GeneratorParityCheck,MinimumDistance.Basic,RowOperations}` (`TauCeti.LinearCode`, `Matrix.generatedBy`, `IsGeneratorMatrix`, `IsParityCheckMatrix`, `Set.hammingMinDist`, `exists_isParityCheckMatrix`) and `TauCeti.LinearAlgebra.Matrix.Rank` (`Matrix.rank_eq_card_iff_vecMul_injective`);
- `PaperLib.InformationTheory.Coding.SpherePacking` (`TauCeti.hammingBall`, `TauCeti.hammingBallVolume`, `TauCeti.hammingDistInf`, `TauCeti.coveringRadius`, `TauCeti.LinearCode.IsCosetLeader`, `TauCeti.hammingDist_lt_of_mem_hammingBall_of_ne`, `TauCeti.exists_code_gilbert_bound`, `TauCeti.pow_le_natCard_mul_hammingBallVolume_of_coveringRadius_le`);
- `CslibFrontier.Foundations.Data.Code.ParityCheck` (`Cslib.Code.syndrome`, `Cslib.Code.syndrome_eq`) and `CslibFrontier.Foundations.Data.Nat.Choose.Entropy` (`Cslib.sum_choose_le_exp_mul_binEntropy`, `Cslib.exp_mul_binEntropy_le_succ_mul_choose`);
- `Mathlib.InformationTheory.Hamming`, `Mathlib.LinearAlgebra.Matrix.Permutation`, and `Mathlib.Analysis.SpecialFunctions.BinaryEntropy`.

## Formalization Notes

During formalization of `arXiv:2512.02822v1`, the following mathematical clarifications and minor numerical adjustments were identified and verified in Lean:

1. **Free distance of the rate-`1/4` octal code in Section 9, Equation (42)**:
   The text states that the rate-`1/4`, memory-`10` convolutional code `G_P(x) = [2327, 2313, 2671, 3175]` (in octal) has free distance `d_free = 29` and therefore corrects up to `14` errors per 44-bit window. However, the binary Hamming weights of the four octal generators are `7, 6, 7, 8` (`2327_8 = 10011010111_2`, `2313_8 = 10011001011_2`, `2671_8 = 10110111001_2`, `3175_8 = 11001111101_2`), whose sum is `28 < 29`. Thus the single-impulse message `m(x) = 1` generates a nonzero codeword of weight `28` under both LSB-first and MSB-first octal bit-ordering conventions. This is proved for every message length `K ≥ 1` in `Papers.arxiv_2512_02822.eq42_free_distance_le_28`, establishing `d_free ≤ 28 < 29` (guaranteeing bounded-distance correction of up to `13` rather than `14` errors per window). The Section 9 binomial calculation `P(Bin(44, 0.1175) > 14) ≈ 8.998 × 10⁻⁵` and `(1 - P)^228 ≈ 0.98` (Section 9, decoding-performance analysis) is nonetheless numerically accurate and independently certified in `windowFailProb_section9_bounds` and `windowSuccessProb_228_bounds`.
2. **ISD security-margin ratio exponent in Section 9, Equations (40)–(41)**:
   Equations (40) and (41) evaluate `C_ISD(Goppa(4096, 3556, 45)) ≈ 7.076 × 10^{40}` (printed as `7.06 × 10^{40}`) and `C_ISD(MCC(5600, 2600, 392)) ≈ 2.089 × 10^{112}` (printed as `2.088 × 10^{112}`). Section 9 reports their ratio as `0.295 × 10^{62} ≈ 2^{204}` (and `2^{102}` for QISD), subtracting the exponents `112 - 40` as `62` rather than `72`. The exact ratio is `≈ 2.952 × 10^{71} ≈ 2^{237.4}`, so the paper's headline security-margin claims (`> 2^{200}` classical and `> 2^{100}` quantum) hold with an even stronger margin (`> 2^{237}` classical and `> 2^{118}` quantum), as proved in `Papers.arxiv_2512_02822.isdComplexity_ratio_5600_gt`.
3. **Omitted permuted error term in Section 5, Step 2, Equation (20)**:
   Displayed Equation (20) writes `c̃ = m_r S G_{PQ} + l_i`, omitting the additive permuted channel error `+ e Rᵀ` (although Step 3 accounts for errors present in `c̃ - l_i`). We prove both the exact noisy identity (`Papers.arxiv_2512_02822.unpermute_eq_noisy`) and the exact noiseless specialization matching Equation (20) when `e = 0` (`Papers.arxiv_2512_02822.unpermute_eq_noiseless`).
4. **Left-kernel vs. dual-codeword terminology in Section 6**:
   Section 6 calls a nonzero vector `w ∈ 𝔽₂^K` satisfying `wᵀ(G_{PQ} + G̃) = 0` a "dual vector"; algebraically this is a left-kernel (row-dependency) vector witnessing rank loss of `G_{PQ} + G̃`, distinct from dual codewords `h ∈ 𝔽₂^N` satisfying `G hᵀ = 0` (Equation (36)). Both are formalized separately in `leftKernel_masked_iff`, `rank_publicGenMatrix_eq_of_disjoint`, and `exists_parityCheckMatrix_publicCode`.
5. **Minor prose index typo in Section 5, Step 3**:
   Section 5, Step 3 writes the final index of the `j`-th deinterleaved component as `(N/n - 1 + j)` instead of `((N/n - 1)n + j)` (0-indexed), as specified by Equation (2) and formalized in `deinterleave`.
6. **Scope of empirical simulation constants**:
   Empirical Monte Carlo averages of error-amplification rates `α / N` reported for specific random code trials in Sections 7 and 9 are simulation inputs rather than deterministic identities; all exact algebraic, combinatorial, coding-theoretic, and numerical inequalities derived from Equations (1)–(42) are proved unconditionally.
