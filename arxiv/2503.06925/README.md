# Formalization of `arXiv:2503.06925`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical specifications, cryptanalytic key-recovery proofs, and stream-cipher constructions from:

> Yash Makwana, Anupama Panigrahi, and Saibal K. Pal, *"Complete Key Recovery of a DNA-based Encryption and Developing a Novel Stream Cipher for Color Image Encryption: Bio-SNOW"*, `arXiv:2503.06925`.

## Source & Attribution

- **Title**: *Complete Key Recovery of a DNA-based Encryption and Developing a Novel Stream Cipher for Color Image Encryption: Bio-SNOW*
- **Author(s)**: Yash Makwana, Anupama Panigrahi, Saibal K. Pal
- **Copyright**: Copyright © 2025 Yash Makwana, Anupama Panigrahi, Saibal K. Pal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.06925 (`arXiv:2503.06925v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All definitions and theorems live in `namespace Papers.arxiv_2503_06925` and are proved unconditionally under standard Lean axioms (`0` `sorry`, `0` custom axioms). The formalization covers every mathematical specification, cryptanalytic argument, algebraic identity, and cipher correctness property in the compiled source `main.tex`:

- **`Papers/arxiv_2503_06925/OldCipher.lean`**: Specifications of the Al-Husainy et al. DNA-based block cipher (Section 3.1, Algorithms 1–2), closed-form transposition characterization, $N = 8$ key-schedule nilpotency, `Cslib.Crypto.Cipher.Correct` instantiation, exact avalanche-effect and related-key vulnerability proofs (Section 3.2), and the proposed improved cipher with diagonal mutator XOR and parameterized Amino Acid S-Box (Section 3.4, Algorithm 3).
- **`Papers/arxiv_2503_06925/KeyRecovery.lean`**: Keysize reduction ($2^{3N} \to 2^N$, Section 3.3.1), transposition inversion from diagonal bits, exact $\mathbb{F}_2$-rank analysis of the reduced off-diagonal and full key-recovery linear systems (Section 3.3.2), exact 4-to-1 functional key equivalence, counterexample to literal unique key recovery, and the headline 2-block complete functional key recovery and full plaintext extraction theorems (Sections 3.3.2–3.3.3).
- **`Papers/arxiv_2503_06925/BioSnow.lean`**: General Feedback Shift Register preliminaries (Section 2), cryptographic evaluation metrics NMAE, PSNR, and Shannon entropy (Section 3.5), and the Bio-SNOW stream cipher over $\mathbb{F}_4$ DNA quads — including 2-bit DNA encoding, `BioXOR`/`BioMUL` field laws and uniqueness, bijective 256-quad nonlinear FSR update, base-4 carry-ripple `ParallelAdd` over four independent 16-quad lanes, `BioRound` (`Transcription` + `Translation`), bijective FSM update, $4^{128} = 2^{256}$ keyspace cardinality, symmetric bitstring encryption, and non-overlapping RGB color image encryption (Sections 4–5).
- **`Papers/arxiv_2503_06925/Witnesses.lean`**: Unconditional concrete non-degenerate witnesses on the paper's `N = 8` (24-bit key, 64-bit block) configuration and full 128-quad Bio-SNOW / `2 × 2` RGB image configurations.
- **`Papers/arxiv_2503_06925.lean`**: Top-level umbrella re-exporting all four modules.

Empirical benchmark tables, plots, NIST randomness test outputs, image histograms, and pixel correlation measurements (Sections 3.5, 5.1, 5.2 item 6, 5.4) are experimental results rather than mathematical theorems and are outside the scope of formal proof.

## Upstream Declarations Reused

- **`Mathlib`**: `ZMod`, `Matrix`, `hammingDist`, `LinearMap`, `Module.finrank`, `LinearMap.finrank_range_add_finrank_ker`, `Real.logb`.
- **`TauCeti`**: `Equiv.hammingDist_comp` (`TauCeti.InformationTheory.Hamming`).
- **`Cslib`**: `Cslib.BitString` (`Cslib.Foundations.Data.BitString`); `Cslib.Probability.PMF.uniformOfFintype` (`Cslib.Probability.PMF`).
- **`CslibFrontier`**: `Cslib.Crypto.Cipher`, `Cslib.Crypto.Cipher.Correct` (`CslibFrontier.Crypto.Computational.Encryption.Cipher`); `Cslib.Crypto.NonceCipher`, `Cslib.Crypto.NonceCipher.Correct` (`CslibFrontier.Crypto.Computational.Encryption.NonceBased`); `Cslib.Probability.PMF.entropy`, `entropy_nonneg`, `entropy_le_log_card`, `entropy_uniform` (`CslibFrontier.Probability.Entropy`).
- **`PaperLib`**: `InformationTheory.Coding.Nucleotide`, `DNAWord`, `dnaCompl`, `dnaCompl_dnaCompl`, `Nucleotide.card_eq` (`PaperLib.InformationTheory.Coding.DNACode.Basic`).

## Correspondence with `main.tex`

| Source Reference (`main.tex`) | Mathematical Content | Lean Declaration(s) |
| :--- | :--- | :--- |
| Sec. 2 (`L106–116`) | General `(m+1)`-cell FSR update | `fsrStep`, `fsrStep_zero`, `fsrStep_succ` |
| Sec. 3.1 (`L124–144`) | `N × N` blocks, `3N`-bit key (`24n` for `N = 8n`), substitution | `SBlock`, `OldKey`, `card_oldKey`, `card_oldKey_eight_mul`, `substituteBlock` |
| Alg. 1 (`L152–163`) | Transposition loop, closed form, involution, diagonal invariance | `swapRowCol`, `transposeStage`, `transposeStage_apply`, `transposeStage_diag` |
| Alg. 2 (`L229–249`) | Cyclic-shift sequence update, $N=8$ nilpotency, cipher correctness | `keyUpdateStep`, `roundKey`, `roundKey_eq_mv_of_ge_five`, `oldSymmetricCipher_correct` |
| Sec. 3.2, Eq. (1) (`L182–200`) | Avalanche effect, 1-bit `mv` flip (`< 7/32` for `N=8`), `rv` sparsity | `avalancheEffect`, `hammingDist_flipMutatorBit`, `avalancheEffect_flipMutatorBit_lt_eight`, `hammingDist_block0_flipRowBit_le` |
| Sec. 3.3.1, Eqs. (2)–(3) (`L202–219`) | Diagonal recovery `r_i ⊕ c_i = p_{ii} ⊕ q_{ii}`, keyspace `2^(3N) → 2^N` | `encryptBlock_diag`, `row_add_col_eq_diag_xor`, `encryptMulti_zero_indep_mv`, `card_rowCol_consistent_with_diag` |
| Sec. 3.3.2 (`L220–222`) | Transposition inversion, rank `N - 1` analysis, `O(N)` `(rv, cv)` recovery | `recoverSumMatrix_eq`, `sub_eq_ciphertext_branch`, `finrank_range_offDiagReducedMap`, `not_finrank_offDiagReducedMap_eq`, `recoverRowCol`, `card_rowCol_consistent_with_block` |
| Sec. 3.3.3, Eq. (4) (`L223–260`) | Mutator recovery, 4-to-1 equivalence, 2-block full cipher break | `recoverMutatorFromExact_eq`, `KeyEquiv`, `card_keyEquiv`, `keyEquiv_iff_encryptMulti_eq`, `not_exact_key_recovery`, `complete_key_recovery_from_two_blocks`, `mem_and_card_recoverKeyCandidates`, `recoverKey_from_consecutive_blocks` |
| Sec. 3.4, Alg. 3 (`L262–328`) | Diagonal mutator XOR, Algorithm 3 equivalence & correctness, attack obstruction | `diagMutatorXor`, `improvedPostStage_eq`, `improvedEncryptBlock`, `improvedSymmetricCipher_correct`, `diagMutatorXor_breaks_diag_recovery`, `improvedEncryptBlock_diag_complement_mv` |
| Sec. 3.5, Eqs. (5)–(7) (`L331–378`) | NMAE, PSNR monotonicity, Shannon entropy (`8` bits for uniform bytes) | `nmae`, `nmae_nonneg`, `psnr`, `psnr_anti_of_pos`, `shannonEntropy`, `shannonEntropy_uniform_byte` |
| Sec. 4.2–4.3 (`L412–513`) | 2-bit DNA encoding, $\mathbb{F}_4$ `BioXOR`/`BioMUL` uniqueness, bijective 256-quad FSR | `bitsToQuad`, `encodeBitsToDNA`, `bioXor`, `bioMul`, `bioMul_unique_field`, `bioSnowFSRStep`, `bioSnowFSRStep_bijective` |
| Sec. 4.3 (`L489–509`) | 4-lane base-4 `ParallelAdd`, `BioRound` (`dnaCompl` + S-Box), bijective FSM | `laneToZMod_laneAdd`, `parallelAdd`, `parallelAdd_no_cross_lane_carry`, `transcription`, `bioRound_bijective`, `fsmUpdate_bijective` |
| Sec. 4.2 (`L414–460`) | Bio-SNOW initialization, keystream, symmetric encryption correctness | `loadFSR`, `initState`, `keystreamStep`, `bioSnowEncryptBits_involutive`, `bioSnowNonceCipher_correct` |
| Sec. 5.1–5.3 (`L535, 579, 594–600`) | Word alignment `y = 4x`, keyspace `4^128 = 2^256`, non-overlapping RGB image cipher | `bioSnow_word_alignment`, `card_bioSnowKey`, `card_bioSnowKey_eq_two_pow`, `imageKeystreamIndex_injective`, `bioSnowImageNonceCipher_correct` |

## Formalization Notes

1. **Linear-system rank and 4-to-1 key-complement symmetry in the complete break (`main.tex:222, 259`, `arXiv:2503.06925`)**:
   In Section 3.3.2 (`main.tex:222`), after reducing the single-block unknowns to $N$ via the diagonal relations $r_i \oplus c_i = d_i$, the text states that the $N^2 - N$ off-diagonal equations yield $N$ linearly independent equations determining the exact row and column vectors, and Section 3.3.3 (`main.tex:259`) then derives the exact mutator vector from two consecutive blocks. Over $\mathbb{F}_2$, eliminating $c_j = r_j \oplus d_j$ turns every off-diagonal relation into $r_i \oplus r_j = A_{ij} \oplus d_j$, whose linear map (`offDiagReducedMap N`) has the 1-dimensional kernel $\mathrm{span}\{\mathbf{1}\}$ and hence rank $N - 1 \neq N$ (`ker_offDiagReducedMap`, `finrank_range_offDiagReducedMap`, `not_finrank_offDiagReducedMap_eq`; likewise `fullKeySystemMap N` has rank $2N - 1$). Globally complementing `(rv, cv)` and/or `mv` preserves the ciphertext on every plaintext of every length (`card_keyEquiv`, `keyEquiv_iff_encryptMulti_eq`), so literal unique key recovery from plaintext-ciphertext pairs is impossible (`not_exact_key_recovery`, demonstrated concretely at $N = 8$ in `witness_key_recovery_and_discrepancy_8`). Nevertheless, the cryptanalytic conclusion holds sharply up to this 4-element functional equivalence class: `recoverKey` deterministically recovers an equivalent key $\widehat{K}$ in $O(N)$ scalar XOR operations from any two consecutive known blocks that encrypts and decrypts every message of every length identically to the true secret key (`complete_key_recovery_from_two_blocks`), and `recoverKeyCandidates` enumerates the exact 4-element set containing the literal key (`mem_and_card_recoverKeyCandidates`).

2. **Substitution index convention (`main.tex:141, 207` vs. `main.tex:139, 221, 303`, `arXiv:2503.06925`)**:
   The display equations at `main.tex:141` and `main.tex:207` write $p'_{ij} = p_{ij} \oplus r_i \oplus c_i$, whereas the prose description (`main.tex:139`, *"Each row and column of the SBlock undergoes an XOR operation with RV and CV respectively"*), the key-recovery equation (`main.tex:221`, $p_{ij} \oplus r_i \oplus c_j$), and Algorithm 3 (`main.tex:303`, `Blocks[i][j][k] ⊕ rv_j ⊕ cv_k`) all use $r_i \oplus c_j$. We formalize the intended $r_i \oplus c_j$ specification and additionally verify in `typoEncryptBlock_eq_iff` that the literal $r_i \oplus c_i$ formula depends solely on $r + c$, leaving $2^N$ pairs indistinguishable on every block.

3. **Algorithm 3 transposition guard and residual gauge symmetry (`main.tex:312`, `arXiv:2503.06925`)**:
   Algorithm 3 (`main.tex:312`) triggers row-column swaps on `cv_k == rv_k` rather than Algorithm 1's `r_i ⊕ c_i = 1`. Because complementing every bit of the transposition mask leaves the composite permutation unchanged (`transposeStage_add_const_one`), Algorithm 3's interleaved loop equals Algorithm 1's transposition followed by `diagMutatorXor mv` (`improvedPostStage_eq`). As intended in Section 3.4, the diagonal mutator XOR breaks the diagonal recovery equation (`diagMutatorXor_breaks_diag_recovery`) and Block-0 mutator invariance (`improvedEncryptBlock_diag_complement_mv`); we also record the residual `(rv, cv) ↦ (rv + 1, cv + 1)` symmetry in `improvedEncryptMulti_complementRowCol`.

4. **Bio-SNOW indexing alignment (`main.tex:415, 424, 438, 487`, `arXiv:2503.06925`)**:
   Consistent with the paper's 128-quad key/IV length (`main.tex:579`, $4^{128} = 2^{256}$) and 256-quad FSR length (`main.tex:402`, $s_0, \dots, s_{255}$), we align the minor 0-based/1-based indexing slips at `main.tex:415, 424` (`[IV_1, …, IV_63]` → 64 quads `IV[0..63]`), `main.tex:438` (`K_9` → `K_65`), and `main.tex:487` (`s_{128}..s_{256}` / `s_{255}` → `s_{128}..s_{255}` / `s_{254}`).

5. **External figure assets (`slide2.png`, `slide7.png`)**:
   Figure image files referenced by `\includegraphics` in `main.tex` are not included in the staged TeX archive. Accordingly, Algorithm 3 and Bio-SNOW's `Translation` are formalized parametrically over the Amino Acid S-Box `sbox` (with bijectivity assumptions stated explicitly wherever decryption/FSM invertibility requires them), `bioMul` is defined as the $\mathbb{F}_4$ multiplication with `0 = A` and `1 = T` (proved unique in `bioMul_unique_field`), and `bioSnowFSRStep_bijective` is proved for any binary quad multiplication `mul`.
