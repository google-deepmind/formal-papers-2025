# Formalization of *XTS mode revisited: high hopes for key scopes?*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Milan Brož and Vladimír Sedláček, *"XTS mode revisited: high hopes for key scopes?"* (`arXiv:2502.18631`).

All definitions and theorems are placed inside `namespace Papers.arxiv_2502_18631` across the five modules under `Papers/arxiv_2502_18631/` (`Papers.arxiv_2502_18631.GF128`, `Papers.arxiv_2502_18631.GF128Order`, `Papers.arxiv_2502_18631.XTS`, `Papers.arxiv_2502_18631.AES128`, and `Papers.arxiv_2502_18631.SecurityLimits`), and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`, or `native_decide`.

## Source & Attribution

- **Title**: *XTS mode revisited: high hopes for key scopes?*
- **Author(s)**: Milan Brož, Vladimír Sedláček
- **Copyright**: Copyright © 2025 Milan Brož, Vladimír Sedláček (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.18631 (`arXiv:2502.18631v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: The Lean 4 formalization files and documentation in this package are licensed under the Apache License, Version 2.0 (`Apache-2.0`, https://www.apache.org/licenses/LICENSE-2.0).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Structure

The formalization covers all compiled mathematical definitions, algebraic identities, concrete cryptographic computations, security bounds, chosen-ciphertext attacks, and key-scope analyses in `main.tex` (`arXiv:2502.18631`):

| Source Section / Item (`main.tex`) | Lean Module (`Papers/arxiv_2502_18631/`) | Key Declarations (`Papers.arxiv_2502_18631.*`) |
| :--- | :--- | :--- |
| §2.1 Units & sectors (`main.tex:77-86`) | `XTS.lean` | `byteBits`, `kibBytes`, `mibBytes`, `gibBytes`, `tibBytes`, `kib_mul_1024_eq_mib`, `gib_mul_1024_eq_tib`, `mib_mul_1024_ne_tib`, `tib_blocks_eq`, `tib256_blocks_eq`, `mib16_blocks_eq`, `kib4_blocks_eq` |
| §2.2 & §3.1 Finite field `𝔽_{2^{128}}` & shift-XOR (`main.tex:89-90, 120-132`) | `GF128.lean`, `GF128Order.lean` | `xtsPoly`, `XTSField`, `xtsAlpha`, `bitStringEquivXTSField`, `mulAlphaBitVec`, `mulAlphaBitString`, `bitVecToXTSField_mulAlphaBitVec`, `bitStringEquivXTSField_mulAlphaBitString`, `irreducible_xtsPoly`, `card_xtsField`, `xtsFieldAlgEquivGaloisField`, `orderOf_xtsAlpha`, `xtsAlpha_pow_ne_of_lt`, `byteSwap128`, `mulAlphaBytes` |
| §3.1 Definition 1: XTS mode (`main.tex:113-122`) | `XTS.lean` | `concatBlocks`, `xtsTweak`, `xtsEncryptBlock`, `xtsDecryptBlock`, `xtsBlockPerm`, `xtsEncryptSectorBlocks`, `xtsEncryptSector`, `xtsDecryptSector`, `xtsEncryptDevice`, `xtsDecryptDevice`, `xtsSectorCipher`, `xtsSectorCipher_correct`, `xtsTweak_zero`, `xtsTweak_succ`, `xtsTweak_eq_iter` |
| §3.1 Example 1: AES-XTS-128 (`main.tex:143-172`) | `AES128.lean` | `aes128Encrypt`, `aes128Decrypt`, `aes128Perm`, `aes128IEEEPerm`, `aesSBox_eq_algebraic`, `aes128Decrypt_aes128Encrypt`, `aes128Encrypt_aes128Decrypt`, `example1_tweak0`, `example1_tweak1`, `example1_xor0`, `example1_enc0`, `example1_ct0`, `example1_xor1`, `example1_enc1`, `example1_ct1`, `example1_xtsEncryptBlock_eq`, `example1_line162_discrepancy` |
| §4.1 Key scopes, Eq. (1) & CCA forgery (`main.tex:190-207`) | `SecurityLimits.lean` | `IsTweakInputCollision`, `isTweakInputCollision_iff_ciphertext`, `tweak_xor_eq_plaintext_xor_of_collision`, `ciphertext_xor_eq_plaintext_xor_of_collision`, `cca_collision_forgery_from_tweaks`, `cca_collision_forgery_from_collision`, `cca_collision_forgery_witness_aes128` |
| §4.1 Birthday collision bounds (`main.tex:200-205`) | `SecurityLimits.lean` | `birthday_collision_prob_le_choose_div`, `birthday_collision_prob_le_sq_div`, `birthday_collision_prob_le_one_sub_exp`, `birthday_collision_prob_ge_min`, `xts_random_tweak_inputs_eq_iid`, `xts_random_tweak_collision_le`, `xts_random_tweak_collision_ge`, `keyScope_1TiB_estimate`, `keyScope_256TiB_estimate`, `birthday_collision_1TiB_le`, `birthday_collision_256TiB_le` |
| §4.2 Maximal sector size `J ≤ 2^{20}` (`main.tex:209-212`) | `XTS.lean` | `maxSectorBlocks`, `xtsTweak_ne_of_lt`, `xtsTweak_sector_injective`, `kib4_blocks_le_maxSectorBlocks` |
| §4.3 Distinct `K, K_T` & Rogaway CCA attack (`main.tex:213-224`) | `SecurityLimits.lean` | `rogaway_same_key_tweak_recovery`, `rogaway_same_key_all_sector_tweaks`, `rogaway_same_key_known_plaintext_forgery`, `rogaway_same_key_cca_arbitrary_plaintext`, `rogaway_zero_ciphertext_attack_fails_of_pos`, `rogaway_attack_witness_aes128` |
| §5 Linear vs. rotating key scopes (`main.tex:237-243`) | `SecurityLimits.lean` | `linearKeyIndex`, `rotatingKeyIndex`, `linearKeyScope_blocks_le`, `linearKeyScope_unused_keys`, `rotatingKeyScope_sector_count`, `rotatingKeyScope_uniform`, `rotatingKeyScope_blocks_le_iff_max_device_size`, `keyScope_schemes_witness` |
| §5 Beyond XTS: lack of full diffusion (`main.tex:245-247`) | `XTS.lean` | `flipSectorBit`, `HasFullBitDiffusion`, `xtsEncryptSectorBlocks_eq_of_block_eq`, `xtsEncryptSectorBlocks_flipSectorBit_of_ne`, `not_hasFullBitDiffusion_xtsEncryptSectorBlocks`, `xtsEncryptDevice_sector_independent` |

In Section 3.1 (`main.tex:125-129`), multiplication by `α` is defined abstractly on polynomial bit strings `a_{127} ... a_0` (`mulAlphaBitVec`, `bitVecToXTSField_mulAlphaBitVec`), whereas Example 1 (`main.tex:155-156`) displays 16-byte blocks in transmission order under the IEEE 1619 little-endian byte convention (`mulAlphaBytes`, `aes128IEEEPerm`, verified in `example1_tweak1` and `example1_xtsEncryptBlock_eq`).

## Upstream Carriers Reused

- **`Mathlib`**: `AdjoinRoot`, `GaloisField`, `Polynomial` over `ZMod 2`, `FiniteField`, `lucas_primality`, `Equiv.Perm`, `finProdFinEquiv`.
- **`Cslib` & `CslibFrontier`**: `Cslib.BitString`, `Cslib.BitString.equivBitVec`, `Cslib.BitString.card`, `Cslib.BitString.add_self` / `add_cancel_left` / `add_cancel_right`, `Cslib.BitString.map_xorEvalPoints_uniformOfFintype`, `Cslib.Crypto.Cipher` / `Cipher.Correct`, `Cslib.Probability.PMF.iid`, `Cslib.Probability.PMF.iid_uniformOfFintype_injective`, `Cslib.Probability.PMF.iid_uniformOfFintype_not_injective_le_one_sub_exp_neg`, `Cslib.Probability.PMF.min_le_iid_not_injective`.

## Formalization Notes

1. **Intermediate plaintext-XOR display in Example 1 (`main.tex:162`, `arXiv:2502.18631`)**:
   In Example 1, `P_{N,0} = 0x44444444444444444444444444444444` and
   `T_{N,0} = E_{K_T}(N) = 0x6752ca5febca0f3fc8dc9dfc2a916295`. On line 162 of `main.tex`, the
   argument printed inside `E_K(P_{N,0} ⊕ T_{N,0})` repeats `T_{N,0}`
   (`0x6752ca5febca0f3fc8dc9dfc2a916295`) rather than the XOR
   `P_{N,0} ⊕ T_{N,0} = 0x23168e1baf8e4b7b8c98d9b86ed526d1`. The subsequent lines 163–164
   (`E_K(P_{N,0} ⊕ T_{N,0}) = 0x13f084e65a7ca361f74957c9b11c7710` and
   `C_{N,0} = 0x74a24eb9b1b6ac5e3f95ca359b8d1585`) are computed from the true XOR
   `0x23168e1baf8e4b7b8c98d9b86ed526d1`. This is formally witnessed under standard Lean axioms by
   `Papers.arxiv_2502_18631.example1_xor0`, `example1_enc0`, `example1_ct0`, and
   `example1_line162_discrepancy`.
2. **Parenthetical unit equivalence for TiB (`main.tex:78`, `arXiv:2502.18631`)**:
   Section 2.1 defines `1 KiB = 2^{10}` bytes, `1 MiB = 2^{20}` bytes (`1024 KiB`), and
   `1 TiB = 2^{40}` bytes, writing `(1024 MiB)` in parentheses after `2^{40}` bytes. Since
   `1024 MiB = 2^{30}` bytes (`1 GiB`), the exact factor is `1024 GiB = 2^{20} MiB = 2^{40}` bytes
   (witnessed by `Papers.arxiv_2502_18631.mib_mul_1024_ne_tib` and `gib_mul_1024_eq_tib`). All
   block-count calculations in Section 4 (`1 TiB = 2^{36}` blocks and `256 TiB = 2^{44}` blocks)
   use the true value `2^{40}` bytes (`tib_blocks_eq`, `tib256_blocks_eq`).
