# SteganoSNN: SNN-Based Audio-in-Image Steganography with Encryption

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical, dynamical, cryptographic, and steganographic components of *"SteganoSNN: SNN-Based Audio-in-Image Steganography with Encryption"* (`arXiv:2511.06573`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *SteganoSNN: SNN-Based Audio-in-Image Steganography with Encryption*
- **Author(s)**: Biswajit Kumar Sahoo, Pedro Machado, Isibor Kennedy Ihianle, Andreas Oikonomou, Srinivas Boppu
- **Copyright**: Copyright © 2025 Biswajit Kumar Sahoo, Pedro Machado, Isibor Kennedy Ihianle, Andreas Oikonomou, Srinivas Boppu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.06573 (`arXiv:2511.06573v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes the four algorithmic stages, mathematical models, worked examples, and correctness/optimality/distortion properties of **SteganoSNN** (`main.tex`, Sections 3.1–3.7 and Sections 4.2–4.3, Tables 1–3, Algorithms 1–3, Examples 1–3):

1. **Audio Digitization & FPGA Double-Dabble (`AudioCoding.lean`)**: Lossless sign-magnitude decimal encoding of all 16-bit signed PCM audio samples (`Int16`, `[-32768, 32767]`), canonical-image bijection, and full 16-cycle correctness of the Binary-to-BCD (Double-Dabble) hardware converter (`main.tex:220, 331-332, 399-402`).
2. **LIF Neuron Dynamics & Algorithm 1 (`LIFNeuron.lean`)**: Exact closed-form solution of the constant-current Leaky Integrate-and-Fire membrane ODE (`τ_m V' = -(V - E_L) + R I`), sub-rheobase silence (in particular at `I_start = 370 pA < 500 pA`), strict monotonicity of `k`-th spike times and spike counts in input current, and finite termination of Algorithm 1 showing its `ΔI = 1 pA` sweep hits every consecutive spike count `0, 1, …, 9` (`main.tex:127, 222-289`).
3. **Spike-Train Modulo-16 Cipher & Section 3.5 Ambiguity (`SpikeCipher.lean`)**: Structural verification of Table 2, pigeonhole proof of modulo-16 bit-width optimality over modulo-8 (`main.tex:315`), key-space cardinality `16 · N`, Examples 1 and 3, exact analysis and disproof of literal `(remainder, KEY)` disambiguation on Table 2 (together with an impossibility theorem across all index selections), two lossless decoder repairs, and `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme` integration (`main.tex:292-325, 357-370`).
4. **2-LSB RGBA Steganographic Embedding, Distortion & End-to-End Recovery (`StegoEmbedding.lean`)**: Bit-level characterization of 2-LSB replacement via upstream `Cslib.Crypto.byteBitsBE` and `Cslib.BitString.binaryWord`, dither-invariance of extraction, sharp per-channel distortion bounds (`≤ 3` pure, `≤ d + 3` with `0..d` dithering; tight at `5` for FPGA `d = 2` and `6` for software `d = 3`), worst-case `MSE_RGBA` and `PSNR` lower bounds, Example 2 and Table 3 verification, Full-HD capacity arithmetic, end-to-end 100% lossless audio stream recovery across arbitrary cover images with `3 · |audio| ≤ |cover|`, and a concrete non-degenerate multi-sample witness (`main.tex:326-449`).

Empirical benchmark measurements (DIV2K 2017 PSNR/SSIM evaluations against SteganoGAN, Aletheia SPA/Triples/WS steganalysis scores, and Xilinx Vivado FPGA LUT/FF synthesis reports in Sections 4.1, 4.4–4.7) are experimental data outside formal proof scope.

## Upstream Declarations Reused

- `CslibFrontier.Crypto.Primitives.ByteString`: `Cslib.Crypto.Byte`, `Cslib.Crypto.FixedBytes`, `Cslib.Crypto.byteBitsBE`
- `CslibFrontier.Foundations.Data.BitString.List.Binary`: `Cslib.BitString.binaryWord`, `Cslib.BitString.binaryValue`, `Cslib.BitString.binaryValue_injective_of_length_eq`, `Cslib.BitString.length_binaryWord`
- `Cslib.Crypto.Protocols.PerfectSecrecy.{Encryption,Defs,Basic}`: `EncScheme`, `EncScheme.ofPure`, `EncScheme.PerfectlySecret`, `EncScheme.perfectlySecret_keySpace_ge`
- `Mathlib.Analysis.SpecialFunctions.{ExpDeriv,Log.Basic}`, `Mathlib.Analysis.Complex.ExponentialBounds`, `Mathlib.Data.Fintype.Card`

## Module Structure & Source Correspondence

| Module | Source Location (`main.tex`) | Key Declarations (`Papers.arxiv_2511_06573.*`) |
| :--- | :--- | :--- |
| `Defs.lean` | §3.1–§3.5, Tables 1–2 (`L219-363`) | `encodeSampleDigits`, `decodeSample`, `LIFParams`, `steganosnnLIFParams`, `spikePattern`, `chosenTimestamp`, `encryptDigit`, `keyIndex`, `candidatePositions`, `RGBAPixel`, `ditherChannel`, `embed2LSB`, `extract2LSB`, `embedPixel`, `extractPixel` |
| `AudioCoding.lean` | §3.2 (`L220`), Fig. 1 (`L167-170`), Ex. 2 (`L332`), §3.7 (`L402`) | `decodeSample_encodeSampleDigits`, `encodeSampleDigits_injective`, `encodeSampleDigits_decodeSample_of_canonical`, `example2_digit_encoding`, `doubleDabble16`, `doubleDabble16_correct`, `doubleDabble16_eq_encodeSampleDigits` |
| `LIFNeuron.lean` | §2 (`L127`), §3.2 (`L222-224`), Alg. 1 (`L228-261`), Table 1 (`L264-289`) | `LIFParams.hasDerivAt_membranePotential`, `LIFParams.membranePotential_lt_vTh_of_le_rheobase`, `LIFParams.spikeTime_strictAntiOn`, `LIFParams.lt_spikeCount_iff`, `LIFParams.spikeCount_monotone`, `LIFParams.exists_current_spikeCount_ge`, `steganosnn_algorithm1_hits_every_digit_level` |
| `SpikeCipher.lean` | Table 2 (`L292-312`), §3.3 (`L314-325`), Ex. 1 (`L317-322`), §3.5 (`L357-370`), Ex. 3 (`L364-370`) | `spikePattern_strictAnti_in_digit`, `spikePattern_timestamp_key_unique`, `encryptDigit_injective`, `mod_eight_remainder_collision`, `exists_injective_zero_preserving_pow2_iff`, `candidatePositions_spec`, `example1_digit6`, `example3_digit1_unique`, `section3_5_key_disambiguation_refuted`, `table2_no_key_selection_resolves_all_collisions`, `decodeDigitByRemainder_encryptDigit`, `decodeDigitWithQuotientKey_encrypt`, `digitEncScheme`, `digitEncScheme_not_perfectlySecret` |
| `StegoEmbedding.lean` | §3.4 (`L326-355`), Ex. 2–3 (`L331-370`), Table 3 (`L341-355`), Alg. 2–3 (`L377-430`), §4.2–§4.3 (`L441-449`) | `byteBitsBE_embed2LSB`, `extractPixel_embedPixel_dither`, `embed2LSB_dither_abs_le`, `embed2LSB_dither_bound_sharp_fpga`, `imageMSERGBA_le_of_pixel_bound`, `psnr_ge_of_mse_le`, `example2_24bit_stream`, `table3_and_example3_verified`, `table3_blue_channel_discrepancy`, `decryptAudioStream_embedAudioStream`, `embedAudioStream_mse_le`, `fullHD_capacity_arithmetic`, `end_to_end_nonvacuity_witness` |

## Formalization Notes

During formalization of `arXiv:2511.06573` (`main.tex`), four concrete mathematical and arithmetic clarifications arose, each recorded with a compiling proof under standard Lean axioms:

1. **Section 3.5 key-indexed candidate-set ambiguity on Table 2 (`main.tex:292-312`, `main.tex:358-362`)**:
   Section 3.5 states that for an extracted remainder `r`, candidate spike positions `{r, r+16, r+32, r+48} ∩ [0, 60]` are compared against the reference spike patterns and that *"if multiple matches exist, the pre-shared `KEY` resolves ambiguity by specifying the index of the correct spike."*
   While this uniquely identifies digits `{1, 3, 5, 7, 8, 9}` (including Example 3's digit `1`; see `matchesCandidateAndKey_unique_on_six_digits` and `example3_digit1_unique`), `section3_5_key_disambiguation_refuted` verifies that three digits in Table 2 still collide with a second distinct digit at the exact same `(remainder, KEY)` pair because their spikes at index `KEY` differ by `16`:
   - Digit `2` (`r = 7`, `KEY = 0`): `P₂[0] = 39` collides with `P₅[0] = 23` (`39 ≡ 23 ≡ 7 (mod 16)`).
   - Digit `4` (`r = 5`, `KEY = 1`): `P₄[1] = 37` collides with `P₉[1] = 21` (`37 ≡ 21 ≡ 5 (mod 16)`).
   - Digit `6` (`r = 12`, `KEY = 3`): `P₆[3] = 44` collides with `P₄[3] = 60` (`44 ≡ 60 ≡ 12 (mod 16)`).

   Furthermore, `table2_no_key_selection_resolves_all_collisions` proves that for *any* index selection on Table 2's spike patterns inducing pairwise-distinct modulo-16 remainders across digits `1..9`, digit `2` is forced to `(r = 7, k = 0)` and collides with digit `5`. Two lossless decoders resolve this completely:
   - **Remainder-map decoding** (`decodeDigitByRemainder`, `decodeDigitByRemainder_encryptDigit`): directly inverts Table 2's injective remainder map (`encryptDigit_injective`), matching `Key_and_Map.py`'s exported digit–remainder JSON map in Algorithm 2 (`main.tex:387`).
   - **Quotient-augmented `(r, KEY, q)` decoding** (`decodeDigitWithQuotientKey`, `decodeDigitWithQuotientKey_encrypt`): supplies the 2-bit quotient `q = chosenTimestamp d / 16 ∈ Fin 4` so `t = r + 16 · q` is recovered exactly before lookup, which is globally unambiguous (`spikePattern_timestamp_key_unique`, explained analytically by `LIFParams.spikeTime_strictAntiOn`).

2. **Table 3 Blue-channel arithmetic (`main.tex:351`)**:
   In Table 3, the Blue channel begins at `75` (`01001011₂`), becomes `76` (`01001100₂`) after adding dithering noise `+1`, and replaces its two LSBs with `10`. Replacing the two LSBs of `76` (`01001100₂`) with `10` yields `78` (`01001110₂`), whereas the printed entry `74` (`01001010₂`) equals the result of replacing the two LSBs of the pre-noise value `75` (`table3_blue_channel_discrepancy`). Both `78` and `74` carry identical 2-LSB payload `10`, so Example 3's extraction `(0, 11)` is unaffected (`table3_and_example3_verified`).

3. **Section 4.2 Full-HD stereo audio duration (`main.tex:444-445`)**:
   At 8 hidden bits (1 byte) per pixel, a `1920 × 1080` cover image provides `2,073,600` bytes (`≈ 2.07 MB`). Under SteganoSNN's encoding of one 16-bit audio channel sample into 6 four-bit nibbles = `3` pixels (`6` pixels per stereo frame, `main.tex:329`), this holds `345,600` stereo frames, which at `48 kHz` equals exactly `7.2` seconds — still comfortably accommodating the paper's 6-second test clip (`1,728,000 ≤ 2,073,600` pixels). The quoted ~11 s (`10.8` s) figure corresponds to the raw `2`-byte/channel-sample (`192,000` bytes/s) PCM bit rate before the `16 → 24` bit decimal-nibble expansion (`fullHD_capacity_arithmetic`).

4. **Channel boundary clamping during dithering (`main.tex:327`, `341-355`, `448`)**:
   Additive channel dithering (`ditherChannel`) is modeled with clamping to `[0, 255]` (`min (c + δ) 255`) so all channel values remain valid 8-bit unsigned bytes (`Cslib.Crypto.Byte`). This agrees identically with Table 3 (where `253 + 1 = 254 ≤ 255`) and preserves the sharp distortion bound `|c' - c| ≤ d + 3` (`embed2LSB_dither_abs_le`).
