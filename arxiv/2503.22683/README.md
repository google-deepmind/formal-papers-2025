# Lean 4 Formalization of `arXiv:2503.22683`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Novel Chaos-Based Cryptographic Scrambling Technique to Secure Medical Images*
- **Author(s)**: Chandra Sekhar Sanaboina
- **Copyright**: Copyright © 2025 Chandra Sekhar Sanaboina (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.22683 (`arXiv:2503.22683v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes the mathematical constructions, algorithms, dynamical systems,
cryptographic properties, and evaluation metrics of Chandra Sekhar Sanaboina, *A Novel
Chaos-Based Cryptographic Scrambling Technique to Secure Medical Images* (`arXiv:2503.22683`,
`cs.CR`) in Lean 4 (`v4.36.0`). All theorems are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`.

The formalization covers:

1. **Two 2D discrete dynamical maps** (Section III, Equations (1)–(2)): exact fixed-point
   classifications, Fréchet derivatives and Jacobian matrices, local hyperbolic instability and
   positive Lyapunov growth for Map 1, stability boundary and escape-basin divergence for Map 2,
   and decoupling of the sequential Gauss–Seidel variant of Map 2.
2. **Encryption and decryption pipelines** (Section III, Equations (3)–(8), Algorithms 1 and 2):
   exact lossless invertibility for arbitrary re-permutation round counts `k` (specializing to
   `k = 3`, i.e., `4` total permutations), integration with upstream
   `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme` and `Cslib.Crypto.Cipher`, exact single-round
   affine normal form (`encrypt_eq_perm_xor`), differential and chosen-plaintext cryptanalysis,
   and a positive information-theoretic perfect-secrecy theorem for fresh one-time uniform masks.
3. **Statistical and image-quality metrics** (Section IV, Equations (9)–(10), Tables 1–3):
   pixel histogram conservation, permutation invariance, uniform expected histogram under one-time
   masking, sharp MSE bounds, closed-form expected MSE against uniform ciphertexts, extended-real
   PSNR properties, strict antitonicity of PSNR in MSE, certified numerical bounds matching
   Table 1, and a concrete non-degenerate `2 × 2` intended-domain witness under the paper's seed.

Empirical Python/Colab simulation figures (Figures 1–9) are experimental evaluations outside
theorem-proving scope; four mathematical discrepancies identified in the preprint's analytical
claims are formally verified and recorded in `## Formalization Notes` below.

## Module Structure & Source Correspondence

| Source item (`arXiv:2503.22683`) | Lean declaration(s) (`Papers.arxiv_2503_22683.*`) | Module |
| :--- | :--- | :--- |
| Grayscale `H × W` image, column-major split/reshape (Section III, Algorithm 1) | `GrayImage`, `flattenColEquiv`, `flattenSplitEquiv`, `splitHalf`, `joinHalf`, `joinHalf_splitHalf`, `splitHalf_joinHalf` | `Defs` |
| Map 1, Equation (1) (Section III) | `map1Step`, `map1Orbit`, `map1Step_fst_abs_le_two`, `map1Step_snd_sub_abs_lt`, `map1Step_fixedPoint_iff_exists_int`, `hasFDerivAt_map1Step`, `map1_fixedPoint_exponential_growth`, `paper_map1_fixedPoint_hyperbolic_repeller` | `Defs`, `ChaoticMaps` |
| Map 2, Equation (2) & parameters (Section III; Section IV) | `map2Step`, `map2Orbit`, `map2SeqStep`, `map2Step_fixedPoint_iff_of_pos`, `hasFDerivAt_map2Step`, `map2_pos_fixedPoint_unstable`, `map2_neg_fixedPoint_det_pow_four`, `map2Orbit_tendsto_atTop_of_escape`, `paper_map2_orbit_tendsto_atTop`, `paper_map2_orbit_unbounded`, `map2SeqOrbit_fst_eq` | `Defs`, `ChaoticMaps` |
| Byte quantization, Equation (3) (Section III, Algorithm 1) | `quantizeByte`, `quantizeByte_toNat`, `quantizeByte_toNat_lt`, `quantizeByte_toNat_le` | `Defs`, `Cipher` |
| Chaotic key derivation (Section III, Equations (3), (5); Section IV) | `ChaoticSeed`, `paperChaoticSeed`, `ScrambleKey`, `chaoticPerm`, `monotone_comp_chaoticPerm`, `deriveKey` | `Defs` |
| Algorithm 1 & Algorithm 2, Equations (4)–(8) (Section III) | `diffuse`, `permuteVec`, `invPermuteVec`, `repermuteVec`, `invRepermuteVec`, `encrypt`, `decrypt`, `encrypt4`, `decrypt4`, `decrypt_encrypt`, `encrypt_decrypt`, `encryptEquiv`, `scrambleEncScheme`, `scrambleCipher`, `scrambleCipher_correct` | `Defs`, `Cipher` |
| Affine collapse & avalanche analysis (Section III, Permutation Process & Algorithm 1) | `effectivePerm`, `effectiveMask`, `encrypt_eq_perm_xor`, `encrypt_hammingDist_eq`, `encrypt_single_pixel_change`, `encrypt_bitHammingDist_eq` | `Cipher` |
| Multi-image key reuse vs. one-time secrecy (Section V, Conclusion) | `encrypt_xor_encrypt`, `cpaDecrypt`, `chosen_plaintext_full_recovery`, `twoImageScheme`, `twoImageScheme_not_perfectlySecret`, `oneTimeUniformScheme`, `oneTimeUniformScheme_ciphertextDist_eq_uniform`, `oneTimeUniformScheme_perfectlySecret` | `Cipher` |
| Histogram analysis (Section IV, Histogram Analysis) | `histogram`, `sum_histogram`, `histogram_comp_perm`, `histogram_xor_const`, `sum_histogram_uniform_mask` | `Defs`, `Metrics` |
| MSE, Equation (9), Tables 1–2 (Section IV) | `mse`, `mse_nonneg`, `mse_symm`, `mse_eq_zero_iff`, `mse_le_max`, `mse_zero_all255`, `mse_comp_perm`, `mse_decrypt_encrypt`, `mse_expected_uniform`, `mse_expected_uniform_zero_image` | `Defs`, `Metrics` |
| PSNR, Equation (10), Tables 1 & 3 (Section IV) | `psnr`, `psnr_nonneg`, `psnr_symm`, `psnr_eq_top_iff`, `psnr_decrypt_encrypt`, `psnr_strictAnti_of_mse_lt`, `table1_psnr_bounds`, `concrete_medical_patch_witness` | `Defs`, `Metrics` |

## Upstream Reuse

This formalization directly builds on:

- **`Cslib`**: `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`, `EncScheme.ofPure`,
  `EncScheme.PerfectlySecret`, `EncScheme.perfectlySecret_iff_ciphertextIndist`, and
  `Cslib.Probability.PMF.uniformOfFintype_map_equiv`.
- **`CslibFrontier`**: `Cslib.Crypto.Cipher`, `Cslib.Crypto.Cipher.Correct`, and
  `Cslib.ProbComp.eval_pure`.
- **`TauCeti`**: `Real.hasDerivAt_tanh` from `TauCeti.Analysis.SpecialFunctions.Hyperbolic`.
- **`Mathlib`**: `Tuple.sort`, `hammingDist`, `Real.logb`, `EReal`, `HasFDerivAt`,
  `finProdFinEquiv`, `finSumFinEquiv`, and `Matrix.det`/`Matrix.trace`.

## Formalization Notes

1. **Map 2 escape divergence at the stated parameters (Section III, Equation (2); Section IV)**:
   Under the simultaneous recurrence of Equation (2),
   `x_{n+1} = x_n + y_n^2 - a r`, `y_{n+1} = b x_n^2`,
   evaluated at the Section IV parameters `a = 0.5`, `b = 0.3`, `r = 2.35` and initial state
   `(x_0, y_0) = (0.1, 0.1)` (`paperChaoticSeed`), the 5th iterate satisfies `x_5 ≥ 7` and
   `y_5 ≥ 7/5` (`paper_map2_step5_enters_escape`), entering an invariant escape basin in which
   both coordinates diverge to `+∞` (`paper_map2_orbit_tendsto_atTop`,
   `paper_map2_orbit_unbounded`). Thus the literal simultaneous Equation (2) does not remain
   within a bounded chaotic attractor at those parameters. By contrast, a sequential
   (Gauss–Seidel) update substituting `y_{n+1} = b x_n^2` before updating `x_{n+1}` decouples
   into the 1D quartic iteration `x_{n+1} = x_n + b^2 x_n^4 - a r` (`map2SeqOrbit_fst_eq`).

2. **Single-round affine collapse and lack of single-pixel avalanche (Section III, Permutation Process & Algorithm 1)**:
   Section III (Permutation Process) states that modifying a single pixel produces far-reaching changes
   across the remaining pixels of the image. For Algorithm 1 as specified (Equations (4)–(6)),
   every permutation stage and split swap distributes over bitwise XOR, collapsing the entire
   `k`-round pipeline into a single global permutation `effectivePerm` followed by a single
   pointwise XOR mask `effectiveMask` (`encrypt_eq_perm_xor`). Consequently, Algorithm 1
   preserves both pixel-level and bit-level Hamming distances identically
   (`encrypt_hammingDist_eq`, `encrypt_bitHammingDist_eq`): changing one plaintext pixel alters
   exactly one ciphertext pixel (`encrypt_single_pixel_change`, illustrated on a `2 × 2` patch
   in `concrete_medical_patch_witness`).

3. **Key reuse across multiple images vs. one-time perfect secrecy (Section V, Conclusion)**:
   Section V (Conclusion) claims that the scheme avoids one-time-key limitations and can
   securely encrypt many images with a single key. Because the affine normal form yields
   `encrypt hHW key P₁ ⊕ encrypt hHW key P₂ = (P₁ ⊕ P₂) ∘ effectivePerm` (`encrypt_xor_encrypt`),
   reusing one key across two images fails `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme.PerfectlySecret`
   for every key distribution (`twoImageScheme_not_perfectlySecret`), and an adversary querying
   the all-zero image together with single-pixel unit probes recovers every arbitrary ciphertext
   under that key (`chosen_plaintext_full_recovery`). Conversely, when fresh uniform second-stage
   XOR masks are drawn once per image (`oneTimeUniformScheme`), the scheme achieves
   `EncScheme.PerfectlySecret` (`oneTimeUniformScheme_perfectlySecret`) and an exact uniform
   expected histogram (`sum_histogram_uniform_mask`).

4. **MSE/PSNR monotonicity and Section IV table/prose conventions (Section IV, Equations (9)–(10), Tables 1–3)**:
   Under Equation (10) with `R = 255` valued in `EReal` (`psnr`), PSNR is strictly decreasing
   in positive MSE (`psnr_strictAnti_of_mse_lt`) and equals `⊤` (`∞`) if and only if the two
   images coincide (`psnr_eq_top_iff`, `psnr_decrypt_encrypt`). This clarifies clerical reversals
   in Section IV (MSE and PSNR discussion), where higher encrypted MSE (`20511.98` vs. `17296.24`)
   corresponds to lower encrypted PSNR (`5.01 dB` vs. `5.75 dB`), as well as Table 3's column
   heading, whose numerical values match Equation (10) applied to the encrypted
   MSE entries of Table 2 (`table1_psnr_bounds`), whereas decrypted PSNR is `∞` (Table 1).

5. **Quantization and permutation conventions (Section III, Equations (3) and (5))**:
   Equation (3) (`mod(round(10^{12} z), 256)`) is formalized using Euclidean integer remainder
   modulo `256` into `BitVec 8` (`quantizeByte_toNat`), ensuring well-defined bytes in `[0, 255]`
   for all `z ∈ ℝ`. Real-valued chaotic sequences are converted to index permutations via
   Mathlib's canonical stable argsort bijection `Tuple.sort` (`chaoticPerm`), ensuring bijective
   permutations even when ties occur.
