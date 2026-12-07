# Formalization of *Image Encryption Scheme Based on Hyper-Chaotic Map and Self-Adaptive Diffusion*

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, cryptographic algorithms,
statistical metrics, and structural properties of Yiqi Tang, *"Image Encryption Scheme Based on
Hyper-Chaotic Map and Self-Adaptive Diffusion"* (`arXiv:2509.06754v3`), proved entirely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Image Encryption Scheme Based on Hyper-Chaotic Map and Self-Adaptive Diffusion*
- **Author(s)**: Yiqi Tang
- **Copyright**: Copyright © 2025 Yiqi Tang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.06754v3 (`arXiv:2509.06754v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes the mathematical constructions and provable claims of `arXiv:2509.06754v3`
under standard Lean axioms:

1. **Benchmark functions & 2D-RA hyper-chaotic map (Section 2)**: the `n`-D and 2D Rastrigin and
   Ackley functions (Eqs. (1)–(4)), the 2D-RA map modulo `1` (Eq. (5)), `[0, 1)` orbit and
   interleaved chaotic sequence invariance, explicit Fréchet derivative and `2 × 2` Jacobian
   matrix away from `(0, 0)` (Eqs. (6)–(7)), non-differentiability cusp at the origin, quantitative
   local expansion lower bounds at `(1/2, 1/2)` and `(1/4, 1/4)`, and formal properties of the
   Section 2.2 chaos indicators (Eqs. (8)–(16)).
2. **Self-adaptive diffusion & chaotic optimization (Section 3)**: the row-major predecessor
   spanning tree (Section 3.1.1), single-step radial placement and frequency-sorted bijection
   (Section 3.1.2), the chaotic-sequence initialization theorem proving that `[0, 1)` initial
   weights preserve all strict integer-count inequalities and alter only equal-count tie-breaking
   (Section 3.2), two-sided lossless reversibility, and constant-image histogram balance and exact
   uniformity.
3. **SHA-256 key generation, confusion, encryption/decryption & RGB extension (Sections 4 & 7)**:
   key derivation using upstream FIPS 180-4 SHA-256 (`Cslib.Crypto.SHA2.sha256`), 8-segment 32-bit
   XOR parameter bounds (with counterexample and sharp repair for `main.tex:289`), unique
   stable-ranking confusion (`Tuple.sort`), exact histogram invariance, two-sided lossless
   encryption/decryption, packaging as a `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme`, and
   channel-wise RGB reversibility.
4. **Statistical metrics & limitations (Sections 5 & 6.2)**: Pearson correlation coefficient
   bounds and affine invariance (Eqs. (17)–(20)), NPCR bounds, metric properties, and confusion
   invariance (Eqs. (21)–(22)), Shannon information entropy via `Cslib.Probability.PMF.entropy`
   (8-bit upper bound `8`, exact attainment of `8` on encrypted constant images with `256 ∣ M * N`),
   exact collapse of the extreme `(0, L - 1)` chessboard image to entropy `0` (Section 6.2.2), and
   single-pixel cropping error propagation to undamaged neighbors (Section 6.2.1).

Empirical numerical simulations, plots, and benchmark comparison tables (Figures 1–19 and
Tables 1–3 in Sections 2.2, 5.1–5.5, and 6.1) are experimental evaluations outside formal deductive
scope.

## Module Structure

- `Papers/arxiv_2509_06754.lean` — root re-export module (`Papers.arxiv_2509_06754`).
- `Papers/arxiv_2509_06754/Defs.lean` — image carriers (`Image`, `GrayImage`, `RGBImage`),
  Rastrigin/Ackley/2D-RA definitions, diffusion prefix operators, SHA-256 key derivation, and
  confusion/encryption/RGB definitions.
- `Papers/arxiv_2509_06754/ChaoticMap.lean` — Section 2 analysis of Rastrigin, Ackley, 2D-RA
  invariance, exact Jacobian/Fréchet derivative, origin cusp, expansion bounds, and Section 2.2
  chaos indicators.
- `Papers/arxiv_2509_06754/Diffusion.lean` — Section 3 and Section 6.2 analysis of self-adaptive
  diffusion, chaotic-initialization invariance, two-sided invertibility, constant-image histogram
  balance/uniformity, chessboard collapse, and cropping propagation.
- `Papers/arxiv_2509_06754/Encryption.lean` — Section 4 and Section 7 analysis of SHA-256 key
  parameter ranges, confusion ranking uniqueness, full lossless encryption/decryption, `Cslib`
  `EncScheme` instantiation, RGB reversibility, and `16 × 16` non-vacuity witness.
- `Papers/arxiv_2509_06754/Metrics.lean` — Section 5 analysis of correlation coefficient, NPCR,
  and Shannon information entropy (`Cslib.Probability.PMF.entropy`).

### Upstream Library Reuse

- `CslibFrontier.Crypto.Primitives.ByteString` (`Cslib.Crypto.Byte`, `Cslib.Crypto.FixedBytes`)
- `CslibFrontier.Crypto.Primitives.Hash.SHA2` (`Cslib.Crypto.SHA2.sha256`, `Word32`)
- `Cslib.Crypto.Protocols.PerfectSecrecy.Encryption` (`EncScheme`, `EncScheme.ofPure`)
- `Cslib.Probability.PMF` & `CslibFrontier.Probability.PMF.Map` (`uniformOfFintype`,
  `uniformOfFintype_map_equiv`, `uniformOfFintype_map_apply`)
- `CslibFrontier.Probability.Entropy` (`Cslib.Probability.PMF.entropy`, `entropy_nonneg`,
  `entropy_pure`, `entropy_uniform`, `entropy_le_log_card`)
- `Mathlib.Data.Fin.Tuple.Sort` (`Tuple.sort`, `Tuple.monotone_sort`, `Tuple.isStable_sort`,
  `Tuple.unique_monotone`, `Tuple.eq_sort_iff`)

## Main Formalized Results

| Source section (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| §2.1.1 Eqs. (1)–(4) (Rastrigin & Ackley) | `rastrigin_fin2`, `rastrigin_nonneg`, `rastrigin_eq_zero_iff`, `ackley_fin2`, `ackley_nonneg`, `ackley_eq_zero_iff` |
| §2.1.2 Eq. (5) (2D-RA map & sequence) | `raMap_mem_Ico`, `raOrbit_mem_Ico`, `raSequence_nonneg`, `raSequence_lt_one` |
| §2.2.3 Eqs. (6)–(7) (Jacobian & expansion) | `hasFDerivAt_raUnwrapped`, `hasFDerivAt_raMap`, `not_differentiableAt_raUnwrappedX_origin`, `raJacobian_half_00_gt`, `raJacobian_quarter_trace_gt` |
| §2.2.3–§2.2.7 Eqs. (8)–(16) (Chaos metrics) | `lyapunovApprox_pos`, `test01MSD_nonneg`, `correlationIntegralPaper_le_two`, `correlationIntegralPaper_eq_two_mul_unordered`, `kolmogorovEntropyApprox_eq` |
| §3.1.1 (Diffusion order) | `predIdx_coords_col_pos`, `predIdx_coords_col_zero`, `predIdx_coordSum_succ` |
| §3.1.2 (Adaptive diffusion step) | `radialKey_injective`, `radialOrder_zero`, `diffusionStepPerm_at_pred`, `diffusionStepPerm_weight_le_of_dist_lt`, `freqOrder_tie_break` |
| §3.2 (Chaotic initialization optimization) | `freqOrder_chaotic_preserves_strict_count_order`, `count_comp_freqOrder_chaotic_eq`, `diffusionStepPerm_at_pred_min_count` |
| §3.1 (Constant-image histogram uniformity) | `adaptiveDiffuse_constImage_balanced`, `adaptiveDiffuse_constImage_uniform_of_dvd`, `encryptWithKey_constImage_uniform_of_dvd` |
| §4.2 (SHA-256 key parameter bounds) | `deriveKeyParams_alpha_le`, `deriveKeyParams_beta_le`, `deriveKeyParams_xInit_mem_Ioc`, `deriveKeyParams_yInit_mem_Ioc`, `deriveKeyParams_alpha_exceeds_paper_bound`, `deriveKeyParams_beta_exceeds_paper_bound` |
| §4.4 (Confusion ranking & invariance) | `rankingPerm_lt_of_lt`, `rankingPerm_tie_break`, `rankingPerm_unique`, `unconfuse_confuse`, `confuse_unconfuse`, `imageHistogram_confuse` |
| §4.5 & §7 (Lossless decryption & RGB) | `decryptWithKey_encryptWithKey`, `encryptWithKey_decryptWithKey`, `decryptImage_encryptImage`, `imageEncScheme`, `uniformImageEncScheme`, `decryptRGBWithKey_encryptRGBWithKey` |
| §5.3 Eqs. (17)–(20) (Correlation coeff.) | `abs_sampleCov_le`, `abs_correlationCoeff_le_one`, `correlationCoeff_symm`, `correlationCoeff_self`, `correlationCoeff_affine_left` |
| §5.4 Eqs. (21)–(22) (NPCR) | `npcr_mem_Icc`, `npcr_eq_zero_iff`, `npcr_eq_hundred_iff`, `npcr_symm`, `npcr_triangle`, `npcr_confuse` |
| §5.5 (Information entropy) | `imageEntropy_nonneg`, `imageEntropy_gray_le_eight`, `imageEntropy_confuse`, `imageEntropy_eq_eight_of_uniform`, `imageEntropy_encryptWithKey_constImage` |
| §6.2.1–§6.2.2 (Cropping & chessboard) | `adaptiveUndiffuse_crop_origin_propagates`, `adaptiveDiffuse_chessboardImage`, `encryptWithKey_chessboardImage`, `imageEntropy_encryptWithKey_chessboard` |

## Formalization Notes

- **32-bit XOR key parameter range (`main.tex:289`, `arXiv:2509.06754v3`)**: Section 4.2 states
  that after splitting the 256-bit SHA-256 key into eight 32-bit segments and computing
  `α = α₁ xor α₂` and `β = β₁ xor β₂`, the resulting decimal integers lie in `[0, 4278181887]`.
  For general 32-bit unsigned words, bitwise XOR spans `[0, 2^32 - 1] = [0, 4294967295]`, which
  strictly exceeds `4278181887`. The explicit 256-bit keys `Papers.arxiv_2509_06754.maxAlphaKey`
  and `Papers.arxiv_2509_06754.maxBetaKey` witness
  `Papers.arxiv_2509_06754.deriveKeyParams_alpha_exceeds_paper_bound` and
  `Papers.arxiv_2509_06754.deriveKeyParams_beta_exceeds_paper_bound` (`4294967295 > 4278181887`),
  and `deriveKeyParams_alpha_le` / `deriveKeyParams_beta_le` prove the sharp upper bound
  `2^32 - 1`. The paper's stated `(0, 1]` range for `x_init` and `y_init` holds verbatim
  (`deriveKeyParams_xInit_mem_Ioc`, `deriveKeyParams_yInit_mem_Ioc`).
- **Radial tie-breaking parameterization (`main.tex:240-242`, `arXiv:2509.06754v3`)**: Since the
  figure files illustrating equidistant left/right placement (`pictures/figure8`, `pictures/figure9`)
  are absent from the staged TeX source, `radialKey` and `radialOrder` are parameterized by
  `leftFirst : Bool`, and every diffusion, uniformity, reversibility, cropping, and chessboard
  theorem is proved uniformly for both conventions.
- **Origin cusp of the 2D-RA Jacobian (`main.tex:89, 129-133`, `arXiv:2509.06754v3`)**: Because
  `raUnwrappedX` contains `√(0.5 x² + 0.5 y²)`, the Jacobian `raJacobian` equals the Fréchet
  derivative away from `(0, 0)` (and away from integer jumps of `mod 1`; `hasFDerivAt_raUnwrapped`,
  `hasFDerivAt_raMap`), whereas at the origin `x ↦ raUnwrappedX α β bias x 0` is not differentiable
  whenever `α + bias ≠ 0` (`not_differentiableAt_raUnwrappedX_origin`).
- **Ordered-pair factor in Eq. (13) (`main.tex:185`, `arXiv:2509.06754v3`)**: Equation (13) writes
  `(2 / (N(N-1))) ∑_{i=1}^N ∑_{j=1, j ≠ i}^N H(R - |series[i] - series[j]|)`. Because every
  unordered pair `{i, j}` (`i ≠ j`) is summed twice while keeping the factor `2 / (N(N-1))`, the
  literal expression equals twice the standard unordered-pair correlation integral
  (`correlationIntegralPaper_eq_two_mul_unordered`) and achieves `2` for sufficiently large `R`
  (`correlationIntegralPaper_le_two`, `correlationIntegralPaper_eq_two_of_diam_le`).
