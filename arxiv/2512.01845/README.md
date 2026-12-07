# JPEGs Just Got Snipped: Croppable Signatures Against Deepfake Images

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Pericle Perazzo, Massimiliano Mattei, Giuseppe Anastasi, Marco Avvenuti, Gianluca Dini, Giuseppe Lettieri, and Carlo Vallati, *"JPEGs Just Got Snipped: Croppable Signatures Against Deepfake Images"* (`arXiv:2512.01845v1`, IEEE IJCNN 2025, DOI: `10.1109/IJCNN64981.2025.11227387`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *JPEGs Just Got Snipped: Croppable Signatures Against Deepfake Images*
- **Author(s)**: Pericle Perazzo, Massimiliano Mattei, Giuseppe Anastasi, Marco Avvenuti, Gianluca Dini, Giuseppe Lettieri, Carlo Vallati
- **Copyright**: Copyright © 2025 Pericle Perazzo, Massimiliano Mattei, Giuseppe Anastasi, Marco Avvenuti, Gianluca Dini, Giuseppe Lettieri, Carlo Vallati (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.01845 (`arXiv:2512.01845v1`); DOI: https://doi.org/10.1109/IJCNN64981.2025.11227387
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization Code License**: Apache License 2.0 (`Apache-2.0`, https://www.apache.org/licenses/LICENSE-2.0)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Upstream Foundations

The paper introduces a pairing-based croppable signature scheme for JPEG images that reduces cropped signature size from $\mathcal{O}(h w)$ (linear in the number of retained image blocks, as in Johnson et al.) to $\mathcal{O}(1)$ by combining a generic base signature on an authenticated ephemeral public key with Boneh–Lynn–Shacham (BLS) aggregate block signatures, and analyzes its integration with JPEG differential DC coding and block-granularity coarsening.

All definitions and theorems live in `namespace Papers.arxiv_2512_01845` and build directly on canonical `Mathlib` and `CslibFrontier` carriers:
- Pairing groups: `Cslib.Crypto.PairingGroupFamily`, `Cslib.Crypto.PrimeOrderGroupFamily`, and `Cslib.Crypto.PairingGroupFamily.pair_right_generator_injective`
- Hardness assumptions: `Cslib.Crypto.coCdhExperiment`, `Cslib.Crypto.coCdhAdvantage`, `Cslib.Crypto.coCdhExperiment_self`, and `Cslib.Crypto.cdhAdvantage`
- Generic signature schemes & random-oracle games: `Cslib.Crypto.Signature.Scheme`, `Cslib.Crypto.Signature.Forger`, `Cslib.Crypto.Signature.Scheme.eufCmaExperiment`, `Cslib.Crypto.Protocols.ROMSignature.oracle`, `Cslib.Crypto.Game.succProbability`, `Cslib.OracleComp.toOuterMeasure_bad_choose_two_of_isCostBounded`
- Asymptotic cryptography & framed encodings: `Cslib.Crypto.Negligible`, `Cslib.PolynomiallyBounded`, `Turing.MultiTapeTM.encPair`, `Turing.MultiTapeTM.encNat`, `Turing.MultiTapeTM.encBits`

## Module Layout

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2512_01845.lean` | Root umbrella re-exporting all submodules |
| `Papers/arxiv_2512_01845/Defs.lean` | `ImageGrid`, 1-based `CropRect` + composition, injective framed `encodeBlockMsg` / `encodeHeaderMsg`, `FullSignature`, `CroppedSignature`, `JohnsonCroppedSignature`, fixed-oracle and ROM `Sign`/`Crop`/`Verify`, `CroppedForgeryCandidate`, `IsValidCropOf`, `IsFreshCroppedForgery` |
| `Papers/arxiv_2512_01845/Correctness.lean` | Block-message distinctness, additive & multiplicative-`G_T` verification correctness, ROM completeness (`romVerify_romSign_crop`), sequential cropping, aggregated signature uniqueness, `O(1)` cropped vs. `O(h * w)` full bit-length bounds, and strict advantage over Johnson et al. |
| `Papers/arxiv_2512_01845/JpegIntegration.lean` | Horizontal differential DC encoding/decoding (`diffEncode`, `diffDecode`), cropping-invariance breakdown under nonzero preceding DC coefficients, and granularity-`g` macro-block coarsening (`g²` reduction vs. strict cropping-precision loss) |
| `Papers/arxiv_2512_01845/SecurityGame.lean` | Adaptive croppable EUF-CMA game (`croppableEufCmaGame`), three-event union bound, base-signature header-forgery reduction (`baseSignatureForger`, `succProbability_headerForgery_le`), ephemeral-key birthday collision bound (`succProbability_ephemeralCollision_le`), and single-block tamper extraction (`singleBlockTamper_extracts_bls_sig`) |
| `Papers/arxiv_2512_01845/CoCDHSim.lean` | Online Co-CDH simulation table, invariants (`TableWf`, `SimInv`), exact projection onto `ROMSignature.oracle`, and identical-until-abort coupling (`realCoCdh_eq_idealSim_of_not_aborted`) |
| `Papers/arxiv_2512_01845/Security.lean` | Explicit Co-CDH reduction (`coCdhReduction`, `succProbability_freshBlockForgery_le`), combined concrete EUF-CMA bound (`succProbability_croppableEufCmaGame_le`), symmetric-pairing CDH corollary (`cdhReduction`, `succProbability_croppableEufCmaGame_le_cdh`), and asymptotic security (`negligible_croppableEufCmaGame`) |
| `Papers/arxiv_2512_01845/Witnesses.lean` | Concrete symmetric prime-order `PairingGroupFamily` on `ZMod 7` (`modSevenPairingGroupFamily`) and unconditional non-degenerate joint-hypothesis non-vacuity witnesses |

## Source-to-Lean Correspondence

The source paper states its definitions, equations, and security/efficiency claims in prose and displayed equations inside Sections 3 and 4 (`main.tex`, `arXiv:2512.01845v1`; Section 5 contains empirical C++ file-size benchmarks).

| Source Location (`main.tex`) | Mathematical Content | Lean Declaration(s) (`Papers.arxiv_2512_01845.*`) |
| :--- | :--- | :--- |
| §3, lines 146–182 (Eq. 1) | Pairing groups, block image matrix $[x_{ij}]_{1 \le i \le h,\, 1 \le j \le w}$, framed block/header encoding | `ImageGrid`, `CropRect`, `cropMatrix`, `encodeBlockMsg`, `encodeHeaderMsg`, `encodeBlockMsg_injective`, `encodeHeaderMsg_injective` |
| §3, lines 196–216 (Eq. 2–3) | `Sign` algorithm ($k \in \mathbb{Z}_r^*$, $\mathit{pk} = k P_2$, $S_{ij} = k H(i \mid j \mid x_{ij})$, $S' = \mathrm{Sign}_K(w \mid h \mid \mathit{pk})$) and distinctness of signed block messages | `FullSignature`, `signWithOracle`, `romSignBlocks`, `romSign`, `imageBlockMessages_nodup`, `imageBlockMsg_injective` |
| §3, lines 217–232 (Eq. 4) | `Crop` algorithm ($S'' = \sum_{i_1 \le i \le i_2,\, j_1 \le j \le j_2} S_{ij}$) and sequential sub-cropping | `CroppedSignature`, `cropFullSignature`, `CropRect.compose`, `cropFullSignature_compose`, `verifyWithOracle_sequential_crop` |
| §3, lines 233–238 (Eq. 5) | `Verify` algorithm and completeness (additive & multiplicative $G_T$, fixed oracle & full ROM) | `verifyPairingWithOracle`, `verifyWithOracle`, `verifyPairingWithOracleMul`, `verifyWithOracleMul`, `romVerify`, `verifyWithOracle_cropFullSignature`, `verifyWithOracleMul_cropFullSignature`, `romVerify_romSign_crop`, `aggBlockSig_unique`, `singleBlock_verifyPairing_iff_bls` |
| §3, lines 40, 77, 120–123, 231–232, 296–299 | Constant $\mathcal{O}(1)$ cropped signature vs. linear $\mathcal{O}(hw)$ full signature and Johnson et al. linear cropped signature | `JohnsonCroppedSignature`, `johnsonCrop`, `fullSigBlockCount_eq`, `croppedSigBlockCount_eq_one`, `johnsonCroppedBlockCount_eq`, `croppedSig_strictly_fewer_blockSigs_than_johnson`, `encodedCroppedSigBitLength_le_const`, `encodedFullSigBitLength_le_linear` |
| §3, lines 39, 76, 200–206, 240–241 | Adaptive croppable EUF-CMA security in the ROM: reduction to base-signature EUF-CMA, ephemeral-key uniqueness, and Co-CDH / symmetric-pairing CDH (concrete and asymptotic) | `CroppableForger`, `CroppableForger.CallBounded`, `croppableEufCmaGame`, `baseSignatureForger`, `succProbability_headerForgery_le`, `succProbability_ephemeralCollision_le`, `singleBlockTamper_extracts_bls_sig`, `coCdhReduction`, `succProbability_freshBlockForgery_le`, `succProbability_croppableEufCmaGame_le`, `cdhReduction`, `succProbability_croppableEufCmaGame_le_cdh`, `negligible_croppableEufCmaGame` |
| §4, lines 246–284 | JPEG horizontal differential DC encoding breaks cropping invariance whenever the preceding column has nonzero DC | `diffEncode`, `diffDecode`, `diffDecode_diffEncode`, `diffEncode_crop_leftmost_eq_iff`, `diffEncode_crop_ne_of_preceding_ne_zero` |
| §4, lines 285–289 | Block granularity $g$ ($8g \times 8g$ macro-blocks): $g^2$ full-signature reduction vs. strict cropping-precision loss for $g \ge 2$ | `macroBlockPixelSide`, `macroBlockPixelSide_examples`, `coarsenImage`, `coarsenImage_blockCount`, `coarsenImage_blockCount_strict_lt`, `CropRect.scale`, `cropMatrix_coarsenImage`, `CropRect.IsGranularityAligned`, `CropRect.scale_isGranularityAligned`, `exists_unaligned_cropRect` |
| Non-vacuity | Unconditional concrete witnesses on `ZMod 7`, a `3 × 4` image, `2 × 2` crop, and a nontrivial `CallBounded` forger | `modSevenPairingGroupFamily`, `witnessBaseScheme`, `witnessForger`, `nonvacuity_correctness_and_size_witness`, `nonvacuity_jpeg_integration_witness`, `nonvacuity_security_witness` |

## Scope & Modeling Notes

- **Framed tuple concatenation (`|`)**: Concatenation in `i | j | x_{ij}` and `w | h | pk` (`main.tex:199, 211`) is instantiated via canonical prefix-free `Turing.MultiTapeTM.encPair` / `encNat` / `encBits` encodings, ensuring exact injectivity (`encodeBlockMsg_injective`, `encodeHeaderMsg_injective`) without delimiter ambiguity.
- **Explicit public metadata**: Following standard signature-scheme interfaces, `CroppedSignature` carries the ephemeral public key `pk` alongside `(S', S'')`, and `Verify` takes the cropping rectangle `r : CropRect h w` (`h, w, i₁, i₂, j₁, j₂`) explicitly (corresponding to the JPEG metadata described in `main.tex:207, 236`).
- **Additive and multiplicative target group**: `Cslib.Crypto.PairingGroupFamily` writes `(G₁, G₂, G_T)` additively; `verifyWithOracleMul` and `verifyPairingWithOracleMul_eq_verifyPairingWithOracle` explicitly establish equivalence with the paper's multiplicative product notation in `Multiplicative (P.GT.Carrier d)` (`main.tex:169, 237`).
- **Asymmetric Co-CDH and symmetric CDH**: The main concrete and asymptotic EUF-CMA bounds are proved in full generality for asymmetric pairing groups `PairingGroupFamily` under the Co-CDH assumption and base-signature EUF-CMA, and specialize directly to standard CDH (`cdhAdvantage`) when `P.G₁ = P.G₀.self` (`succProbability_croppableEufCmaGame_le_cdh`), matching the symmetric-pairing exposition of `main.tex:149, 240`.
