# Formalization of arXiv:2507.14229

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, algebraic and cryptographic
properties of the affine cipher, statistical frequency-feature equivariance, and hybrid
modular-statistical neural network architecture and cross-entropy objective from:

> Vanja Stojanović, Žiga Lesar, and Ciril Bohak, *Using Modular Arithmetic Optimized Neural
> Networks To Crack Affine Cryptographic Schemes Efficiently*, `arXiv:2507.14229` (2025).

## Source & Attribution

- **Title**: *Using Modular Arithmetic Optimized Neural Networks To Crack Affine Cryptographic Schemes Efficiently*
- **Author(s)**: Vanja Stojanović, Žiga Lesar, CIril Bohak
- **Copyright**: Copyright © 2025 Vanja Stojanović, Žiga Lesar, CIril Bohak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.14229 (`arXiv:2507.14229v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The source manuscript (`main.tex`, `arXiv:2507.14229`) is primarily
an empirical machine-learning cryptanalysis study and contains no numbered theorem or proof
environments. This package faithfully formalizes every mathematical definition, architectural
specification, and explicit mathematical statement in the compiled paper under standard Lean
axioms, together with the information-theoretic and statistical properties underpinning the
paper's cryptanalytic setting (perfect secrecy at sequence length `L = 1` vs. failure of perfect
secrecy for `L ≥ 2`, affine frequency-permutation equivariance, frequency-based key uniqueness,
exact parameter-count scaling in `L`, and convexity/differentiability/argmax-optimality of the
cross-entropy training objective). The empirical PyTorch training curves and test-accuracy tables
on Project Gutenberg English text (Section 4, Table 1, Figures 2–3) are empirical observations
outside formal proof scope.

## Modules & Upstream Reuse

All paper-specific declarations live inside `namespace Papers.arxiv_2507_14229` and are
re-exported by `Papers/arxiv_2507_14229.lean`:

- **`Papers/arxiv_2507_14229/AffineCipher.lean`** — Alphabet encoding `charToZMod26` (Eq. 2),
  Gromov's additive modular form `additiveModular` (Eq. 1), raw and keyed affine cipher
  encryption/decryption (Eq. 3), invertibility characterization
  `affineEncryptRaw_bijective_iff_coprime`, keyspace cardinalities (`card_mulKey_26 : 12`,
  `card_affineKey_26 : 312`, bijection `affineKey26EquivFin312`), group action `AffineKey m`,
  two-point key uniqueness `affineKey_eq_of_two_points`, and the probabilistic schemes
  `affineCharEncScheme` / `affineSeqEncScheme` built on
  `Cslib.Crypto.Protocols.PerfectSecrecy.EncScheme` (reusing `EncScheme.ofPure`,
  `EncScheme.PerfectlySecret`, `EncScheme.perfectlySecret_iff_ciphertextIndist`,
  `EncScheme.perfectlySecret_keySpace_ge`, and
  `CslibFrontier.Crypto.Protocols.PerfectSecrecy.Characterization`'s
  `ciphertextDist_ofPure_uniformOfFintype_apply`).
- **`Papers/arxiv_2507_14229/StatisticalFeatures.lean`** — Normalized ciphertext letter frequency
  vector `letterFreq` (`S ∈ ℝ²⁶`), probability simplex properties (`letterFreq_nonneg`,
  `letterFreq_le_one`, `sum_letterFreq`), affine frequency-permutation equivariance
  (`letterFreq_encryptSeq`, `letterFreq_encryptSeq_apply`), position-permutation invariance
  (`letterFreq_comp_equiv`), unique key recovery from ciphertext frequencies
  (`affineKey_eq_of_letterFreq_eq`), and concrete English-alphabet witness
  `statisticalFeatures_26_witness`.
- **`Papers/arxiv_2507_14229/HybridNetwork.lean`** — Dense and Dense + ReLU layers built directly
  on `TauCeti.Neuromanifold.dense` and `TauCeti.Neuromanifold.reluActivation`; the Modular Branch
  (`ModularBranchParams`, `embedSeq`, `flattenEmbedding`, `modularBranchForward`), Statistical
  Branch (`StatisticalBranchParams`, `statisticalBranchForward`), Fusion Head
  (`HybridAffineNetParams`, `hybridForward`, `hybridForwardOfCiphertext`,
  `hybridForwardLogits312`), exact parameter scaling `hybridParamCount_paper` (`2048 * L + 117208`),
  and softmax/cross-entropy loss (`softmaxProb`, `crossEntropyLoss`, `IsPredictedKey`) built
  directly on `Cslib.GameTheory.PredictionMarket.lmsrCost` and `lmsrPrice` (reusing
  `lmsrPrice_pos`, `sum_lmsrPrice`, `lmsrPrice_add_const`, `lmsrCost_add_const`, `lmsrCost_zero`,
  `sub_lmsrCost_eq_mul_log_lmsrPrice`, `convexOn_lmsrCost`, and `hasFDerivAt_lmsrCost`), plus the
  concrete end-to-end witness `hybridNet_26_witness`.

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2507_14229` |
| :--- | :--- |
| §2, Eq. (1) `\label{additive_modular}` (`main.tex:186-189`) | `additiveModular`, `affineEncryptRaw_eq_additiveModular` |
| §3, Eq. (2) `\label{mapping}` (`main.tex:218-222`) | `UpperLetter`, `charToZMod26`, `charToZMod26_A`, `charToZMod26_B`, `charToZMod26_Z`, `card_upperLetter` |
| §3, `12` valid multipliers `gcd(a, 26) = 1` (`main.tex:224`) | `card_mulKey_eq_totient`, `totient_26`, `card_mulKey_26`, `isUnit_iff_coprime_val`, `mulKey_ne_zero` |
| §3, invertibility iff `gcd(a, 26) = 1` (`main.tex:224`) | `affineEncryptRaw_bijective_iff_isUnit`, `affineEncryptRaw_bijective_iff_coprime`, `affineDecrypt_affineEncrypt`, `affineEncrypt_affineDecrypt` |
| §3, Eq. (3) `\label{affine_cipher}` (`main.tex:227-233`) | `AffineKey`, `affineEncryptRaw`, `affineEncrypt`, `affineDecrypt`, `encryptSeq`, `decryptSeq`, `affineCharEncScheme`, `affineSeqEncScheme` |
| §3.1, `312` affine keys / output logits (`main.tex:288, 313`) | `card_affineKey`, `card_affineKey_26`, `affineKey26EquivFin312`, `paperOutputLogits` |
| §3.1, normalized frequency vector `S ∈ ℝ²⁶` (`main.tex:246`) | `letterCount`, `letterFreq`, `letterFreq_nonneg`, `letterFreq_le_one`, `sum_letterFreq`, `letterFreq_encryptSeq`, `affineKey_eq_of_letterFreq_eq` |
| §3.1, Modular & Statistical branches, Fig. 1 (`main.tex:249-315`) | `denseLayer`, `denseReluLayer`, `ModularBranchParams`, `embedSeq`, `flattenEmbedding`, `modularBranchForward`, `StatisticalBranchParams`, `statisticalBranchForward`, `HybridAffineNetParams`, `hybridForward`, `hybridForwardOfCiphertext`, `hybridForwardLogits312`, `hybridParamCount_paper` |
| §3.1, Cross-entropy loss & argmax key prediction (`main.tex:313, 317`) | `softmaxProb`, `crossEntropyLoss`, `IsPredictedKey`, `crossEntropyLoss_eq_neg_log_softmax`, `crossEntropyLoss_pos`, `crossEntropyLoss_add_const`, `crossEntropyLoss_zero_affineKey_26`, `convexOn_crossEntropyLoss`, `hasFDerivAt_crossEntropyLoss`, `isPredictedKey_iff_max_softmax`, `isPredictedKey_iff_min_crossEntropy`, `exists_isPredictedKey` |
| §1/§3.1/§4, Perfect-secrecy dichotomy & non-vacuity witnesses | `affineCharEncScheme_perfectlySecret`, `not_affineSeqEncScheme_perfectlySecret`, `not_affineSeqEncScheme_26_perfectlySecret`, `affineCipher_26_witness`, `statisticalFeatures_26_witness`, `hybridNet_26_witness` |

## Formalization Notes

- **Sequence length `L` vs. dataset size (`main.tex:245`):** In Section 3.1 (`main.tex:245`), the
  prose parenthetically writes "where `L` is the size of the dataset `L ∈ {100, 500, 1000, 10 000}`",
  whereas the immediately preceding formula `C = (c₁, c₂, ..., c_L)`, the flattening dimension
  `16L` (`main.tex:256`), and Section 4.1 (`main.tex:325`, Table 1) consistently use `L` as the
  ciphertext sequence length. The formalization follows this intended meaning (`c : Fin L → ZMod m`
  and flattened dimension `L * embedDim`).
- **Non-empty sequence guard (`0 < L`):** In `StatisticalFeatures.lean`, the simplex normalization
  identity `sum_letterFreq` carries the explicit hypothesis `hL : 0 < L` to avoid Lean's
  totalized real division `0 / 0 = 0` at `L = 0`.
