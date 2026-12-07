# Encrypted Vector Similarity Computations Using Partially Homomorphic Encryption (`arXiv:2503.05850`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical foundations, homomorphic cryptosystem proofs, vector
normalization identities, and encrypted vector similarity protocol of Sefik Serengil and Alper
Ozpinar, verified under standard Lean axioms.

## Source & Attribution

- **Title**: *Encrypted Vector Similarity Computations Using Partially Homomorphic Encryption: Applications and Performance Analysis*
- **Author(s)**: Sefik Serengil, Alper Ozpinar
- **Copyright**: Copyright © 2025 Sefik Serengil, Alper Ozpinar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.05850 (`arXiv:2503.05850v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This package formalizes all mathematical definitions, algebraic homomorphic proofs, decryption
correctness theorems, vector normalization identities, Algorithm 1 (`alg:compute_similarity`),
and fixed-point quantization accuracy bounds from Sections 2–4 of `arXiv:2503.05850` under
standard Lean axioms:

- **Section 2 (Partially Homomorphic Encryption):** Abstract additively and multiplicatively
  homomorphic encryption interfaces (`eq:homomorphic_computation_add`,
  `eq:homomorphic_computation_scalar`, `eq:homomorphic_computation_multiply`); concrete
  multiplicative instantiations for RSA and ElGamal; verbatim algebraic proofs of additive
  homomorphism and scalar multiplication together with full decryption correctness for Paillier
  (Section 2.1, both canonical `g = 1 + n` and general generator `g`), Damgård–Jurik (Section 2.2,
  for all expansion parameters `s : ℕ` via iterative Hensel discrete logarithm, plus reduction to
  Paillier at `s = 1`), and Okamoto–Uchiyama (Section 2.3, modulo `n = p^2 q` with decryption
  modulo `p`).
- **Section 3 (Vector Similarity):** Cosine similarity (`eq:cosine`), L2 normalization
  (`eq:alpha_norm`, `eq:beta_norm`), reduction of cosine similarity to the inner product of
  L2-normalized vectors (`eq:cosine_updated`), Cauchy–Schwarz bounds, and the abstract's min-max
  coordinate normalization into `[0, 1]`.
- **Section 4 (Vector Similarity Computation with PHE):** Algorithm 1 (`alg:compute_similarity`)
  for computing encrypted inner products over any `AdditivePHE` scheme, concrete instantiations for
  Paillier, Damgård–Jurik, and Okamoto–Uchiyama, zero-overflow natural-number recovery, and
  end-to-end encrypted cosine similarity error bounds for both nonnegative floor quantization
  (`≤ 2 * √d / scale` whenever `scale ^ 2 < M`) and arbitrary signed embeddings via centered
  modular decoding (`≤ √d / scale + d / (4 * scale ^ 2)` whenever `2 * (scale ^ 2 + scale * d + d) < M`).
- **Out of scope (empirical evaluation):** Section 5 presents experimental runtime, key/ciphertext
  size, and numerical loss benchmarks on the LFW dataset (FaceNet128d, FaceNet512d, VGG-Face)
  comparing LightPHE and TenSEAL; those empirical measurements are not mathematical theorems and
  are not formalized.

## Module Structure

- `Papers/arxiv_2503_05850.lean` — Root export module.
- `Papers/arxiv_2503_05850/Defs.lean` — `AdditivePHE`, `MultiplicativePHE`, and Algorithm 1
  (`algComputeSimilarity`, `dec_algComputeSimilarity_enc`).
- `Papers/arxiv_2503_05850/Paillier.lean` — Section 2.1 Paillier equations
  (`eq:paillier_generic`–`eq:paillier_scalar_3`), upstream `CslibFrontier` bridge, and
  general-generator decryption.
- `Papers/arxiv_2503_05850/DamgardJurik.lean` — Section 2.2 Damgård–Jurik equations
  (`eq:damgard_generic`–`eq:damgard_scalar_3`), Paillier specialization at `s = 1`, and full
  iterative Hensel decryption modulo `n ^ s`.
- `Papers/arxiv_2503_05850/OkamotoUchiyama.lean` — Section 2.3 Okamoto–Uchiyama equations
  (`eq:okamoto_generic`–`eq:okamoto_scalar_3`), key structure, and full decryption modulo `p`.
- `Papers/arxiv_2503_05850/MultiplicativePHE.lean` — Section 2 multiplicative homomorphism for RSA
  and ElGamal.
- `Papers/arxiv_2503_05850/VectorSimilarity.lean` — Section 3 cosine similarity, L2 normalization,
  and min-max normalization.
- `Papers/arxiv_2503_05850/EncryptedSimilarity.lean` — Section 4 encrypted dot-product
  instantiations, fixed-point quantization error bounds, and end-to-end witnesses.

## Source-to-Lean Correspondence

| Source Reference (`main.tex`) | Lean Declaration (`namespace Papers.arxiv_2503_05850`) |
| :--- | :--- |
| Eq. `eq:homomorphic_computation_add` (L132–135) | `AdditivePHE.dec_cAdd_enc` |
| Eq. `eq:homomorphic_computation_scalar` (L141–144) | `AdditivePHE.dec_cSmul_enc` |
| Eq. `eq:homomorphic_computation_multiply` (L148–151) | `MultiplicativePHE.dec_cMul_enc`, `rsaInvert_mul_rsaEval`, `elGamalMultiplicativePHE`, `groupElGamalMultiplicativePHE` |
| Eq. `eq:paillier_generic` (L159–162) | `paillierEncryptMod`, `paillierEncryptNat`, `paillierEncryptMod_one_add_eq_ciphertext` |
| Eqs. `eq:paillier_c1`–`eq:paillier_summary` (L166–207) | `paillierEncryptMod_mul`, `paillierEncryptNat_mul_mod`, `paillierDecrypt_mul_recall` |
| Eqs. `eq:paillier_scalar_1`–`eq:paillier_scalar_3` & decryption (L213–230) | `paillierEncryptMod_pow`, `paillierEncryptNat_pow_mod`, `paillierDecrypt_pow_of_mem_support`, `paillierGeneralDecrypt_encrypt`, `paillierAdditivePHE` |
| Sec. 2.2 `s = 1` reduction & Eq. `eq:damgard_generic` (L234–239) | `damgardJurikEncryptMod`, `damgardJurikEncryptNat`, `damgardJurikEncryptMod_one_eq_paillier`, `damgardJurikEncryptNat_one_eq_paillier` |
| Eqs. `eq:damgard_c1`–`eq:damgard_summary` (L243–284) | `damgardJurikEncryptMod_mul`, `damgardJurikEncryptNat_mul_mod`, `damgardJurikDecrypt_mul` |
| Eqs. `eq:damgard_scalar_1`–`eq:damgard_scalar_3` & decryption (L290–307) | `damgardJurikEncryptMod_pow`, `damgardJurikEncryptNat_pow_mod`, `djLogOneAdd_oneAdd_pow`, `damgardJurikDecrypt_oneAddPowHom_mul`, `damgardJurikAdditivePHE` |
| Eq. `eq:okamoto_generic` (L313–316) | `okamotoUchiyamaEncryptMod`, `okamotoUchiyamaEncryptNat`, `OkamotoUchiyamaKey` |
| Eqs. `eq:okamoto_c1`–`eq:okamoto_summary` (L320–371) | `okamotoUchiyamaEncryptMod_mul`, `okamotoUchiyamaEncryptNat_mul_mod`, `OkamotoUchiyamaKey.decrypt_mul` |
| Eqs. `eq:okamoto_scalar_1`–`eq:okamoto_scalar_3` & decryption (L377–394) | `okamotoUchiyamaEncryptMod_pow`, `okamotoUchiyamaEncryptNat_pow_mod`, `OkamotoUchiyamaKey.decrypt_encrypt`, `OkamotoUchiyamaKey.toAdditivePHE` |
| Eq. `eq:cosine` (L400–403) | `cosineSimilarity`, `cosineSimilarity_eq_cos_angle` |
| Eqs. `eq:alpha_norm`, `eq:beta_norm` (L407–415) | `l2Normalize`, `l2Normalize_eq_inv_norm_smul`, `norm_l2Normalize` |
| Eq. `eq:cosine_updated` (L417–420) | `cosineSimilarity_eq_inner_l2Normalize`, `cosineSimilarity_eq_sum_l2Normalize` |
| Abstract min-max normalization (L93) | `minMaxNormalize`, `minMaxNormalize_mem_Icc`, `minMaxNormalize_attains_zero_and_one` |
| Algorithm 1 `alg:compute_similarity` (L443–456) | `algComputeSimilarity`, `dec_algComputeSimilarity_enc`, `paillier_algComputeSimilarity_decrypt`, `damgardJurik_algComputeSimilarity_decrypt`, `okamotoUchiyama_algComputeSimilarity_decrypt` |
| Sec. 4–5 encrypted cosine similarity & quantization loss (L439–519, L569) | `encryptedCosineSimilarity_nonneg_error`, `paillier_encryptedCosineSimilarity_error`, `damgardJurik_encryptedCosineSimilarity_error`, `okamotoUchiyama_encryptedCosineSimilarity_error`, `encryptedCosineSimilarity_signed_error` |

## Upstream Dependencies Reused

- **`CslibFrontier`:** `Cslib.Crypto.Paillier.oneAddUnit`, `oneAddPowHom`, `powSelfHom`,
  `unitsEquiv`, `logOneAdd`, `coprime_totient`, `ciphertext`, `natCast_ciphertext`;
  `Cslib.Crypto.paillierEncrypt`, `paillierDecrypt`, `paillierDecrypt_oneAddPowHom_mul`,
  `paillierDecrypt_mul`, `paillierCPAAdvantage_le_dcrAdvantage`; `Cslib.Crypto.RSADesc`,
  `rsaEval`, `rsaInvert`, `rsa_pow_mul_modEq`; `Cslib.Crypto.PrimeOrderGroupFamily.elGamalEncrypt`,
  `elGamalDecrypt`, `elGamalDecrypt_elGamalEncrypt`.
- **`Mathlib`:** `EuclideanSpace`, `InnerProductGeometry.angle`, `InnerProductGeometry.cos_angle`,
  `NormedSpace.normalize`, `NormedSpace.norm_normalize_eq_one_iff`, `ZMod`, `Nat.totient`,
  `round`, `abs_sub_round`.

## Formalization Notes

1. **Algorithm 1 loop upper bound (`alg:compute_similarity`, `main.tex:450-453`,
   `arXiv:2503.05850`):** Algorithm 1 initializes `encrypted_similarity` at 0-based index `0`
   (`encrypted_source_embedding[0] × target_embedding[0]`) and writes `for i ← 1 to n` for
   `n`-dimensional vectors. Under inclusive loop bounds, this performs `n + 1` accumulations and
   indexes position `n`, which is out of bounds for a 0-indexed `n`-dimensional array (recorded by
   `Papers.arxiv_2503_05850.alg1_inclusive_loop_exceeds_dim`). In `algComputeSimilarity`, we
   require `0 < n` and accumulate over `i = 1, ..., n - 1`, recovering the exact `n`-dimensional
   inner product (`dec_algComputeSimilarity_enc`).
2. **Okamoto–Uchiyama scalar-multiplication randomness description (`main.tex:387`,
   `arXiv:2503.05850`):** The prose sentence introducing Equation `eq:okamoto_scalar_3` states
   that scalar multiplication uses the random key `r₁` raised to the power of `k` (and cites
   `\ref{eq:damgard_scalar_3}`), whereas the displayed Equation `eq:okamoto_scalar_3`
   (`main.tex:391`) correctly writes `ε(m₁ × k, r₁ × k) = (g^(m₁ × k) × h^(r₁ × k)) mod n`. We
   prove the displayed identity (`okamotoUchiyamaEncryptMod_pow`) and verify via a concrete
   counterexample (`Papers.arxiv_2503_05850.okamotoUchiyama_scalar_pow_randomness_counterexample`,
   at `p = 5, q = 7, n = 175, g = 2, h = 2^175 mod 175, m₁ = 1, r₁ = 2, k = 3`) that
   `ε(m₁, r₁) ^ k ≠ ε(m₁ * k, r₁ ^ k)`.
