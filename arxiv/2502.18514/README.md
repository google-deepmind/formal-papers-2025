# CipherFace: A Fully Homomorphic Encryption-Driven Framework for Secure Cloud-Based Facial Recognition

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, homomorphic encryption identities, encrypted
distance transformations, and three-stage protocol from Sefik Serengil and Alper Ozpinar,
*"CipherFace: A Fully Homomorphic Encryption-Driven Framework for Secure Cloud-Based Facial
Recognition"* (`arXiv:2502.18514v1`).

## Source & Attribution

- **Title**: *CipherFace: A Fully Homomorphic Encryption-Driven Framework for Secure Cloud-Based Facial Recognition*
- **Author(s)**: Sefik Serengil, Alper Ozpinar
- **Copyright**: Copyright © 2025 Sefik Serengil, Alper Ozpinar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.18514v1 (`arXiv:2502.18514v1`, February 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all mathematical content of Sections 4 and 5 of `main.tex`
(`arXiv:2502.18514v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
inside `namespace Papers.arxiv_2502_18514`, built directly on Mathlib's `EuclideanSpace ℝ (Fin n)`,
`NormedSpace.normalize`, and `InnerProductGeometry.angle`, together with `CslibFrontier`'s
Paillier and ElGamal homomorphic encryption modules. Sections 1–3 and 6–7 (literature survey,
DeepFace/TenSEAL engineering architecture, and empirical runtime tables on LFW) are descriptive
and experimental measurements outside formal proof scope.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2502_18514/Defs.lean` | `AdditiveHE`, `MultiplicativeHE`, `RingFHE`, `VectorFHE`, `DistanceMetric`, `euclideanDist`, `squaredEuclideanDist`, `cosineSimilarity`, `cosineDist`, `unitNormalize`, `minMaxNormalize`, `firstMatchIndex`, `plainVerify`, `plainIdentify`. |
| `Papers/arxiv_2502_18514/Distances.lean` | Equations (3)–(8), squared-threshold equivalence and boundary sharpness, geometric angle/unit-sphere relations, min-max positivity bounds, and counterexamples for affine shift distortion. |
| `Papers/arxiv_2502_18514/Homomorphic.lean` | `RingFHE` projections (`toAdditiveHE`, `toMultiplicativeHE`), coordinatewise `RingFHE.toVectorFHE`, upstream `CslibFrontier` Paillier & ElGamal instantiations, RSA multiplicative HE, and concrete randomized polynomial ideal-masking `polyIdealFHE` / `polyIdealVectorFHE`. |
| `Papers/arxiv_2502_18514/Protocol.lean` | Algorithms 1–3 (`alg1ComputeEmbeddings`, `alg2HomomorphicComputations`, `alg3FaceRecognition`), min-max variants, decryption & end-to-end equivalence theorems, asymmetry counterexample, and 3D joint non-vacuity witness. |
| `Papers/arxiv_2502_18514.lean` | Top-level public re-export module. |

## Source-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2502_18514.*`) |
| :--- | :--- |
| Eq. (1) (`main.tex:132-135`) | `AdditiveHE.decrypt_add_encrypt`, `RingFHE.decrypt_add_encrypt`, `paillierAdditiveHE`, `paillier_probabilistic_add_hom` |
| Eq. (2) (`main.tex:141-144`) | `MultiplicativeHE.decrypt_mul_encrypt`, `RingFHE.decrypt_mul_encrypt`, `elGamalMultiplicativeHE`, `rsaMultiplicativeHE` |
| FHE supports both `+` and `·` (`main.tex:146`) | `RingFHE.toAdditiveHE`, `RingFHE.toMultiplicativeHE`, `polyIdealFHE` |
| Eq. (3) (`main.tex:152-155`) | `euclideanDist`, `euclideanDist_eq_sqrt_sum` |
| Eq. (4) (`main.tex:157-160`) | `cosineDist`, `cosineDist_eq_one_sub_cos_angle`, `cosineDist_nonneg`, `cosineDist_le_two` |
| Eq. (5) & threshold comparison (`main.tex:162-167`) | `squaredEuclideanDist`, `squaredEuclideanDist_eq_dist_sq`, `squaredEuclideanDist_eq_inner_sub`, `euclideanDist_lt_iff_squared_lt` |
| Eqs. (6)–(8) (`main.tex:173-186`) | `unitNormalize`, `unitNormalize_apply`, `norm_unitNormalize`, `cosineDist_eq_one_sub_inner_normalize`, `cosineDist_lt_iff_one_sub_inner_lt` |
| Min-max positivity motivation (`main.tex:169`) | `minMaxNormalize`, `minMaxNormalize_mem_Icc`, `inner_unitNormalize_minMaxNormalize_mem_Icc`, `cosineDist_minMaxNormalize_mem_Icc` |
| Algorithm 1 (`main.tex:190-211`) | `alg1ComputeEmbeddings`, `alg1ComputeEmbeddingsMinMax` |
| Algorithm 2 (`main.tex:215-246`) | `alg2EncryptedStep`, `alg2HomomorphicComputations`, `alg2HomomorphicComputationsMinMax`, `alg2_decrypt_euclidean`, `alg2_decrypt_cosine`, `alg2_decrypt_cosine_minMax_consistent` |
| Algorithm 3 & end-to-end protocol (`main.tex:250-283`) | `alg3ThresholdMatch`, `alg3FaceRecognition`, `alg3_match_iff_plainVerify_euclidean`, `alg3_match_iff_plainVerify_cosine`, `cipherFace_endToEnd_correct`, `cipherFace_ringFHE_endToEnd_correct`, `cipherFace_endToEnd_cosine_nonzero`, `cipherFace_endToEnd_minMax_consistent` |
| Non-degenerate witnesses | `paillier_mod15_witness`, `rsa_mod15_witness`, `polyIdealFHE_encrypt_injective_rand`, `polyIdealFHE_wrong_key_ne`, `cipherFace_nonvacuity_witness` |

## Formalization Notes

Four minor statement and algorithmic discrepancies in `main.tex` (`arXiv:2502.18514v1`) were
clarified and documented with compiling witnesses under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Algorithm 1 vs. Algorithm 2 min-max normalization asymmetry (`main.tex:201-205` vs.
   `main.tex:224-227`)**: For `distance_metric = "cosine"`, Algorithm 1 applies min-max
   normalization followed by `L²`-normalization to database embeddings (`main.tex:202-204`),
   whereas Algorithm 2 applies only `L²`-normalization to the target embedding (`main.tex:225-226`),
   matching Equations (6)–(8) (`main.tex:173-186`) and the narrative summary (`main.tex:278-282`).
   Combining literal Algorithm 1 (with min-max) and literal Algorithm 2 (without min-max) yields
   mismatched preprocessing: `Papers.arxiv_2502_18514.exists_asymmetric_minMax_self_dist_pos`
   and `Papers.arxiv_2502_18514.alg1MinMax_alg2Literal_self_mismatch` exhibit an embedding
   `α = (-1, 0) ∈ [-1, 1]²` (with `gMin = -1, gMax = 1`, `threshold = 1 / 2`) for which plaintext
   self-identification succeeds (`some 0`) while the asymmetric encrypted pipeline decrypts to
   distance `1` and rejects (`none`); `Papers.arxiv_2502_18514.exists_asymmetric_minMax_negative_inner`
   further shows that the asymmetric encrypted dot product can remain strictly negative.
   We formalize both consistent protocols:
   - the `L²`-normalized Equations (6)–(8) pipeline (`cipherFace_endToEnd_correct` and
     `cipherFace_endToEnd_cosine_nonzero`), which recovers the exact original cosine distance; and
   - the symmetrically min-max-normalized pipeline (`alg2_decrypt_cosine_minMax_consistent` and
     `cipherFace_endToEnd_minMax_consistent`), which guarantees nonnegative encrypted dot products
     in `[0, 1]` and matches plaintext cosine identification on the min-max-normalized embeddings.

2. **Affine distortion of cosine distance under min-max normalization (`main.tex:169, 202`)**:
   When `gMin = 0` and `0 < gMax`, min-max normalization is positive rescaling and preserves cosine
   distance exactly (`Papers.arxiv_2502_18514.cosineDist_minMaxNormalize_of_zero`). When
   `gMin ≠ 0`, however, shifting coordinates by `-gMin` does not preserve angles even if applied
   identically to both embeddings: `Papers.arxiv_2502_18514.exists_minMaxNormalize_cosineDist_ne`
   shows `θ(α, β) = 1` changes to `1 / 5` on `α = (1, 0), β = (0, 1) ∈ [-1, 1]²`, and
   `Papers.arxiv_2502_18514.exists_minMaxNormalize_reverses_cosineOrder` shows that min-max
   normalization can strictly reverse the relative ordering of cosine distances.

3. **Non-negativity of the Euclidean threshold (`main.tex:162, 262`)**:
   Algorithm 3 replaces the plaintext comparison `d(α, β) < τ` by `d(α, β)² < τ * τ`
   (`main.tex:262`). This equivalence requires the natural standing condition `0 ≤ τ`, proved in
   `Papers.arxiv_2502_18514.euclideanDist_lt_iff_squared_lt` and shown sharp by
   `Papers.arxiv_2502_18514.exists_neg_threshold_euclidean_mismatch` (`τ = -1`).

4. **Algorithm header wording (`main.tex:195, 220`)**:
   Algorithm 1's `\Ensure` clause mentions storing the norm for cosine distance (`main.tex:195`),
   while its body normalizes in place and returns only `encrypted_embeddings`; Algorithm 2's
   `\Ensure` clause refers to "cosine similarity" (`main.tex:220`), while line 239 computes
   `one - encrypted_source_embedding · encrypted_target_embedding`, which is cosine distance as
   stated in the body text (`main.tex:171, 280`). The formalization follows the algorithm bodies
   and body text verbatim.
