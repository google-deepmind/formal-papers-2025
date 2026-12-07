# ChipmunkRing (`arXiv:2510.09617v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Dmitrii A. Gerasimov's *"ChipmunkRing: A Practical Post-Quantum Ring Signature Scheme for Blockchain Applications"* (`arXiv:2510.09617v1`), verified entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

**Scope & Outcome:** All sound mathematical definitions, algorithms, algebraic correctness theorems, NTT ring-structure theorems, Section 5 threshold secret-sharing properties, Section 7 Grover bounds, Theorem 4 (Acorn zero-knowledge), and the Acorn-layer hiding clause of Theorem 5 are formally proved. Conversely, four central security claims of the compiled preprint — **Theorem 1** (EUF-CMA unforgeability), **Theorem 2** (computational anonymity), **Theorem 3** (Acorn soundness), and the overall ring-anonymity clause of **Theorem 5** (along with strong anonymity `|𝒜| = |ℛ|`) — do not hold for the specified algorithms and are formally **refuted** by public `0-sorry` disproof theorems under all standing and local hypotheses, accompanied by unconditional non-degenerate witnesses on the paper's exact parameters (`n = 512`, `q = 3,168,257`). In addition, the arithmetic collision inequality **Equation (6)** is refuted and sharply repaired from `2^{-750}` to `2^{-749}`.

## Source & Attribution

- **Title**: *ChipmunkRing: A Practical Post-Quantum Ring Signature Scheme for Blockchain Applications*
- **Author(s)**: Dmitrii A. Gerasimov
- **Copyright**: Copyright © 2025 Dmitrii A. Gerasimov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.09617v1 (`arXiv:2510.09617v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

1. **Acorn Verification uses no secret key (Theorem 3, `main.tex:279-298, 356-398`, `arXiv:2510.09617v1`):**
   Equation (5) defines `AcornProof_i(M, R) = SHAKE256^{iter}(SerializedInput(pk_i, M, r_i))[0..proof_size]`, and Algorithm 4 verifies a proof solely by recomputing this same public hash chain from `(pk_i, M, r_i)` and comparing for equality. Because no private key enters either proof generation or verification, the witness-free prover `acornForge` produces an accepting proof with probability `1` for every public key `pk` (`Papers.arxiv_2510_09617.acorn_forge_accepts`) — even for a concrete non-degenerate public key `pk` with nonzero non-unit `A ∈ ChipmunkRq` that admits no valid secret key (`Papers.arxiv_2510_09617.acorn_soundness_refutation_concrete`). This holds unconditionally for any hash function and regardless of Ring-LWE hardness, negating both the claimed advantage bound `2^{-149} + 2^{-750}` (`Papers.arxiv_2510_09617.not_acorn_soundWith`) and asymptotic soundness (`Papers.arxiv_2510_09617.not_acorn_asymptotic_sound`, `main.tex:379`). Conversely, this same secret-independence makes Acorn proofs trivially zero-knowledge (`acorn_zero_knowledge_exact`, statistical distance `0 ≤ 2^{-768}`, proving Theorem 4) and makes the Acorn proof array perfectly signer-hiding (`Papers.arxiv_2510_09617.acorn_layer_perfect_signer_hiding`, proving the Acorn-layer clause of Theorem 5). Downstream results not formalized (depend on Theorem 3): none.

2. **Arithmetic discrepancy in Equation (6) (`main.tex:389`, `arXiv:2510.09617v1`):**
   The proof of Theorem 3 states `C(1000, 2) · 2^{-768} < 2^{-750}`. Since `C(1000, 2) = 499,500 > 262,144 = 2^{18}`, the reverse strict inequality holds (`Papers.arxiv_2510_09617.acorn_collision_bound_gt_750`, directly negating Equation (6) via `Papers.arxiv_2510_09617.not_acorn_collision_bound_750`). Because `499,500 < 524,288 = 2^{19}`, the sharp power-of-two upper bound is `2^{-749}` (`Papers.arxiv_2510_09617.acorn_collision_bound_749`). Downstream results not formalized: none.

3. **Two-signature linear key recovery in Chipmunk HOTS and ChipmunkRing (Theorem 1, `main.tex:168, 215, 644-663`, `arXiv:2510.09617v1`):**
   Equation (4) specifies the core HOTS signature as the affine linear function `σ = s₀ · H(M) + s₁` in `R_q = ℤ_q[X]/(X^n + 1)`, and Algorithm 2 invokes `σ_chip = chipmunk_sign(sk_π, c)` directly on the static signer key `sk_π`. Under EUF-CMA (Definition 4, `main.tex:634-638`), an adversary with signing-oracle access obtains two honest signatures `(c₁, σ₁)` and `(c₂, σ₂)` from the same key. Whenever `H(c₁) - H(c₂)` is a unit in `R_q`, `hotsRecoverSecret` recovers `(s₀, s₁)` exactly (`Papers.arxiv_2510_09617.hots_two_signature_key_recovery`), enabling universal forgery on any unqueried message `M*` that passes every check of Algorithm 3 and matches an honest signature bit-for-bit (`Papers.arxiv_2510_09617.chipmunkRing_two_query_forgery`). Using the NTT ring isomorphism `ChipmunkRq ≃+* (Fin 512 → ZMod 3168257)` (`chipmunkNttEquiv`, enabled by `prime_chipmunkQ` and `3168257 ≡ 1 (mod 1024)`), the exact fraction of units in `ChipmunkRq` is `(3168256 / 3168257)^512 > 0.9998` (`Papers.arxiv_2510_09617.chipmunkRq_two_query_rom_forgery_prob_gt`), and asymptotically stays `≥ 1/2` whenever `q ≥ 2n` (`Papers.arxiv_2510_09617.not_negligible_two_query_forgery_prob`). All standing hypotheses of this disproof are simultaneously inhabited on a concrete non-degenerate ring with `n = 512`, `q = 3,168,257`, `k = 4`, and `HasSmallCoeffs 1` secrets in `Papers.arxiv_2510_09617.chipmunkRing_standing_hypotheses_nonvacuity`. Downstream results not formalized (depend on Theorem 1): none. Note also that the informal proofs in Section 6.2 (`main.tex:654, 671, 675`) refer to Fiat-Shamir simulation and `Σ`-protocol zero-knowledge rather than the Acorn + HOTS algorithms specified in Sections 3.2 and 4.

4. **Raw core HOTS signature breaks ring anonymity (Theorem 2, Theorem 5 overall anonymity, Definition 5, `main.tex:63, 215, 245, 412, 665-677`, `arXiv:2510.09617v1`):**
   Algorithm 2 outputs the raw HOTS signature `σ_chip = chipmunk_sign(sk_π, c)` in the clear, and Algorithm 3 verifies `σ_chip` on `c`. Evaluating `hotsVerify` against each ring public key `pk_i` (`chipmunkRingIdentifySigner`) accepts `i = π` with probability `1` (`chipmunkRing_distinguisher_accepts_real_signer`) and rejects verification-distinct keys `j ≠ π` (`hots_cross_verify_false_of_unit`), yielding distinguishing advantage `1` (`Papers.arxiv_2510_09617.chipmunkRing_anonymity_advantage_one`) and collapsing the anonymity set to `{π}` of size `1 < k` (`Papers.arxiv_2510_09617.chipmunkRing_anonymitySet_singleton`, `Papers.arxiv_2510_09617.chipmunkRing_not_strong_anonymity`). Even for independently uniformly drawn secret keys `s₁_j ∈ R_q`, the collision probability is `1 / |R_q|` (`chipmunkRing_random_key_collision_prob`), giving distinguishing advantage `1 - 1 / |R_q| ≥ 1/2` (`Papers.arxiv_2510_09617.chipmunkRing_not_computationally_anonymous`), jointly witnessed on `n = 512, q = 3,168,257, k = 4` by `Papers.arxiv_2510_09617.chipmunkRing_standing_hypotheses_nonvacuity`. Downstream results not formalized (depend on Theorem 2 / Theorem 5 overall anonymity): none (the independent Acorn-layer hiding clause of Theorem 5 is proved in `Papers.arxiv_2510_09617.acorn_layer_perfect_signer_hiding`).

5. **Notation clarifications in Sections 3.1.1 and 5.2 (`main.tex:132, 606`):**
   - Section 3.1.1 (`main.tex:132`) refers to `X^n + 1` as the `n`-th cyclotomic polynomial; for a power of two `n = 512`, `X^n + 1` is the `(2n)`-th (`1024`-th) cyclotomic polynomial, and the ring `R_q = ℤ_q[X]/(X^n + 1)` is modeled canonically via `Cslib.Negacyclic (ZMod q) n`.
   - Algorithm 5 line 606 (`main.tex:606`) states *"Reconstruct master polynomials `v₀, v₁` from interpolated coefficients"*, whereas Section 5.1 (`main.tex:586`) shares the private polynomials `s₀, s₁`. `threshold_reconstruct_keypair` proves that Lagrange interpolation reconstructs `(s₀, s₁)` directly and that multiplying by `A` recovers `(v₀, v₁)`, while `threshold_hots_homomorphic_aggregation` proves that aggregating individual HOTS signature shares with the same precomputed Lagrange weights reproduces `s₀ · H(M) + s₁` without reconstructing `(s₀, s₁)` in the clear.

6. **Empirical benchmarks (`main.tex` Sections 8--11):**
   Sections 8--11 report C implementation benchmarks, hardware setup, and Cellframe blockchain deployment notes, which contain no mathematical theorems to formalize.

## Module Structure & Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2510_09617.*`) | Status |
| :--- | :--- | :--- |
| §1.1 Def. 1 (`main.tex:44`), §3.1.2 Def. 3 (`main.tex:172`) | `RingSignatureScheme`, `RingSignatureScheme.Correct` | Formalized |
| §1.1 Def. 2 (`main.tex:51`), §7.2 (`main.tex:720-721`) | `PostQuantumSecurityLevel`, `chipmunk_quantum_sieve_parameters` | Formalized |
| §1.1 Def. 3 (`main.tex:53`) | `IsValidThreshold`, `chipmunkShamirParams` | Formalized |
| §1.1 Def. 4 (`main.tex:55`) | `ZKProofSystem`, `.Complete`, `.SoundWith`, `.StatisticallyZeroKnowledge` | Formalized |
| §1.1 Def. 5 (`main.tex:63`) | `anonymitySet`, `HasStrongAnonymity`, `chipmunkRing_not_strong_anonymity` | Formalized / Refuted for scheme |
| §3.1.1 Def. 1 (`main.tex:132`) | `ChipmunkRingPoly`, `ringLWESample`, `ringLWEAdvantage`, `ringLWESample_eq_negacyclic` | Formalized (via `Cslib.Crypto.ModuleLWE`) |
| §3.1.1 Def. 2 & Eq. (4) (`main.tex:138-170`) | `chipmunkN`, `chipmunkQ`, `prime_chipmunkQ`, `HotsPublicKey`, `HotsSecretKey`, `hotsSign`, `hotsVerify`, `hots_verify_sign` | Formalized (via `Cslib.Negacyclic`) |
| §3.2 Alg. 1 (`main.tex:187`) | `hotsKeyGen`, `hotsKeyGen_isValid` | Formalized |
| §3.2 Algs. 2--3 (`main.tex:202-247`) | `ChipmunkRingSystem`, `chipmunkRingSign`, `chipmunkRingVerify`, `chipmunkRing_single_correctness`, `chipmunkRingScheme_correct` | Formalized |
| §4.2--4.3 Eq. (5) & Alg. 4 (`main.tex:279-367`) | `AcornDomain`, `AcornSystem`, `acornProof`, `acornVerify`, `linkabilityTag`, `acorn_verify_proof`, `acornZKSystem_complete` | Formalized |
| §4.4 Thm. 3 (`main.tex:379`) | `acornForge`, `acorn_forge_accepts`, `not_acorn_soundWith`, `not_acorn_asymptotic_sound`, `acorn_soundness_refutation_concrete` | **Refuted** |
| §4.4 Eq. (6) (`main.tex:389`) | `not_acorn_collision_bound_750`, `acorn_collision_bound_gt_750`, `acorn_collision_bound_749` | **Refuted & sharply repaired** |
| §4.4 Thm. 4 (`main.tex:399`) | `acornSimulator`, `acorn_zero_knowledge_exact`, `acorn_zero_knowledge_bound_768` | Formalized |
| §4.4 Thm. 5 & Eq. (8) (`main.tex:412-425`) | `acorn_rom_uniform_proof_prob`, `acorn_layer_perfect_signer_hiding`, `acorn_layer_guessing_prob_eq_inv_card` (Acorn layer); `chipmunkRing_anonymity_advantage_one`, `chipmunkRing_not_computationally_anonymous` (overall scheme) | Acorn layer formalized; overall anonymity **Refuted** |
| §5.1--5.3 Alg. 5 (`main.tex:577-627`) | `lagrangeWeightAtZero_eq_prod`, `sharePoly`, `reconstructPoly`, `reconstructPoly_eq_lagrange_sum`, `threshold_reconstruct_poly`, `threshold_reconstruct_keypair`, `threshold_hots_homomorphic_aggregation`, `threshold_hots_verify`, `threshold_poly_privacy`, `threshold_keypair_privacy`, `threshold_concrete_witness` | Formalized (via `Cslib.Crypto.Protocols.SecretSharing.Shamir` & `Shamir.Linear`) |
| §6.2 Thm. 1 (`main.tex:644`) | `hotsRecoverSecret`, `hots_two_signature_key_recovery`, `chipmunkRingTwoQueryForger`, `chipmunkRing_two_query_forgery`, `chipmunkRq_two_query_rom_forgery_prob_gt`, `not_negligible_two_query_forgery_prob` | **Refuted** |
| §6.2 Thm. 2 (`main.tex:665`) | `chipmunkRingIdentifySigner`, `chipmunkRing_anonymity_advantage_one`, `chipmunkRing_random_key_collision_prob`, `chipmunkRing_not_computationally_anonymous` | **Refuted** |
| §7.3.2 Grover Bound (`main.tex:742-754`) | `grover_ring_identification_bound` | Formalized (via `Cslib.Quantum.grover_success`) |
| Joint Non-Vacuity Witness | `chipmunkRing_standing_hypotheses_nonvacuity`, `acorn_soundness_refutation_concrete`, `threshold_concrete_witness` | Formalized |

## Upstream Libraries Reused

- `CslibFrontier.Foundations.Algebra.Negacyclic` (`Cslib.Negacyclic`, `Cslib.rotMatrix`, `Cslib.negacyclicMul`)
- `CslibFrontier.Crypto.Computational.LWE.Module` (`Cslib.Crypto.ModuleLWE.sample`, `.advantage`, `.ofCoeffs_comp_sample`)
- `Cslib.Crypto.Protocols.SecretSharing.Shamir` & `CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear` (`Shamir.Params`, `.share`, `.reconstruct`, `.reconstruct_share_eq_secret`, `.Polynomial.lagrangeWeightAtZero`, `.interpCoeffs`, `.share_add`)
- `Cslib.Probability.PMF`, `Cslib.Probability.StatisticalDistance`, `CslibFrontier.Crypto.Game`, `Cslib.Crypto.Negligible`
- `CslibFrontier.Computability.QueryComplexity.Quantum.Grover` (`Cslib.Quantum.grover_success`)
- `Mathlib.NumberTheory.LucasPrimality` (`lucas_primality`), `Mathlib.LinearAlgebra.Lagrange`, `Mathlib.Algebra.Polynomial.Roots`
