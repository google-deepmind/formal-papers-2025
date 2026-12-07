# Anamorphic Cryptography using Baby-Step Giant-Step Recovery (`arXiv:2505.23772`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of William J Buchanan and Jamie Gilchrist, *Anamorphic Cryptography using Baby-Step Giant-Step Recovery* (`arXiv:2505.23772`). Every formalized definition, algorithm, algebraic identity, complexity bound, security reduction, and concrete elliptic-curve/Schnorr instantiation is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on `Mathlib` (`WeierstrassCurve.Affine.Point`, `OrderOfElement`) and `CslibFrontier` (`ElGamal`, `DiscreteLog`, `DiffieHellman.Finite`, `GenericGroup.BabyStepGiantStep`, `SchnorrGroup`).

## Source & Attribution

- **Title**: *Anamorphic Cryptography using Baby-Step Giant-Step Recovery*
- **Author(s)**: William J Buchanan, Jamie Gilchrist
- **Copyright**: Copyright © 2025 William J Buchanan, Jamie Gilchrist (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.23772 (`arXiv:2505.23772v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, algorithms, correctness claims, security properties, and group-operation complexity comparisons in the compiled source `main.tex` (Sections 1–4):

- Standard additive-group (ECC) ElGamal encryption and decryption (Section 3.1), together with recalls of `CslibFrontier`'s prime-order and explicit-coin ElGamal theorems.
- Anamorphic ECC Encryption (Algorithm 1), Dictator Decryption (Algorithm 2), Alice's Covert Decryption (Algorithm 3), and shared-secret key derivation (Sections 3.2, 3.4, 3.5).
- Computable brute-force and bounded Baby-Step Giant-Step (BSGS) covert message recovery over both additive (`ECC-DLP-Vanilla`, `ECCDLP-BSGS`) and multiplicative (`Vanilla-DLP`, `BSGS-DLP`) groups, plus generic-group oracle query-complexity certificates proving the quadratic speedup `2 * ⌊√(B - 1)⌋ + 1` vs. `B - 1` group operations (Sections 3.3, 3.4, 4).
- Security analysis: exact ciphertext indistinguishability from standard ElGamal, zero advantage for any unbounded Dictator distinguisher, plausible deniability, secrecy of Alice's public point `tc = t • G`, finite-group and asymptotic `PrimeOrderGroupFamily` ECDLP/DDH reductions, and key-reuse difference recovery (Sections 1, 2, 3.2, 3.3, 3.6).
- Concrete canonical instantiations: injective affine point-to-integer encoding on Weierstrass curves over `ZMod p`, nonsingularity of the SEC 2 `secp256k1` generator on `y² = x³ + 7`, an unconditional prime-order elliptic-curve witness on `y² = x³ + 7` over `ZMod 43` (order `31`), and a `Cslib.Crypto.schnorrGroups` witness `(p = 47, q = 23, g = 2)`.

The hardware wall-clock timing measurements in Table 1 (`main.tex:288-333`, recorded on an Intel i7-3770 Windows PC) and the companion Go/Python/React demo application described in the Appendix (`main.tex:346-515`) are empirical benchmark and software engineering artifacts rather than mathematical claims; the underlying algorithmic speedup of BSGS over naive search for both DLP and ECDLP is proved formally via exact group-operation query bounds.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2505_23772` | Root re-export umbrella |
| `Papers.arxiv_2505_23772.Scheme` | Section 3.1 ElGamal, Algorithms 1–2, Algorithm 3 Stage 1, Section 3.5 key derivation, `ZMod q` module bridge |
| `Papers.arxiv_2505_23772.Recovery` | Computable brute-force and bounded BSGS recovery (additive ECC and multiplicative DLP), public-point compromise, generic-group oracle query bounds and `CslibFrontier` BSGS recalls |
| `Papers.arxiv_2505_23772.Security` | Exact ciphertext indistinguishability, zero Dictator advantage, plausible deniability, finite and asymptotic ECDLP/DDH reductions, key-reuse analysis |
| `Papers.arxiv_2505_23772.Instantiations` | Injective `affinePointToInt`, `secp256k1` curve and nonsingular base point, prime-order `y² = x³ + 7` over `ZMod 43` and `Cslib.Crypto.schnorrGroups` witnesses |

## Source Correspondence

| Source Reference (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2505_23772.*`) |
| :--- | :--- |
| Section 3.1, ElGamal encryption (`main.tex:97-121`) | `elGamalEncrypt`, `elGamalDecrypt`, `elGamalDecrypt_elGamalEncrypt`, `primeOrderElGamal_correct`, `explicitCoinElGamal_correct` |
| Section 3.2 & Algorithm 1, Anamorphic ECC Encryption (`main.tex:134-152`, `215-228`) | `standardEncodedElGamalEncrypt`, `anamorphicEncrypt`, `anamorphicEncrypt_eq_standardEncodedElGamalEncrypt`, `anamorphicEncryptZMod` |
| Section 3.2 & Algorithm 2, Decryption by Dictator (`main.tex:154-160`, `231-241`) | `dictatorDecrypt`, `dictatorDecrypt_anamorphicEncrypt`, `dictatorDecryptZMod_anamorphicEncryptZMod` |
| Section 3.2 & Algorithm 3, Covert Decryption by Alice (`main.tex:162-173`, `244-254`) | `aliceRecoverPoint`, `aliceRecoverPoint_anamorphicEncrypt`, `bruteForceRecover`, `bsgsRecover`, `bsgsRecoverBound`, `aliceDecryptBruteForce_anamorphicEncrypt`, `aliceDecryptBSGS_anamorphicEncrypt` |
| Section 3.5, Key Derivation and Shared Secret (`main.tex:256-264`) | `sharedSecret_agreement` |
| Sections 3.2, 3.3 & 3.6, Secrecy of Alice's Public Key `tc = t • G` (`main.tex:175-209`, `266-274`) | `recoverPointFromPublicPoint`, `aliceDecryptFromPublicPoint`, `aliceDecryptFromPublicPoint_eq_aliceDecryptBSGS`, `aliceDecryptFromPublicPoint_anamorphicEncrypt` |
| Sections 1, 2 & 3.3, Anamorphic Indistinguishability, Plausible Deniability & ECDLP (`main.tex:54`, `62`, `66`, `206`) | `eval_anamorphicEncryptComp_eq_standardElGamalComp`, `dictatorAnamorphicAdvantage_eq_zero`, `dictatorCovertAdvantage_eq_zero`, `plausible_deniability_unique_key`, `covertKeyRecoveryAdvantage_eq_dlAdvantage`, `covertNonceRecoveryAdvantage_eq_dlAdvantage`, `discreteLog_implies_nonceRecovery_negligible`, `ddh_implies_anamorphicBitINDCPA`, `aliceRecoverDiff_of_keyReuse` |
| Section 4, Vanilla vs. BSGS (DLP & ECDLP) (`main.tex:276-337`) | `bruteForceRecoverMul_complete`, `bsgsRecoverBoundMul_complete`, `boundedBSGSOracleBound`, `bruteForceOracle`, `evalPure_groupAnswer_boundedBSGSOracleBound`, `isQueryBounded_boundedBSGSOracleBound`, `bsgsQueryBound_sq_le`, `bsgsQueryBound_lt_bruteForce`, `fullGroupBSGS_correct_and_bounded`, `subgroupBSGS_correct_and_bounded` |
| Abstract & Section 3.2, `secp256k1` / `y² = x³ + 7` & Schnorr Witnesses (`main.tex:54`, `135`) | `affinePointToInt`, `affinePointToInt_injective`, `koblitzCurve`, `secp256k1Curve`, `secp256k1_generator_nonsingular`, `secp256k1Generator`, `addOrderOf_koblitzGen43`, `ellipticCurve_nonvacuity_witness`, `schnorr_nonvacuity_witness` |

## Modeling Notes

- **Integer encoding `Int(rY)`**: Algorithms 1 and 2 (`main.tex:149`, `158`, `223`, `237`) map elliptic curve points to integers via an encoding function `Int(·)`. The algebraic scheme in `Scheme.lean` is stated parametrically for any encoding `intEnc : E → M` into an additive commutative group `M` (requiring no injectivity for Dictator correctness), and `Instantiations.lean` supplies a concrete injective encoding `affinePointToInt` on `WeierstrassCurve.Affine (ZMod p)`.
- **Single-ciphertext secrecy vs. ECDLP hardness (Section 3.3)**: For a single ciphertext with fresh uniform Alice key `t ∈ ZMod q`, `eval_anamorphicEncryptComp_eq_standardElGamalComp` shows that `c₁ = (cm + t) • G` is information-theoretically independent of `cm` (even against an unbounded adversary). Meanwhile, recovering the ephemeral scalar `r = cm + t` from `c₁` or Alice's secret key `t` from `(c₁, cm)` is proved strictly equivalent to the discrete-logarithm problem (`covertNonceRecoveryAdvantage_eq_dlAdvantage`, `covertKeyRecoveryAdvantage_eq_dlAdvantage`, `discreteLog_implies_nonceRecovery_negligible`). Under key reuse across two ciphertexts, `aliceRecoverDiff_of_keyReuse` records that `c₁' - c₁ = (cm₂ - cm₁) • G` leaks `cm₂ - cm₁` via bounded BSGS.
