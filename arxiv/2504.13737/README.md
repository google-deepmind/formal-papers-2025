# Breaking ECDSA with Two Affinely Related Nonces (`arXiv:2504.13737`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Breaking ECDSA with Two Affinely Related Nonces* (`arXiv:2504.13737v1`) by Jamie Gilchrist, William J. Buchanan, and Keir Finlow-Bates. All mathematical definitions, derivations, key-recovery theorems, brute-force verification guarantees, concrete elliptic-curve witnesses, and sharpness counterexamples are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Breaking ECDSA with Two Affinely Related Nonces*
- **Author(s)**: Jamie Gilchrist, William J. Buchanan, Keir Finlow-Bates
- **Copyright**: Copyright © 2025 Jamie Gilchrist, William J. Buchanan, Keir Finlow-Bates (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.13737 (`arXiv:2504.13737v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Upstream Carriers

The formalization builds directly on canonical upstream mathematical and cryptographic carriers:

- **Finite fields and modular arithmetic**: `ZMod p` and `ZMod n` from `Mathlib.Data.ZMod.Basic` and `Mathlib.Algebra.Field.ZMod`, together with `Matrix.det_fin_three` from `Mathlib.LinearAlgebra.Matrix.Determinant.Basic`.
- **Short Weierstrass elliptic curves and group law**: `WeierstrassCurve.shortCurve` from `TauCeti.AlgebraicGeometry.EllipticCurve.ShortWeierstrass`, `WeierstrassCurve.Affine.Point` (`AddCommGroup`) from `Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point`, `xCoord`/`yCoord`/`eq_or_eq_neg_of_xCoord_eq` from `TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic`, and `addOrderOf` from `Mathlib.GroupTheory.OrderOfElement`.
- **SHA-256 message hashing**: `Cslib.Crypto.SHA2.sha256` from `CslibFrontier.Crypto.Primitives.Hash.SHA2`, `Cslib.Crypto.Byte` and `Cslib.Crypto.bytesToBitsBE` from `CslibFrontier.Crypto.Primitives.ByteString`, and `Cslib.BitString.binaryValue` from `CslibFrontier.Foundations.Data.BitString.List.Binary`.

## Module Structure

- [`Papers/arxiv_2504_13737.lean`](Papers/arxiv_2504_13737/): root export module.
- [`Papers/arxiv_2504_13737/Background.lean`](Papers/arxiv_2504_13737/Background.lean): Section 2.1 modular arithmetic identities, Section 2.2 short Weierstrass curve equation and affine point-addition/doubling formulas verified against Mathlib's group law, `ZMod n` scalar multiplication on a generator of order `n`, and Section 2.3 / Appendix `gen_keys.py` point-compression injectivity.
- [`Papers/arxiv_2504_13737/ECDSA.lean`](Papers/arxiv_2504_13737/ECDSA.lean): Section 2.3 ECDSA domain parameters, public-key derivation, SHA-256 hash-to-scalar conversion, ECDSA signing and verification correctness, and Section 3 revealed-nonce and nonce-reuse algebraic recovery theorems.
- [`Papers/arxiv_2504_13737/AffineAttack.lean`](Papers/arxiv_2504_13737/AffineAttack.lean): Section 4 step-by-step algebraic derivation of Equation (15) (Equations (7)–(15)), `3 × 3` determinant characterization of the denominator, same-message and counter-nonce specializations, end-to-end ECDSA and SHA-256 key-recovery theorems, Section 4.1 brute-force parameter search soundness/completeness/uniqueness, and Appendix 6.1 integer-modular recovery matching `recover_key.py` (including `secp256k1N`).
- [`Papers/arxiv_2504_13737/Examples.lean`](Papers/arxiv_2504_13737/Examples.lean): unconditional prime-order elliptic-curve witness on $y^2 = x^3 + 7$ over $\mathbb{F}_{43}$ (order $31$, generator $G = (2, 12)$), joint non-vacuity witnesses for general affine, unit-counter, and brute-force recovery over identical messages, and concrete sharpness counterexamples for vanishing denominators.

## Source Correspondence

All declarations live in `namespace Papers.arxiv_2504_13737`.

| Source reference (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Section 2.1 (`main.tex:68-84`): modular arithmetic identities | `nat_mod_add_mod`, `nat_mod_mul_mod`, `nat_mod_add_comm`, `nat_mod_mul_comm`, `nat_mod_add_mul_mod`, `nat_mod_mul_add_mod`, `int_mod_add_mod`, `int_mod_mul_mod`, `int_mod_add_mul_mod`, `int_mod_mul_add_mod` |
| Section 2.2, Eq. (1) (`main.tex:102`): $y^2 = x^3 + ax + b$ | `shortCurve_equation_iff`, `shortCurve_discr` |
| Section 2.2 (`main.tex:118-123`): affine point addition & doubling | `shortCurve_slope_of_x_ne`, `shortCurve_slope_self`, `shortCurve_addX`, `shortCurve_addY`, `shortCurve_point_add_of_x_ne`, `shortCurve_point_add_self_of_two_mul_y_ne_zero` |
| Section 2.2, Eq. (2) (`main.tex:129`): scalar multiplication | `zmodSmul`, `zmodSmul_natCast`, `zmodSmul_add`, `zmodSmul_mul`, `zmodSmul_neg`, `zmodSmul_affine`, `zmodSmul_injective` |
| Section 2.2–2.3, Eqs. (3)–(4) (`main.tex:142, 158, 161`) & `gen_keys.py` (`main.tex:310-313`) | `ECDSAParams`, `ECDSAParams.pubKey`, `ECDSAParams.pubKey_injective`, `compressedPubKey`, `eq_of_compressedPubKey_eq` |
| Section 2.3, Eqs. (5)–(6) (`main.tex:165-174`) & `sign_with_offset.py` (`main.tex:344-353`) | `sha256Nat`, `sha256Scalar`, `sha256Nat_lt`, `ECDSASignature`, `ECDSAParams.rCoord`, `ECDSAParams.signScalar`, `ECDSAParams.signMessage`, `ECDSAParams.IsValidSignature`, `ECDSAParams.Verify`, `ECDSAParams.IsValidSignature.verify` |
| Section 3 (`main.tex:181`): revealed-nonce & nonce-reuse attacks | `revealed_nonce_recovery`, `nonce_reuse_nonce_recovery`, `nonce_reuse_recovery`, `recoverPrivKey_zero_a`, `recoverPrivKey_nonce_reuse` |
| Section 4, Eqs. (9)–(10) & derivation steps (Eqs. (7)–(14), `main.tex:201-234`) | `nonce_eq_div_s`, `affine_substitution_eq`, `affine_mul_s2_eq`, `affine_collect_priv_eq`, `affine_factor_priv_eq`, `affine_cleared_denom_eq`, `affine_system_det_eq_den` |
| Section 4, Eq. (15) (`main.tex:238-243`) | `affineRecoveryNum`, `affineRecoveryDen`, `recoverPrivKey`, `privKey_eq_recoverPrivKey`, `privKey_eq_recoverPrivKey_same_message`, `privKey_eq_recoverPrivKey_counter`, `affineRecoveryDen_ne_zero_iff`, `ecdsa_affine_nonce_key_recovery`, `ecdsa_affine_nonce_key_recovery_sha256`, `ecdsa_affine_nonce_key_recovery_same_message_sha256` |
| Section 4.1 (`main.tex:267-271`): brute-forcing `(a, b)` | `ECDSAParams.testAffineCandidate`, `ECDSAParams.testAffineCandidate_sound`, `ECDSAParams.testAffineCandidate_complete`, `ECDSAParams.bruteForceAffine`, `ECDSAParams.bruteForceAffine_eq_singleton` |
| Appendix 6.1, `recover_key.py` (`main.tex:369-392`) | `secp256k1N`, `secp256k1N_pos`, `privKey_eq_of_isUnit_den`, `recover_key_int_mod`, `recover_key_nat_val` |
| Intended-domain witnesses & denominator sharpness | `ecdsaParams43`, `witness_affine_same_message`, `witness_counter_same_message`, `witness_bruteForce_same_message`, `counterexample_neg_nonce_den_zero`, `counterexample_counter_nonce_den_zero` |

## Formalization Notes

1. **Non-vanishing denominator condition for Equation (15) (`main.tex:38, 240, 280`, `arXiv:2504.13737v1`)**:
   Section 4 derives the closed-form recovery formula `priv = (a * s₂ * h₁ - h₂ * s₁ + b * s₁ * s₂) / (r₂ * s₁ - a * r₁ * s₂) mod n` (Equation (15), `main.tex:240`; note that the comment in `recover_key.py` at `main.tex:385` refers to it as Equation (7), whereas compiled Equation (7) is the affine recurrence `k_{n+1} = a * k_n + b` at `main.tex:201`) and states in the abstract and conclusion (`main.tex:38, 280`) that any known affine relation `k₂ = a * k₁ + b` between two distinct nonces yields private-key recovery, without recording the invertibility condition `r₂ * s₁ - a * r₁ * s₂ ≢ 0 (mod n)` (equivalently `a * (r₂ * h₁ - r₁ * h₂) + b * r₂ * s₁ ≢ 0 (mod n)` by `affineRecoveryDen_ne_zero_iff`, which is the determinant of the `3 × 3` linear system in `(k₁, k₂, priv)` by `affine_system_det_eq_den`).
   When this denominator vanishes, the linear system becomes underdetermined (`linear_system_underdetermined_of_den_eq_zero`) and modular inversion in Equation (15) and `recover_key.py` fails, even when both ECDSA signatures are valid and use distinct nonces:
   - **Negated nonces (`a = -1, b = 0`, same message)**: for every valid signature `(r, s)` with nonce `k`, the distinct nonce `-k` (over odd prime order `n`) signs the same message hash with valid signature `(r, -s)`, causing both denominator and numerator to vanish identically (`affineRecoveryDen_eq_zero_of_neg_nonce_same_message`; concrete curve witness in `Papers.arxiv_2504_13737.counterexample_neg_nonce_den_zero`).
   - **Unit counter (`a = 1, b = 1`, same message)**: even for the paper's counter-nonce relation `k₂ = k₁ + 1` (`main.tex:203`) with distinct `r`-coordinates `r₁ ≠ r₂`, an unlucky message hash makes `r₂ * s₁ - r₁ * s₂ ≡ 0 (mod n)` — demonstrated concretely on $y^2 = x^3 + 7 / \mathbb{F}_{43}$ (order $31$) with `priv = 7`, `k₁ = 2`, `k₂ = 3`, `h₁ = h₂ = 5`, and valid signatures `(7, 27)` and `(4, 11)` in `Papers.arxiv_2504_13737.counterexample_counter_nonce_den_zero`.
   - **Sharp repair**: adding the exact non-degeneracy hypothesis `affineRecoveryDen r₁ s₁ r₂ s₂ a ≠ 0` (or `IsUnit` in a general commutative ring / `ZMod n`) makes `privKey_eq_recoverPrivKey`, `ecdsa_affine_nonce_key_recovery`, `ECDSAParams.bruteForceAffine_eq_singleton`, and `recover_key_int_mod` unconditionally valid, while `affine_cleared_denom_eq` holds without any invertibility hypothesis.

2. **Curve base field $\mathbb{F}_p$ vs. subgroup order $n$ (`main.tex:150` vs. `main.tex:207, 240, 337, 383`)**:
   Section 2.3 informally writes that `priv` and `k` are drawn from $\mathbb{F}_p$, whereas Section 4 and Appendix 6.1 work modulo the prime order `n` of the generator point `G`. The formalization cleanly distinguishes the base field `ZMod p` of the curve from the scalar field `ZMod n` of keys, nonces, and signature components (`ECDSAParams p n`, instantiated with `p = 43 ≠ 31 = n` in `ecdsaParams43`).

3. **Background notation clarifications (`main.tex:68-84, 118-123`)**:
   In Section 2.1, the left-distributivity identity (`main.tex:83`) omits the outer `\bmod p` on the left-hand side (consistent with the surrounding convention in `main.tex:66, 86` that all operations are evaluated modulo `p`); `Background.lean` proves the exact modular identities with explicit outer `% p`. In Section 2.2, the affine point-addition table (`main.tex:118-123`) omits the point at infinity for inverse pairs (`x₁ = x₂, y₁ = -y₂`) and 2-torsion doubling (`2 * y₁ = 0`); `Background.lean` works with Mathlib's complete `WeierstrassCurve.Affine.Point` group law and proves exact agreement with the table in the non-vertical cases (`x₁ ≠ x₂` and `2 * y₁ ≠ 0`).
