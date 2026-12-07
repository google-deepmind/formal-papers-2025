# LightDSA: Mathematical Foundations of RSA, DSA, ECDSA, and EdDSA (`arXiv:2505.23773`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical digital signature algorithms, correctness proofs,
algebraic nonce-reuse security claims, and elliptic curve form foundations from Section 2 of
Serengil and Ozpinar (`arXiv:2505.23773`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

**Scope:** All mathematical definitions, signing/verification equations, correctness proofs, and
algebraic security statements in Section 2 (`main.tex:122-511`), together with complete abelian
group laws and concrete prime-order generators for LightDSA's elliptic curve families (prime-field
Weierstrass, binary-field Koblitz, prime-field Edwards, and twisted Edwards), are formalized in
`namespace Papers.arxiv_2505_23773`. Sections 3–4 (`main.tex:514-893`) consist of Python library
usage examples and empirical runtime benchmark tables without mathematical theorems and are out of
scope.

## Source & Attribution

- **Title**: *LightDSA: A Python-Based Hybrid Digital Signature Library and Performance Analysis of RSA, DSA, ECDSA and EdDSA in Variable Configurations, Elliptic Curve Forms and Curves*
- **Author(s)**: Sefik Serengil, Alper Ozpinar
- **Copyright**: Copyright © 2025 Sefik Serengil, Alper Ozpinar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.23773 (`arXiv:2505.23773v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules & Source Correspondence

All declarations are re-exported by `Papers/arxiv_2505_23773.lean` under
`namespace Papers.arxiv_2505_23773`.

| Module | Paper Section / Equations (`main.tex`) | Key Formalized Results |
| :--- | :--- | :--- |
| `Papers/arxiv_2505_23773/RSA.lean` | §2.1 RSA (`main.tex:122-198`, `eq:rsa_encrypt`–`eq:rsa_proof_3_3`) | `rsaSign` (`Cslib.Crypto.rsaInvert`), `rsaVerifyVal` (`Cslib.Crypto.rsaEval`), `rsa_euler_step`, `rsa_sign_verify_of_coprime`, `rsa_coprime_sharp`, `rsa_sign_verify_desc` (`Cslib.Crypto.rsaEval_rsaInvert_mod`), `rsa_verifyVal_sign_desc_lt`, `rsa_nonvacuity` |
| `Papers/arxiv_2505_23773/DSA.lean` | §2.2 DSA (`main.tex:202-343`, `eq:dsa_1`–`eq:dsa_21`) | `DSAParams`, `DSAParams.g_pow_q_mod_p`, `DSAParams.orderOf_g_eq_q`, `DSAParams.verify_exponent_identity`, `DSAParams.verify_pow_mod_p`, `DSAParams.verify_correct`, `DSAParams.verify_correct_factored`, `dsa_eq11_counterexample`, `dsa_nonvacuity` |
| `Papers/arxiv_2505_23773/EdwardsGroup.lean` | Edwards & Twisted Edwards curve forms (`main.tex:108, 679-798`) | Complete abelian group law `AddCommGroup (EdwardsPoint E hd)` via explicit birational isomorphism `edwardsPointEquivWeierstrass` (`2 ≠ 0`) and characteristic-`2` classification; `TwistedEdwardsCurve`, `AddCommGroup (TwistedEdwardsPoint T hc hd)`, `TwistedEdwardsPoint.addEquivEdwards`, coordinate formulas `add_x`/`add_y`/`neg_x`/`neg_y` |
| `Papers/arxiv_2505_23773/EllipticForms.lean` | Curve families (`main.tex:93, 106-110, 516, 599-798`) | `weierstrassXCoord`, `koblitzCurve`, `koblitzCurve_Δ_of_char_two`, `koblitzCurve_isElliptic`, `GF8`/`gf8ToNat`, concrete prime-order generators `secp13k1_order7_witness`, `koblitz_gf8_order7_witness`, `edwards19_order5_witness`, `twistedEdwards13_order3_witness` |
| `Papers/arxiv_2505_23773/ECDSA.lean` | §2.3 ECDSA (`main.tex:347-432`, `eq:ecdsa_1`–`eq:ecdsa_10`, `main.tex:363`) | `ecdsa_verify_point_eq`, `ecdsa_verify_correct`, `ecdsa_nonce_point_ne_zero`, nonce-reuse recovery `ecdsa_nonce_reuse_recovers_nonce` / `ecdsa_nonce_reuse_recovers_key` / `ecdsa_nonce_reuse_recovers_key_closed`, hybrid curve instantiations, birational transport `ecdsa_verifyPoint_edwardsEquivWeierstrass`, and four non-vacuity witnesses (`ecdsa_weierstrass_nonvacuity`, `ecdsa_koblitz_nonvacuity`, `ecdsa_edwards_nonvacuity`, `ecdsa_twistedEdwards_nonvacuity`) |
| `Papers/arxiv_2505_23773/EdDSA.lean` | §2.4 EdDSA (`main.tex:433-511`, `eq:eddsa_public`–`eq:eddsa_5_2`, `main.tex:442`) | `eddsa_verify_correct`, `eddsa_full_scheme_correct`, reduced-scalar `eddsa_verify_correct_mod`, nonce-reuse recovery `eddsa_nonce_reuse_recovers_key`, birational equivalence `eddsa_verify_edwardsEquivWeierstrass`, hybrid curve instantiations, and four non-vacuity witnesses (`eddsa_edwards_nonvacuity`, `eddsa_twistedEdwards_nonvacuity`, `eddsa_weierstrass_nonvacuity`, `eddsa_koblitz_nonvacuity`) |

### Upstream Library Reuse

- **CSLib / `cslib-frontier`**:
  - `Cslib.Crypto.RSADesc`, `Cslib.Crypto.rsaInvert`, `Cslib.Crypto.rsaEval`,
    `Cslib.Crypto.rsaEval_rsaInvert_mod`, and `Cslib.Crypto.rsaEval_rsaInvert`
    (`CslibFrontier.Crypto.Computational.RSATrapdoor`).
  - `EdwardsCurve`, `EdwardsCurve.Point`, `EdwardsCurve.add`, `EdwardsCurve.neg`,
    `EdwardsCurve.denom_ne_zero`
    (`CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.Edwards`), extended in
    `EdwardsGroup.lean` with full associativity and a birational additive isomorphism to
    Weierstrass form.
  - `MontgomeryCurve`, `MontgomeryCurve.Point`, `MontgomeryCurve.toWeierstrass`, and
    `MontgomeryCurve.toWeierstrassEquiv`
    (`CslibFrontier.Foundations.AlgebraicGeometry.EllipticCurve.Montgomery`).
- **Mathlib**: `WeierstrassCurve`, `WeierstrassCurve.Affine.Point` (`AddCommGroup`), `ZMod`,
  `Nat.totient`, `Nat.ModEq`, `AdjoinRoot`, and `orderOf`/`addOrderOf`.

## Formalization Notes

- **DSA verification equation `eq:dsa_11` (`main.tex:272`, `arXiv:2505.23773`)**: The displayed
  verification check in Equation `eq:dsa_11` writes
  `((g ^ u₁ mod p) * (y ^ u₂ mod p)) mod q = r`, omitting the outer reduction modulo `p` before
  reducing modulo `q`. Under all standing and local hypotheses of Section 2.2, the literal
  expression can fail to equal `r`: `Papers.arxiv_2505_23773.dsa_eq11_counterexample` proves that
  for `p = 7`, `q = 3`, `h = 2`, `g = 4`, `x = 1`, `k = 2`, `H(m) = 2` (with `r = 2 ≠ 0` and
  `s = 2 ≠ 0`), literal `eq:dsa_11` evaluates to `1 ≠ 2 = r`. The paper's own proof concludes with
  Equation `eq:dsa_21` (`main.tex:342`), `((g ^ u₁ * y ^ u₂) mod p) mod q = r`, which is proved in
  full generality in `Papers.arxiv_2505_23773.DSAParams.verify_correct` and its factored form
  `(((g ^ u₁ mod p) * (y ^ u₂ mod p)) mod p) mod q = r` in
  `Papers.arxiv_2505_23773.DSAParams.verify_correct_factored`.
