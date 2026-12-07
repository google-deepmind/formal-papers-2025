# DM-RSA: An Extension of RSA with Dual Modulus (`arXiv:2507.14197v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, constructions, worked example, and theorems of
*DM-RSA: An Extension of RSA with Dual Modulus* (`arXiv:2507.14197v1`) by Andriamifidisoa Ramamonjy
and Rufine Marius Lalasoa, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

- **Paper**: Andriamifidisoa Ramamonjy, Rufine Marius Lalasoa, *DM-RSA: An Extension of RSA with Dual Modulus*, `arXiv:2507.14197v1` (July 2025).

### 1. Example 2.2 First-Branch Ciphertext Residue (`DRSA-ENG-2.tex`, lines 86, 92, 97, 101, and 102, `arXiv:2507.14197v1`)

- **Compiled source statement**:
  In Example 2.2 (`DRSA-ENG-2.tex`, lines 65–104 of `arXiv:2507.14197v1`), with parameters $p_1 = 53$, $q_1 = 97$, $N_1 = 5141$, $\varphi(N_1) = 4992$, $p_2 = 61$, $q_2 = 89$, $N_2 = 5429$, $\varphi(N_2) = 5280$, public exponent $k = 7$, private exponents $d_1 = 4279$ and $d_2 = 2263$, and message $z = 65$, lines 86 and 101 state:
  $$E_7(65) = (65^7 \bmod 5141,\ 65^7 \bmod 5429) = (2979,\ 3757),$$
  line 92 states:
  $$2979^{4279} \bmod 5141 = 65,$$
  and lines 97 and 102 conclude that CRT decryption of $(2979, 3757)$ returns $z = 65$.
- **Note**:
  All key-generation values ($N_1 = 5141$, $\varphi(N_1) = 4992$, $N_2 = 5429$, $\varphi(N_2) = 5280$, $\gcd(7, 4992) = \gcd(7, 5280) = 1$, $d_1 = 4279$, $d_2 = 2263$) and the second-branch calculations ($65^7 \bmod 5429 = 3757$ and $3757^{2263} \bmod 5429 = 65$) are exact. However, for the first modulus $N_1 = 5141$:
  $$65^7 = 4\,902\,227\,890\,625 = 953\,555\,318 \times 5141 + 787,$$
  so $65^7 \bmod 5141 = 787 \neq 2979$. The printed value $2979$ is the residue $2211^7 \bmod 5141 = 2979$, raising $2979$ to the private exponent $d_1 = 4279$ modulo $5141$ yields $2979^{4279} \bmod 5141 = 2211 \neq 65$, and CRT decryption of $(2979, 3757)$ does not return $65$.
- **Lean counterexample / disproof**:
  In `Papers/arxiv_2507_14197/Example.lean`:
  - `Papers.arxiv_2507_14197.example_pow_65_7_mod_5141_ne_2979` proves `(encrypt 5141 5429 7 65).1 = 65 ^ 7 % 5141 ∧ 65 ^ 7 % 5141 ≠ 2979`.
  - `Papers.arxiv_2507_14197.example_encrypt_65_ne_2979_3757` proves `encrypt 5141 5429 7 65 ≠ (2979, 3757)`.
  - `Papers.arxiv_2507_14197.example_pow_2979_4279_mod_5141_eq_2211` and `Papers.arxiv_2507_14197.example_pow_2979_4279_mod_5141_ne_65` prove `2979 ^ 4279 % 5141 = 2211` and `2979 ^ 4279 % 5141 ≠ 65`.
  - `Papers.arxiv_2507_14197.example_decrypt_2979_3757_ne_65` proves `decrypt example_coprime_moduli 4279 2263 2979 3757 ≠ 65`.
- **Formalized statement**:
  With the exact first ciphertext residue $w_1 = 65^7 \bmod 5141 = 787$ and second ciphertext residue $w_2 = 65^7 \bmod 5429 = 3757$, encryption gives $E_7(65) = (787, 3757)$, the first branch decrypts to $787^{4279} \bmod 5141 = 65$, the second branch decrypts to $3757^{2263} \bmod 5429 = 65$, and Chinese Remainder Theorem reconstruction yields $D_{4279, 2263}(787, 3757) = 65$. These amended statements are proved in `Papers.arxiv_2507_14197.example_encrypt_65`, `Papers.arxiv_2507_14197.example_branch₁_recover`, `Papers.arxiv_2507_14197.example_branch₂_recover`, and `Papers.arxiv_2507_14197.example_decrypt_787_3757`.

## Source & Attribution

- **Title**: *DM-RSA: An Extension of RSA with Dual Modulus*
- **Author(s)**: Andriamifidisoa Ramamonjy, Rufine Marius Lalasoa
- **Copyright**: Copyright © 2025 Andriamifidisoa Ramamonjy, Rufine Marius Lalasoa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.14197 (`arXiv:2507.14197v1`); arXiv cs.CR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

The paper introduces **DM-RSA (Dual Modulus RSA)**, an extension of the RSA public-key cryptosystem
that operates symmetrically on two independent semiprime moduli $N_1 = p_1 q_1$ and
$N_2 = p_2 q_2$ generated from four distinct prime numbers $p_1, q_1, p_2, q_2$.

In the source preprint, Theorem 2.3's computational-hardness assumption ("factoring $N_1$ or $N_2$
is computationally difficult") and physical timing side-channel discussion are stated informally
without a formal complexity-theoretic or physical-leakage model. This formalization proves the exact
algebraic, number-theoretic, black-box reduction, and uniform-distribution statistical independence
theorems underlying Definition 2.1, Example 2.2, and Theorem 2.3 (Points 1–4):

1. **Key Generation, Encryption, and CRT Decryption (Definition 2.1)**:
   - Euler's totients of the dual moduli satisfy $\varphi(N_i) = (p_i - 1)(q_i - 1) \ge 2$ for
     $i \in \{1, 2\}$, and pairwise distinctness of the four primes implies $\gcd(N_1, N_2) = 1$.
   - For a public exponent $k$ coprime to both $\varphi(N_1)$ and $\varphi(N_2)$, there exist unique
     private exponents $d_i < \varphi(N_i)$ satisfying $k d_i \equiv 1 \pmod{\varphi(N_i)}$.
   - Encryption maps a message $z$ to the dual ciphertext pair
     $$E_k(z) = (z^k \bmod N_1,\ z^k \bmod N_2),$$
     and decryption recombines the two branch decryptions via the Chinese Remainder Theorem:
     $$D_{d_1, d_2}(w_1, w_2) = \mathrm{CRT}(w_1^{d_1} \bmod N_1,\ w_2^{d_2} \bmod N_2).$$
   - Both the natural-number formulation (via `Nat.chineseRemainder`) and the canonical residue-ring
     formulation on $\mathbb{Z}/(N_1 N_2)\mathbb{Z}$ and
     $(\mathbb{Z}/N_1\mathbb{Z}) \times (\mathbb{Z}/N_2\mathbb{Z})$ (via `ZMod.chineseRemainder`)
     are formalized together with compatibility bridges.

2. **DM-RSA Correctness, Factorization Equivalence, Classical RSA Reduction, Redundancy, and Branch
   Independence (Theorem 2.3)**:
   - **Main Statement (Black-Box Reduction from Classical RSA)**: Any exact DM-RSA inverter
     $A: (\mathbb{Z}/N_1\mathbb{Z}) \times (\mathbb{Z}/N_2\mathbb{Z}) \to
     \mathbb{Z}/(N_1 N_2)\mathbb{Z}$ yields a single-query exact classical RSA inverter on
     $\mathbb{Z}/N_1\mathbb{Z}$ and on $\mathbb{Z}/N_2\mathbb{Z}$; more generally, for any
     imperfect adversary $A$, there exist auxiliary residues $r_2 \in \mathbb{Z}/N_2\mathbb{Z}$
     (resp. $r_1 \in \mathbb{Z}/N_1\mathbb{Z}$) achieving a uniform classical-RSA inversion success
     fraction at least as large as $A$'s DM-RSA success fraction.
   - **Point 1 (Factorization and Totient Equivalence)**: For a semiprime modulus $N = p q$ with
     distinct primes $p < q$, knowing $(N, \varphi(N))$ uniquely determines $\{p, q\}$ via
     $s = p + q = N + 1 - \varphi(N)$ and constructively recovers both prime factors via
     $p = (s - \lfloor\sqrt{s^2 - 4 N}\rfloor)/2$ and $q = (s + \lfloor\sqrt{s^2 - 4 N}\rfloor)/2$.
   - **Point 2 (Moduli Redundancy Under Partial Compromise)**: Compromising a single modulus (for
     instance, observing $w_1 = (E_k(z))_1$ and even factoring $N_1$ to learn $d_1$ and
     $z \bmod N_1 = w_1^{d_1}$) does not determine $z < N_1 N_2$: for every candidate residue
     $r_2 < N_2$, there exists a unique message $z < N_1 N_2$ with $(E_k(z))_1 = w_1$ and
     $z \bmod N_2 = r_2$. In $\mathbb{Z}/(N_1 N_2)\mathbb{Z}$, the fiber over any fixed first
     ciphertext $w_1 \in \mathbb{Z}/N_1\mathbb{Z}$ has cardinality $N_2 = p_2 q_2 > 1$, and
     symmetrically the fiber over any fixed second ciphertext $w_2 \in \mathbb{Z}/N_2\mathbb{Z}$
     has cardinality $N_1 = p_1 q_1 > 1$.
   - **Point 3 (Decryption Correctness via CRT)**: For all natural numbers $z$ (including messages
     not coprime to $N_1$ or $N_2$), $(z^k \bmod N_i)^{d_i} \equiv z \pmod{N_i}$ for $i \in \{1, 2\}$,
     and Chinese Remainder Theorem reconstruction satisfies
     $D_{d_1, d_2}(E_k(z)) = z \bmod (N_1 N_2)$, so $D_{d_1, d_2}(E_k(z)) = z$ for all
     $z < N_1 N_2$. On residue rings, $E_k$ and $D_{d_1, d_2}$ form a bundled multiplicative
     equivalence $\mathbb{Z}/(N_1 N_2)\mathbb{Z} \simeq^* (\mathbb{Z}/N_1\mathbb{Z}) \times
     (\mathbb{Z}/N_2\mathbb{Z})$.
   - **Point 4 (Statistical Branch Independence)**: The maps
     $z \mapsto ((E_k(z))_1, z \bmod N_2)$ and $z \mapsto (z \bmod N_1, (E_k(z))_2)$ are bijections
     $\mathbb{Z}/(N_1 N_2)\mathbb{Z} \simeq (\mathbb{Z}/N_1\mathbb{Z}) \times
     (\mathbb{Z}/N_2\mathbb{Z})$, and under the uniform distribution on
     $\mathbb{Z}/(N_1 N_2)\mathbb{Z}$, any observable event $A \subseteq \mathbb{Z}/N_1\mathbb{Z}$
     on the first modulus branch is statistically independent of any event
     $B \subseteq \mathbb{Z}/N_2\mathbb{Z}$ on the second modulus branch (both for opposite
     plaintext residues and for the two ciphertext components).

3. **Worked Verification of Example 2.2**:
   - Verifies all parameters of Example 2.2 ($p_1 = 53, q_1 = 97, N_1 = 5141, \varphi(N_1) = 4992$,
     $p_2 = 61, q_2 = 89, N_2 = 5429, \varphi(N_2) = 5280$, $k = 7, d_1 = 4279, d_2 = 2263$,
     $z = 65$), proves the arithmetic discrepancy on the printed first ciphertext residue
     ($65^7 \bmod 5141 = 787 \neq 2979$; see `## Formalization Notes`), verifies repaired encryption and CRT
     decryption recovery $D_{4279, 2263}(787, 3757) = 65$, and instantiates the main Definition 2.1
     and Theorem 2.3 theorems on this parameter set.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Section-to-Module Mapping

| Paper Section / Item (`arXiv:2507.14197v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2, Definition 2.1 (DM-RSA Encryption & CRT Decryption) | `Papers/arxiv_2507_14197/DualModulusRSA.lean` | `publicKey`, `privateKey`, `totient_prime_mul`, `coprime_prime_mul_prime_mul`, `privateExponent`, `privateExponent_eq_of_modEq`, `exists_privateExponent`, `encrypt`, `decrypt`, `decrypt_lt_mul`, `decrypt_modEq_unique`, `decrypt_eq_of_modEq`, `encryptZMod`, `decryptZMod`, `natCast_decrypt_eq_decryptZMod` |
| Section 2, Theorem 2.3 (Main Statement, Point 1, and Point 3) | `Papers/arxiv_2507_14197/Correctness.lean` | `pow_modEq_self_of_prime_mul`, `rsa_recover_mod`, `decrypt_encrypt_mod`, `decrypt_encrypt_eq`, `decrypt_encrypt_eq_of_primes`, `encrypt_decrypt_eq`, `decryptZMod_encryptZMod`, `encryptZMod_decryptZMod`, `dmRsaEquiv`, `prime_sum_eq_of_totient`, `prime_factors_eq_of_mul_and_totient`, `prime_diff_sq_eq_of_totient`, `recover_primes_of_mul_and_totient`, `rsa_invert_left_of_dmRsa_invert`, `rsa_invert_right_of_dmRsa_invert`, `exists_rsa_advantage_left_of_dmRsa_advantage`, `exists_rsa_advantage_right_of_dmRsa_advantage` |
| Section 2, Theorem 2.3 (Point 2 and Point 4) | `Papers/arxiv_2507_14197/Redundancy.lean` | `exists_unique_message_of_first_ciphertext`, `exists_unique_message_of_second_ciphertext`, `firstCiphertext_eq_iff_castHom_eq`, `firstCiphertextSecondResidueEquiv`, `secondCiphertextFirstResidueEquiv`, `card_messages_with_first_ciphertext`, `one_lt_card_messages_with_first_ciphertext`, `card_messages_with_second_ciphertext`, `one_lt_card_messages_with_second_ciphertext`, `branch_independence_firstCiphertext_secondResidue`, `branch_independence_firstResidue_secondCiphertext`, `branch_independence_ciphertexts` |
| Section 2, Example 2.2 (Worked Numerical Example) | `Papers/arxiv_2507_14197/Example.lean` | `example_N₁_eq`, `example_phi₁_eq`, `example_N₂_eq`, `example_phi₂_eq`, `example_publicKey`, `example_privateKey`, `example_coprime_moduli`, `example_k_coprime`, `example_d₁_inv`, `example_d₂_inv`, `example_d₁_eq`, `example_d₂_eq`, `example_encrypt_65`, `example_branch₁_recover`, `example_branch₂_recover`, `example_decrypt_787_3757`, `example_pow_65_7_mod_5141_ne_2979`, `example_pow_2979_4279_mod_5141_ne_65`, `example_decrypt_2979_3757_ne_65`, `example_decrypt_encrypt_of_primes`, `example_recover_primes₁`, `example_card_messages_first_ciphertext`, `example_card_messages_second_ciphertext` |
