# Correctness of Extended RSA Public Key Cryptosystem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Dar-jen Chang and Suranjan Gautam**, *"Correctness of Extended RSA Public Key Cryptosystem"* (`arXiv:2512.24531v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Correctness of Extended RSA Public Key Cryptosystem*
- **Author(s)**: Dar-jen Chang, Suranjan Gautam
- **Copyright**: Copyright © 2025 Dar-jen Chang, Suranjan Gautam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.24531 (`arXiv:2512.24531v1`); arXiv cs.CR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, theorems, corollaries, remarks, and worked examples from Sections 1–6 of `arXiv:2512.24531v1`, together with an unconditional proof of the general necessity condition discussed in Subsection 7.1, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero external megatheorems:

1. **Generalized and Extended RSA Encryption and Decryption (Sections 1 & 6)**:
   - Encryption $\mathrm{Enc}(m) = m^e \bmod N$ (`rsaEnc`) and decryption $\mathrm{Dec}(c) = c^d \bmod N$ (`rsaDec`).
   - Existence and uniqueness of the private exponent $d \in [1, \phi(N))$ satisfying $e d \equiv 1 \pmod{\phi(N)}$ when $1 \leq e < \phi(N)$ and $\gcd(e, \phi(N)) = 1$ (`exists_unique_private_exponent`).
   - Equivalence of the correctness conditions $\mathrm{Dec}(\mathrm{Enc}(m)) \equiv m \pmod{N}$, $(m^e)^d \equiv m \pmod{N}$, and exact recovery $\mathrm{Dec}(\mathrm{Enc}(m)) = m$ for $m < N$ (`rsaDec_rsaEnc_modEq_iff`, `rsaDec_rsaEnc_eq_iff_modEq`).
2. **Preliminary Number Theory (Section 2)**:
   - Euclidean division and remainder characterizations on $\mathbb{N}$ and $\mathbb{Z}$ (`nat_div_add_mod`, `int_ediv_add_emod`).
   - Fundamental Theorem of Arithmetic: existence and uniqueness of prime-power factorization for $N > 1$ (`factorization_theorem_exists`, `factorization_theorem_unique`) and prime-exponent bounds for divisors (`dvd_iff_primeFactors_subset_and_factorization_le`, `divisor_factorization_le`, `divisor_prod_primeFactors_eq`).
   - Divisibility by products of coprime divisors (`product_of_divisors`, `product_of_divisors_int`), coprimality of divisors of coprime integers (`coprime_of_divisors`, `coprime_of_divisors_int`), and submultiplicativity / coprime multiplicativity of $\gcd(m, P Q)$ (`gcd_mul_le`, `gcd_mul_eq_of_coprime`, `product_of_gcd`).
   - Congruence modulo coprime factors $N = P Q$ (`congruence_theorem`, `congruence_theorem_int`).
3. **The $\phi\text{-set}$, Euler's Totient Function $\phi(N)$, and Euler's Theorem (Sections 3 & 5)**:
   - The reduced residue set $\phi\text{-set}(N) = \{m \in \{1, \ldots, N\} \mid \gcd(m, N) = 1\}$ (`phiSet`), its bijection with the unit group $(\mathbb{Z}/N\mathbb{Z})^\times$ (`phiSetEquivUnits`, `phiSetEquivUnits_coe`), and its cardinality $|{\phi\text{-set}(N)}| = \phi(N)$ (`card_phiSet_eq_totient`).
   - Evaluation formulas for $\phi(p)$, $\phi(p_1 \cdots p_k)$, $\phi(p_1^{k_1} \cdots p_m^{k_m}) = n \prod (1 - 1/p_i)$, and multiplicativity $\phi(P Q) = \phi(P)\phi(Q)$ for $\gcd(P, Q) = 1$ (`euler_totient_prime`, `euler_totient_prod_primes`, `euler_totient_prod_indexed_primes`, `euler_totient_prod_prime_pow_rat`, `euler_totient_mul_prod_one_sub_inv`, `corollary_euler_totient`).
   - Euler's totient theorem $m^{\phi(N)} \equiv 1 \pmod{N}$ for $\gcd(m, N) = 1$ (`euler_theorem`, `euler_theorem_of_mem_phiSet`).
4. **The Extended Residue Set $\Phi\text{-set}(N)$ and $\Phi(N)$ (Section 4)**:
   - Definition of $\Phi\text{-set}(N) = \{m \in \{1, \ldots, N\} \mid \gcd(P, Q) = 1 \text{ where } P = \gcd(m, N), Q = N / P\}$ (`bigPhiSet`) and $\Phi(N) = |{\Phi\text{-set}(N)}|$ (`bigPhi`).
   - Coprimality $\gcd(m, N / \gcd(m, N)) = 1$ for $m \in \Phi\text{-set}(N)$ (`gcd_div_gcd_eq_one_of_mem_bigPhiSet`), inclusion $\phi\text{-set}(N) \subseteq \Phi\text{-set}(N)$ (`phiSet_subset_bigPhiSet`), and inequality $\phi(N) \leq \Phi(N)$ (`totient_le_bigPhi`).
   - Proof that $\Phi\text{-set}(N) = \{1, \ldots, N\}$ and $\Phi(N) = N$ when $N$ is a product of distinct primes, and the sharp equivalence with `Squarefree N` for $N > 0$ (`phi_set_theorem`, `phi_set_theorem_finset`, `bigPhiSet_eq_Icc_iff_squarefree`, `bigPhi_eq_self_iff_squarefree`).
5. **Correctness of Extended RSA, Worked Examples, and Necessity of $\Phi\text{-set}(N)$ (Sections 6 & 7.1)**:
   - Main theorem: $(m^e)^d \equiv m \pmod{N}$ for all $m \in \Phi\text{-set}(N)$ whenever $1 \leq e$, $1 \leq d$, and $e d \equiv 1 \pmod{\phi(N)}$ (`extended_rsa_correctness`, `extended_rsa_rsaDec_rsaEnc_modEq`, `extended_rsa_rsaDec_rsaEnc_eq`, `generalized_rsa_correctness`).
   - Distinct-prime, squarefree, and classical two-prime RSA corollaries (`corollary_extended_rsa`, `corollary_extended_rsa_finset`, `corollary_extended_rsa_squarefree`, `classical_rsa_correctness`).
   - Worked examples for $N = 10$ ($e = 3, d = 7$) and $N = 20$ ($e = 3, d = 3$), deduced directly from `classical_rsa_correctness` and `extended_rsa_correctness`, together with explicit non-recovery on $\{2, 6, 10, 14, 18\} = \{1, \ldots, 20\} \setminus \Phi\text{-set}(20)$ (`example_10_correctness`, `example_20_correctness_on_bigPhiSet`, `example_20_failures`, `example_20_correctness_iff`).
   - General proof of the necessity condition discussed in Subsection 7.1: for any $N$, $e > 1$, $d \geq 1$, and $1 \leq m \leq N$, $(m^e)^d \equiv m \pmod{N}$ implies $m \in \Phi\text{-set}(N)$, yielding the biconditional characterization `extended_rsa_correctness_iff_mem_bigPhiSet`.

## Section-to-Module Mapping

| Paper Section (`arXiv:2512.24531v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (`section-1`, `subsection-1`) | `Papers/arxiv_2512_24531/ExtendedRSA.lean` | `rsaEnc`, `rsaDec`, `exists_unique_private_exponent`, `rsaDec_rsaEnc_modEq_iff`, `rsaDec_rsaEnc_eq_iff_modEq` |
| Section 2 (`section-2`, `subsection-2-1` to `subsection-2-3`) | `Papers/arxiv_2512_24531/NumberTheory.lean` | `nat_div_add_mod`, `int_ediv_add_emod`, `factorization_theorem_exists`, `factorization_theorem_unique`, `divisor_prod_primeFactors_eq`, `product_of_divisors`, `coprime_of_divisors`, `product_of_gcd`, `congruence_theorem` |
| Section 3 (`section-3`) | `Papers/arxiv_2512_24531/NumberTheory.lean` | `phiSet`, `phiSet_ten`, `phiSetEquivUnits`, `card_phiSet_eq_totient`, `euler_totient_prime`, `euler_totient_prod_primes`, `euler_totient_prod_indexed_primes`, `euler_totient_prod_prime_pow_rat`, `euler_totient_mul_prod_one_sub_inv`, `corollary_euler_totient` |
| Section 4 (`section-4`) | `Papers/arxiv_2512_24531/NumberTheory.lean` | `bigPhiSet`, `bigPhi`, `bigPhiSet_ten`, `bigPhi_ten`, `gcd_div_gcd_eq_one_of_mem_bigPhiSet`, `phiSet_subset_bigPhiSet`, `totient_le_bigPhi`, `phi_set_theorem`, `phi_set_theorem_finset`, `bigPhiSet_eq_Icc_iff_squarefree`, `bigPhi_eq_self_iff_squarefree` |
| Section 5 (`section-5`) | `Papers/arxiv_2512_24531/NumberTheory.lean` | `euler_theorem`, `euler_theorem_of_mem_phiSet` |
| Section 6 (`section-6`) | `Papers/arxiv_2512_24531/ExtendedRSA.lean` | `exists_mul_totient_add_one_of_le`, `pow_mul_totient_add_one_modEq_gcd`, `pow_mul_totient_add_one_modEq_div_gcd`, `extended_rsa_correctness`, `corollary_extended_rsa`, `classical_rsa_correctness`, `example_10_correctness`, `example_20_correctness_on_bigPhiSet`, `example_20_failures`, `example_20_correctness_iff` |
| Subsection 7.1 (`subsection-7-1`) | `Papers/arxiv_2512_24531/ExtendedRSA.lean` | `mem_bigPhiSet_of_pow_pow_modEq`, `extended_rsa_correctness_iff_mem_bigPhiSet` |
