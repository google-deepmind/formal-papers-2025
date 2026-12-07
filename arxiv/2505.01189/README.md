# Principal Non-singularity of Fourier Matrices on $\mathbb Z_p \times \mathbb Z_q$ and $\mathbb Z_2^k \times \mathbb Z_q$

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Principal Non-singularity of Fourier Matrices on $\mathbb Z_p \times \mathbb Z_q$ and $\mathbb Z_2^k \times \mathbb Z_q$*
- **Author(s)**: Weiqi Zhou
- **Copyright**: Copyright © 2026 Weiqi Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.01189 (`arXiv:2505.01189v3`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, structural identities, lemmas (Lemmas 1–5), the main theorem (Theorem 1), corollaries (Corollaries 1–2), non-vacuity witnesses, and finite-permutation verifications from `fpq.tex` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

## Module Overview

- `Papers/arxiv_2505_01189.lean`: Public umbrella module re-exporting the entire formalization.
- `Papers/arxiv_2505_01189/Basic.lean`: Principal submatrices and minors (`principalSubmatrix`, `principalMinor`), `IsPrincipallyNonsingular`, `IsPrincipallyNonsingularUponPerm`, unnormalized Fourier matrices (`fourierMatrix`, `complexFourierMatrix`, `prodFourierMatrix`), Kronecker product and Chinese Remainder Theorem permutation identities, and baseline examples ($F_2$ principally non-singular, $F_4$ principally singular).
- `Papers/arxiv_2505_01189/PolynomialMultiplicity.lean`: Frenkel's root-multiplicity vs. sparsity bound over integral domains (`rootMultiplicity_lt_support_card`, `lt_support_card_of_X_sub_C_pow_dvd`) and sharpness counterexamples at $a = 0$ and $\deg p \ge \operatorname{char} D$.
- `Papers/arxiv_2505_01189/CyclotomicIdeals.lean`: Cyclotomic subrings $\mathbb Z[\zeta_n] \subseteq \mathbb C$, prime ideals $\langle 1 - \zeta_q \rangle$, residue field isomorphisms $\mathbb Z[\zeta_{mq}]/\langle 1 - \zeta_q \rangle \simeq+* \mathbb F_{q^{\varphi(m)}}$, persistence of primitive $p$-th roots modulo $\langle 1 - \zeta_q \rangle$, and $\mathbb Z[\zeta_{2q}] = \mathbb Z[\zeta_q]$ with $\mathbb Z[\zeta_q]/\langle 1 - \zeta_q \rangle \simeq+* \mathbb Z/q\mathbb Z$.
- `Papers/arxiv_2505_01189/MainTheorem.lean`: Main criterion for principal non-singularity of $F \otimes F_n$ (`isPrincipallyNonsingular_kronecker_fourierMatrix_subring`, `isPrincipallyNonsingular_kronecker_fourierMatrix`, `isPrincipallyNonsingular_kronecker_fourierMatrix_of_pow`).
- `Papers/arxiv_2505_01189/FiniteFieldChebotarev.lean`: Chebotarëv's theorem over $\mathbb Z[\zeta_p]$ and $\mathbb C$ proved via bialternant Schur factorization, effective threshold `zhangThreshold` ($\Gamma_p$), finite-field Chebotarëv theorem over $\mathbb F_{q^{p-1}}$, principal non-singularity of $F_p \otimes F_q$ and $F_{pq}$ upon permutation, and Dirichlet prime-progression non-vacuity.
- `Papers/arxiv_2505_01189/WalshKronecker.lean`: Iterated Kronecker powers $F_2^{\otimes k}$ and Walsh indexing on $\mathbb Z_2^k$, verified column permutations for $k = 1, 2, 3$ (including the exact count of `8` valid permutations for $k = 2$), and principal non-singularity upon permutation of $F_2^{\otimes k} \otimes F_q$ and the Fourier matrix on $\mathbb Z_2^k \times \mathbb Z_q$.

## Source-to-Lean Correspondence

| Source Reference (`fpq.tex`) | Informal Role | Lean Declaration (`Papers.arxiv_2505_01189`) | Lean File | Status | Fidelity | Notes |
| --- | --- | --- | --- | --- | --- | --- |
| Sec. 1, para. 1 | Principal submatrix, minor, principally non-singular (upon permutation) | `principalSubmatrix`, `principalMinor`, `IsPrincipallyNonsingular`, `IsPrincipallyNonsingularUponPerm` | `Basic.lean` | Formalized | Exact | Polymorphic over index type `α` and commutative ring `R` |
| Sec. 1, para. 2 | Unnormalized Fourier matrices $F_n$ and on $\prod_\ell \mathbb Z_{n_\ell}$ | `fourierMatrix`, `complexFourierMatrix`, `prodFourierMatrix`, `fourierMatrix_eq_vandermonde` | `Basic.lean` | Formalized | Exact | Includes Vandermonde identification |
| Sec. 1, para. 3 | Baseline examples: $F_2$ principally non-singular, $F_4[\{0,2\},\{0,2\}]$ singular | `isPrincipallyNonsingular_complexFourierMatrix_two`, `not_isPrincipallyNonsingular_complexFourierMatrix_four` | `Basic.lean` | Formalized | Exact | Direct principal-minor verification |
| Sec. 1, Eq. `\label{EqDefK}` & para. 6 | Kronecker product $F_m \otimes F_n$, swap, and CRT permutation equivalence with $F_{mn}$ | `fourierMatrix_kronecker_apply`, `fourierMatrix_kronecker_eq_prodFourierMatrix`, `fourierMatrix_kronecker_swap`, `fourierMatrix_kronecker_perm_fourierMatrix_of_coprime` | `Basic.lean` | Formalized | Exact | Uses `ZMod.chineseRemainder` |
| Sec. 2, Lemma 1 | Root multiplicity $m < h$ (number of non-zero coefficients) over integral domains | `rootMultiplicity_lt_support_card`, `lt_support_card_of_X_sub_C_pow_dvd` | `PolynomialMultiplicity.lean` | Formalized | Exact | Includes sharpness witnesses at $a = 0$ and $\operatorname{char} D = 3$ |
| Sec. 2, Theorem 1 | Principal non-singularity of $F \otimes F_n$ from residue-domain criterion | `isPrincipallyNonsingular_kronecker_fourierMatrix_subring`, `isPrincipallyNonsingular_kronecker_fourierMatrix`, `isPrincipallyNonsingular_kronecker_fourierMatrix_of_pow` | `MainTheorem.lean` | Formalized | Exact | Faithful adjugate / Cramér + Lemma 1 induction proof |
| Sec. 2, Lemma 2 | $\langle 1 - \zeta_q \rangle$ prime in $\mathbb Z[\zeta_{mq}]$ iff $q$ generates $\mathbb Z_m^*$, with quotient $\mathbb F_{q^{\varphi(m)}}$ | `isPrime_span_one_sub_zetaRight_iff`, `cyclotomicQuotientEquivGaloisField` | `CyclotomicIdeals.lean` | Formalized | Exact | Uses cyclotomic ramification and inertia degrees |
| Sec. 2, Lemma 3 | Image of $\zeta_p$ in $\mathbb Z[\zeta_{pq}]/\langle 1 - \zeta_q \rangle$ remains a primitive $p$-th root | `isPrimitiveRoot_quotient_zetaLeft` | `CyclotomicIdeals.lean` | Formalized | Exact | Holds for any proper ideal containing $1 - \zeta_q$ |
| Sec. 2, Lemma 4 | Finite-field Chebotarëv theorem over $\mathbb F_{q^{p-1}}$ for $q > \Gamma_p$ | `zhangThreshold`, `zhang_chebotarev_field`, `zhang_chebotarev_galoisField` | `FiniteFieldChebotarev.lean` | Formalized | Exact | Proved via bialternant Schur factorization and field norm divisibility |
| Sec. 2, Corollary 1 | Principal non-singularity of $F_p \otimes F_q$ (and $F_{pq}$ upon permutation) | `isPrincipallyNonsingular_complexFourierMatrix_prime_kronecker`, `isPrincipallyNonsingularUponPerm_complexFourierMatrix_mul_primes`, `exists_odd_prime_gt_and_orderOf_eq_totient` | `FiniteFieldChebotarev.lean` | Formalized | Exact | Includes Dirichlet prime-progression non-vacuity witness |
| Sec. 2, Lemma 5 | $\langle 1 - \zeta_q \rangle$ prime in $\mathbb Z[\zeta_q]$ with quotient $\mathbb F_q$, and $\mathbb Z[\zeta_{2q}] = \mathbb Z[\zeta_q]$ | `isPrime_span_one_sub_zeta_prime`, `cyclotomicPrimeQuotientEquivZMod`, `cyclotomicSubring_two_mul_prime_eq` | `CyclotomicIdeals.lean` | Formalized | Exact | Specializes to $m = 2$ in Corollary 2 |
| Sec. 2, Corollary 2, Walsh remark & Appendix | Principal non-singularity upon permutation of $F_2^{\otimes k} \otimes F_q$ for $k \in \{1, 2, 3\}$ | `iteratedHadamardTwo`, `iteratedHadamardTwo_submatrix_walshIndexEquiv`, `walshPermTwo`, `walshPermThree`, `card_valid_walshPermTwo_eq_eight`, `isPrincipallyNonsingular_iteratedFourierTwo_one_kronecker`, `isPrincipallyNonsingularUponPerm_iteratedFourierTwo_kronecker`, `isPrincipallyNonsingularUponPerm_boolProdFourier_kronecker` | `WalshKronecker.lean` | Formalized | Exact | Kernel-verified fraction-free determinants for $k = 1, 2, 3$ and exact count `8` for $k = 2$ |
