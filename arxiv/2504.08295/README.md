# Exploring the Relationships Between the Divisors of Friends of $10$ (`arXiv:2504.08295v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Sagar Mandal's paper *Exploring the Relationships Between the Divisors of Friends of $10$* (`arXiv:2504.08295v1`).

## Source & Attribution

- **Title**: *Exploring the Relationships Between the Divisors of Friends of $10$*
- **Author(s)**: Sagar Mandal
- **Copyright**: Copyright © 2025 Sagar Mandal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.08295 (`arXiv:2504.08295v1`); DOI: https://doi.org/10.5281/zenodo.15206287; News Bulletin of Calcutta Mathematical Society 48 (1-3) (2025), 21-32
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms, stated over canonical `Nat.abundancyIndex`, `Nat.AreFriends`, `ArithmeticFunction.sigma 1`, and `TauCeti.Nat.IsExactDivisor` definitions:

- **Definitions & Structural Decomposition (`Papers/arxiv_2504_08295/Basic.lean`)**:
  - `IsFriendOfTen F` (`Nat.AreFriends F 10`, i.e., $0 < F$, $F \ne 10$, and $I(F) = 9 / 5$), cross-multiplied characterization $5 \sigma_1(F) = 9 F$ (`isFriendOfTen_iff_five_mul_sigma_one_eq`), and unconditional structural consequences: $5 \mid F$ (`IsFriendOfTen.five_dvd`), $\mathrm{Odd}(F)$ (`IsFriendOfTen.odd`), $\mathrm{IsSquare}(F)$ (`IsFriendOfTen.isSquare`), and $\omega(F) \ge 3$ (`IsFriendOfTen.three_le_card_primeFactors`).
  - Fundamental identity (Eq. (1)): $\sigma_1(5^{2a}) \sigma_1(Q^2) = 9 \cdot 5^{2a - 1} Q^2$ (`IsFriendOfTen.sigma_one_five_pow_mul_sigma_one_sq_eq`).
  - **Remark 2.4**: product identity (`IsFriendOfTen.prod_sigma_one_eq`) and exact divisibility $9 \parallel \sigma_1(F)$ (`IsFriendOfTen.isExactDivisor_nine_sigma_one`, `IsFriendOfTen.not_twentySeven_dvd_sigma_one`).
  - **Lemma 2.1** (parts (a)–(e)) on `Nat.abundancyIndex` (`abundancyIndex_mul_of_coprime`, `abundancyIndex_lt_mul_of_one_lt`, `abundancyIndex_prod_prime_pow_eq_geom_sum`, `abundancyIndex_prod_prime_pow_eq_sub_div`, `abundancyIndex_prod_prime_pow_le_of_le`, `abundancyIndex_prod_prime_pow_lt`).
  - **Theorem 2.2** (citing Chatterjee–Mandal–Mandal, Theorem 1.3): $p \mid \sigma_1(q^{2a}) \iff 2a + 1 \equiv 0 \pmod f$ (`dvd_sigma_one_prime_pow_even_iff_pow_modEq`, `dvd_sigma_one_prime_pow_even_iff`).
- **Exponent Restrictions (`Papers/arxiv_2504_08295/Exponents.lean`)**:
  - **Theorem 1.1**: Not all half-exponents $a_i$ of prime divisors of a friend of $10$ satisfy $a_i \equiv 13 \pmod{27}$, proved both directly via $19 \mid \sigma_1(5^{2a_1})$ and $27 \mid \sigma_1(19^{2a_2})$ (`not_all_half_exp_modEq_thirteen`) and as a contrapositive of Theorem 1.2 (`not_all_half_exp_modEq_thirteen_of_thm1_2`, `not_all_half_exp_modEq_thirteen_of_isFriendOfTen`).
  - **Theorem 1.2**: Not all half-exponents $a_i$ satisfy $a_i \equiv 1 \pmod 3$, proved via the prime-divisor chain $5 \to 31 \to 331 \to 7$ (`not_all_half_exp_modEq_one`, `not_all_half_exp_modEq_one_of_isFriendOfTen`).
  - **Non-squarefree core corollary**: Not all half-exponents equal $1$ (`not_all_half_exp_eq_one`), so some prime factor divides $F$ to at least the fourth power (`exists_primeFactor_four_le_factorization`).
- **Modulo-$8$ Congruences & Lower Bounds (`Papers/arxiv_2504_08295/CongruencesAndBounds.lean`)**:
  - **Proposition 2.3**: Residue of $\sigma_1(5^{2a}) \bmod 8$ according to $a \bmod 4 \in \{0, 1, 2, 3\}$ (`sigma_one_five_pow_two_mul_mod_eight`).
  - **Theorem 1.3**: $\sigma_1(5^{2a}) + \sigma_1(Q^2) \equiv 6 \pmod 8 \iff \mathrm{Even}(a)$ (`sigma_one_add_sigma_one_sq_mod_eight_eq_six_iff`).
  - **Theorem 1.4**: $\sigma_1(5^{2a}) + \sigma_1(Q^2) \equiv 2 \pmod 8 \iff \mathrm{Odd}(a)$ (`sigma_one_add_sigma_one_sq_mod_eight_eq_two_iff`).
  - **Section 1 $a = 1$ application**: When $F = 5^2 Q^2$, $\sigma_1(Q^2) \equiv 3 \pmod 8$, $45 Q^2 = 31 \sigma_1(Q^2)$, and $Q^2 = 248 t' + 217$, $F = 6200 t' + 5425$ for some $t' \in \mathbb{N}$ (`friendOfTen_twentyFive_mul_sq_form`).
  - **Theorem 1.5**: Strict AM-GM lower bound $F > \frac{25}{81} \prod_{i=1}^{\omega(F)} (2 a_i + 1)^2$ (`lt_of_isFriendOfTen_indexed`, `lt_of_isFriendOfTen_primeFactors`).
  - **Corollary 1.6**: $F > 625 \cdot 9^{\omega(F) - 3}$ for every friend $F$ of $10$ (`sixHundredTwentyFive_mul_nine_pow_lt_of_isFriendOfTen`).

## Section-to-Module Mapping

| Source Location (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1, lines 70–82 & Eq. (1) | `Papers/arxiv_2504_08295/Basic.lean` | `IsFriendOfTen`, `isFriendOfTen_iff_five_mul_sigma_one_eq`, `IsFriendOfTen.sigma_one_five_pow_mul_sigma_one_sq_eq`, `IsFriendOfTen.five_dvd`, `IsFriendOfTen.odd`, `IsFriendOfTen.isSquare`, `IsFriendOfTen.three_le_card_primeFactors` |
| Section 2, Lemma 2.1 (lines 139–152) | `Papers/arxiv_2504_08295/Basic.lean` | `abundancyIndex_mul_of_coprime`, `abundancyIndex_lt_mul_of_one_lt`, `abundancyIndex_prod_prime_pow_eq_geom_sum`, `abundancyIndex_prod_prime_pow_eq_sub_div`, `abundancyIndex_prod_prime_pow_le_of_le`, `abundancyIndex_prod_prime_pow_lt` |
| Section 2, Theorem 2.2 (citing Chatterjee–Mandal–Mandal, Theorem 1.3; lines 156–158) | `Papers/arxiv_2504_08295/Basic.lean` | `dvd_sigma_one_prime_pow_even_iff_pow_modEq`, `dvd_sigma_one_prime_pow_even_iff` |
| Section 2, Remark 2.4 (lines 200–206) | `Papers/arxiv_2504_08295/Basic.lean` | `IsFriendOfTen.prod_sigma_one_eq`, `IsFriendOfTen.isExactDivisor_nine_sigma_one`, `IsFriendOfTen.not_twentySeven_dvd_sigma_one` |
| Theorem 1.1 (lines 85–88) & Section 2.1 (lines 208–224) | `Papers/arxiv_2504_08295/Exponents.lean` | `not_all_half_exp_modEq_thirteen`, `not_all_half_exp_modEq_thirteen_of_thm1_2`, `not_all_half_exp_modEq_thirteen_of_isFriendOfTen` |
| Theorem 1.2 (lines 89–92) & Section 2.2 (lines 226–228) | `Papers/arxiv_2504_08295/Exponents.lean` | `not_all_half_exp_modEq_one`, `not_all_half_exp_modEq_one_of_isFriendOfTen`, `not_all_half_exp_eq_one`, `exists_primeFactor_four_le_factorization` |
| Section 2, Proposition 2.3 (lines 160–198) | `Papers/arxiv_2504_08295/CongruencesAndBounds.lean` | `sigma_one_five_pow_two_mul_mod_eight` |
| Theorem 1.3 (lines 94–96) & Section 2.3 (lines 230–257) | `Papers/arxiv_2504_08295/CongruencesAndBounds.lean` | `sigma_one_add_sigma_one_sq_mod_eight_eq_six_iff` |
| Theorem 1.4 (lines 97–99) & Section 2.4 (lines 259–286) | `Papers/arxiv_2504_08295/CongruencesAndBounds.lean` | `sigma_one_add_sigma_one_sq_mod_eight_eq_two_iff` |
| Section 1, lines 100–120 & Eq. (2) | `Papers/arxiv_2504_08295/CongruencesAndBounds.lean` | `friendOfTen_twentyFive_mul_sq_form` |
| Theorem 1.5 (lines 124–126) & Section 2.5 (lines 287–315) | `Papers/arxiv_2504_08295/CongruencesAndBounds.lean` | `two_mul_add_one_mul_pow_lt_sigma_one_prime_pow`, `lt_of_isFriendOfTen_indexed`, `lt_of_isFriendOfTen_primeFactors` |
| Corollary 1.6 (lines 128–135) | `Papers/arxiv_2504_08295/CongruencesAndBounds.lean` | `sixHundredTwentyFive_mul_nine_pow_lt_of_isFriendOfTen` |
