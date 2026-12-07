# A note on solitary numbers

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A note on solitary numbers*
- **Author(s)**: Sagar Mandal
- **Copyright**: Copyright © 2025 Sagar Mandal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.11694 (`arXiv:2503.11694v2`); DOI: https://doi.org/10.7546/nntdm.2025.31.3.617-623; Notes on Number Theory and Discrete Mathematics, 31(3), 2025, 617-623
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Formalization Scope

This directory formalizes Sagar Mandal's paper *"A note on solitary numbers"* (`arXiv:2503.11694v2`) in Lean 4. Every definition, lemma, remark, corollary, and theorem in Sections 1–3 of `main.tex` is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.

## Module Structure & Source Correspondence

| Source section / label | Lean module | Main declarations |
|:--- |:--- |:--- |
| Top-level re-export | `Papers/arxiv_2503_11694.lean` | Umbrella re-exporting all formalization modules |
| Section 1 (Friendly & solitary numbers, Anderson–Hickerson criterion) | `PaperLib/NumberTheory/FriendlyNumbers/Basic.lean` | `Nat.AreFriends`, `Nat.IsFriendly`, `Nat.IsSolitary`, `Nat.isSolitary_of_coprime_sigma_one`, `Nat.Prime.pow_isSolitary`, `Nat.areFriends_six_twentyEight`, `Nat.areFriends_thirty_oneHundredForty` |
| Section 2 (`\label{Lemma 2.1}` – `\label{Lemma 2.5}`) & Section 3 definition of friend of $14$ | `Papers/arxiv_2503_11694/AbundancyProperties.lean` | `abundancyIndex_mul_of_coprime`, `abundancyIndex_lt_mul_left`, `abundancyIndex_prod_prime_pow_eq_geom_sum`, `abundancyIndex_prod_prime_pow_eq_sub_div`, `abundancyIndex_prod_prime_pow_le_of_le`, `abundancyIndex_prod_prime_pow_lt`, `IsFriendOfFourteen`, `isFriendOfFourteen_iff`, `IsFriendOfFourteen.fourteen_lt` |
| Section 3 (`\label{thm 3.1}`: odd & non-square) | `Papers/arxiv_2503_11694/FriendsOfFourteen.lean` | `IsFriendOfFourteen.odd`, `IsFriendOfFourteen.not_isSquare`, `IsFriendOfFourteen.odd_and_not_isSquare` |
| Section 3 (`\label{rem3.1}`: $4 \parallel \sigma_1(F)$) | `Papers/arxiv_2503_11694/FriendsOfFourteen.lean` | `IsFriendOfFourteen.four_dvd_and_not_eight_dvd_sigma_one`, `IsFriendOfFourteen.four_exact_dvd_sigma_one` |
| Section 3 (`\label{thm 3.2}` & Corollary: $p \equiv 7 \pmod 8$ and $7^{2a} \parallel F$) | `Papers/arxiv_2503_11694/FriendsOfFourteen.lean` | `IsFriendOfFourteen.even_factorization_of_mod_eight_eq_seven`, `IsFriendOfFourteen.exists_pow_two_mul_exact_dvd_of_mod_eight_eq_seven`, `IsFriendOfFourteen.exists_seven_pow_two_mul_exact_dvd` |
| Section 3 (Exponents mod $8$ & odd-exponent prime divisors) | `Papers/arxiv_2503_11694/FriendsOfFourteen.lean` | `IsFriendOfFourteen.factorization_mod_eight_ne_seven`, `IsFriendOfFourteen.card_primeFactors_odd_factorization_le_two` |
| Section 3 ($3 \parallel F$ & `\label{lemma 3.8}`) | `Papers/arxiv_2503_11694/FriendsOfFourteen.lean` | `IsFriendOfFourteen.three_exact_dvd_of_three_dvd`, `IsFriendOfFourteen.not_three_dvd_and_five_dvd` |
| Section 3 ($\omega(F)$ lower bounds & $p < 1.4 \sqrt{F}$) | `Papers/arxiv_2503_11694/FriendsOfFourteen.lean` | `IsFriendOfFourteen.four_le_cardDistinctFactors_of_three_or_five_dvd`, `IsFriendOfFourteen.eight_le_cardDistinctFactors_of_coprime`, `IsFriendOfFourteen.prime_dvd_le_mul_sqrt` |
