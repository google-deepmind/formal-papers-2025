# A Question of Erdős and Graham on Covering Systems

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sarosh Adenwalla, *"A Question of Erdős and Graham on Covering Systems"* (`arXiv:2501.15170`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Question of Erdős and Graham on Covering Systems*
- **Author(s)**: Sarosh Adenwalla
- **Copyright**: Copyright © 2025 Sarosh Adenwalla (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.15170 (`arXiv:2501.15170v3`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, propositions, lemmas, theorems, examples, and open conjectures in `main.tex` (`arXiv:2501.15170`), inside `namespace Papers.arxiv_2501_15170`, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Congruence Systems & Coprime-Disjointness (`Defs.lean`)**: formalizes congruences `(a, d) : ℤ × ℕ`, covering systems (`IsCoveringSystem`), distinct covering systems (`IsDistinctCoveringSystem`), overlapping congruences (`Overlaps`), coprime-disjoint (CD) congruence sets (`IsCoprimeDisjoint`), non-intersecting integers (`IsNonIntersecting`), and CD covering integers (`IsCDCovering`), together with the Chinese Remainder Theorem overlap characterization (`overlaps_iff_modEq_gcd`, `overlaps_of_coprime`).
2. **Density, Inclusion-Exclusion & Divisor Sums (`Density.lean`)**: formalizes the natural density `δ(A) = m / lcm(d_1, ..., d_t)` (`asymptotic_density_eq`, `density_eq_one_iff_isCoveringSystem`), the reciprocal-sum lower bound `∑_{i=1}^t 1 / d_i ≥ 1` for covering systems (`coveringSystem_sum_inv_ge_one`, Lemma `P1`), the alternating inclusion-exclusion density formula for CD congruence sets (`cd_density_eq_alternating_sum` and `cd_distinct_density_eq_formula`, Lemma `good`), and the Euler-product identity for `∑_{d ∣ n, d > 1} 1 / d` (`sum_inv_divisors_gt_one_eq_euler_prod`, Folklore Proposition).
3. **Nonexistence of CD Covering Systems (`NoCDCovering.lean`)**: proves that if `n > 1` is non-intersecting with smallest prime factor `p`, then `ω(n / p) < p` (`nonIntersecting_div_minFac_primeFactors_lt`, Lemma `nice`), deduces the two-case prime factorization bound (`nonIntersecting_primeFactors_cases`), and proves the main result (`no_cd_covering`, Theorem `T1`) across Cases 1a (`sum_inv_divisors_gt_one_lt_one_of_case1_odd`), 1b (`density_two_mul_primePow_lt_one`), and 2 (`sum_inv_divisors_gt_one_lt_one_of_case2`).
4. **Non-Intersecting Families & Open Questions (`NonIntersectingFamilies.lean`)**: proves that every prime power `p^k` (`k ≥ 1`) is non-intersecting with CD density `(p^k - 1) / (p^k (p - 1))` (`primePow_isNonIntersecting`, `primePow_cd_density`, Proposition 4.1), characterizes when `q p^k` (`p ≠ q` primes, `k ≥ 1`) is non-intersecting (`k = 1` or `p > 2`) with CD density `(p^k - 1) / (p^k (p - 1)) + 1 / q` (`prime_mul_primePow_isNonIntersecting_iff`, `prime_mul_primePow_cd_density`, Proposition 4.2), verifies the `n = 20` counterexample to the converse of Theorem `T1` (`twenty_cdDensityFormula`, `twenty_not_isNonIntersecting`), formalizes Conjecture 5.1 as `AdenwallaConjecture`, proves the pairwise-gcd cardinality bound `cd_pairwise_gcd_card_le`, and verifies Stijn Cambie's example `{3, 6, 12, 18, 30, 42}` (`cambieModuli_pairwise_gcd_card_le`, `cambieModuli_not_realizable_cd`).

## Module Map

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (`main.tex`, lines 52–70) | `Papers/arxiv_2501_15170/Defs.lean` | `Covers`, `Overlaps`, `IsCoveringSystem`, `IsDistinctCoveringSystem`, `IsCoprimeDisjoint`, `divisorCongruenceSet`, `IsNonIntersecting`, `IsCDCovering`, `overlaps_iff_modEq_gcd`, `overlaps_of_coprime` |
| Section 2 (`main.tex`, lines 75–126) | `Papers/arxiv_2501_15170/Density.lean` | `lcmModuli`, `density`, `cdDensityFormula`, `asymptotic_density_eq`, `density_eq_one_iff_isCoveringSystem`, `coveringSystem_sum_inv_ge_one`, `cd_density_eq_alternating_sum`, `cd_distinct_density_eq_formula`, `sum_inv_divisors_gt_one_eq_euler_prod` |
| Section 3 (`main.tex`, lines 131–194) | `Papers/arxiv_2501_15170/NoCDCovering.lean` | `nonIntersecting_div_minFac_primeFactors_lt`, `nonIntersecting_primeFactors_cases`, `sum_inv_divisors_gt_one_lt_one_of_case1_odd`, `sum_inv_divisors_gt_one_lt_one_of_case2`, `no_cd_covering` |
| Sections 4–5 (`main.tex`, lines 197–252) | `Papers/arxiv_2501_15170/NonIntersectingFamilies.lean` | `primePow_isNonIntersecting`, `primePow_cd_density`, `prime_mul_primePow_isNonIntersecting_iff`, `prime_mul_primePow_cd_density`, `twenty_cdDensityFormula`, `twenty_not_isNonIntersecting`, `AdenwallaConjecture`, `cd_pairwise_gcd_card_le`, `cambieModuli`, `cambieModuli_pairwise_gcd_card_le`, `cambieModuli_not_realizable_cd` |
| All sections | `Papers/arxiv_2501_15170.lean` | Umbrella re-export of all four modules |
