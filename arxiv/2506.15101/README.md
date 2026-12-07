# Formalization of *On the Modern Structure of the Gauss-Landau Theorem*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Manuel M. Aguilera, *On the Modern Structure of the Gauss-Landau Theorem* (`arXiv:2506.15101v1`).

## Formalization Notes

All numbered propositions and theorems (Propositions 1–4 and Theorems 5–7), unnumbered definitions, worked examples, and Landau's asymptotic formula from `arXiv:2506.15101v1` are formalized faithfully under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no substantive divergences from the source paper.

Source: Manuel M. Aguilera, *On the Modern Structure of the Gauss-Landau Theorem* (`arXiv:2506.15101v1`).

## Source & Attribution

- **Title**: *On the Modern Structure of the Gauss-Landau Theorem*
- **Author(s)**: Manuel M. Aguilera
- **Copyright**: Copyright © 2025 Manuel M. Aguilera (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.15101 (`arXiv:2506.15101v1`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, proposition, theorem, worked problem, and proof argument in `main.tex` (`arXiv:2506.15101v1`) is formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s. In particular, Landau's asymptotic formula $\lim_{x \to \infty} \frac{\log f(x)}{\sqrt{x \log x}} = 1$ cited in Section 4 is proved from first principles on top of the Prime Number Theorem in the reusable library module `PaperLib.GroupTheory.Order.LandauAsymptotic`.

## Module Map

- `Papers/arxiv_2506_15101.lean` — Root entry point re-exporting all modules of the formalization.
- `Papers/arxiv_2506_15101/AncientBackground.lean` — Section 2: Euclid's *Elements* Book VII (Propositions 1–3: VII.1, VII.2, VII.3, Euclidean algorithm step; Proposition 4: VII.34, worked ratio problem `(8, 12) → (2, 3)`) and Theorem 5 (Gauss's first proof of the Fundamental Theorem of Arithmetic by strong induction).
- `Papers/arxiv_2506_15101/GaussLandau.lean` — Sections 2–3: common-base prime factorization for finite families of nonzero integers (`involvedPrimes`, `eq_prod_involvedPrimes`, `int_eq_sign_mul_prod_involvedPrimes`), prime-exponent characterizations of common divisors and common multiples, the two-number identity `gcd(a, b) * lcm(a, b) = a * b` via exponents, Theorem 6 (the Gauss–Landau theorem for finite sets and `Fin`-indexed families), and the modern infinite-product and prime-exponent-vector formulations (`primeExponentVec`, `Nat.nth Nat.Prime`, `finprod`).
- `Papers/arxiv_2506_15101/ModernApplications.lean` — Section 4: Theorem 7 (unique disjoint cycle decomposition and order of permutations in `S_n`), the `S_{40}` `(24, 16)`-cycle worked problem (order `48`), Landau's function `g(n) = f(n)` (`Equiv.Perm.landau n`) with its partition-LCM equivalence and asymptotic behavior, full 7-partition enumeration and classical/modern solutions for `n = 5`, Landau's 1958 three-variable GCD/LCM distributive identity via `exponent_median_identity`, and the textbook example `gcd(60, 90) = 30`.
- `PaperLib/GroupTheory/Order/LandauAsymptotic.lean` — Reusable library module proving the asymptotic sum of primes $\sum_{p \le N} p \sim N^2 / (2 \log N)$, the prime-power sum bound for permutation orders, and Landau's asymptotic theorem $\log g(n) \sim \sqrt{n \log n}$ (and its continuous-variable floor form).

## Main Results Correspondence

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2506_15101.*`) |
| --- | --- |
| §2 Propositions 1–3 (Euclid VII.1–VII.3) & Euclidean step | `euclid_VII_1`, `euclid_VII_2`, `euclid_VII_3_nat`, `euclid_VII_3_int`, `euclidean_algorithm_step` |
| §2 Proposition 4 (Euclid VII.34) & Problem `(8, 12)` | `IsLeastRatioPair`, `euclid_VII_34`, `isLeastRatioPair_unique`, `ratio_problem_8_12` |
| §2 Theorem 5 (Gauss's First Proof of FTA) | `fta_existence`, `fta_uniqueness`, `fundamental_theorem_of_arithmetic` |
| §2 Definition (Common-base prime factorization) | `involvedPrimes`, `eq_prod_involvedPrimes`, `int_eq_sign_mul_prod_involvedPrimes` |
| §3.1 Common divisor / multiple characterizations | `dvd_forall_iff_factorization_le`, `forall_dvd_iff_factorization_ge`, `gcd_eq_prod_involvedPrimes_inf'`, `lcm_eq_prod_involvedPrimes_sup'` |
| §3.2 Two-number case & `a * b = gcd * lcm` | `gcd_eq_prod_min`, `lcm_eq_prod_max`, `gcd_mul_lcm_via_exponents` |
| §3.3 Theorem 6 (Gauss–Landau Theorem) | `gauss_landau_gcd`, `gauss_landau_lcm`, `gauss_landau_fin`, `gauss_landau_modern_gcd`, `gauss_landau_modern_lcm`, `gauss_landau_finprod_gcd`, `gauss_landau_finprod_lcm` |
| §4 Theorem 7 (Disjoint cycle decomposition & order) | `permutation_cycle_decomposition_and_order_fintype`, `permutation_cycle_decomposition_and_order` |
| §4 Problem (`S_{40}`, cycles of lengths `24` and `16`) | `lcm_24_16_via_gauss_landau`, `exists_perm_fin40_cycleType_24_16`, `orderOf_perm_fin40_cycles_24_16` |
| §4 Definition (`f(n) = g(n)`) & Landau's asymptotic | `isGreatest_landau_orderOf`, `isGreatest_landau_partition_lcm`, `landau_eq_sup_partition_lcm`, `landau_asymptotic_nat`, `landau_asymptotic_real` |
| §4 Problem (`n = 5`, classical & modern solutions) | `partition_five_parts_image`, `card_partition_five`, `partition_five_lcm_table`, `landau_five_classical`, `primeExponentVec_three`, `primeExponentVec_two`, `lcm_three_two_modern`, `gauss_landau_modern_gcd`, `gauss_landau_modern_lcm` |
| §4 Problem (Landau, 1958) | `exponent_median_identity`, `landau_1958_pos`, `landau_1958` |
| §4 Textbook example `gcd(60, 90) = 30` | `gcd_60_90_via_gauss_landau` |
