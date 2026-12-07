# Nonexistence of Consecutive Powerful Triplets Around Cubes with Prime-Square Factors

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Jialai She's paper *Nonexistence of Consecutive Powerful Triplets Around Cubes with Prime-Square Factors* (`arXiv:2507.16828`, 2025-09-24 revision), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Nonexistence of Consecutive Powerful Triplets Around Cubes with Prime-Square Factors*
- **Author(s)**: Jialai She
- **Copyright**: Copyright © 2025 Jialai She (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.16828 (`arXiv:2507.16828v3`, 2025-09-24 revision); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all compiled results of `arXiv:2507.16828` (2025-09-24 revision), proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems (the Section 4 conjectural remarks take the open conjecture `Nat.PowSubOneNotPowerfulConjecture` as an explicit `Prop` hypothesis binder):

- **Theorem 1**: There exist no primes $p, q$ and integers $x, a, b$ satisfying
  $$x^3 - 1 = p^2 a^3, \qquad x^3 + 1 = q^2 b^3,$$
  and hence no consecutive powerful triplet $(x^3 - 1, x^3, x^3 + 1)$ of this form (without positivity assumptions on $x, a, b$).
- **Corollary 1**: For any primes $p, q$ and integers $x, a$ with $a \neq 0$, the equation $x^6 - 1 = p^2 q^2 a^3$ has no solution.
- **Section 4 Conjectural Remarks (`\section{Conclusion}`)**: Conditional on the open conjecture `Nat.PowSubOneNotPowerfulConjecture` (that $x^n - 1$ is never powerful for integers $x > 1$ and $n > 2$), both the nonexistence of cube-centered powerful triplets $(x^3 - 1, x^3, x^3 + 1)$ and the $a > 2$ regime of Catalan's equation $x^a - y^b \neq 1$ follow.
- **Classical Diophantine Prerequisites (proved from scratch under standard Lean axioms)**:
  - Bridges between `Monoid.IsPowerful` and `Nat.IsRFull 2` / `Int.IsRFull 2`, Golomb's unique $a^2 b^3$ representation via `PaperLib.NumberTheory.PowerfulNumbers.SquarefreeCube`, and the open conjectures `Nat.ErdosMollinWalshConjecture` and `Nat.PowSubOneNotPowerfulConjecture` (`PaperLib.NumberTheory.PowerfulNumbers.Consecutive`).
  - Classification of integer points on the Euler–Mordell curve $y^2 = x^3 - 432$ and $u^2 \pm u + 1 = 3 v^3$ via Fermat's Last Theorem for exponent $3$, together with the Delone–Nagell classification $u^3 - 2 v^3 = 1 \iff (u, v) \in \{(1, 0), (-1, -1)\}$ via the pure cubic order $\mathbb{Z}[\sqrt[3]{2}]$ and $3$-adic Skolem congruences (`PaperLib.NumberTheory.Diophantine.PureCubicUnit`).
  - Classification of integer solutions to the Ljunggren–Tzanakis cyclic cubic Thue equation $x^3 - 3 x y^2 - y^3 = 1$ via the cyclic cubic order $\mathbb{Z}[t]/(t^3 - 3 t - 1)$, Siegel's unit relation, relative norm-$1$ units, and $3$-adic / $2$-adic Skolem descent, yielding the Nagell–Ljunggren classifications for $x^2 + 3 = 4 y^3$ and $u^2 \pm u + 1 = v^3$ (`PaperLib.NumberTheory.Diophantine.CyclicCubicOrder`, `PaperLib.NumberTheory.Diophantine.TzanakisCubic`).

## Module Structure

- [`Papers/arxiv_2507_16828.lean`](Papers/arxiv_2507_16828/): Root umbrella module exporting all paper modules.
- [`Papers/arxiv_2507_16828/ElementaryLemmas.lean`](Papers/arxiv_2507_16828/ElementaryLemmas.lean):
  - **Lemma 1**: `exists_cube_of_mul_eq_mul_cube_of_isCoprime`, `coprime_split_prime_sq_mul_cube`, `prime_gcd_split_prime_sq_mul_cube`, `prime_gcd_split_prime_sq_mul_cube_ordered`.
  - **Lemma 4**: `gcd_sub_one_sq_add_self_add_one`, `gcd_add_one_sq_sub_self_add_one`, `gcd_cyclotomic_three_pair`.
  - **Lemma 5**: `cube_sub_cube_eq_two_iff`, `cube_sub_cube_eq_one_iff`.
  - **Lemma 6 (`\label{lem:corrv3}` and `\eqref{factor3}`)**: `sq_add_self_add_one_pos`, `sq_sub_self_add_one_pos`, `padicValInt_three_sq_add_self_add_one`, `padicValInt_three_sq_sub_self_add_one`.
- [`Papers/arxiv_2507_16828/Lemmas.lean`](Papers/arxiv_2507_16828/Lemmas.lean):
  - **Lemma 2**: re-exported from `PaperLib.NumberTheory.Diophantine.PureCubicUnit` (`Int.sq_add_self_add_one_eq_three_mul_cube_iff`, `Int.sq_sub_self_add_one_eq_three_mul_cube_iff`).
  - **Lemma 3**: `exists_cube_eq_sq_add_self_add_one_iff`, `exists_cube_eq_sq_sub_self_add_one_iff`.
  - **Lemma 7**: re-exported from `PaperLib.NumberTheory.Diophantine.PureCubicUnit` (`Int.cube_sub_two_mul_cube_eq_one_iff`).
  - **Lemma 8**: `cube_sub_four_mul_cube_eq_one_iff`, `cube_sub_eighteen_mul_cube_eq_one_iff`, `cube_sub_thirtySix_mul_cube_eq_one_iff`, `cube_sub_mem_four_eighteen_thirtySix_mul_cube_eq_one_iff`, alongside `two_mul_cube_sub_cube_eq_one_iff` and `eighteen_mul_cube_sub_cube_eq_one_iff`.
- [`Papers/arxiv_2507_16828/MainResult.lean`](Papers/arxiv_2507_16828/MainResult.lean):
  - **Theorem 1**: `not_cube_sub_one_eq_prime_sq_mul_cube_and_add_one`, `not_exists_cube_sub_one_eq_prime_sq_mul_cube_and_add_one`, `not_exists_powerfulPos_triplet_around_cube_prime_sq`, `not_exists_nat_powerful_triplet_around_cube_prime_sq`, and one-sided sharpness benchmarks (`exists_cube_add_one_eq_prime_sq_mul_cube_and_powerful`, `exists_cube_sub_one_eq_prime_sq_mul_cube`).
- [`Papers/arxiv_2507_16828/Corollary.lean`](Papers/arxiv_2507_16828/Corollary.lean):
  - **Auxiliary System (`\eqref{subcaseeqcor}`)**: `not_sub_one_eq_two_prime_sq_and_add_one_eq_four_prime_sq`.
  - **Corollary 1**: `not_pow_six_sub_one_eq_prime_sq_mul_prime_sq_mul_cube`, `not_exists_pow_six_sub_one_eq_prime_sq_mul_prime_sq_mul_cube`, and the $a = 0$ sharpness witness `exists_pow_six_sub_one_eq_prime_sq_mul_prime_sq_mul_cube_at_zero`.
  - **Conclusion (`\section{Conclusion}`)**: `not_exists_powerfulPos_triplet_around_cube_of_powSubOneNotPowerfulConjecture` and `catalan_mihailescu_of_powSubOneNotPowerfulConjecture`.
