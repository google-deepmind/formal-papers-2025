# The Sufficient Conditions for Insolvability of Some Diophantine Equations of $n$-th Degree

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Eteri Samsonadze, *The sufficient conditions for insolvability of some
Diophantine equations of $n$-th degree* (*Признаки неразрешимости некоторых диофантовых уравнений
$n$-ой степени*, `arXiv:2505.07878v1`).

## Formalization Notes

The notes below record two localized statement discrepancies observed while formalizing the compiled
source `main.tex` (Eteri Samsonadze, *The sufficient conditions for
insolvability of some Diophantine equations of $n$-th degree*, `arXiv:2505.07878v1`, `arXiv:2505.07878`,
2025-05-10), together with compiling Lean 4 counterexamples (`InvarianceExamples.lean`) and proved
amended statements (`SolutionInvariance.lean`, `InvarianceExamples.lean`) in
`namespace Papers.arxiv_2505_07878` under standard Lean axioms.

### 1. Typographical Exponent on the Right-Hand Side of (2.6)

- **Source location**: `main.tex` (`arXiv:2505.07878v1`), Section 2, Пример 1, Equation (2.6) (ll. 177–181).
- **Note**: Equation (2.6) prints the right-hand side exponent as $n$ instead of $4n$:
  $$P\left(\sum_{i=1}^{m} x_i^{4n} = b (5^s)^{4n}\right) = P\left(\sum_{i=1}^{m} x_i^{n} = b\right) \quad (m \le 4).$$
  The preceding general formula (2.4) (at $p = 5$, $(p - 1)n = 4n$) gives $P(\sum_{i=1}^m x_i^{4n} = b(5^s)^{4n}) = P(\sum_{i=1}^m x_i^{4n} = b)$.
- **Counterexample (`printed_eq_2_6_counterexample` in [`InvarianceExamples.lean`](Papers/arxiv_2505_07878/InvarianceExamples.lean))**: Taking $m = 2$, $n = 2$, $s = 1$, and $b = 5$ (satisfying $2 \le m \le 4$, $2 \le n$, and $1 \le s$), the left-hand count satisfies $P_2^8(5 \cdot 5^8) = P_2^8(5) = 0$ (since $2^8 = 256 > 5$ and $0^8, 1^8 \in \{0, 1\}$ cannot sum to $5$ with $2$ summands), whereas the printed right-hand count satisfies $P_2^2(5) \ge 2$ (witnessed by $(1, 2)$ and $(2, 1)$).
- **Amended statement (`powerSumSolCount_four_mul_five_pow` in [`InvarianceExamples.lean`](Papers/arxiv_2505_07878/InvarianceExamples.lean))**: For $m \le 4$ and $n, s \ge 1$,
  `powerSumSolCount m (4 * n) (b * (5 ^ s) ^ (4 * n)) = powerSumSolCount m (4 * n) b`.

### 2. Fixed Parameter $b$ in Лемма 4

- **Source location**: `main.tex` (`arXiv:2505.07878v1`), Section 2, Лемма 4 (ll. 267–270; proof on ll. 272–281).
- **Note**: The statement of Лемма 4 fixes $b$ in the hypothesis:
  > If $P_m^n(b (d_{p_i})^n) = P_m^n(b)$ for $m \le m_i$ ($i = 1, 2, \dots, l$), then $P_m^n(b (d_{p_1 p_2 \dots p_l})^n) = P_m^n(b)$ for $m \le \min(m_1, m_2, \dots, m_l)$.

  In the proof (ll. 273–278), removing the factor $(p_l^{n_l})^n$ invokes single-prime scaling invariance at the **shifted** parameter $b' = b (p_1^{n_1} \cdots p_{l-1}^{n_{l-1}})^n$, rather than at the original fixed $b$. When single-prime invariance holds only at the single value $b$, the multi-prime conclusion can fail. Note that Теорема 2 is unaffected, because Теорема 1 establishes single-prime invariance uniformly for all $b' \ge 0$.
- **Counterexample (`printed_lem_2_4_counterexample` in [`InvarianceExamples.lean`](Papers/arxiv_2505_07878/InvarianceExamples.lean))**: Take $m = 2$, $n = 3$, $b = 851$, $p = (7, 3)$, and $m_1 = m_2 = 2$. For all $m' \le 2$, $i \in \{0, 1\}$, and $s \ge 1$, we have
  $$P_{m'}^3\bigl(851 \cdot (p_i^s)^3\bigr) = P_{m'}^3(851) = 0$$
  (for $m' = 0$, $851 \cdot p_i^{3s} > 0$; for $m' = 1$, $23 \mid 851$ while $23^2 \nmid 851$ and $23 \nmid p_i$; for $m' = 2$, $851 \equiv 5 \pmod 9$, $7^{3s} \equiv 1 \pmod 9$, and sums of two cubes modulo $9$ lie in $\{0, 1, 2, 7, 8\}$, while $851 \cdot (3^s)^3 \equiv \pm 4 \pmod 7$ and sums of two cubes modulo $7$ lie in $\{0, 1, 2, 5, 6\}$). However, $8^3 + 199^3 = 7881111 = 851 \cdot 21^3$, so $P_2^3(851 \cdot (7 \cdot 3)^3) > 0 \neq 0 = P_2^3(851)$.
- **Amended statement (`powerSumSolCount_mul_prod_pow_eq` in [`SolutionInvariance.lean`](Papers/arxiv_2505_07878/SolutionInvariance.lean))**: Quantifying the single-prime scaling hypothesis over all nonnegative integers $b'$ yields $P_m^n\bigl(b (\prod_{i=1}^l p_i^{e_i})^n\bigr) = P_m^n(b)$ whenever $m \le m_i$ for all $i$.

## Source & Attribution

- **Title**: *The sufficient conditions for insolvability of some Diophantine equations of $n$-th degree* (*Признаки неразрешимости некоторых диофантовых уравнений $n$-ой степени*)
- **Author(s)**: Eteri Samsonadze (Ivane Javakhishvili Tbilisi State University)
- **Copyright**: Copyright © 2025 Eteri Samsonadze (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2505.07878> (`arXiv:2505.07878v1`, `arXiv:2505.07878`, submitted 2025-05-10; `arXiv math.NT (2025)`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2505_07878.lean` and `Papers/arxiv_2505_07878/*.lean`) and companion documentation (`README.md`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Formalizes all compiled mathematical definitions, lemmas, propositions, theorems, remarks, and examples in Sections 1–4 of `main.tex` (`arXiv:2505.07878v1`, ll. 41–645).
- **Statement discrepancies**: Two localized statement discrepancies in Section 2 (Equation (2.6) on l. 178 and Лемма 4 on ll. 267–270) are documented in `## Formalization Notes`, together with compiling Lean counterexamples and proved amended theorems; downstream results in Sections 2 and 4 are unaffected.

## Module Structure

All paper declarations live in `namespace Papers.arxiv_2505_07878` and are re-exported from the umbrella module [`Papers/arxiv_2505_07878.lean`](Papers/arxiv_2505_07878/).

1. [`Preliminaries.lean`](Papers/arxiv_2505_07878/Preliminaries.lean) — Section 1 and Section 2/3 helpers:
   - `powerSum`, `solCount`, `posSolCount`, `powerSumSolCount`, `powerSumPosSolCount`, finiteness for `1 ≤ n` (`finite_powerSum_sol`, `finite_powerSum_pos_sol`), scaling monotonicity (`powerSumSolCount_le_mul_pow`, Equations (1.1)–(1.2)), and trivial solvability for `b ≤ m` (`exists_powerSum_eq_of_le`, `exists_powerSum_eq_mul_pow_of_le`).
   - Factorial `p`-adic multiplicity bounds (Лемма 2: `multiplicity_factorial_lt`, `padicValNat_factorial_lt`, `prime_factorization_factorial_lt`), binomial prime-power divisibility (Лемма 3, Equation (2.7): `prime_pow_succ_dvd_choose_mul_pow`), and prime-power congruences (Equations (2.8)–(2.9), ll. 434–436, l. 457: `modEq_pow_totient_one_of_not_dvd`, `modEq_pow_totient_zero_of_dvd`, `two_pow_modEq_one_of_not_dvd`, `two_pow_modEq_zero_of_dvd`, `zmod_pow_totient_div_two_of_not_dvd`, `zmod_pow_totient_div_two_of_dvd`).
   - `φ`-divisors and degrees (Определение 1: `IsPhiDivisor`, `phiDivisorDeg`, `phiDivisorDeg_spec`, concrete witnesses `isPhiDivisor_30_two`, `not_isPhiDivisor_30_five`, `phiDivisorDeg_6_two`, `phiDivisorDeg_6_three`).
2. [`SolutionInvariance.lean`](Papers/arxiv_2505_07878/SolutionInvariance.lean) — Section 2 core scaling-invariance theory (Лемма 1 through Теорема 2):
   - Modular decomposition (Лемма 1, Equation (2.1): `remainderCarrySum`, `powerSum_mul_add_eq`, `powerSumSolCount_mul_pow_pow_eq_sum`, `solCount_mul_add_eq_zero_of_not_dvd`).
   - Invariance criteria (Предложение 1: `powerSumSolCount_mul_pow_eq_of_modEq_one`; Equation (2.4): `powerSumSolCount_mul_pow_totient_mul_eq_of_prime`; Предложение 2: `powerSumSolCount_mul_pow_eq_of_totient_dvd`; Теорема 1, Equation (2.11): `powerSumSolCount_mul_pow_totient_mul_eq`; repaired Лемма 4: `powerSumSolCount_mul_prod_pow_eq`; Теорема 2, Equations (2.12)–(2.13): `powerSumSolCount_mul_prod_phiDivisor_eq`, `powerSumSolCount_mul_prod_phiDivisor_two_eq`, `powerSumSolCount_mul_factor_phiDivisor_eq`).
3. [`InvarianceExamples.lean`](Papers/arxiv_2505_07878/InvarianceExamples.lean) — Section 2 examples, Diophantine applications, and statement-discrepancy counterexamples:
   - Counterexamples for Section 2 discrepancies (`printed_eq_2_6_counterexample`, `printed_lem_2_4_counterexample`), repaired Equation (2.6) (`powerSumSolCount_four_mul_five_pow`), Пример 1–Пример 2 (Equations (2.5) and (2.14)–(2.22)), and Diophantine applications (2.23)–(2.25) (`not_exists_powerSum_three_six_233280`, `powerSumSolCount_three_six_233280`, `powerSumSolCount_seven_four_73728`, `not_exists_int_sum_sq_three_four_pow`).
4. [`BaseInsolvability.lean`](Papers/arxiv_2505_07878/BaseInsolvability.lean) — Section 3 (ll. 376–480):
   - Interval gap criterion (Теорема 3, Equation (3.1): `mul_pow_add_one_le_succ_pow_sub_one_of_lt`, `not_exists_powerSum_eq_of_mem_Icc_pow`, `not_exists_powerSum_eq_of_lt_two_pow`).
   - Modular `{0, 1}` criteria (Лемма 5: `not_exists_powerSum_eq_of_modEq_zero_or_one`; Теорема 4, Equation (3.2): `not_exists_powerSum_totient_mul_eq_of_lt_mod`; Теорема 5, Equation (3.3): `not_exists_powerSum_two_even_of_mod_four`; Equation (3.4) remark: `exists_powerSum_two_two_iff`, `mod_four_ne_three_of_even_padicValNat`; Теорема 6: `not_exists_powerSum_two_pow_mul_eq_of_lt_mod`).
   - Modular `{0, 1, -1}` criteria (Лемма 6: `not_exists_powerSum_eq_of_zmod_cases`; Теорема 7, Equation (3.5): `not_exists_powerSum_totient_div_two_mul_eq`, `not_exists_powerSum_totient_div_two_dvd_eq`).
   - All five Section 3 concrete examples in Пример 3 (`not_exists_powerSum_12_32015`, `not_exists_powerSum_6_7028`, `not_exists_powerSum_3_9005`, `not_exists_powerSum_two_6_45399`, `not_exists_powerSum_127_15_23607`).
5. [`StandardEquations.lean`](Papers/arxiv_2505_07878/StandardEquations.lean) — Section 4 (ll. 482–645):
   - Standard power-sum predicate and nonnegative criteria (Определение 2: `IsStandardPowerSum`, `isStandardPowerSum_prod_pow`, `isStandardPowerSum_two_even`; Предложение 3: `powerSumSolCount_eq_of_isStandardPowerSum`; Теорема 8: `exists_powerSum_mul_pow_iff_of_isStandardPowerSum`, `not_exists_powerSum_mul_pow_iff_of_isStandardPowerSum`; Теорема 9 parts 1–4; Пример 4 items 1–3).
   - Strictly positive solution transfer (Equations (4.3)–(4.5) and Предложение 4: `exists_mul_eq_of_powerSumSolCount_eq`, `powerSumPosSolCount_eq_of_solCount_eq`; Теорема 10; Теорема 11, Equation (4.6); Equation (4.7)).
   - Prime-power Fermat insolvability and `φ`-divisor twisting (Теорема 12, Equation (4.8): `not_exists_pos_powerSum_two_prime_pow`; Теорема 13, Equations (4.9)–(4.10): `not_exists_pos_powerSum_two_even_mul_prime_pow`, `not_exists_pos_powerSum_two_even_two_three_prime`), plus all eight items of Пример 5 (the final Section 4 example).
