# Formalization of *Carl Størmer and his Numbers* (`arXiv:2511.03030v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Carl Størmer and his Numbers*
- **Author(s)**: Matthew Kroesche, Lance L. Littlejohn, Graeme Reinhart
- **Copyright**: Copyright © 2026 Matthew Kroesche, Lance L. Littlejohn, Graeme Reinhart (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.03030 (`arXiv:2511.03030v3`); arXiv math.HO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled mathematical definitions, lemmas, theorems, worked examples, and proofs in *Carl Størmer and his Numbers* (`Carl_Stormer_and_His_Numbers_with_author_names_07_01_25__1_.tex`, `arXiv:2511.03030v3`), together with exhaustive certifications of Table 1 (all `35` pairs `(p, S(p))` and completeness for primes `p ≤ 373`), Table 2 (`1..107`), and Table 3 (`N = 100`), strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero external megatheorems.

- **Section 4 (Biographical sketch)**: Historical biography and portrait (`Stormer.jpg`) of Carl Størmer; contains no formalizable mathematical statements.
- **Table 3 large-cutoff rows (`N ∈ {1000, 10000, 100000, 1000000}`)**: `N = 100` is certified exactly (`70` in `Nat.stormerNumbers`, `69` in `stormerSet`, plus `86` for the weaker bound `n ≤ (n ^ 2 + 1).maxPrimeFac`), and `card_Icc_stormerNumbers_eq_card_Icc_stormerSet_add_one` proves for every `1 ≤ N` that the Conway–Guy and Definition 2.1 counts differ by exactly `1`. The four larger tabular rows `1000..1000000` are not computed inside Lean's kernel without `native_decide`; external arithmetic checks confirm `(720 / 719, 7102 / 7101, 70780 / 70779, 704537 / 704536)` (Conway–Guy vs. Definition 2.1), showing that Table 3 switches from Definition 2.1 (`719, 7101, 704536`) to Conway–Guy at `N = 100000` (`70780` vs. `70779`), as logged in [Formalization Notes](#formalization-notes).
- **Open conjecture (Section 3, Everest–Harman Conjecture 1.5)**: The conjectured natural density `Real.log 2` for Størmer numbers is defined as the canonical open-conjecture predicate `Nat.EverestHarmanStormerConjecture` in `PaperLib/NumberTheory/SmoothNumbers/StormerDensity.lean`. Its boundary-cutoff and interval-counting equivalences (`Nat.everestHarmanStormerConjecture_iff_one_lt`, `Nat.everestHarmanStormerConjecture_iff_tendsto_card_Icc`, `Papers.arxiv_2511_03030.everestHarman_conjecture_iff_tendsto_card_Icc`) and conditional consequences (`Nat.EverestHarmanStormerConjecture.hasAsymptoticDensity_compl`, `Nat.EverestHarmanStormerConjecture.infinite_compl`) are proved under standard Lean axioms. For Section 3's heuristic probabilistic discussion, the non-rigorous uniformity assumption is omitted as noted by the authors, while the deterministic prime bounds (`stormerPair_bounds`) and Mertens asymptotic limit (`tendsto_sum_primes_two_mul_le_sq`) are proved unconditionally.
- **Statement discrepancies**: Thirteen typographical, boundary, missing-hypothesis, or convention discrepancies in the compiled preprint are documented with formal counterexample/witness theorems and sharp repaired theorems in [Formalization Notes](#formalization-notes).
- **Conventions**: Where the paper writes `ℕ` for positive integers, Lean theorems use `n : ℕ` with explicit `1 ≤ n` / `0 < n` guards. `stormerSet` follows Definition 2.1 (excluding `1`), while `Nat.stormerNumbers` and `conwayGuyStormerSet` (`insert 1 stormerSet`) follow Conway and Guy's convention from Remark 2.1 and Theorems 5.1–5.3. For Lehmer's recurrence in Section 5, `arccot x := Real.pi / 2 - Real.arctan x` (`arccot 0 = π / 2`) satisfies `arccot_eq_alternating_sum_lehmer` for all `a : ℕ` and `0 < b` (including `0 < a < b`), whereas `gregory x := Real.arctan (1 / x)` totalizes `gregory 0 = 0` and therefore requires `0 < b ≤ a` in `gregory_eq_alternating_sum_lehmer` (witnessed by `lehmer_lt_one_erratum`).

## Architecture & Module Map

### Reusable Library Addition (`PaperLib/`)

- `PaperLib/NumberTheory/SmoothNumbers/StormerDensity.lean`:
  - `Nat.IsStormerNumber`, `Nat.stormerNumbers`: Conway–Guy Størmer predicate and set.
  - `Nat.isStormerNumber_iff_not_mem_smoothNumbers`, `Nat.isStormerNumber_iff_two_mul_le_maxPrimeFac`: characterizations via `Nat.smoothNumbers (2 * n)` and `Nat.maxPrimeFac (n ^ 2 + 1)`, plus arithmetic benchmarks at `0, 1, 2, 3, 7`.
  - `Nat.EverestHarmanStormerConjecture`: canonical statement that `Nat.stormerNumbers` has asymptotic natural density `Real.log 2` (Everest and Harman 2008, Conjecture 1.5), with boundary/interval equivalences and conditional complement density and infinitude results.

### Paper Modules (`Papers.arxiv_2511_03030`)

- `Papers/arxiv_2511_03030/Basic.lean`:
  - Repaired Fermat Two Squares Theorem (`fermat_two_squares_iff`, `fermat_two_squares_unique`, `fermat_two_squares_two_unique`) and discrepancy witnesses (`fermat_two_squares_erratum_two`, `fermat_two_squares_erratum_five`).
  - Core Størmer definitions (`IsPrimeOneModFour`, `IsStormerPair`, `existsUnique_stormerPair`, `stormerFun`, `stormerSet`, `conwayGuyStormerSet`, `IsConwayGuyCond`) and Remark 2.2 bounds (`two_least_residue_solutions_sq_eq_neg_one`, `stormer_eq_half_iff`, `stormer_lt_half_of_five_lt`).
- `Papers/arxiv_2511_03030/Continuants.lean`:
  - Tridiagonal continuant matrices (`tridiagContinuantMatrix`, `det_tridiagContinuantMatrix`), reversal symmetry (`continuant_reverse`), general and coprime Euclidean partial quotient continuant reconstructions (`euclidQuotients`, `continuant_euclidQuotients_gcd`, `continuant_tail_euclidQuotients_gcd`, `continuant_euclidQuotients`, `continuant_eq_of_canonical`, `euclid_continuant_erratum_coprime`), and H. J. S. Smith's palindromic two-squares proof (`isStormerPair_of_palindromic_continuant`, `smith_palindromic_continuant`, `palindromic_continuant_sum_two_squares`, `smith_fermat_two_squares`).
  - Worked example `p = 13` (`example_smith_13`) and discrepancy witnesses (`example_smith_13_erratum_mod`, `example_smith_13_erratum_sq`).
- `Papers/arxiv_2511_03030/StormerNumbers.lean`:
  - Bridges to `Nat.stormerNumbers` (`conwayGuyStormerSet_eq_stormerNumbers`, `isConwayGuyCond_iff_isStormerNumber`).
  - Theorem 2.1 (`stormerFun_injOn`, `infinite_stormerSet`, `card_stormerSet`), Theorem 2.2 (`odd_prime_dvd_sq_add_one_mod_four`, `sq_add_one_factorization_odd_primes`, `sq_add_one_erratum_one`), Theorem 2.3 (`mem_stormerSet_iff_maxPrimeFac`, `mem_stormerSet_iff_getLast`), and Section 2 examples (`stormerFun_113`, `stormerFun_38921`, `stormerFun_four_mul_sq_add_one`, `stormerFun_157`, `stormerFun_353`, `stormerFun_233`, `mem_stormerSet_89`).
  - Discrepancy witnesses (`table2_omits_89`, `table3_100_erratum`, `heuristic_sq_mod_erratum`, `not_tendsto_card_stormerFun_image_le_div_log_two`), convention-difference identity (`card_Icc_stormerNumbers_eq_card_Icc_stormerSet_add_one`), conjecture equivalence (`everestHarman_conjecture_iff_tendsto_card_Icc`), prime bounds (`stormerPair_bounds`), and Mertens `log 2` limit (`tendsto_sum_primes_two_mul_le_sq`).
- `Papers/arxiv_2511_03030/Tables.lean`:
  - Complete verification of all `35` Table 1 pairs (`table1Pairs`, `table1_certified`, `table1_complete_le_373`, and `stormerFun_41` through `stormerFun_373`), exhaustive `1..107` certification of Table 2 (`table2_all_mem_stormerNumbers`, `table2_exact_Icc_107_stormerNumbers`, `table2_exact_Icc_107_stormerSet`, `table2_card_76`), and exact Table 3 counts at `N = 100` (`table3_100_exact`, `table3_100_weak_bound_eq_86`).
- `Papers/arxiv_2511_03030/GregoryNumbers.lean`:
  - Rational `π` approximations (`archimedes_pi_bounds`, `zu_pi_approx_rel_error`, `zu_pi_best_rational_approx_four_digits`), Gregory numbers (`gregory`, `hasSum_gregory`, `tendsto_sum_gregory`), Gaussian prime criteria (`gaussianInt_prime_of_prime_norm`, `gaussianInt_irreducible_of_prime_sq_add_sq`), and complex argument identities.
  - Classical arctangent identities (`gregory_three`, `gregory_eighteen_div_five`, `vega_identity`, `gregory_seventy`, `euler_identity`, `machin_identity`, `machin_pi_identity`, `stormer_1896_identity`), discrepancy witnesses (`example_5_1_erratum`, `example_5_5_erratum`), and Lehmer's recurrence (`arccot`, `lehmerStep`, `lehmerSeq`, `lehmerQuots`, `arccot_eq_alternating_sum_lehmer`, `gregory_eq_alternating_sum_lehmer`, `lehmer_lt_one_erratum`).
- `Papers/arxiv_2511_03030/StormerTheorem.lean`:
  - Størmer's Theorem (Theorem 5.1: `stormer_theorem`, `stormer_theorem_conwayGuy`, `stormer_theorem_arctan`, `gregory_linearIndependentOn_stormerNumbers`, `not_exists_gregory_one_span_stormerSet`, `stormer_uniqueness_prime_factor`, `coprime_sq_add_sq_odd_prime_mod_four`), discrepancy witnesses (`stormer_theorem_boundary_witness`, `stormer_theorem_prime_divisors_erratum`), plus membership and non-membership verifications for `1, 2, 5, 57, 70, 239, 682, 12943`.
  - Todd's Theorem B (`toddVal`, `IsToddIrreducible`, `isToddIrreducible_iff_mem_stormerNumbers`, `todd_example_three`, `todd_erratum_two_eq`, `todd_erratum_two_reducible`) and Todd's Theorem A (`not_isStormerNumber_iff_prime_dvd_occurs_lt`, `isStormerNumber_iff_exists_prime_dvd_not_lt`, `todd_theorem_a_erratum_one`, `todd_theorem_a_erratum_two`, `todd_theorem_a_erratum_three`).

## Formalization Notes

This document records the discrepancies found between literal compiled statements in *Carl Størmer and his Numbers* by Matthew Kroesche, Lance L. Littlejohn, and Graeme Reinhart (`Carl_Stormer_and_His_Numbers_with_author_names_07_01_25__1_.tex`, `arXiv:2511.03030v3`) and the verified mathematical theorems in Lean 4. Every counterexample, witness, and repaired theorem below is proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Section 1, Theorem 1.1 (Fermat's Two Squares Theorem — omitted `p = 2` and ordering condition)**
   - *Source location*: `Carl_Stormer_and_His_Numbers_with_author_names_07_01_25__1_.tex:88–95` (`arXiv:2511.03030v3`).
   - *Discrepancy*: The printed theorem states that a prime $p$ is a sum of two positive squares "only when $p \equiv 1 \bmod 4$" and asserts that "there exists unique positive integers $a$ and $b$ such that $p = a^2 + b^2$." This omits $p = 2 = 1^2 + 1^2$ and omits an ordering guard such as $a < b$ (since $(a, b)$ and $(b, a)$ are distinct ordered solutions whenever $p \equiv 1 \pmod 4$).
   - *Lean witness and repair (`Papers/arxiv_2511_03030/Basic.lean`)*:
     - `Papers.arxiv_2511_03030.fermat_two_squares_erratum_two` (`Nat.Prime 2 ∧ 0 < 1 ∧ 2 = 1 ^ 2 + 1 ^ 2 ∧ 2 % 4 ≠ 1`).
     - `Papers.arxiv_2511_03030.fermat_two_squares_erratum_five` (`(1, 2) ≠ (2, 1)` with both solving `5 = a ^ 2 + b ^ 2`).
     - Sharp repairs: `Papers.arxiv_2511_03030.fermat_two_squares_iff` (disjunction `p = 2 ∨ p % 4 = 1`), `Papers.arxiv_2511_03030.fermat_two_squares_two_unique`, and `Papers.arxiv_2511_03030.fermat_two_squares_unique` (`a < b`).

2. **Section 1, Euclidean algorithm continuants (omitted coprimality hypothesis $\gcd(s, r) = 1$)**
   - *Source location*: `Carl_Stormer_and_His_Numbers_with_author_names_07_01_25__1_.tex:133–142` (`arXiv:2511.03030v3`).
   - *Discrepancy*: The printed derivation asserts $s = [q_1, \dots, q_n]$ and $r = [q_2, \dots, q_n]$ for arbitrary natural numbers $r < s$ without assuming $\gcd(s, r) = 1$. Whenever $\gcd(s, r) > 1$, the continuants reconstruct $s / \gcd(s, r)$ and $r / \gcd(s, r)$ instead (for example, $s = 4, r = 2$ gives partial quotients `[2]` with continuant $2 \neq 4$).
   - *Lean witness, generalization, and specialization (`Papers/arxiv_2511_03030/Continuants.lean`)*:
     - `Papers.arxiv_2511_03030.euclid_continuant_erratum_coprime` (`euclidQuotients 4 2 = [2]`, `continuant (euclidQuotients 4 2) ≠ 4`, `continuant (euclidQuotients 4 2).tail ≠ 2`).
     - Unconditional generalizations: `Papers.arxiv_2511_03030.continuant_euclidQuotients_gcd` (`= s / Nat.gcd s r`) and `Papers.arxiv_2511_03030.continuant_tail_euclidQuotients_gcd` (`= r / Nat.gcd s r`).
     - Coprime specializations: `Papers.arxiv_2511_03030.continuant_euclidQuotients` and `Papers.arxiv_2511_03030.continuant_tail_euclidQuotients`.

3. **Section 1, Worked example $p = 13$ (omitted square and exponent misprint)**
   - *Source location*: `Carl_Stormer_and_His_Numbers_with_author_names_07_01_25__1_.tex:164, 167` (`arXiv:2511.03030v3`).
   - *Discrepancy*: Line 164 writes $x_0 \equiv -1 \bmod 13$ for $x_0 = 5$ instead of $x_0^2 \equiv -1 \bmod 13$, and line 167 writes `[2, 1] + [2]^2 = 3^3 + 2^2` instead of `[2, 1]^2 + [2]^2 = 3^2 + 2^2 = 13`.
   - *Lean witness and repair (`Papers/arxiv_2511_03030/Continuants.lean`)*:
     - `Papers.arxiv_2511_03030.example_smith_13_erratum_mod` (`(5 : ZMod 13) ≠ -1 ∧ (5 : ZMod 13) ^ 2 = -1`).
     - `Papers.arxiv_2511_03030.example_smith_13_erratum_sq` (`[2, 1] + [2]^2 ≠ 13`, `3^3 + 2^2 ≠ 13`, alongside the corrected identities `[2, 1]^2 + [2]^2 = 13` and `3^2 + 2^2 = 13`).
     - Corrected full calculation: `Papers.arxiv_2511_03030.example_smith_13`.

4. **Section 2, Table 2 (omission of Størmer number `89`)**
   - *Source location*: `Carl_Stormer_and_His_Numbers_with_author_names_07_01_25__1_.tex:229–241` (`arXiv:2511.03030v3`).
   - *Discrepancy*: Table 2 jumps from `88` directly to `90`, omitting `89 = S(233)` even though `(233, 89)` appears in Table 1 (`Carl_Stormer_and_His_Numbers_with_author_names_07_01_25__1_.tex:215`).
   - *Lean witness and exhaustive certification (`Papers/arxiv_2511_03030/StormerNumbers.lean`, `Papers/arxiv_2511_03030/Tables.lean`)*:
     - `Papers.arxiv_2511_03030.stormerFun_233`, `Papers.arxiv_2511_03030.mem_stormerSet_89`, and `Papers.arxiv_2511_03030.table2_omits_89` (`89 ∈ stormerSet ∧ 89 ∈ Nat.stormerNumbers ∧ 89 ∉ table2List`).
     - Exhaustive `1..107` certification: `Papers.arxiv_2511_03030.table2_all_mem_stormerNumbers`, `Papers.arxiv_2511_03030.table2_exact_Icc_107_stormerNumbers`, `Papers.arxiv_2511_03030.table2_exact_Icc_107_stormerSet`, and `Papers.arxiv_2511_03030.table2_card_76` (confirming `89` is the unique omission in `1..107`).

5. **Section 2, Equation (2.3) and Theorem 2.3 (missing `1 < x₀` guard in odd-prime factorization)**
   - *Source location*: `Carl_Stormer_and_His_Numbers_with_author_names_07_01_25__1_.tex:281–287, 314–320` (`arXiv:2511.03030v3`).
   - *Discrepancy*: Equation (2.3) states for $x_0 \in \mathbb{N}$ ($x_0 \ge 1$) that $x_0^2 + 1 = 2^r p_1^{r_1} \cdots p_m^{r_m}$ with $p_1 < \dots < p_m$ odd primes ($m \ge 1$), and Theorem 2.3 applies that factorization to $p_m$. At $x_0 = 1$, $1^2 + 1 = 2^1$ has no odd prime divisors ($P^+(1^2 + 1) = 2 \not\equiv 1 \pmod 4$), so Equation (2.3) with $m \ge 1$ requires $x_0 > 1$.
   - *Lean witness and theorems (`Papers/arxiv_2511_03030/StormerNumbers.lean`)*:
     - `Papers.arxiv_2511_03030.sq_add_one_erratum_one` (`1 ^ 2 + 1 = 2`, no odd prime divisors, `¬ IsPrimeOneModFour ((1 ^ 2 + 1).maxPrimeFac)`, `1 ∉ stormerSet`, `1 ∈ Nat.stormerNumbers`).
     - Explicit `1 < x₀` guard on `Papers.arxiv_2511_03030.exists_odd_prime_dvd_sq_add_one`, `Papers.arxiv_2511_03030.maxPrimeFac_sq_add_one_isPrimeOneModFour`, and `Papers.arxiv_2511_03030.sq_add_one_factorization_odd_primes`, while `Papers.arxiv_2511_03030.mem_stormerSet_iff_maxPrimeFac` holds across all `x₀ : ℕ` (with `1 ≤ x₀` guarding `x₀ = 0`).

6. **Section 3, Table 3 (count `86` at `N = 100`, and convention switch at `N = 100000`)**
   - *Source location*: `Carl_Stormer_and_His_Numbers_with_author_names_07_01_25__1_.tex:367–371` (`arXiv:2511.03030v3`).
   - *Discrepancy*:
     - At $N = 100$ (`L367`), Table 3 prints `86` Størmer numbers, whereas the true count in `1..100` is `70` under Conway–Guy (`Nat.stormerNumbers`, including `1`) and `69` under Definition 2.1 (`stormerSet`, excluding `1`); `86` counts positive integers `≤ 100` satisfying the weaker bound $P^+(n^2 + 1) \ge n$.
     - Across rows `1000`, `10000`, `100000`, and `1000000` (`L368–371`), Table 3 switches convention: `1000 ↦ 719`, `10000 ↦ 7101`, and `1000000 ↦ 704536` exclude `1` (Definition 2.1 `stormerSet`, while Conway–Guy counts are `720`, `7102`, `704537`), whereas `100000 ↦ 70780` includes `1` (Conway–Guy `Nat.stormerNumbers`, while Definition 2.1 gives `70779`).
   - *Lean witnesses and exact `N = 100` certifications (`Papers/arxiv_2511_03030/StormerNumbers.lean`, `Papers/arxiv_2511_03030/Tables.lean`)*:
     - `Papers.arxiv_2511_03030.table3_100_erratum` (`≤ 84` and `≠ 86`).
     - `Papers.arxiv_2511_03030.table3_100_exact` (`(Set.Icc 1 100 ∩ Nat.stormerNumbers).ncard = 70` and `(Set.Icc 1 100 ∩ stormerSet).ncard = 69`).
     - `Papers.arxiv_2511_03030.table3_100_weak_bound_eq_86` (`= 86` for `n ≤ (n ^ 2 + 1).maxPrimeFac`).
     - `Papers.arxiv_2511_03030.card_Icc_stormerNumbers_eq_card_Icc_stormerSet_add_one` (proving for every `1 ≤ N` that the two conventions differ by exactly `1`).

7. **Section 3, Equation (3.1) (prime cutoff `p ≤ n` vs. Størmer-number cutoff `S(p) ≤ n`)**
   - *Source location*: `Carl_Stormer_and_His_Numbers_with_author_names_07_01_25__1_.tex:380–382` (`arXiv:2511.03030v3`).
   - *Discrepancy*: Equation (3.1) writes $|\{S(p) \mid p \le n\}| / n \to \ln 2$, placing the cutoff $p \le n$ on the prime $p$ rather than on $S(p) \le n$. By Chebyshev's prime counting bound, $|\{S(p) \mid p \in \mathbb{P}_{4k+1}, p \le n\}| \le \pi(n) = o(n)$, so the literal expression converges to $0 \neq \ln 2$.
   - *Lean disproof and repaired conjecture (`Papers/arxiv_2511_03030/StormerNumbers.lean`, `PaperLib/NumberTheory/SmoothNumbers/StormerDensity.lean`)*:
     - `Papers.arxiv_2511_03030.tendsto_card_stormerFun_image_le_div_zero` and `Papers.arxiv_2511_03030.not_tendsto_card_stormerFun_image_le_div_log_two`.
     - Repaired open conjecture and interval-counting equivalence: `Nat.EverestHarmanStormerConjecture` and `Papers.arxiv_2511_03030.everestHarman_conjecture_iff_tendsto_card_Icc`.

8. **Section 3, Heuristic argument (`x₀² ≡ 1 mod p` misprint)**
   - *Source location*: `Carl_Stormer_and_His_Numbers_with_author_names_07_01_25__1_.tex:385` (`arXiv:2511.03030v3`).
   - *Discrepancy*: Writes *"since $x_0^2 \equiv 1 \bmod p$ and $p \mid (x_0^2 + 1)$"* instead of $x_0^2 \equiv -1 \bmod p$. For every Størmer pair `(p, x₀)`, `(x₀ : ZMod p) ^ 2 = -1 ≠ 1` (e.g. `2 ^ 2 = -1 ≠ 1` in `ZMod 5`).
   - *Lean witness (`Papers/arxiv_2511_03030/StormerNumbers.lean`)*:
     - `Papers.arxiv_2511_03030.heuristic_sq_mod_erratum`.

9. **Section 5, Theorem 5.1 (truncated sentence, nonzero denominator guard, and omitted *odd* in proof)**
   - *Source location*: `Carl_Stormer_and_His_Numbers_with_author_names_07_01_25__1_.tex:539–541, 548` (`arXiv:2511.03030v3`).
   - *Discrepancy*:
     - Lines 539–541 end mid-sentence (*"...where each $n$ is a Størmer number and each $n$."*) and assume only $\gcd(a, b) = 1$, which permits $(a, b) = (0, 1)$ where $t_{0/1} = \arctan(1/0)$ has zero denominator. Lean requires `0 < a` and `0 < b` in `stormer_theorem` (matching positive integers in Section 5, while `stormer_theorem_arctan` generalizes to `0 < a`, `b : ℤ` via `Real.arctan (b / a)`).
     - Line 548 writes *"all prime divisors of $a^2 + b^2$ are congruent to $1 \bmod 4$ since $\gcd(a, b) = 1$"*, omitting *odd* (false at $a = 1, b = 1$, since $2 \mid 1^2 + 1^2$ and $2 \not\equiv 1 \pmod 4$).
   - *Lean witnesses and repairs (`Papers/arxiv_2511_03030/StormerTheorem.lean`)*:
     - `Papers.arxiv_2511_03030.stormer_theorem_boundary_witness`, `Papers.arxiv_2511_03030.stormer_theorem`, `Papers.arxiv_2511_03030.stormer_theorem_arctan`.
     - `Papers.arxiv_2511_03030.stormer_theorem_prime_divisors_erratum` and `Papers.arxiv_2511_03030.coprime_sq_add_sq_odd_prime_mod_four`.

10. **Section 5, Example 5.1 (omitted scalar factor `5`)**
    - *Source location*: `Carl_Stormer_and_His_Numbers_with_author_names_07_01_25__1_.tex:610` (`arXiv:2511.03030v3`).
    - *Discrepancy*: Writes $(3 + i)(2 + i) = 1 + i$, dropping the positive integer factor $5$; the exact Gaussian integer identity is $(3 + i)(2 + i) = 5(1 + i)$ (same argument, preserving $t_3 = t_1 - t_2$).
    - *Lean witness and repair (`Papers/arxiv_2511_03030/GregoryNumbers.lean`)*:
      - `Papers.arxiv_2511_03030.example_5_1_erratum` (`(⟨3, 1⟩ : GaussianInt) * ⟨2, 1⟩ ≠ ⟨1, 1⟩`) and `Papers.arxiv_2511_03030.example_5_1_gaussian`.

11. **Section 5, Theorem 5.2 (Todd's Theorem B — omitted restriction $n_j < n$)**
    - *Source location*: `Carl_Stormer_and_His_Numbers_with_author_names_07_01_25__1_.tex:641–648` (`arXiv:2511.03030v3`).
    - *Discrepancy*: The definition of Todd irreducibility for $(n) = \arctan(n)$ omits the ordering bound $n_j < n$ (present in Todd 1949). Without $n_j < n$, every $(n)$ is reducible; for example, $(2) = 3(1) - (3)$ even though $2$ is a Størmer number.
    - *Lean witness and repair (`Papers/arxiv_2511_03030/StormerTheorem.lean`)*:
      - `Papers.arxiv_2511_03030.todd_erratum_two_eq` and `Papers.arxiv_2511_03030.todd_erratum_two_reducible`.
      - Repaired definition and equivalences: `Papers.arxiv_2511_03030.IsToddIrreducible` (requiring `1 ≤ m ∧ m < n`), `Papers.arxiv_2511_03030.isToddIrreducible_iff_mem_stormerNumbers`, and `Papers.arxiv_2511_03030.isToddIrreducible_iff_mem_conwayGuyStormerSet`.

12. **Section 5, Theorem 5.3 (Todd's Theorem A — inverted biconditional sense)**
    - *Source location*: `Carl_Stormer_and_His_Numbers_with_author_names_07_01_25__1_.tex:652–655` (`arXiv:2511.03030v3`).
    - *Discrepancy*: Theorem 5.3 writes "$n$ is a Stormer number if and only if all prime factors of $1 + n^2$ occur among the prime factors of $1 + m^2$ for $m = 1, 2, \dots, n - 1$," which inverts the equivalence ("is a Størmer number" rather than "is *not* a Størmer number"). The printed biconditional fails immediately at $n = 1, 2, 3$.
    - *Lean counterexamples and repairs (`Papers/arxiv_2511_03030/StormerTheorem.lean`)*:
      - `Papers.arxiv_2511_03030.todd_theorem_a_erratum_one`, `Papers.arxiv_2511_03030.todd_theorem_a_erratum_two`, and `Papers.arxiv_2511_03030.todd_theorem_a_erratum_three`.
      - Repaired formulations: `Papers.arxiv_2511_03030.not_isStormerNumber_iff_prime_dvd_occurs_lt` and `Papers.arxiv_2511_03030.isStormerNumber_iff_exists_prime_dvd_not_lt`.

13. **Section 5, Example 5.5 (Euler identity intermediate sign misprint)**
    - *Source location*: `Carl_Stormer_and_His_Numbers_with_author_names_07_01_25__1_.tex:704` (`arXiv:2511.03030v3`).
    - *Discrepancy*: Writes $6t_1 - 10t_2 = t_1 - 5(t_1 - 2t_2) = t_1 - 5t_7$, whereas $t_1 - 5(t_1 - 2t_2) = -4t_1 + 10t_2 \neq 6t_1 - 10t_2$; the middle sign should be $+ 5(t_1 - 2t_2)$ (which matches $6t_1 - 10t_2$ and $t_1 - 5t_7$ when accounting for the intended sign on $t_7$, with the final Euler identity $t_1 = 5t_7 + 2t_{79/3}$ remaining true).
    - *Lean witness and verified identity (`Papers/arxiv_2511_03030/GregoryNumbers.lean`)*:
      - `Papers.arxiv_2511_03030.example_5_5_erratum` and `Papers.arxiv_2511_03030.euler_identity`.
