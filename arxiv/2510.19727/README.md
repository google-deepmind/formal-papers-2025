# Formalization of arXiv:2510.19727v2 — *Resolution of two conjectures by Erdős and Hall concerning separable numbers*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Resolution of two conjectures by Erdős and Hall concerning separable numbers*
- **Authors**: Stijn Cambie and Wouter van Doorn
- **Copyright**: Copyright © 2025–2026 Stijn Cambie and Wouter van Doorn (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: https://arxiv.org/abs/2510.19727 (`arXiv:2510.19727v2`, staged at `ErdosHall.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original preprint is provided "as-is" and without warranties of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of `CC BY 4.0` (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2510_19727/` together with this `README.md` constitute an AI-generated formalization adapted from `arXiv:2510.19727v2`, translating the paper's mathematical definitions, lemmas, claims, and theorems into machine-checked Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes all definitions, lemmas, claims, theorems, and mathematical remarks of Stijn Cambie and Wouter van Doorn, *Resolution of two conjectures by Erdős and Hall concerning separable numbers* (`arXiv:2510.19727v2`), under `Papers/arxiv_2510_19727/` inside `namespace Papers.arxiv_2510_19727` with zero `sorry`s, using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) together with two published `PaperLib` short-interval prime-gap megatheorems (`PaperLib.Nat.dusart_exists_prime_Icc` and `PaperLib.Chebyshev.cullyHugill_dudek_theta_lt_add_two_thirds` from `PaperLib.NumberTheory.Prime.ShortIntervalGaps`) corresponding to external Lemma 3:

- **Interlocking pairs, separability, and divisor-count comparison (`Defs.lean`)**: `AreInterlocking`, decidability, consecutive-divisor characterization, coprimality of distinct interlocking integers, concrete witnesses `(63, 64)`, `(3, 4)`, and `(21, 10)` (including $2^6 = 64$ with $6 + 1 = 7$ prime refuting a remark in Erdős–Hall 1978), `IsSeparable`, `separableCount`, and Lemma 1.
- **Non-separable powers of two (`NonSeparablePowers.lean`)**: Theorem 2 ($2^k$ is not separable for every $k > 2$ with $k \equiv 1, 2, 9, 10 \pmod{12}$), threshold sharpness at $k = 1$ and $k = 2$, and positive lower asymptotic density $\ge 1/3$ of exponents $k$ for which $2^k$ is not separable.
- **Interval divisor-free sieve bound and consecutive-divisor growth (`DivisorGrowth.lean` and `PaperLib.NumberTheory.Sieve.IntervalDivisorFree`)**: Tenenbaum's uniform $c x \log y / \log z$ upper bound for $2 \le y \le z \le x$ (Section 2, Lemma 4, proved unconditionally via Selberg's $\Lambda^2$ sieve and Mertens' reciprocal product bound) and the lower bound $|S(x)| > x / 2$ for every positive integer $x$ (Section 2, Lemma 5).
- **Explicit prime gaps and tower bounds (`PrimeGapBounds.lean` and `PaperLib.NumberTheory.Prime.ShortIntervalGaps`)**: the short-interval prime-gap bounds of Dusart and Dudek–Cully-Hugill (Section 2, Lemma 3), together with the two supporting claims used in the proof of Theorem 6: $e_i \le n_i^{1/4}$ for $t + 1 \le i \le r$ (Claim 7) and $(p_i / n_i)^{e_i} < e^{1/4^i}$ (Claim 8).
- **Separable powers of two and positive lower density (`SeparablePowers.lean`)**: Theorem 6 (separability of $2^k$ for all $k \in 2^t S$ and positive lower asymptotic density $\ge 1 / 2^{t + 1}$, plus non-vacuity witness $2^{50} \in 2^t S$).
- **Interlocking pairs with primorial product (`PrimorialProducts.lean`)**: non-existence of interlocking factorizations of $P_k$ for odd $k > 1$, Theorem 9 ($m n = P_k \implies k \le 8$), finiteness of interlocking pairs whose product equals a primorial $P_k$, and explicit constructions for all even $k \le 8$.

## Section-to-Module Correspondence

| Source Location (`ErdosHall.tex`, `arXiv:2510.19727v2`) | Lean Module | Key Declarations (`Papers.arxiv_2510_19727.*`) |
| :--- | :--- | :--- |
| Abstract & Section 1 (lines 71–86): interlocking pairs, separability, `(63, 64)`, $A(x)$ | `Papers/arxiv_2510_19727/Defs.lean` | `AreInterlocking`, `areInterlocking_iff_consecutive`, `AreInterlocking.coprime_of_ne`, `areInterlocking_63_64`, `areInterlocking_21_10`, `IsSeparable`, `exists_prime_succ_ge_five_isSeparable_two_pow`, `separableCount` |
| Section 2, Lemma 1 (lines 93–103): $\tau(m) = \tau(n)$ ($n < m$) and $\tau(m) = \tau(n) - 1$ ($n > m$) when $d_2(n) < d_2(m)$ | `Papers/arxiv_2510_19727/Defs.lean` | `AreInterlocking.card_divisors_eq_of_lt`, `AreInterlocking.card_divisors_eq_pred_of_gt`, `AreInterlocking.card_divisors_of_minFac_lt` |
| Section 2, Theorem 2 (lines 105–119) & positive lower density of non-separable $2^k$ | `Papers/arxiv_2510_19727/NonSeparablePowers.lean` | `not_isSeparable_two_pow_of_mod_twelve`, `isSeparable_two_pow_one`, `isSeparable_two_pow_two`, `one_third_le_lowerAsymptoticDensity_not_isSeparable_two_pow`, `lowerAsymptoticDensity_not_isSeparable_two_pow_pos` |
| Section 2, Lemma 4 (lines 129–131) & Lemma 5 (lines 133–161): $\lvert S(x) \rvert > x / 2$ | `Papers/arxiv_2510_19727/DivisorGrowth.lean` | `exists_const_card_no_divisor_Icc_le`, `divisorExpBoundedSet`, `separableExpShift`, `separableCutoffC`, `separableBaseSet`, `separableBaseFinset`, `half_lt_card_separableBaseFinset` |
| Section 2, Lemma 3 (lines 123–125), Claim 7 (lines 176–182), & Claim 8 (lines 186–200) | `Papers/arxiv_2510_19727/PrimeGapBounds.lean` | `exists_prime_Ioc_dusart_and_dudek`, `nextPrimeAbove`, `primeFactorPred`, `prefixPrimeProdPowTwo`, `prefixPrimeNext`, `primeFactorPred_le_rpow_quarter_of_mem_separableBaseSet`, `nextPrime_div_pow_lt_exp_of_mem_separableBaseSet` |
| Section 2, Theorem 6 (lines 165–211): separability on $2^t S$ and lower density $\ge 1 / 2^{t + 1}$ | `Papers/arxiv_2510_19727/SeparablePowers.lean` | `isSeparable_two_pow_of_mem_separableBaseSet`, `isSeparable_two_pow_of_mem_two_pow_smul`, `two_pow_separableExpShift_mem_two_pow_smul`, `one_div_two_pow_le_lowerAsymptoticDensity_isSeparable_two_pow`, `lowerAsymptoticDensity_isSeparable_two_pow_pos` |
| Section 2, odd-$k$ observation (line 221), Theorem 9 (lines 223–229), finiteness (line 73), and even $k \le 8$ realizability (lines 231–232) | `Papers/arxiv_2510_19727/PrimorialProducts.lean` | `firstPrimesProd`, `not_areInterlocking_of_mul_eq_firstPrimesProd_odd`, `le_eight_of_areInterlocking_of_mul_eq_firstPrimesProd`, `finite_interlocking_mul_eq_firstPrimesProd`, `exists_areInterlocking_mul_eq_firstPrimesProd_of_even_le_eight` |

## Formalization Notes

In `ErdosHall.tex`, all theorem-like environments in Section 2 share a single sequential counter (`Lemma 1`, `Theorem 2`, `Lemma 3`, `Lemma 4`, `Lemma 5`, `Theorem 6`, `Claim 7`, `Claim 8`, `Theorem 9`). Two minor positive-integer conventions in the paper are made explicit in the Lean types: `1 < n` in Lemma 1 (`AreInterlocking.card_divisors_eq_of_lt` and companions) so that $d_2(n)$ is well-defined, and `1 ≤ x` in Lemma 5 (`half_lt_card_separableBaseFinset`) since `0 / 2 < 0` fails at `x = 0 : ℕ`. Lemma 3 (Dusart and Dudek–Cully-Hugill short-interval prime gaps) is imported from `PaperLib.NumberTheory.Prime.ShortIntervalGaps`, where the two external analytic prime-gap inputs (`PaperLib.Nat.dusart_exists_prime_Icc` and `PaperLib.Chebyshev.cullyHugill_dudek_theta_lt_add_two_thirds`) are declared as `PaperLib` megatheorems; accordingly, Lemma 3, Claim 8, and Theorem 6 depend on these two `PaperLib` megatheorems (with Claim 8 and Theorem 6 depending on them transitively via Lemma 3), while Lemma 1, Theorem 2, Lemma 4 (proved unconditionally via Selberg's sieve), Lemma 5, Claim 7, and Theorem 9 are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) alone.

## Related formalizations

- **Companion Lean formalization (Stijn Cambie, Wouter van Doorn)** ([https://github.com/Woett/Lean-files](https://github.com/Woett/Lean-files)) — Original Lean formalization referenced in arXiv:2510.19727; this Lean 4 package is an independent AI-generated formalization from the paper.
