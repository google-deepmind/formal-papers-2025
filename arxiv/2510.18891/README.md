# Primes in LCM Recurrences

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Benoît Cloitre, *Primes in LCM recurrences* (`arXiv:2510.18891v3`), formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Primes in LCM recurrences*
- **Author(s)**: Benoit Cloitre
- **Copyright**: Copyright © 2026 Benoit Cloitre (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.18891 (`arXiv:2510.18891v3`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  - `Papers.arxiv_2510_18891.MainConjecture` (`conj:main`): global conjecture that $b_n \in \{1\} \cup \mathbb{P}$ for all $n \ge 2$.
  - `Papers.arxiv_2510_18891.ConjectureC1` ($\mathrm{C}_1$): global conjecture that $c_n \in \{1\} \cup \mathbb{P}$ for all $n \ge 2$.
  - `Papers.arxiv_2510_18891.PrimeDetectionHypothesis` (`hyp:detect`): prime-index detection hypothesis for $c_q$ at primes $q \ge 5$.
  - `Nat.TwinPrimeConjecture` (`PaperLib.NumberTheory.GoldbachTwin.Basic`) and `Nat.HardyLittlewoodTwinPrimeConjecture` (`PaperLib.NumberTheory.BatemanHorn.Dickson`): the Twin Prime Conjecture and quantitative Hardy–Littlewood Conjecture B asymptotic $\pi_2(x) \sim 2 C_2 x / (\log x)^2$.
  - `Nat.ElliottHalberstamAt` and `Nat.ElliottHalberstamConjecture` (`PaperLib.NumberTheory.Sieve.LogIntegralEquidistribution`): Elliott–Halberstam equidistribution hypothesis (`prop:EH`).
  - `Papers.arxiv_2510_18891.ConjectureSQ2` (`conj:SQ2`), `Papers.arxiv_2510_18891.ConjectureCB` (`conj:CB`), and `Papers.arxiv_2510_18891.ConjectureDSAt` / `Papers.arxiv_2510_18891.ConjectureDS` (`conj:DS`): Section 7 conjectures on primes in arithmetic progressions.

## Formalization Notes

None.

## Mathematical Scope & Assumptions

All unconditional theorems, propositions, lemmas, corollaries, and concrete examples in `arXiv:2510.18891v3` are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external pillar assumptions:

- **Unconditional results**:
  - The Companion–Sieve framework for the $K = 1$ LCM recurrence $a_1 = 1$, $a_n = a_{n-1} + \mathrm{lcm}(n, a_{n-1})$ and multiplicative increments $b_n = n / \gcd(n, a_{n-1})$, together with the Siegel–Walfisz and Bombieri–Vinogradov progression estimates and elementary large-prime sieve bounds.
  - **Asymptotic density $1$ (`thm:density1-intro`, `thm:density1`)**: the set $\{n \ge 2 : b_n \in \{1\} \cup \mathbb{P}\}$ (and $\{n \in \mathbb{N} : b_n \in \{1\} \cup \mathbb{P}\}$) has asymptotic natural density $1$.
  - **Effective finite reduction (`thm:finite-intro`, `lem:t0-exists`, `prop:Nstar`, `cor:finite-reduction`, `prop:thin`)**: for every prime $p$, the prime checkpoint $t_0(p)$ exists and is primitive recursive and Turing computable (`Mathlib.Computability.Partrec`), giving a Turing-computable threshold $N^*(P_0)$ above which any hypothetical counterexample $b_n \notin \{1\} \cup \mathbb{P}$ has only prime factors exceeding $P_0$, with residual deficit exceptions of size $o(x)$.
  - **Unconditional $K = 2$ structure and twin-prime Selberg sieve (`lem:inhibition`, `prop:staircase`, `lem:barrier`, `thm:twin-selberg`)**: for $x_1 = 1$, $x_n = 2 x_{n-1} + \mathrm{lcm}(n, x_{n-1})$, $c_n = n / \gcd(n, x_{n-1})$, twin-prime inhibition ($c_p = p \implies c_{p+2} = 1$, with explicit witness $(11, 13)$), the complete $2$-adic staircase ($v_2(x_n) = 2k + 2$ on $[2^{2k+1}, 2^{2k+3} - 1]$ and $c_{2 \cdot 4^k} = 2$), the $p$-adic valuation barrier, and the uniform upper-bound Selberg sieve $\Pi_2(x; p, -2) \le C_0 x / ((p - 1)(\log x)^2)$ for twin primes in arithmetic progressions.
- **Open conjectures and conditional results**:
  - Statements that the paper itself formulates as open conjectures (`MainConjecture` / `conj:main`, `ConjectureC1`, `PrimeDetectionHypothesis` / `hyp:detect`, `Nat.TwinPrimeConjecture`, `Nat.HardyLittlewoodTwinPrimeConjecture`, `Nat.ElliottHalberstamAt` / `Nat.ElliottHalberstamConjecture`, `ConjectureSQ2` / `conj:SQ2`, `ConjectureCB` / `conj:CB`, and `ConjectureDSAt` / `ConjectureDS` / `conj:DS`) are formalized as `Prop` definitions, and every theorem in Sections 1.3, 6, and 7 that assumes one of these hypotheses (`thm:twin`, `prop:auto-inhibition`, `cor:larger-twin`, `thm:twin-intro`, `cor:McEachen`, `prop:barrier-twin`, `prop:detection`, the Hardy–Littlewood twin-prime frequency asymptotic, `thm:density-k2`, `thm:k2-intro`, `prop:EH`, and the Section 7 residual-obstruction reductions) takes that exact `Prop` predicate as an explicit hypothesis and is proved under standard Lean axioms.
  - Purely numerical verification remarks for large finite ranges ($n \le 10^6$ for `conj:main`, $n \le 20000$ / $10000$ for `A135508`, and $p \le 20000$ / $1000$ for `conj:SQ2` and `rem:cramer`) are narrative empirical illustrations in the paper; concrete initial-value tables, the $n = 50$ worked example, small-prime checkpoint bounds ($p \in \{2, 3, 5, 7, 11, 13\}$), early appearances of $7$ in $(c_n)$, and sharpness witnesses ($p \in \{5, 13, 17\}$ for `conj:SQ2` and $(5, 7)$ / $(11, 13)$ for `K = 2`) are verified in Lean.

## Section-to-Module Mapping

| Paper Section | Lean Module | Principal Declarations |
| :--- | :--- | :--- |
| Sec. 1.1–1.2, Sec. 2.1–2.2, Sec. 2.3 (`thm:SW`, `lem:large-squares`, `lem:two-large`), Sec. 3 (`sec:framework`) | `Papers/arxiv_2510_18891/Basic.lean` | `lcmSeq`, `lcmInc`, `MainConjecture`, `primeModError`, `exists_siegel_walfisz_primeError`, `card_filter_large_prime_sq_dvd_le`, `exists_card_filter_two_large_primes_dvd_le`, `lcmInc_of_prime`, `guaranteedStock`, `guaranteedStock_dvd_lcmSeq`, `prodCompanion`, `oneHitStock`, `oneHitDeficit`, `oneHitCompanion`, `lcmInc_dvd_oneHitCompanion`, `totalDeficit`, `lcmInc_eq_one_or_prime_of_totalDeficit_le_one` |
| Sec. 1.3 (`thm:density1-intro`, `thm:finite-intro`), Sec. 2.3 (`thm:BV`), Sec. 4 (`sec:density`), Sec. 5 (`sec:checkpoints`) | `Papers/arxiv_2510_18891/Density.lean` | `maxNegOneError`, `exists_bombieri_vinogradov_primeModError`, `badMediumPrimes`, `badMediumSet`, `exists_badMediumPrimes_sum_inv_le_and_card_isLittleO`, `goodMediumExceptionalSet`, `card_goodMediumExceptionalSet_le`, `hasAsymptoticDensity_one_lcmInc_prime_or_one`, `hasAsymptoticDensity_one_lcmInc_prime_or_one_all`, `checkpoint`, `primrec_checkpoint`, `computable_checkpoint`, `thresholdNStar`, `computable_thresholdNStar`, `oneHitDeficit_eq_zero_of_thresholdNStar_le`, `mem_primeFactors_lcmInc_gt_of_thresholdNStar_le`, `finite_reduction_intro`, `exists_residual_one_lt_totalDeficit_isLittleO` |
| Sec. 1.3 (`thm:twin-intro`), Sec. 6.1–6.5 (`sec:twin`) | `Papers/arxiv_2510_18891/TwinVariant.lean` | `k2Seq`, `k2Inc`, `ConjectureC1`, `k2Inc_add_two_eq_one_of_twin`, `prime_sub_two_of_k2Inc_eq_one`, `twinPrimeConjecture_of_infinite_k2Inc_eq_one`, `k2Inc_twin_of_five_lt`, `k2Inc_larger_twin_eq_one`, `twin_intro`, `staircaseThreshold`, `padicValNat_two_k2Seq_and_k2Inc_staircase`, `k2Inc_eq_two_of_even`, `infinite_setOf_k2Inc_eq_two`, `k2Inc_prime_eq_self_of_not_prime_sub_two`, `le_padicValNat_of_k2Inc_eq_prime`, `barrier_larger_twin`, `k2Inc_prime_eq_one_iff`, `twinPrimePairCount`, `card_prime_k2Inc_eq_one_eq_twinPrimePairCount_sub_one`, `card_prime_k2Inc_eq_one_isEquivalent_hardyLittlewood` |
| Sec. 1.3 (`thm:k2-intro`), Sec. 6.6 (`subsec:k2density`) | `Papers/arxiv_2510_18891/TwinDensity.lean` | `PrimeDetectionHypothesis`, `primeDetectionHypothesis_of_conjectureC1`, `k2GuaranteedStock`, `k2GuaranteedStock_dvd_k2Seq`, `k2OneHitStock`, `k2OneHitDeficit`, `k2OneHitCompanion`, `ordCompl_two_k2Inc_dvd_k2OneHitCompanion`, `k2OddTotalDeficit`, `ordCompl_two_k2Inc_eq_one_or_prime_of_k2OddTotalDeficit_le_one`, `k2Inc_eq_one_or_prime_of_k2OddTotalDeficit_le_one`, `exists_twinPrimesModCount_odd_prime_neg_two_le`, `hasAsymptoticDensity_k2Inc_one_or_prime`, `k2_intro`, `eventually_k2Inc_prime_eq_self_of_finite_twinPrimes`, `infinite_prime_k2Inc_eq_one_of_twinPrimeConjecture` |
| Sec. 7 (`sec:conclusion`) | `Papers/arxiv_2510_18891/Conjectures.lean` | `exists_eh_threshold_large_prime_empty_and_bv_bound`, `ConjectureSQ2`, `oneHitDeficit_eq_zero_of_sq_dvd_of_conjectureSQ2`, `squareWindowRatio`, `chebyshevModFourAvg`, `ConjectureCB`, `isSquare_neg_one_zmod_iff`, `ConjectureDSAt`, `ConjectureDS`, `exists_oneHitDeficit_eq_zero_of_conjectureDSAt`, `exists_two_large_primes_of_not_one_or_prime_of_conjectureSQ2_of_conjectureDSAt_half`, `exists_eventually_lcmInc_prime_or_one_of_conjectureDSAt` |
| Umbrella Re-export | `Papers/arxiv_2510_18891.lean` | Publicly imports and exports all five modules above under `Papers.arxiv_2510_18891` |

Supporting reusable analytic and sieve infrastructure developed for this formalization lives in `PaperLib/NumberTheory/Sieve/LogIntegralEquidistribution.lean` (interval-supremum Bombieri–Vinogradov theorem for $\pi(y; q, a) - \mathrm{Li}(y) / \varphi(q)$ and the canonical Elliott–Halberstam conjecture `Nat.ElliottHalberstamAt` / `Nat.ElliottHalberstamConjecture`) and `PaperLib/NumberTheory/Sieve/ProgressionTwinSieve.lean` (2-dimensional Selberg upper-bound sieve for twin primes in arithmetic progressions `Nat.twinPrimesModCount`).
