# Formalization of *Resolution of Erdős' problems about unimodularity* (`arXiv:2501.10333`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Stijn Cambie's paper addressing Erdős Problems 690 and 692 on the
unimodality of natural-density sequences arising from divisors in intervals and $k$-th distinct
prime factors.

## Source & Attribution

- **Title**: *Resolution of Erd\H{o}s' problems about unimodularity*
- **Author(s)**: Stijn Cambie
- **Copyright**: Copyright © 2025 Stijn Cambie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.10333 (`arXiv:2501.10333v1`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

*Source note*: The staged source `main.tex` carries `arXiv:2501.10333`
(dated 2025-01-17 in `SOURCE_LICENSE.txt`, with no separate arXiv version metadata file).

## Scope

All definitions, lemmas, claims, theorems, and Appendix A calculations in this formalization are
proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no
additional axioms or `sorry`.

- **Formalized results**:
  - Section 1: natural density $\delta_r(n, m)$, unimodality and plateau
    local maxima, and the hand-verified $n = 3$ non-unimodality witness
    ($\delta_1(3, 6) = 7/20$, $\delta_1(3, 7) = 1/3$, $\delta_0(3, 7) = 8/15$,
    $\delta_1(3, 8) = 38/105$).
  - Section 2: Theorem 1 ($\delta_1(1, m)$ is non-increasing for $m \ge 3$
    and unimodal via parallel induction on $L(m)$ and $A(m)$), Claim 1
    (`\label{clm:delta0>delta1}` via Mertens' estimates and the combinatorial sieve), finiteness
    of plateau local maxima, and Theorem 2 ($\omega(\exp(n^c))$ local maxima with $c = 1/4$ and
    eventual non-unimodality of $(\delta_1(n, m))_{m \ge n + 2}$).
  - Section 3: prime-support densities $\delta_r(i)$, $k$-th prime factor
    densities $d_k(p)$, Claim 2, monotonicity propagation, eventual
    strict decrease of $(d_k(p_i))_i$ for every $k \ge 1$, and Theorem 3 classifying unimodality
    of $d_k(p)$ ($k \in \{1, 2, 3\}$ unimodal; $4 \le k \le 20$ non-unimodal via kernel-verified
    fixed-point interval arithmetic over the first $191$ primes).
  - Appendix A: exact rational verification of all tables for
    $(\delta_r(i))_{0 \le r \le 4,\, 0 \le i \le 9}$ and $(d_k(p_i))_{1 \le k \le 5,\, 0 \le i \le 10}$
    together with the explicit valley inequalities for $k = 4$ and $k = 5$.
- **External companion scripts**: The paper cites external GitHub scripts
  (`Erdosproblem692_n_le20`, `Recurs_n2`, `Recurs_n3`, `690_k<=20`) in Section 1 and Section 2–3
  remarks. Every theorem, claim, explicit $n = 3$ calculation, finite classification
  ($4 \le k \le 20$), and Appendix A table stated in `main.tex` is proved directly in Lean 4
  without relying on external code.
- **Errata**: One intermediate inequality in the Section 3 proof (`main.tex:268`) is reversed as
  stated; see [Formalization Notes](#formalization-notes) for the formal counterexample and repaired step.

## Section-to-Module Mapping

| Paper section (`main.tex`) | Lean module (`namespace Papers.arxiv_2501_10333`) | Key declarations |
| :--- | :--- | :--- |
| Section 1 (unimodality & local maxima, lines 90–108) | `Papers/arxiv_2501_10333/Unimodality.lean` | `IsSeqMode`, `IsSeqUnimodal`, `IsSeqPlateauPeak`, `not_isSeqUnimodal_of_valley`, `exists_isSeqPlateauPeak_Icc`, `finite_peaks_of_antitoneOn_Ici` |
| Section 1 ($\delta_r(n, m)$ & $n = 3$ example, lines 90–102) | `Papers/arxiv_2501_10333/DivisorDensity.lean` | `divisorIooDensity`, `hasAsymptoticDensity_divisorIooSet`, `divisorIooDensity_succ_prime_succ`, `divisorIooDensity_one_three_six`..`eight`, `not_isSeqUnimodal_divisorIooDensity_three` |
| Section 2 (Theorem 1 setup & step identities, lines 125–158) | `Papers/arxiv_2501_10333/SmallBoundaryStep.lean` | `smallLargePrimeLcm`, `oneDivisorIooIccCount`, `divisorIooDensity_one_one_eq_count_div`, `oneDivisorIooIccCount_prime_succ`, `divisorIooDensity_one_one_prime_sq_succ` |
| Section 2 (Theorem 1, lines 120–164) | `Papers/arxiv_2501_10333/SmallBoundaryUnimodality.lean` | `oneDivisorIooIccCount_div_totient_eq`, `totient_smallLargePrimeLcm_le_count`, `antitone_divisorIooDensity_one_shift`, `isSeqUnimodal_divisorIooDensity_one_shift`, `isSeqUnimodal_divisorIooDensity_one` |
| Section 2 (Claim 1 & peak finiteness, lines 182–201) | `Papers/arxiv_2501_10333/DeltaComparison.lean` | `divisorIooDensity_zero_ge_prod_mul_log`, `divisorIooDensity_one_lt_zero_half_pow`, `divisorIooDensity_one_lt_zero_of_theta_exp`, `finite_peaks_divisorIooDensity_one` |
| Section 2 (Theorem 2, lines 176–219) | `Papers/arxiv_2501_10333/AsymptoticMaxima.lean` | `divisorIooDensity_one_two_mul_prime_succ_lt`, `divisorIooDensity_one_prime_succ_gt_half_pow`, `eventually_exp_half_pow_le_ncard_peaks_divisorIooDensity_one`, `tendsto_peaks_div_exp_divisorIooDensity_one`, `eventually_not_isSeqUnimodal_divisorIooDensity` |
| Section 3 (Claim 2, eventual decrease, Theorem 3 Part 1, lines 226–269) & Appendix A tables (lines 330–350) | `Papers/arxiv_2501_10333/KthPrimeRecursion.lean` | `primeDivisorSupportDensity`, `kthPrimeFactorDensity`, `primeDivisorSupportDensity_zero_succ`, `primeDivisorSupportDensity_succ_succ`, `kthPrimeFactorDensity_succ_prime_succ`, `eventually_strictAnti_kthPrimeFactorDensity`, `isSeqUnimodal_kthPrimeFactorDensity_one_two_three`, `appendixA_primeDivisorSupportDensity_eq`, `appendixA_kthPrimeFactorDensity_eq` |
| Section 3 (Theorem 3 Part 2 & classification, lines 231–234, 270) & Appendix A valleys (lines 346–355) | `Papers/arxiv_2501_10333/KthPrimeCounterexamples.lean` | `primes191_getD_eq_nth_prime`, `kthPrimeFactorDensity_mem_interval`, `not_isSeqUnimodal_kthPrimeFactorDensity_Icc_4_20`, `kthPrimeFactorDensity_unimodality_classification`, `kthPrimeFactorDensity_succ_unimodality_classification`, `appendixA_kthPrimeFactorDensity_four_valley`, `appendixA_kthPrimeFactorDensity_five_valley` |
| Root export | `Papers/arxiv_2501_10333.lean` | Re-exports all eight modules above |

## Building

```bash
lake build
```

## Formalization Notes

This document records mathematical discrepancies identified in the compiled LaTeX source of
Stijn Cambie, *Resolution of Erdős' problems about unimodularity* (`arXiv:2501.10333`,
dated 2025-01-17 in `SOURCE_LICENSE.txt`, file
`main.tex`). None of the main theorems of the paper are affected.

### 1. Reversed tail-monotonicity implication in Section 3

- **Source location**: `main.tex`, Section 3,
  line 268 (proof of Theorem 3, `arXiv:2501.10333`, 2025-01-17).
- **Statement in source**:
  > For this, note that $\delta_{k-1}(i - 1) < \delta_{k-1}(i)$ implies
  > $\frac{\delta_{k-1}(i - 1)}{p_i} < \frac{\delta_{k-1}(i)}{p_{i+1}}$.
- **Discrepancy**: Because $p_i < p_{i+1}$, a strict increase in the numerator
  $\delta_{k-1}(i - 1) < \delta_{k-1}(i)$ does not imply
  $\delta_{k-1}(i - 1) / p_i < \delta_{k-1}(i) / p_{i+1}$. Moreover, to deduce that the tail of
  $d_k(p_i) = \delta_{k-1}(i - 1) / p_i$ is decreasing from the fact that $\delta_{k-1}$ is
  eventually non-increasing, the implication needed is the reverse inequality.
- **Formal counterexample**: In `Papers/arxiv_2501_10333/KthPrimeRecursion.lean`,
  `Papers.arxiv_2501_10333.delta_two_lt_and_kthPrimeFactorDensity_three_gt` and
  `Papers.arxiv_2501_10333.not_kthPrimeFactorDensity_lt_of_delta_lt` exhibit the concrete
  counterexample $k = 3$, $i = 3$ (with $p_3 = 7$ and $p_4 = 11$):
  $$\delta_2(2) = \frac{7}{30} < \frac{4}{15} = \delta_2(3),$$
  while
  $$d_3(p_3) = \frac{\delta_2(2)}{7} = \frac{1}{30} > \frac{4}{165} = \frac{\delta_2(3)}{11} = d_3(p_4).$$
- **Repaired step**: In `Papers/arxiv_2501_10333/KthPrimeRecursion.lean`,
  `Papers.arxiv_2501_10333.kthPrimeFactorDensity_prime_succ_lt_of_delta_le` proves that for
  all $k, i \in \mathbb{N}$ with $\delta_k(i + 1) \le \delta_k(i)$ and $0 < \delta_k(i)$,
  $$d_{k+1}(p_{i+2}) = \frac{\delta_k(i + 1)}{p_{i+2}} < \frac{\delta_k(i)}{p_{i+1}} = d_{k+1}(p_{i+1}).$$
  Using this valid direction, Theorem 3 (`isSeqUnimodal_kthPrimeFactorDensity_one_two_three`)
  and eventual strict decrease of every $d_k(p)$ (`eventually_strictAnti_kthPrimeFactorDensity`)
  follow directly from the monotonicity of $\delta_0$, $\delta_1$, and $\delta_2$.
