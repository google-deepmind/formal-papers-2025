# Sums of Squares of Integers Except for a Fixed One (`arXiv:2504.03467v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of *Sums of squares of integers except for a fixed one* (`arXiv:2504.03467v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Sums of squares of integers except for a fixed one*
- **Author(s)**: Wonjun Chae, Yun-seong Ji, Kisuk Kim, Kyoungmin Kim, Byeong-Kweon Oh, Jongheun Yoon
- **Copyright**: Copyright © 2025 Wonjun Chae, Yun-seong Ji, Kisuk Kim, Kyoungmin Kim, Byeong-Kweon Oh, Jongheun Yoon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.03467 (`arXiv:2504.03467v1`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

For each positive integer $\rho$, let $S_\rho = \{n \in \mathbb{N} \mid n \neq \rho\}$, let $\Sigma_\rho(n)$ be the set of representation lengths $m$ for which $n = x_1^2 + \dots + x_m^2$ with $x_i \in S_\rho$, let $k_\rho(n) = \inf \Sigma_\rho(n) \in \mathbb{N} \cup \{\infty\}$, let $I(\rho) = \{n \in \mathbb{Z}_{>0} \mid k_\rho(n) = \infty\}$, and let $M(\rho) = \sup \{k_\rho(n) \mid n \in \mathbb{Z}_{>0},\, n \notin I(\rho)\}$.

All definitions, intermediate propositions, finite classifications, and main theorems of `arXiv:2504.03467v1` are formalized under standard Lean axioms without additional axioms:

- **Complete formula for $M(\rho)$**:
  - $M(2) = 8$,
  - $M(1) = M(3) = 6$,
  - $M(\rho) = 5$ if and only if $\rho = 5$, $\rho = 2^{m+1}$, or $\rho = 3 \cdot 2^m$ for some $m \ge 1$,
  - $M(\rho) = 4$ otherwise (equivalently, $\rho \ge 6$ and either $9 \mid \rho$ or $\rho$ has a prime divisor $p > 3$).
- **Complete classification of all pairs $(\rho, n)$ with $k_\rho(n) \ge 5$**: exact level-by-level characterization of $k_\rho(n) = \infty, 8, 7, 6, 5$ and $k_\rho(n) \le 4$ across all positive integers $\rho$ and $n$.

### Formalization Notes

- In Section 3, Theorem 3.1 (the paper cites Kim–Oh, *Ramanujan J.* 59 (2022), 653–670) and Theorem 3.3 (left as an exercise in the preprint) are proved directly from Gauss–Legendre's three-square theorem, Lagrange's four-square theorem, $2$-adic scaling/descent, and explicit Pythagorean-rotation $d$-shift replacements.
- In Section 3, Proposition 3.4 is proved elementarily by $3$-adic descent and the orthogonal lifting transformation $(-x+2y+2z,\, 2x-y+2z,\, 2x+2y-z)$, with the paper's standing positivity assumption $n > 0$ made explicit.
- In Section 3, Theorem 3.2 is proved for all $a \ge 2$ (and unified with $a = 1$, $\rho = 4$): for $a \ge 7$ following the paper's case analysis on $n \bmod 8$ and composite sum-of-two-squares decomposition of $2^{2k} + 1$, and for $2 \le a \le 6$ via explicit $d$-shift witnesses and $2$-adic descent.

## Section-to-Module Map

| Paper Section / Result | Lean Module | Key Declarations (`Papers.arxiv_2504_03467`) |
| --- | --- | --- |
| §1 Definitions ($S_\rho, \Sigma_\rho, k_\rho, I(\rho), M(\rho)$), §2 $I(1)$ & $I(\rho)$ | `Papers/arxiv-2504.03467/Defs.lean` | `S`, `IsSumSquaresExcept`, `Sigma`, `k`, `I`, `M`, `N`, `I_one`, `I_eq_empty_of_two_le`, `four_le_M` |
| §2 Theorem 2.1 ($n \ge 550\rho^2$) | `Papers/arxiv-2504.03467/LargeIntegers.lean` | `exists_sum_four_sq_sum_eq_zero_of_mod_four_eq_two`, `exists_sum_four_sq_sum_eq_one_of_odd`, `theorem_2_1`, `k_le_four_of_ge_550_mul_sq` |
| §2 Theorem 2.2 ($M(1)=6$) & $1 \le \rho \le 5$ | `Papers/arxiv-2504.03467/SmallRho.lean` | `theorem_2_2`, `k_one_classification`, `k_two_classification`, `M_two`, `k_three_classification`, `M_three`, `k_four_classification`, `M_four`, `k_five_classification`, `M_five` |
| §3 Propositions 3.4–3.5 & Theorem 3.6 ($9 \mid \rho$) | `Papers/arxiv-2504.03467/DivNine.lean` | `prop_3_4`, `prop_3_4_gcd`, `prop_3_4_dvd_three`, `prop_3_5`, `prop_3_5_pm`, `theorem_3_6_four`, `theorem_3_6` |
| §3 Theorem 3.2 ($\rho = 2^{a+1}$) | `Papers/arxiv-2504.03467/PowerOfTwo.lean` | `exists_sq_add_sq_two_pow_even_add_one_avoid`, `isSumSquaresExcept_two_pow_four_iff`, `k_two_pow_classification`, `M_two_pow`, `theorem_3_2` |
| §3 Theorem 3.1 ($p > 3$, $p \mid \rho$) & Theorem 3.3 ($\rho = 3 \cdot 2^{a+1}$) | `Papers/arxiv-2504.03467/PrimeAndThreePowTwo.lean` | `isSumSquaresExcept_four_of_not_four_dvd_of_six_le`, `theorem_3_1_four`, `theorem_3_1`, `isSumSquaresExcept_three_mul_two_pow_four_iff`, `theorem_3_3` |
| §1 Main Theorems ($M(\rho)$ & $k_\rho(n) \ge 5$) | `Papers/arxiv-2504.03467/MainResults.lean` | `M_classification`, `M_eq_eight_iff`, `M_eq_six_iff`, `M_eq_five_iff`, `M_eq_four_iff_otherwise`, `M_eq_four_iff`, `five_le_k_iff`, `k_ge_five_exact_classification` |
| Umbrella entrypoint | `Papers/arxiv-2504.03467.lean` | Re-exports all modules above |
