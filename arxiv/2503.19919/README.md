# An Extension of the Prouhet–Tarry–Escott Problem to Nonnegative, Noninteger Powers (`arXiv:2503.19919v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *An Extension of the Prouhet-Tarry-Escott Problem to Nonnegative, Noninteger Powers*
- **Author(s)**: David Treeby, Edward Wang
- **Copyright**: Copyright © 2025 David Treeby, Edward Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.19919 (`arXiv:2503.19919v1`); DOI: https://doi.org/10.1080/00029890.2024.2419799; The American Mathematical Monthly 2024, 132(2), 171-174
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled mathematical definitions, lemmas, theorems, and
applications in `monthly.tex` (`arXiv:2503.19919v1`). Every
result is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), building on `TauCeti.thueMorse`, `TauCeti.thueMorseSign`, and the
Prouhet–Thue–Morse identities (`PaperLib.Computability.AutomaticSequence.ThueMorse`) as well
as Mathlib's polynomial algebra (`Polynomial`) and binomial power series
(`Real.one_add_rpow_hasFPowerSeriesOnBall_zero`).

## Module & Source Mapping

| Module | Paper Section | Main Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2503_19919/IntegerPowers.lean` | Sections 1 & 2 | `diffPoly`, `diffPoly_eq_sum_range`, `diffPoly_eq_sum_Icc`, `degree_sub_comp_X_add_C`, `degree_diffPoly_of_le`, `natDegree_diffPoly_of_le`, `diffPoly_self_isConst_ne_zero`, `diffPoly_eq_zero_of_lt`, `prouhet_tarry_escott_consecutive`, `sixteen_consecutive_signed_sum_eq_zero`, `sixteen_cubes_balanced_partition` |
| `Papers/arxiv_2503_19919/NonIntegerPowers.lean` | Section 3 | `signedPowerSum`, `signedPowerSum_natCast_eq_eval`, `hasSum_binomial_one_add_rpow`, `tsum_binomial_one_add_rpow`, `one_add_rpow_sub_partialSum_eq_tsum`, `one_add_rpow_sub_partialSum_isBigO`, `binomialTail_isBigO`, `signedPowerSum_eq_rpow_mul_sum_tsum`, `signedPowerSum_eq_rpow_mul_tsum_eval_zero`, `signedPowerSum_eq_rpow_mul_sum_tail`, `signedPowerSum_isBigO`, `tendsto_signedPowerSum_atTop`, `tendsto_signedPowerSum_nat_atTop`, `exists_nat_abs_signedPowerSum_lt` |
| `Papers/arxiv_2503_19919.lean` | Root Export | Re-exports `IntegerPowers` and `NonIntegerPowers` |

## Mathematical Summary

1. **Difference polynomials and integer powers**: For a nonnegative integer $j$, the recursive
   difference polynomials $f_0^j(X) = (X + 1)^j$ and
   $f_{n+1}^j(X) = f_n^j(X) - f_n^j(X + 2^n)$ satisfy
   $f_n^j(X) = \sum_{k=1}^{2^n} \varepsilon_{\mathrm{TM}}(k - 1)(X + k)^j$. Over any
   characteristic-zero integral domain, subtracting $P(X + c)$ ($c \ne 0$) lowers positive degree
   by $1$, yielding $\deg f_n^j = j - n$ for $n \le j$, a nonzero constant polynomial $f_j^j$, and
   $f_n^j = 0$ for $j < n$ (extending to arbitrary commutative rings). Evaluating at $n = 4$ gives
   the 16-cube balanced partition into two sets of 8 cubes with equal total side length, surface
   area, and volume.
2. **Asymptotic vanishing for non-integer powers**: For real exponent $j$ and
   $f_n^j(x) = \sum_{k=1}^{2^n} \varepsilon_{\mathrm{TM}}(k - 1)(x + k)^j$, Newton's generalized
   binomial expansion of $(1 + k/x)^j$ for $x > 2^n$, interchange of finite and infinite sums,
   cancellation of the terms $i < n$ via $f_n^i(0) = 0$, and the $O(y^n)$ binomial tail bound
   yield $f_n^j(x) = O(x^{j - n})$ as $x \to \infty$. Consequently, $f_n^j(x) \to 0$ as
   $x \to \infty$ for every $j \in [0, n)$, and signed sums of $j$-th powers of $2^n$ consecutive
   integers become arbitrarily small for sufficiently large starting integers.
