# Series of Even Powers of $\pi$ via the Cosine Product Representation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alois Schiessl, *Just another method for generating series of even powers of number Pi* (`arXiv:2503.11422v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Just another method for generating series of even powers of number Pi*
- **Author(s)**: Alois Schiessl
- **Copyright**: Copyright © 2025 Alois Schiessl (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.11422 (`arXiv:2503.11422v1`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers the entire mathematical development of the compiled source (`main.tex`, `arXiv:2503.11422v1`), from the finite elementary symmetric polynomial identities of Section 1 through the specialization and infinite cosine product limit of Section 2 to the general nested-sum series identities, explicit low-order formulas ($n = 1, 2, 3, 4, 5$), partial sum evaluations, and comparison-test convergence bounds of Section 3. All results are formalized inside `namespace Papers.arxiv_2503_11422` on canonical `Mathlib` types (`ℕ`, `ℝ`, `ℂ`, `Finset`, `Multiset.esymm`, `HasSum`, `Summable`, `tsum`, `Filter.Tendsto`, `Real.cos`, `Complex.cos`, `Real.pi`) under standard Lean axioms.

## Module Map

- [`Papers/arxiv_2503_11422.lean`](Papers/arxiv_2503_11422/): Root module re-exporting all four submodules.
- [`Papers/arxiv_2503_11422/NestedSymmetricSums.lean`](Papers/arxiv_2503_11422/NestedSymmetricSums.lean):
  - Recursive $k$-fold nested sum `nestedSum` and accumulator `nestedSumWith`.
  - Equivalence with `k`-subset sums over `Finset.Icc 1 M` (`nestedSum_eq_sum_powersetCard`) and `Multiset.esymm` (`nestedSum_eq_esymm`).
  - Finite product identity `prod_one_add_mul_eq_one_add_sum_nestedSum`: $\prod_{k=1}^M (1 + x_k t) = 1 + \sum_{k=1}^M \sigma_{M,k}(x) t^k$.
  - Specialization $t = -x^2$, $x_k = (k - 1/2)^{-2} = 2^2 (2k - 1)^{-2}$ (`oddRecipSq`, `one_div_sub_half_sq`, `nestedSum_one_div_sub_half_sq`, `prod_one_sub_sq_div_sub_half_sq_eq_nestedSum`).
  - Exact rational partial sum evaluations for $n = 2$ ($M = 2, 3, 4$) and $n = 3$ ($M = 3, 4, 5$).
- [`Papers/arxiv_2503_11422/CosineProduct.lean`](Papers/arxiv_2503_11422/CosineProduct.lean):
  - Partial products `cosPartialProd M z` $= \prod_{k=1}^M (1 - z^2 / (k - 1/2)^2)$.
  - Euler's infinite product for $\cos(\pi z)$ on $\mathbb{C}$ (`complex_tendsto_euler_cos_prod`), locally uniform convergence on $\mathbb{C}$ (`tendstoLocallyUniformlyOn_cosPartialProd`), and the real specialization (`real_tendsto_euler_cos_prod`).
- [`Papers/arxiv_2503_11422/NestedSeriesCoeffs.lean`](Papers/arxiv_2503_11422/NestedSeriesCoeffs.lean):
  - Infinite nested odd reciprocal square sums `infNestedOddRecipSq n` and convergence of partial sums (`tendsto_nestedSum_oddRecipSq`).
  - Power-series coefficient extraction via iterated derivatives at $0$: `pi_pow_two_mul_div_factorial_eq_two_pow_mul_infNestedOddRecipSq`.
- [`Papers/arxiv_2503_11422/PiPowerSeries.lean`](Papers/arxiv_2503_11422/PiPowerSeries.lean):
  - Main identity `one_div_factorial_mul_pi_div_two_pow_eq_infNestedOddRecipSq`: $\frac{1}{(2n)!}(\frac{\pi}{2})^{2n} = \mathrm{infNestedOddRecipSq}(n)$ for all $n \in \mathbb{N}$.
  - Explicit unfolded series for $n = 1$ (`one_div_two_factorial_mul_pi_div_two_sq`, `pi_sq_div_eight_eq_tsum`), $n = 2$ (`pi_pow_four_series`), $n = 3$ (`pi_pow_six_series`), $n = 4$ (`pi_pow_eight_series`), and $n = 5$ (`pi_pow_ten_series`).
  - Full iterated product series `fullOddRecipSqIterated n` $= (\pi^2 / 8)^n$ (`fullOddRecipSqIterated_eq_pow`, `fullOddRecipSqIterated_two`, `fullOddRecipSqIterated_three`) and strict comparison bound `infNestedOddRecipSq_lt_pow_pi_sq_div_eight` for all $n \ge 2$.

## Source Correspondence

| Source Location (`main.tex`) | Mathematical Statement | Lean Declaration(s) |
|:--- |:--- |:--- |
| Sec. 1, lines 77–99 | Nested-sum definition of $\sigma_{M,k}(x)$ and equality with `k`-subset sum and `Multiset.esymm` | `nestedSum`, `nestedSum_eq_sum_powersetCard`, `nestedSum_eq_esymm`, `nestedSum_eq_zero_of_lt` |
| Sec. 1, lines 82–85, 100–118 | $\prod_{k=1}^M (1 + x_k t) = 1 + \sum_{k=1}^M \sigma_{M,k}(x) t^k$ and explicit $k = 1, 2, 3, 4$ | `prod_one_add_mul_eq_one_add_sum_nestedSum`, `nestedSum_one`–`nestedSum_four` |
| Sec. 2, lines 122–293 | Substitution $t = -x^2$, $x_k = (k - 1/2)^{-2} = 2^2 (2k - 1)^{-2}$ and factoring out $2^{2k}$ | `oddRecipSq`, `one_div_sub_half_sq`, `nestedSum_one_div_sub_half_sq`, `prod_one_sub_sq_div_sub_half_sq_eq_nestedSum` |
| Sec. 2, lines 295–310 | Infinite cosine product $\cos(\pi x) = \prod_{k=1}^{\infty} (1 - x^2 / (k - 1/2)^2)$ | `cosPartialProd`, `complex_tendsto_euler_cos_prod`, `tendstoLocallyUniformlyOn_cosPartialProd`, `real_tendsto_euler_cos_prod` |
| Sec. 3, lines 351–399, 604–617 | Coefficient comparison $\frac{\pi^{2n}}{(2n)!} = 2^{2n} \mathrm{infNestedOddRecipSq}(n)$ | `infNestedOddRecipSq`, `tendsto_nestedSum_oddRecipSq`, `pi_pow_two_mul_div_factorial_eq_two_pow_mul_infNestedOddRecipSq` |
| Sec. 3, lines 619–631 | General identity $\frac{1}{(2n)!}(\frac{\pi}{2})^{2n} = \mathrm{infNestedOddRecipSq}(n)$ | `one_div_factorial_mul_pi_div_two_pow_eq_infNestedOddRecipSq` |
| Abstract & Sec. 3, lines 35–55, 401–432, 478–502, 565–602 | Explicit unfolded series for $n = 1, 2, 3, 4, 5$ ($\pi^2, \pi^4, \pi^6, \pi^8, \pi^{10}$) | `one_div_two_factorial_mul_pi_div_two_sq`, `pi_sq_div_eight_eq_tsum`, `pi_pow_four_series`, `pi_pow_six_series`, `pi_pow_eight_series`, `pi_pow_ten_series` |
| Sec. 3, lines 433–476, 504–563 | Exact rational partial sums for $n = 2$ ($M = 2, 3, 4$) and $n = 3$ ($M = 3, 4, 5$) | `nestedSum_oddRecipSq_two_two`, `nestedSum_oddRecipSq_three_two`, `nestedSum_oddRecipSq_four_two`, `nestedSum_oddRecipSq_three_three`, `nestedSum_oddRecipSq_four_three`, `nestedSum_oddRecipSq_five_three` |
| Sec. 3, lines 632–749 | Full product series $(\pi^2 / 8)^n$ and strict comparison bound for $n \ge 2$ | `fullOddRecipSqIterated`, `fullOddRecipSqIterated_eq_pow`, `fullOddRecipSqIterated_two`, `fullOddRecipSqIterated_three`, `infNestedOddRecipSq_le_pow_pi_sq_div_eight`, `infNestedOddRecipSq_lt_pow_pi_sq_div_eight` |
