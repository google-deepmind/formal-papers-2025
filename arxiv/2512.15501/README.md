# Arithmetic Sensitivity of Cumulant Growth in Lacunary Sums (`arXiv:2512.15501v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title:** Arithmetic sensitivity of cumulant growth in lacunary sums: transcendental versus algebraic ratio limits
- **Authors:** Christoph Aistleitner, Zakhar Kabluchko, Joscha Prochno
- **Copyright:** Copyright © 2025 Christoph Aistleitner, Zakhar Kabluchko, Joscha Prochno (retained under CC BY 4.0)
- **Source:** [arXiv:2512.15501v1](https://arxiv.org/abs/2512.15501) (formalized version: `arXiv:2512.15501v1`)
- **Source Paper License:** Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties:** The source work is licensed as-is and provided without warranties or representations of any kind (see Section 5 of the CC BY 4.0 license at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice:** This directory contains an AI-generated Lean 4 formalization (plus `README.md`) adapted from the source preprint, translating the mathematical definitions, theorem statements, and proofs into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization verifies all compiled definitions, lemmas, theorems, and quantitative examples in Sections 1–6 of Aistleitner, Kabluchko, and Prochno (`arXiv:2512.15501v1`), proved entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

The three open problems posed in Section 1.5 (`Problem 1`, `Problem 2`, and `Problem 3`) are conjectures/research directions rather than proved theorems in the source preprint and are outside the scope of the formalized theorems.

Main formalized results:

1. **Lacunary Sums and Independent Model** (Section 1.1 & Section 5.1):
   For any integer frequency sequence $a : \mathbb{N} \to \mathbb{N}$, the partial sums
   $S_n(\omega) = \sum_{k=1}^n \cos(2\pi a_k \omega)$ on `TauCeti.Probability.uniformMeasure 0 1`
   are compared with the independent model $\widetilde{S}_n = \sum_{k=1}^n \cos(2\pi a_k U_k)$ on
   the infinite product measure $\bigotimes_{\mathbb{N}} \mathrm{Unif}[0, 1]$. Each summand has the
   equilibrium arcsine distribution with modified Bessel moment-generating function $I_0(t)$, yielding
   $\kappa_m(\widetilde{S}_n) = n \widetilde{\kappa}_m$, odd-cumulant vanishing
   $\widetilde{\kappa}_{2j+1} = 0$, and exact values $\widetilde{\kappa}_2 = 1/2$,
   $\widetilde{\kappa}_4 = -3/8$, $\widetilde{\kappa}_6 = 5/4$, $\widetilde{\kappa}_8 = -1155/128$,
   and $\widetilde{\kappa}_{10} = 3591/32$.

2. **Theorem A — Transcendental Ratio Limits** (Section 1.2, Section 2, Section 3):
   Under $a_k > 0$, $a_k < a_{k+1}$ ($k \ge 1$), and $a_{k+1} / a_k \to \eta > 1$ for a
   transcendental real number $\eta$ (formalized both over $\mathbb{Z}$ and over $\mathbb{Q}$),
   for every $m \in \mathbb{N}$:
   $$\kappa_m(S_n) - n \widetilde{\kappa}_m = \mathcal{O}(1) \quad (n \to \infty)
   \qquad\text{and}\qquad
   \lim_{n \to \infty} \frac{\kappa_m(S_n)}{n} = \widetilde{\kappa}_m.$$
   Non-vacuity is witnessed constructively on $a_k = \lfloor (2 + L)^k \rfloor$, where $L$ is
   Liouville's constant.

3. **Theorem B — Non-Linear Cumulant Growth for the Erdős–Fortet Sequence** (Section 1.3 & Section 4):
   For $a_k = 2^k + 1$ (ratio limit $\eta = 2$, algebraic):
   - $\kappa_m(S_n) = 0$ for all odd $m \in \mathbb{N}$ and $n \in \mathbb{N}$,
   - $\kappa_2(S_n) = n / 2$ for all $n \in \mathbb{N}$,
   - $\kappa_4(S_n) = (-3 n + 28) / 8$ for all $n \ge 4$,
   - $\kappa_6(S_n) = (45 n^2 + 380 n - 1875) / 16$ for all $n \ge 7$,
   establishing quadratic growth $\kappa_6(S_n) / n^2 \to 45 / 16$ and
   $\kappa_6(S_n) - n \widetilde{\kappa}_6 \ne \mathcal{O}(1)$.

4. **Combinatorial Formula and Theorem C — Perron Recurrences** (Section 1.4, Section 5.2, Section 6):
   - General combinatorial formula $\kappa_m(S_n) = 2^{-m} \sum_{T \in \mathcal{T}_m(n)} \mathrm{mult}(T)$
     (`cumulant_lacunarySum_eq`) and crosscut expression for $\mathrm{mult}(T)$ (`tupleMult_eq_sum_minElems`).
   - Eventual linearity $\kappa_m(S_n) = 2^{-m}(w_m n + b_m)$ ($n > n_1(m)$) for any positive integer
     sequence admitting a dominant-root Binet representation (`HasDominantRootRepr`, plus the
     rational-irreducible variant), instantiated on Fibonacci (`Nat.fib`), Lucas (`lucas`), and
     geometric sequences ($c \cdot b^k$).
   - Kepler's ratio limit $F_{k+1}/F_k \to \varphi$, exact Fibonacci cumulants $\kappa_1 = 0$,
     $\kappa_2 = n/2 + 1$ ($n \ge 2$), $\kappa_3 = 3n/2$ ($n \ge 4$), $\kappa_4 = (45n - 106)/8$
     ($n \ge 6$), and $\kappa_5 = 20n - 2145/16$ ($n \ge 8$), and the geometric third-cumulant
     slope $\kappa_3(S_n)/n \to 3/4 \ne 0$ for $a_k = 2^k$.

## Section-to-Module Map

| Source section | Lean module | Main declarations |
|:--- |:--- |:--- |
| Umbrella | `Papers.arxiv_2512_15501` | Re-exports all paper modules |
| Sections 1.1, 5.1 | `Papers.arxiv_2512_15501.IndependentModel` | `lacunarySum`, `indepLacunarySum`, `indepModelCumulant`, `mgf_cos_two_pi_mul_uniformMeasure`, `cumulant_indepLacunarySum`, `indepModelCumulant_odd`, `indepModelCumulant_two`..`ten`, `moment_lacunarySum`, `moment_indepLacunarySum` |
| Section 2 (`lemma_poly`, Diophantine split/tail) | `Papers.arxiv_2512_15501.Transcendental` | `exists_delta_eps_abs_sum_pow_ge`, `exists_hadamard_ratio_of_strictMono_tendsto`, `exists_cutoff_diophantine_split_and_trivial` |
| Sections 1.2, 2 (`lemma1`, `lemma2`), 3 (`th1`) | `Papers.arxiv_2512_15501.TranscendentalTheorem` | `exists_cutoff_moment_factor_and_indep`, `moment_lacunarySumRange_eq_indepCosSum_unit`, `cumulant_add_of_integral_pow_mul_pow_eq`, `cumulant_lacunarySum_sub_isBigO`, `tendsto_cumulant_lacunarySum_div`, `cumulant_lacunarySum_natFloor_liouville_isBigO` |
| Section 4 (definitions, odd, `m = 2`) | `Papers.arxiv_2512_15501.ErdosFortet.Basic` | `erdosFortetSeq`, `zeroSumCount`, `splitZeroSumCount`, `zeroSumCount_erdosFortet_odd`, `zeroSumCount_erdosFortet_two` |
| Section 4 (`m = 4`) | `Papers.arxiv_2512_15501.ErdosFortet.Case4` | `splitZeroSumCount_erdosFortet_two_two`, `splitZeroSumCount_erdosFortet_three_one`, `zeroSumCount_erdosFortet_four` |
| Section 4 (`(3, 3)` split) | `Papers.arxiv_2512_15501.ErdosFortet.Case33` | `splitZeroSumCount_erdosFortet_three_three` |
| Section 4 (`(5, 1)` split) | `Papers.arxiv_2512_15501.ErdosFortet.Case51` | `multiset_pow2_sum_card5`, `splitZeroSumCount_erdosFortet_five_one` |
| Section 4 (`(4, 2)` split) | `Papers.arxiv_2512_15501.ErdosFortet.Case42` | `splitZeroSumCount_erdosFortet_four_two` |
| Sections 1.3, 4 (`th2`) | `Papers.arxiv_2512_15501.ErdosFortet` | `zeroSumCount_erdosFortet_six`, `cumulant_lacunarySum_erdosFortet_odd`, `cumulant_lacunarySum_erdosFortet_two`, `cumulant_lacunarySum_erdosFortet_four`, `cumulant_lacunarySum_erdosFortet_six`, `not_isBigO_cumulant_lacunarySum_erdosFortet_six_sub` |
| Sections 1.4, 6 (setup & dichotomy) | `Papers.arxiv_2512_15501.PerronRecurrence` | `HasDominantRootRepr`, `tupleGap`, `exists_sum_upper_bound`, `sum_eq_zero_of_pow_sum_eq_zero`, `exists_bounded_gap_dichotomy`, `exists_sum_dichotomy`, `exists_large_gap_split_partition`, `hasDominantRootRepr_fib`, `hasDominantRootRepr_lucas`, `hasDominantRootRepr_geom` |
| Sections 5.2, 6 (`theo:fibonacci_general`) | `Papers.arxiv_2512_15501.CombinatorialFormula` | `signedTuples`, `zeroSumPartitions`, `tupleMult`, `tupleMult_eq_sum_minElems`, `cumulant_lacunarySum_eq`, `exists_eventually_linear_cumulant_of_hasDominantRootRepr`, `exists_eventually_linear_cumulant_of_irreducible_rat` |
| Section 1.4 (Fibonacci & $2^k$ examples) | `Papers.arxiv_2512_15501.FibonacciExamples` | `kepler_fib_ratio_limit`, `cumulant_lacunarySum_fib_one`..`five`, `cumulant_lacunarySum_two_pow_three` |

Supporting reusable library modules developed alongside this paper:
- `PaperLib.Order.Partition.Crosscut` (`IncidenceAlgebra.minElems`, `IncidenceAlgebra.sum_mu_top_of_isUpperSet`, `IncidenceAlgebra.sum_mu_top_finpartition_of_isUpperSet`)
- `PaperLib.Probability.Moments.CumulantPartition` (`ProbabilityTheory.cumulant_eq_of_forall_moment_eq`, `ProbabilityTheory.cumulant_eq_diagCumulant`, `ProbabilityTheory.jointCumulantC`, `ProbabilityTheory.cumulant_eq_sum_jointCumulantC`, `ProbabilityTheory.cumulant_odd_eq_zero_of_moment_odd_eq_zero`, `ProbabilityTheory.cumulant_four_eq_moment_of_mean_zero`, `ProbabilityTheory.cumulant_five_eq_moment_of_mean_zero`, `ProbabilityTheory.cumulant_six_eq_moment_of_odd_zero`)
