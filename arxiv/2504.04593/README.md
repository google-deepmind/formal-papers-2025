# Remarks on Fixed Point Assertions in Digital Topology, 10

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Laurence Boxer, *Remarks on Fixed Point Assertions in Digital Topology, 10* (`arXiv:2504.04593v1`).

## Formalization Notes

Three minor repairable discrepancies were found in `main-4-6-25.tex` (`arXiv:2504.04593v1`); each is accompanied by a formal counterexample and amended statement/proof under standard Lean axioms, and every downstream result is proved.

1. **Parameter range for the $\ell_p$ metric (`main-4-6-25.tex:266`, Subsection 2.2)**
   - **Statement in source**: The $\ell_p$ distance formula $d(x, y) = \bigl(\sum_{i=1}^n |x_i - y_i|^p\bigr)^{1/p}$ on $\mathbb{Z}^n$ is stated for $p > 0$ and referred to as a metric.
   - **Note**: For $n \ge 2$ and $0 < p < 1$, the triangle inequality fails on $(0, 0), (1, 0), (1, 1) \in \mathbb{Z}^2$ (`Papers.arxiv_2504_04593.not_lpDist_triangle_of_lt_one`).
   - **Formalization**: The discrete separation bound $1 \le d_p(x, y)$ (`one_le_lpDist_of_ne`, `isUniformlyDiscreteDist_lpDist`) holds for all $p > 0$, while restricting to $1 \le p$ yields a genuine metric space (`lpMetricSpace`, `subsetLpMetricSpace`) and preserves uniform discreteness (`isUniformlyDiscreteSpace_subsetLpMetricSpace`).

2. **Intermediate tail estimate in the proof of Theorem 3.1 (`main-4-6-25.tex:454`)**
   - **Statement in source**: The proof writes $d(x_{n+m}, x_n) \le k^{m-1} d(x_{n+1}, x_n) \le k^{m+n} d(x_1, x_0)$.
   - **Note**: Because $0 \le k < 1$, the factor $k^{m-1}$ decreases in $m$ rather than summing $\sum_{i=0}^{m-1} k^{n+i}$, and the inequality fails even for a 3-point uniformly discrete contraction (`Papers.arxiv_2504_04593.ekBanach_proof_step_counterexample`, at $n = 0$, $m = 2$, $k = 1/2$).
   - **Formalization**: Using the geometric tail bound $d(f^{n+m}(x_0), f^n(x_0)) \le \frac{k^n}{1 - k} d(f(x_0), x_0)$ (`Papers.arxiv_2504_04593.ekBanach_geometric_tail_bound`) yields Cauchyness and completes the proof of Theorem 3.1 (`Papers.arxiv_2504_04593.existsUnique_isFixedPt_of_isDigitalContraction`).

3. **Intermediate geometric sum bound in the proof of Theorem 4.1 (`main-4-6-25.tex:631-635`)**
   - **Statement in source**: For $m > n$, the proof writes $\sum_{i=0}^{m-1} A^{n+i} d(x_0, x_1) \le A^m d(x_0, x_1)$ with $A = \frac{a+b}{1-(a+b)} \in [0, 1)$.
   - **Note**: For $n = 0$, $m = 2$, and $A = 1/2$ on $[0, 1]_{\mathbb{Z}}$, $\sum_{i=0}^{1} (1/2)^i = 3/2 > 1/4 = (1/2)^2$ (`Papers.arxiv_2504_04593.gopalPrf1_proof_step_counterexample`).
   - **Formalization**: Summing $i = 0, \dots, m - n - 1$ gives the sharp tail estimate $d(T^n x_0, T^m x_0) \le \frac{A^n}{1 - A} d(x_0, T x_0)$ (`Papers.arxiv_2504_04593.gopalPrf1_geometric_tail_bound`), establishing Cauchyness and Theorem 4.1 (`Papers.arxiv_2504_04593.existsUnique_isFixedPt_of_isGopalContraction`).

## Source & Attribution

- **Title**: *Remarks on Fixed Point Assertions in Digital Topology, 10*
- **Author(s)**: Laurence Boxer
- **Copyright**: Copyright © 2025 Laurence Boxer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.04593 (`arXiv:2504.04593v1`); arXiv math.GT
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled mathematical definitions, propositions, theorems, assertions, counterexamples, and all seven rendered figures (`GopalPrelimPrf4.eps.png` through `Gop3.3Ineq.eps.png`) in `arXiv:2504.04593v1` (`main-4-6-25.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms. All declarations live inside `namespace Papers.arxiv_2504_04593` and reuse canonical `Mathlib` and `PaperLib` carriers (`SimpleGraph.DigitalImage`, `Combinatorics.Grid.cuAdj`, `SimpleGraph.AdjOrEq`, `SimpleGraph.IsDigitalContinuous`, `SimpleGraph.DigitalContinuous`, `Metric.IsUniformlyDiscreteSpace`, `Filter.EventuallyConst`, `IsHardyRogersContraction`, `Metric.IsCiricQuasiContractionWith`, `Metric.hausdorffDist`, `Function.MetricCompatible`, `Function.WeaklyCompatible`).

Three minor repairable discrepancies in the source text (`main-4-6-25.tex:266`, `main-4-6-25.tex:454`, and `main-4-6-25.tex:631-635`) are witnessed by formal counterexamples, repaired with sharp bounds, and documented in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Section 2 (Preliminaries) | `Papers/arxiv_2504_04593/Preliminaries.lean` | `cuAdj_iff_digitalGridGraph_adj`, `IsKappaPath`, `exists_isKappaPath_iff_reachable`, `IsKappaConnected`, `isKappaConnected_iff_preconnected`, `kappaComponent`, `digitalContinuous_iff_isDigitalContinuous`, `digitalContinuous_iff_image_connected`, `digitalContinuous_iff_adjOrEq`, `lpDist`, `not_lpDist_triangle_of_lt_one`, `lpMetricSpace`, `subsetLpMetricSpace`, `shortestPathMetricSpace`, `isUniformlyDiscreteSpace_of_finite`, `isUniformlyDiscreteSpace_subsetLpMetricSpace`, `isUniformlyDiscreteSpace_shortestPathMetricSpace`, `IsEventuallyConstant`, `isEventuallyConstant_iff_filter`, `isEventuallyConstant_of_cauchySeq`, `completeSpace_of_isUniformlyDiscreteSpace`, `continuous_of_isUniformlyDiscreteSpace`, `not_digitalContinuous_of_contraction_witness` |
| Section 3 (Banach Contraction Principle) | `Papers/arxiv_2504_04593/BanachAndGopal.lean` | `IsDigitalContraction`, `IsDigitalContraction.exists_contractingWith`, `existsUnique_isFixedPt_of_isDigitalContraction`, `existsUnique_isFixedPt_of_isDigitalContraction_digitalImage`, `ekBanach_proof_step_counterexample`, `ekBanach_geometric_tail_bound` |
| Section 4 & Figs. 1–7 (Gopalakrishnan et al.) | `Papers/arxiv_2504_04593/BanachAndGopal.lean` | `cm_adjacency_strict_extension_witness`, `exists_isFixedPt_const`, `unitIntervalImage`, `unitIntervalFlip_digitalContinuous`, `not_exists_isFixedPt_unitIntervalFlip`, `gopalPrelimPrf4_refutation`, `hasFixedPointProperty_iff_nonempty_subsingleton`, `gopalPrf1_fig2_literal_refutation`, `gopalPrf1_fig3_literal_refutation`, `gopalPrf1_fig3_eq_of_eq`, `existsUnique_isFixedPt_of_isGopalContraction_complete`, `existsUnique_isFixedPt_of_isGopalContraction`, `gopalPrf1_proof_step_counterexample`, `gopalPrf1_geometric_tail_bound`, `not_uncorrectedGopPrf2`, `existsUnique_isFixedPt_of_isGopalAssertion42_hausdorff_complete`, `existsUnique_isFixedPt_of_isGopalAssertion42`, `not_gopPrf2Err_for_arbitrary_seq`, `gopPrf2Err_of_isGopalAssertion42`, `not_uncorrectedGop3_3`, `existsUnique_isFixedPt_of_isGopalAssertion43_hausdorff_complete`, `existsUnique_isFixedPt_of_isGopalAssertion43`, `not_gop33Ineq_when_x_ne_xi`, `not_gop33Ineq_of_eq_arbitrary_seq`, `gop33Ineq_of_isGopalAssertion43`, `not_gop33_global_case_dichotomy` |
| Section 5 (Mishra & Tripathi's Mappings) | `Papers/arxiv_2504_04593/MishraTripathi.lean` | `MishTripAssertion31`, `MishTripAssertion32`, `mishTripCounterexampleH`, `mishTripCounterexampleG`, `range_mishTripCounterexampleH_subset_range_G`, `mishTripCounterexample_contraction`, `not_exists_isFixedPt_mishTripCounterexampleG`, `not_mishTripAssertion31_exists`, `not_mishTripAssertion31`, `not_mishTripAssertion32_exists`, `not_mishTripAssertion32`, `MishTripAssertionCor`, `not_mishTripAssertionCor`, `subsingleton_of_mishTripCor_isUniformlyDiscreteSpace`, `metricCompatible_of_mishTripCor_isUniformlyDiscreteSpace` |
| Sections 6–8 (Parveen–Raman, Saluja–Jhade, Shaheen et al.) | `Papers/arxiv_2504_04593/ParveenSalujaShaheen.lean` | `parvRaman_indeterminate_at_common_isFixedPt`, `not_parvRamanAssertion_unitInterval`, `IsWeaklyCommutative`, `IsWeaklyCommutative.weaklyCompatible`, `IsSalujaContraction.const_left`, `IsSalujaContraction.const_right`, `salujaAssertion31_iff_subsingleton`, `not_salujaAssertion31_euclidean`, `IsTStable`, `eventually_eq_iterate_of_isUniformlyDiscreteSpace`, `isTStable_of_eventually_eq_of_isUniformlyDiscreteSpace`, `iterate_eq_of_isUniformlyDiscreteSpace_of_dist_lt`, `tendsto_of_isUniformlyDiscreteSpace_of_dist_lt`, `natInvImage`, `not_completeSpace_natInv`, `not_isUniformlyDiscreteSpace_natInv`, `berinde_misquote_counterexample`, `berinde_lemma_of_tendsto_zero`, `shaheen_example1_not_nat_valued`, `shaheen_example1_not_int_valued` |
| Barrel Export | `Papers/arxiv_2504_04593.lean` | Re-exports all modules under `Papers.arxiv_2504_04593` |
