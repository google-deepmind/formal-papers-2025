# Fast Rational Search via Stern–Brocot Tree (`arXiv:2512.18036v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains the Lean 4 formalization of **Fast Rational Search via Stern-Brocot Tree**
by Connor Weyers and N. V. Vinodchandran (`arXiv:2512.18036v1`).

## Source & Attribution

- **Title**: *Fast Rational Search via Stern-Brocot Tree*
- **Author(s)**: Connor Weyers, N. V. Vinodchandran
- **Copyright**: Copyright © 2025 Connor Weyers, N. V. Vinodchandran (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.18036 (`arXiv:2512.18036v1`); arXiv cs.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, comparison-query algorithms, claims, theorems, asymptotic derivations,
and best-rational-approximation correctness results from `arXiv:2512.18036v1` are formalized and
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
The empirical timing and average random-sample runtime tables in Section 4 (Tables 1, 2, and 4 and
Figure 2) record cluster benchmark measurements rather than mathematical theorems. For Table 3, the 24 rational approximations for $\pi$, $e$, $\sqrt{2}$, and
$\sqrt{5}$ at tolerances $\delta \in \{10^{-1}, 10^{-2}, 10^{-3}, 10^{-4}, 10^{-5}, 10^{-6}\}$ are
formally certified as unique minimum-denominator approximations in `Approximation.lean`; the higher-precision
benchmark rows $\delta \in \{10^{-7}, \dots, 10^{-15}\}$ are empirical table entries not certified in Lean.

## Section-to-Module Mapping

| Paper Section | Lean Module | Main Formalized Results |
|:--- |:--- |:--- |
| Section 2 & Section 3.0 (`SBTree.tex`, `algorithm.tex` lines 3–67) | `Papers/arxiv_2512_18036/Defs.lean` | Traversal directions `Direction`, unimodular Stern–Brocot brackets `SBBracket`, reduced endpoints and mediant, Farey neighbor bridge `SBBracket.areFareyNeighbors` and Farey interval projection `SBBracket.toFareyInterval`, sentinel root `SBBracket.unit`, tree children `leftChild`/`rightChild`, denominator-bounded halting `haltsAtBound`, repeated mediants `stepNum`/`stepDen`/`stepRat`, segment update `advanceSegment`, `ValidCompressedPath`, `queryCost`, and `pathQueryCost`. |
| Section 2, Section 3.1 & Section 3.2 Claim 1 (`SBTree.tex`, Figure 1, `algorithm.tex` `\label{subsec:cf}`) | `Papers/arxiv_2512_18036/SternBrocot.lean` | Finite Stern–Brocot tree generation `sbTreeNodes`, Figure 1 witnesses (`1/3`, `2/3`, `5/7`), compressed path recurrences `segDen` ($d_i$) and `prevSegDen` ($m_i$), Claim 1 ($d_i = m_i + m_{i-1}$ and $m_i / d_i \ge 1/2$), Euler continuant correspondence `evalCompressedRat_eq_convs_ofSimpList` ($5/12 = [0; 2, 2, 2]$, $9/14 = [0; 1, 1, 1, 4]$), canonical bridge `evalCompressedRat_eq_sternBrocotVal` to `PaperLib.NumberTheory.SternBrocot.Tree`, and bijection `compressedPathEquiv` between nonempty valid compressed paths and $(0, 1) \cap \mathbb{Q}$. |
| Section 3.0 Algorithms 1–2 & Section 3.2 Claim 2 | `Papers/arxiv_2512_18036/Algorithm.lean` | Oracle-parameterized (`cmp : ℚ → Ordering`) exponential search `runExpSearch`, binary search `runBinSearch` / `runBinSearchEarly`, and compressed Stern–Brocot search `runRationalSearch` / `runRationalSearchEarly` counting every comparison query; Claim 2 on actual oracle execution (`claim_two_expSearch_binSearch`, `claim_two_expSearch_binSearchEarly`); and exact termination, output, and query-count theorems for every $\alpha \in (0, 1)$ (`runRationalSearch_of_mem_Ioo`, `runRationalSearchEarly_of_mem_Ioo`, `runRationalSearchEarly_evalCompressedRat_last_one`). |
| Section 3.2 Theorem 1 & Equations 1–5 | `Papers/arxiv_2512_18036/UpperBound.lean` | Real-`logb` query-cost identities, warm-up 1-segment bound $\frac{5}{\log_2 3} \le 3.1547$ (`warmup_pathQueryCost_le`, `warmup_rat_search_bound_rat`), 2-segment bound $\frac{10}{\log_2 13} \le 2.7024$ (`twoSeg_queryCost_le`, `twoSegConst_le_approx`), 4-segment expansion Equations 2–5 (`segDen_four_step_expansion`, `segDen_div_four_step_eq`, `segDen_div_four_step_ge_fourStepGrowth`, `four_step_queryCost_le`), extremal tuple $(4, 2, 2, 4)$ (`fourStepGrowth_extremal`), base cases $l = 1, 2, 3, 4$, and Theorem 1 quantified over all $\alpha \in (0, 1)$ on actual oracle execution (`theorem_one_rat_search_bound_rat`, `theorem_one_rat_search_early_bound_rat`, `theorem_one_nonvacuity_witness`: $\frac{16}{\log_2 73}\log_2 n \le 2.5849\log_2 n$). |
| Section 3.3 (`algorithm.tex` lines 412–451) | `Papers/arxiv_2512_18036/LowerBound.lean` | Two-step denominator ratio recurrence, limiting ratios `phiA`/`phiB` (`phiA_eq_system`, `phiB_eq_system`, `phiA_mul_phiB`), alternating paths `altPath`, Binet decomposition `altDen_eq_binet`, `Filter.Tendsto` convergence (`tendsto_altDenOdd_div_altDen`, `tendsto_altDen_succ_div_altDenOdd`, `tendsto_altPathQueryCost_div_logb`), global maximization of $\frac{G(a)+G(b)}{\log_2(\phi_a\phi_b)}$ at $\{a, b\} = \{8, 1\}$ (`altRate_le_lowerBoundConst`), constant bound $\frac{8}{\log_2(5+2\sqrt{6})} > 2.4189$, and actual oracle-execution lower bounds (`runRationalSearch_altPath_eight_one`, `runRationalSearchEarly_altPath_eight_one`, `exists_altPath_eight_one_lower_bound_oracle`). |
| Sections 3.4, 3.5 & Section 4 Table 3 | `Papers/arxiv_2512_18036/Approximation.lean` | Best rational approximation specification (`IsBestRationalApprox`, `IsUniqueBestRationalApprox`), Cauchy–Haros mediant optimality, actual comparison-oracle algorithm `runBestRatApprox` with termination and unique optimality for arbitrary $r \in \mathbb{R}$, $\delta > 0$, and valid brackets (`runBestRatApprox_spec`, `runBestRatApprox_unit_spec`, and the $(0, \infty)$ extension `exists_bestRatApprox_pos_real`), Kwek–Mehlhorn $1/n^2$ separation (`kwek_mehlhorn_separation`) and closed-interval uniqueness (`kwek_mehlhorn_interval_unique`), and Table 3 certified best rational approximations for $\sqrt{2}$, $\sqrt{5}$, $\pi$, and $e$ at $\delta = 10^{-1}, \dots, 10^{-6}$. |
