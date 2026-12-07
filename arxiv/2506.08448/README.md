# Formalization of `arXiv:2506.08448`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Systematic and Efficient Construction of Quadratic Unconstrained Binary Optimization Forms for High-order and Dense Interactions* by Hyakka Nakada and Shu Tanaka (`arXiv:2506.08448`, JPSJ 94, 094801, 2025), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Systematic and Efficient Construction of Quadratic Unconstrained Binary Optimization Forms for High-order and Dense Interactions*
- **Author(s)**: Hyakka Nakada, Shu Tanaka
- **Copyright**: Copyright © 2025 Hyakka Nakada, Shu Tanaka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.08448 (`arXiv:2506.08448v1`); DOI: https://doi.org/10.7566/JPSJ.94.094801
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all analytical definitions, exact quadratization theorems, convergence proofs, bit-width bounds, machine-learning regressor encodings, variable/penalty counts, and cost comparisons in Sections 1–4 and Appendices A–D of `arXiv:2506.08448` (Eqs. (1)–(22) and Table 2). The numerical SciPy SLSQP parameter-fitting experiment in Section 3.3 (Figures 2–3, Table 1) is computational rather than a theorem and is outside formal proof scope, while its underlying mathematical properties (convex tangent polylines lying below $f$, $C^2$ ReLU-integral convergence, and RBF convexity) are formalized in full.

All declarations live in `namespace Papers.arxiv_2506_08448` and reuse canonical pseudo-Boolean, matrix, and interval-integral carriers from `Mathlib`, `TauCeti` (`TauCeti.intervalIntegral.tendsto_riemannSum`), and `CslibFrontier` (`Cslib.BitString.bitVal`, `Cslib.BitString.signVal`, `Cslib.BitString.lowDegree`, `Cslib.BitString.signSpan`, `Cslib.BitString.multilinearExtension`).

## Module Structure

- `Papers/arxiv_2506_08448.lean`: top-level umbrella exporting all submodules.
- `Papers/arxiv_2506_08448/Defs.lean`: QUBO/Ising equivalence, Rosenberg quadratization, binary idempotence and exponential multilinear expansion, composite objective (Eq. (1)), and ReLU continuous/binary variational representations (Eqs. (2), (3), (15)).
- `Papers/arxiv_2506_08448/Discretization.lean`: one-hot discretization method (Section 3.1, Eqs. (4)–(5)), feasibility under strict penalties, and QUBO (`lowDegree 2`) membership.
- `Papers/arxiv_2506_08448/ReLUExpansion.lean`: polyline/ReLU equivalence (Eqs. (6)–(7)), convex tangent polylines, Wolfe duality (Eq. (10)), signed binarization and sign extraction (Eqs. (11)–(13)), bit-width covering characterization (Eq. (12)), and full ReLU-expansion QUBO equivalence (Eqs. (8), (9), (14)).
- `Papers/arxiv_2506_08448/CalculusAndAppendices.lean`: explicit $C^2$ ReLU integral representation and Riemann quadrature convergence (Appendix A, Eqs. (20)–(21)), non-integer binarization (Appendix B, Eq. (22)), Kernel Regressor bit-width upper bounds (Appendix C), and $C^2$ convexity of the RBF and rational quadratic kernels (Appendix D).
- `Papers/arxiv_2506_08448/MLRegressors.lean`: binary squared-distance linearization, QUBO encodings and Table 2 counts for Gaussian Mixture Models (Section 4.1, Eqs. (16)–(17)), RBF Kernel Regressors including the Mixed method (Section 4.2, Eq. (18)), tri-layer ReLU Neural Networks (Section 4.3, Eq. (19)), Section 4.4 cost comparisons, and concrete non-degenerate joint non-vacuity witnesses.

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Main Lean declaration(s) |
| :--- | :--- |
| Sec. 1 (`main.tex:44`, Fig. 1): QUBO / Ising equivalence | `mem_lowDegree_two_iff_exists_qubo`, `lowDegree_two_eq_signSpan_two`, `quboEval_eq_dotProduct` |
| Sec. 1 (`main.tex:48-51`): Rosenberg quadratization | `rosenbergPenalty_nonneg`, `rosenbergPenalty_eq_zero_iff`, `rosenberg_quadratization_max`, `rosenberg_unique_maximizer` |
| Sec. 1 (`main.tex:82-84`): Binary idempotence & `exp(∑ x_i)` | `bitVal_pow_eq`, `eval_multilinearExtension_eq`, `exp_sum_bitVal_eq_sum_monomial`, `exp_sum_three_bits` |
| Sec. 2 Eqs. (1)–(3) (`main.tex:97-120`): Objective & ReLU Legendre | `targetObjective`, `relu_eq_ite`, `isGreatest_unitInterval_mul_relu`, `relu_eq_sSup_unitInterval` |
| Sec. 3.1 Eq. (4) (`main.tex:132-137`): Single-term discretization | `isGreatest_discretizationObj`, `discretizationObj_maximizer_feasible`, `discretizationObj_mem_lowDegree_two` |
| Sec. 3.1 Eq. (5) (`main.tex:139-147`): Multi-term discretization | `isGreatest_multiDiscretizationObj_iff`, `multiDiscretization_sSup_eq`, `multiDiscretizationObj_mem_lowDegree_two`, `card_discretization_aux` |
| Sec. 3.2 Eqs. (6)–(7) (`main.tex:156-169`): Polyline = ReLU expansion | `polylineEval_eq_reluExpansionEval`, `reluExpansionEval_eq_of_ge_last`, `polyline_literal_parenthetical_counterexample` |
| Sec. 3.2 (`main.tex:182`): Convex tangent polyline lower bound | `tangent_le_of_convexOn`, `tangent_polyline_le_of_convexOn` |
| Sec. 3.2 Eqs. (8)–(9) (`main.tex:213-226`): ReLU-expanded objective | `reluApproxTarget_eq_sum_relu`, `reluApproxTarget_eq_sSup_inner` |
| Sec. 3.2 Eq. (10) (`main.tex:271-279`): Wolfe duality | `wolfe_weak_duality`, `wolfe_strong_duality_relu_linear` |
| Sec. 3.2 Eqs. (11), (13) (`main.tex:284-306`): Signed binarization & sign extraction | `signedBinaryVal_range`, `existsUnique_signedBinaryVal`, `signedBinaryVal_le_zero_of_msb_false`, `one_le_signedBinaryVal_of_msb_true`, `relu_eq_msb_mul_of_binarization` |
| Sec. 3.2 Eq. (12) (`main.tex:289-294`): Bit-width domain cover | `bitWidth_cover_iff`, `bitWidth_cover_logb_iff`, `eq12_min_counterexample` |
| Sec. 3.2 Eq. (14) (`main.tex:312-322`): Full ReLU-expansion QUBO | `isGreatest_reluQuboObjScaled_fixed`, `isGreatest_reluQuboObjScaled_iff`, `reluQuboObjScaled_mem_lowDegree_two` |
| Sec. 3.2 Eq. (15) (`main.tex:326-332`): Binary ReLU maximizer | `isGreatest_bool_mul_relu`, `relu_eq_max_bool`, `eq_zero_or_one_of_maximizer_unitInterval` |
| Sec. 4.1 Eqs. (16)–(17) (`main.tex:378-395`): GMM QUBOs | `binarySqDist_eq_affine`, `gmmDensity_eq_gmmObj`, `gmm_discretization_exact`, `gmm_discretization_mem_lowDegree_two`, `gmm_reluExpansion_exact_iff`, `gmm_reluExpansion_mem_lowDegree_two` |
| Sec. 4.2 Eq. (18) & Table 2 (`main.tex:400-412,438`): KR QUBOs & Mixed method | `kr_discretization_exact`, `kr_reluExpansion_exact_iff`, `kr_reluExpansion_mem_lowDegree_two`, `kr_reluExpansion_counts`, `kr_mixed_exact_fixed`, `kr_mixed_mem_lowDegree_two`, `card_kr_mixed_aux` |
| Sec. 4.3 Eq. (19) & Table 2 (`main.tex:420-435`): Neural Network QUBOs | `nn_positive_exact_qubo`, `nnPosQuboObj_mem_lowDegree_two`, `nn_qubo_exact_on_grid`, `nnQuboObj_mem_lowDegree_two`, `card_nn_qubo_aux` |
| Sec. 4.4 (`main.tex:436-446`): Cost comparisons | `gmm_relu_fewer_aux_iff`, `kr_half_neg_crossover_exact`, `kr_all_neg_crossover_logb`, `kr_half_neg_threshold_counterexample` |
| App. A Eqs. (20)–(21) (`main.tex:468-487`): $C^2$ ReLU integral & quadrature | `c2_taylor_integral_repr`, `c2_relu_integral_repr`, `c2_relu_integral_repr_of_contDiff`, `tendsto_c2ReluQuadrature`, `tendsto_c2_relu_expansion`, `c2_relu_coeff_nonneg` |
| App. B Eq. (22) (`main.tex:488-499`): Non-integer binarization | `nonIntGridVal_min_le`, `le_nonIntGridVal_max`, `exists_nonIntGridVal_near`, `relu_nonIntGridVal_eq_msb_mul`, `abs_relu_sub_msb_mul_le`, `tendsto_nonIntScale_zero`, `relu_trivial_of_constant_sign` |
| App. C (`main.tex:501-506`): KR bit-width upper bound | `kr_bitWidth_args_le`, `kr_logb_le_logb`, `kr_clog_covers`, `kr_nat_bitWidth_gt_logb_counterexample` |
| App. D (`main.tex:508-515`): RBF & rational quadratic convexity | `contDiff_rbfKernel`, `iteratedDeriv_two_rbfKernel_pos`, `convexOn_rbfKernel`, `contDiffOn_rationalQuadraticKernel`, `iteratedDeriv_two_rationalQuadraticKernel_pos`, `convexOn_rationalQuadraticKernel` |

## Formalization Notes

During formalization of `arXiv:2506.08448`, four minor statement discrepancies in the compiled LaTeX source (`main.tex`) were identified and resolved with explicit counterexamples and exact repaired theorems under standard Lean axioms:

1. **Polyline continuity condition (`main.tex:162`)**: The prose correctly assumes continuity of Eq. (6) at the interior knots $q = \alpha_1, \ldots, \alpha_{M-1}$, while the parenthetical writes $a_m \alpha_m + b_m = a_{m-1} \alpha_{m-1} + b_{m-1}$ for $m = 2, \ldots, M-1$. Continuity at $q = \alpha_m$ actually requires evaluating both adjacent segments at the shared knot $\alpha_m$: $a_m \alpha_m + b_m = a_{m-1} \alpha_m + b_{m-1}$ for $m = 1, \ldots, M-1$ (`IsContinuousPolyline`). `Papers.arxiv_2506_08448.polyline_literal_parenthetical_counterexample` exhibits a concrete $M = 3$ polyline satisfying the literal parenthetical (for all $m = 1, 2$) where Eq. (6) and Eq. (7) disagree on $[\alpha_0, \alpha_M)$; under `IsContinuousPolyline`, `Papers.arxiv_2506_08448.polylineEval_eq_reluExpansionEval` proves Eq. (6) = Eq. (7) identically on $[\alpha_0, \alpha_M)$.
2. **Bit-width formula in Eq. (12) and integer ceiling in Appendix C (`main.tex:293, 504-506`)**: Solving the paper's domain-covering inequalities $1 - 2^D \le \min(q_{\text{int}} - \lfloor\alpha\rfloor)$ and $\max(q_{\text{int}} - \lfloor\alpha\rfloor) \le 2^D$ (`main.tex:289`) yields $2^D \ge \max(\max q_{\text{int}} - \lfloor\alpha\rfloor, 1 + \lfloor\alpha\rfloor - \min q_{\text{int}})$ (`bitWidth_cover_iff`, `bitWidth_cover_logb_iff`), whereas Eq. (12) (`main.tex:293`) prints $\min$ instead of $\max$. `Papers.arxiv_2506_08448.eq12_min_counterexample` shows that for $q_{\min} = 0, q_{\max} = 8, \alpha = 3/2$, the literal $\min$ formula yields $D = 1$, which cannot represent $q_{\text{int}} = 8$. In Appendix C (`main.tex:504-506`), for $0 < \alpha < N$, both the $\min$ and repaired $\max$ expressions are bounded above by $N$, so the real logarithmic bound $\log_2(\max(N - \lfloor\alpha\rfloor, 1 + \lfloor\alpha\rfloor)) \le \log_2 N$ holds (`kr_logb_le_logb`), while for integer bit width $D \in \mathbb{N}$ the sharp bound is $D \le \lceil \log_2 N \rceil$ (`kr_clog_covers`; `kr_nat_bitWidth_gt_logb_counterexample` confirms $D \ge 2 > \log_2 3$ at $N = 3, \alpha = 1/2$).
3. **Auxiliary binary variable count $D + 1$ vs. $D$ (`main.tex:204, 321, 366, 369, 410-411, 433-434`)**: Eqs. (11), (14), and (22) sum $j = 0, 1, \ldots, D$, which uses $D + 1$ binary variables (`card_binarization_bits`) to cover the $2^{D+1}$ integers in $[1 - 2^D, 2^D]$, whereas Table 2 and Sections 4.2–4.3 count $D$ bits per negative term. The formalization proves the exact counts $M K'_p + M K'_n (D + 1)$ (`kr_reluExpansion_counts`) and $K''_p + K''_n (D + 1)$ (`card_nn_qubo_aux`).
4. **Kernel Regressor crossover threshold at $K'_n = K'/2$ (`main.tex:441`)**: With $K'_p = K'_n = K'/2$ and $D = \log_2 N$, comparing ReLU-expansion against discretization $(N + 1) K'$ gives the exact crossover $M > 2(N + 1)/(1 + D)$ (for $D$ bits) or $M > 2(N + 1)/(2 + D)$ (for $D + 1$ bits) (`kr_half_neg_crossover_exact`), whereas $M > (N + 1)/\log_2 N$ is the crossover for the all-negative case $K'_n = K'$ (`kr_all_neg_crossover_logb`). `Papers.arxiv_2506_08448.kr_half_neg_threshold_counterexample` shows that at $N = 8, M = 4, K'_p = K'_n = 1$ (and $N = 16, M = 5$ with $D + 1$ bits), $M > (N + 1)/\log_2 N$ holds while ReLU-expansion still uses strictly fewer auxiliary variables than discretization.

Two harmless LaTeX typographical slips in `main.tex` are also handled silently in the corresponding standard definitions: `x` for `q` in Eq. (2) (`main.tex:112`) and the repeated `h_1(t) \le 0` for `h_2(t) \le 0` in Eq. (10) (`main.tex:274`, clarified immediately on `main.tex:278`).
