# A Unified Framework for Bohr-Type Inequalities Using Multiple Schwarz Functions (`arXiv:2510.00684v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Raju Biswas and Rajib Mandal, *A unified framework for Bohr-type inequalities using multiple Schwarz functions* (`arXiv:2510.00684v1`, `math.CV`). All sound definitions, background theorems, key lemmas, main inequalities, radius sharpness claims, remarks, and numerical tables are formally verified under standard Lean axioms; one secondary sharpness claim in the source paper—that the area coefficient $(1 - r_{p,k}^{2m})^2/(8 r_{p,k}^{2m})$ in Theorem 3.4 cannot be improved—is formally refuted for all $K > 1$ (`Papers.arxiv_2510_00684.theorem3_4_areaCoeff_not_sharp_of_one_lt_K`; see **Formalization Notes** below).

## Source & Attribution

- **Title**: *A unified framework for Bohr-type inequalities using multiple Schwarz functions*
- **Author(s)**: Raju Biswas, Rajib Mandal
- **Copyright**: Copyright © 2025 Raju Biswas, Rajib Mandal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.00684 (`arXiv:2510.00684v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers all mathematical definitions, background theorems (Classical Bohr, Theorem A, Lewy's theorem, Theorem B Parts 1–2, Theorem C), key lemmas (Lemmas 2.1–2.5), main theorems (Theorems 3.1–3.4), remarks (Remarks 3.1–3.5), and numerical radius tables (Tables 1–3) in `Biswas.tex`. Figures 1–3 (`fig0.pdf`, `fig00.pdf`, `fig1.pdf`, `fig2.pdf`) are illustrative numerical plots of root locations and are not used in any proof. All declarations live inside `namespace Papers.arxiv_2510_00684` and are built on canonical `Mathlib` and `PaperLib` carriers (`IsDiskSchur`, `IsBoundedHolomorphicOn`, `BoundedHolomorphicAlg.supNorm`, `taylorCoeffZero`, `subdiskAreaIntegral`, `IsKQuasiconformalHarmonicOn`, `beltramiEccentricity`).

Note that three specific compiled statements in `arXiv:2510.00684v1` admit formal counterexamples (in particular, the claimed sharpness of the area coefficient in Theorem 3.4 when $K > 1$, the unscaled displays in Theorem B Part 2 and Theorem 3.4, and the strict inequality in Remark 3.1 at the boundary $m = p, K = 1$); see **Formalization Notes** below for exact details, sharp repairs, and formal disproofs.

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2510_00684.lean` | Umbrella module re-exporting all five submodules |
| `Papers/arxiv_2510_00684/Defs.lean` | Higher-order Schwarz classes $\mathcal{B}_m$, multi-Schwarz majorant/area sums, Classical Bohr, Theorem A, harmonic mapping preliminaries (Lewy, sense-preserving, $K$-quasiconformal), Lemmas 2.1–2.5 |
| `Papers/arxiv_2510_00684/Theorem3_1.lean` | Theorem 3.1 (inequality, sharpness, non-vacuity), Remarks 3.1–3.2, Table 1, Theorem C |
| `Papers/arxiv_2510_00684/Theorem3_2.lean` | Theorem 3.2 (inequality, sharpness, non-vacuity), Remark 3.3, Table 2, Theorem B (Part 1) |
| `Papers/arxiv_2510_00684/Theorem3_3.lean` | Theorem 3.3 (inequality, sharpness, non-vacuity), Remark 3.4, Table 3, Theorem B (Part 2 + unscaled counterexample) |
| `Papers/arxiv_2510_00684/Theorem3_4.lean` | Theorem 3.4 (inequality, homogeneous form, unscaled counterexample, sharpness of $r_{p,k}$, sharpness of area coefficient at $K = 1$, non-sharpness of area coefficient for $K > 1$, non-vacuity), Remark 3.5 |

## Formalization Map

All Lean identifiers below are in `namespace Papers.arxiv_2510_00684`.

| Source Item (`Biswas.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Classical Bohr inequality & sharpness (`Biswas.tex:86-88`) | `classical_bohr_inequality`, `classical_bohr_radius_sharp` |
| Classes $\mathcal{B}_m$ & Schwarz lemma (`Biswas.tex:95-96`) | `IsHigherOrderSchwarz`, `SchwarzClassOrder`, `IsHigherOrderSchwarz.norm_le_pow`, `isHigherOrderSchwarz_pow` |
| Subdisk area $S_r(h)$ (`Biswas.tex:97-99`) | `subdiskArea_div_pi_eq_series`, `subdiskArea_eq_image_area_of_injOn`, `schwarzAreaSeriesSum_eq_subdiskAreaIntegral_div_pi` |
| Theorem A (`Biswas.tex:101-104`) | `theoremA_kayumov_ponnusamy`, `theoremA_radius_sharp`, `theoremA_coeff_sharp` |
| Harmonic mappings, Lewy, $K$-quasiconformal (`Biswas.tex:106-112`) | `harmonic_canonical_jacobian`, `lewy_locally_univalent_iff_jacobian_ne_zero`, `sense_preserving_add_conj_iff`, `k_quasiconformal_harmonic_add_conj_iff` |
| Theorem B, Part 1 (`Biswas.tex:114-116`) | `theoremB_part1_bohr_inequality`, `theoremB_part1_bohr_inequality_schur`, `theoremB_part1_radius_sharp` |
| Theorem B, Part 2 (`Biswas.tex:116-118`) | `theoremB_part2_bohr_inequality`, `theoremB_part2_bohr_inequality_unit_supNorm`, `theoremB_part2_bohr_inequality_homogeneous`, `theoremB_part2_radius_sharp`, `theoremB_part2_unscaled_counterexample` |
| Theorem C (`Biswas.tex:119-124`) | `theoremC_lowerRadius`, `theoremC_lowerRadius_le_sharpRadius`, `theoremC_bohr_inequality`, `theoremC_upper_eq_iff`, `theoremC_upper_sharp` |
| Lemma 2.1 (`Biswas.tex:137-138`) | `lemma2_1_schwarz_pick` |
| Lemma 2.2 (`Biswas.tex:139-140`) | `lemma2_2_iteratedDeriv_bound`, `lemma2_2_taylorCoeff_bound` |
| Lemma 2.3 (`Biswas.tex:141-143`) | `lemma2_3_l2_coeff_domination`, `lemma2_3_l1_coeff_bound` |
| Lemma 2.4 (`Biswas.tex:145-147`) | `lemma2_4_deriv_bohr_domination`, `lemma2_4_integrated_tail_bound` |
| Lemma 2.5 (`Biswas.tex:148-151`) | `lemma2_5_refined_bohr_tail`, `lemma2_5_refined_bohr_tail_one` |
| Theorem 3.1 (`Biswas.tex:154-205`) | `thm3_1Radius`, `thm3_1Bound`, `theorem3_1_bohr_inequality_schur`, `theorem3_1_bohr_inequality`, `theorem3_1_radius_sharp`, `theorem3_1_bound_sharp`, `theorem3_1_nonvacuity` |
| Remark 3.1 (`Biswas.tex:206-214`) | `remark3_1_radius_le_inv_rpow_three`, `remark3_1_radius_lt_of_gt_or_gt`, `remark3_1_boundary_eq_of_eq_and_K_eq_one` |
| Remark 3.2 (`Biswas.tex:215-226`) | `remark3_2_radius_lt_one_third_of_one_lt_K`, `remark3_2_radius_eq_one_third_of_K_eq_one`, `remark3_2_sharp_theoremC`, `remark3_2_sharp_theoremC_sharp`, `remark3_2_tendsto_classical_bohr_radius` |
| Table 1 (`Biswas.tex:228-239`) | `table1_m1`, `table1_strictMono` |
| Theorem 3.2 (`Biswas.tex:255-314`) | `thm3_2UpperRadius`, `thm3_2Radius`, `thm3_2Radius_lt_upperRadius`, `theorem3_2_bohr_inequality`, `theorem3_2_radius_sharp`, `theorem3_2_nonvacuity` |
| Remark 3.3 (`Biswas.tex:315-321`) | `remark3_3_tendsto_theoremB_part1_radius`, `remark3_3_unit_case` |
| Table 2 (`Biswas.tex:323-336`) | `table2_m1_q1`, `table2_m3_q3`, `table2_m3_q2`, `table2_m5_q30`, `table2_m10_q30` |
| Theorem 3.3 (`Biswas.tex:344-382`) | `thm3_3UpperRadius`, `thm3_3Radius`, `thm3_3Radius_lt_upperRadius`, `theorem3_3_bohr_inequality`, `theorem3_3_radius_sharp`, `theorem3_3_nonvacuity` |
| Remark 3.4 (`Biswas.tex:383-389`) | `remark3_4_tendsto_theoremB_part2_radius`, `remark3_4_unit_case` |
| Table 3 (`Biswas.tex:391-404`) | `table3_m1_q1`, `table3_m3_q3`, `table3_m3_q2`, `table3_m5_q30`, `table3_m10_q30` |
| Theorem 3.4 (`Biswas.tex:412-470`) | `thm3_4Radius`, `thm3_4AreaCoeff`, `theorem3_4_bohr_inequality_of_le`, `theorem3_4_bohr_inequality`, `theorem3_4_bohr_inequality_unit_supNorm`, `theorem3_4_bohr_inequality_homogeneous`, `theorem3_4_unscaled_counterexample`, `theorem3_4_radius_sharp`, `theorem3_4_areaCoeff_sharp_of_K_eq_one`, `theorem3_4_upper_bound_aux_sharp`, `theorem3_4_areaCoeff_not_sharp_of_one_lt_K`, `theorem3_4_nonvacuity` |
| Remark 3.5 (`Biswas.tex:471-473`) | `remark3_5_areaCoeff_diag` |

## Formalization Notes

1. **Non-sharpness of the area coefficient in Theorem 3.4 for $K > 1$** (`Biswas.tex:416`, `arXiv:2510.00684v1`): Theorem 3.4 states that both $r_{p,k}$ and $\mu_{p,m,K} := (1 - r_{p,k}^{2m})^2 / (8 r_{p,k}^{2m})$ cannot be improved. While the radius $r_{p,k}$ is sharp for all $K \ge 1$ (`Papers.arxiv_2510_00684.theorem3_4_radius_sharp`), and $\mu_{p,m,K}$ is sharp both when $K = 1$ (`Papers.arxiv_2510_00684.theorem3_4_areaCoeff_sharp_of_K_eq_one`) and for the intermediate scalar upper bound in the proof (`Papers.arxiv_2510_00684.theorem3_4_upper_bound_aux_sharp`), the constant $\mu_{p,m,K}$ is **not** sharp for the harmonic mapping inequality whenever $K > 1$ (so $k = (K - 1)/(K + 1) > 0$). Specifically, combining Parseval's identity with the Kayumov–Ponnusamy $L^2$ tail estimate provides an $O((1 - |a_0|^2)^2)$ improvement in the Cauchy–Schwarz bound for $\sum_{n=1}^\infty |b_n| |\omega_p(z)|^n$, yielding a strictly larger universal constant $\mu > \mu_{p,m,K}$ for which the inequality still holds for all sense-preserving $K$-quasiconformal harmonic mappings with $h \in \mathcal{B}$ and all $|z| \le r_{p,k}$. This is formally proved under standard Lean axioms in `Papers.arxiv_2510_00684.theorem3_4_areaCoeff_not_sharp_of_one_lt_K` (with standing-hypothesis non-vacuity in `Papers.arxiv_2510_00684.theorem3_4_nonvacuity`). No downstream results in the paper depend on this refuted sharpness claim.

2. **Missing unit-norm normalization in the displays of Theorem B (Part 2) and Theorem 3.4** (`Biswas.tex:117` and `Biswas.tex:413-414`, `arXiv:2510.00684v1`): Both displays combine quadratic terms in $h$ on the left-hand side with a linear $\Vert h \Vert_\infty$ on the right-hand side without stating $\Vert h \Vert_\infty \le 1$ (whereas the proof of Theorem 3.4 at `Biswas.tex:418` explicitly normalizes $\Vert h \Vert_\infty \le 1$). Without $\Vert h \Vert_\infty \le 1$, the literal unscaled displays fail whenever $\Vert h \Vert_\infty > 1$, as formally witnessed under standard Lean axioms by `Papers.arxiv_2510_00684.theoremB_part2_unscaled_counterexample` ($h(z) = 3 + z, g = 0, K = 1, r = 0$) and `Papers.arxiv_2510_00684.theorem3_4_unscaled_counterexample` ($h(z) = 6z, g = 0, K = 1, p = m = 1, \omega_1(z) = z, z = 1/3$). Both the Schur-normalized ($\Vert h \Vert_\infty \le 1$) statements and the scale-invariant homogeneous repairs are proved (`theoremB_part2_bohr_inequality`, `theoremB_part2_bohr_inequality_homogeneous`, `theorem3_4_bohr_inequality`, `theorem3_4_bohr_inequality_homogeneous`).

3. **Boundary equality in Remark 3.1 and Remark 3.2(i) when $m = p$ and $K = 1$** (`Biswas.tex:212-213, 221`, `arXiv:2510.00684v1`): Remark 3.1 asserts $G_{p,m,k}(3^{-1/m}) > 0$ and $r_{p,m,k} \in (0, 3^{-1/m})$ for all $m \ge p$, and Remark 3.2(i) writes $r_0 \in (0, 1/3)$ for $p = m = 1$. When $m = p$ and $K = 1$ (so $k = 0$), both summands vanish and we have exact equality $G_{p,p,0}(3^{-1/p}) = 0$ and $r_{p,p,0} = 3^{-1/p}$, formally proved in `Papers.arxiv_2510_00684.remark3_1_boundary_eq_of_eq_and_K_eq_one` (and at $p = m = 1, K = 1$, $r_{1,1,0} = 1/3$ in `Papers.arxiv_2510_00684.remark3_2_radius_eq_one_third_of_K_eq_one`). The non-strict bound $r_{p,m,k} \le 3^{-1/m}$ holds for all $m \ge p, K \ge 1$ (`remark3_1_radius_le_inv_rpow_three`), and the strict inequality $r_{p,m,k} < 3^{-1/m}$ holds whenever $p < m$ or $K > 1$ (`remark3_1_radius_lt_of_gt_or_gt`, `remark3_2_radius_lt_one_third_of_one_lt_K`).
