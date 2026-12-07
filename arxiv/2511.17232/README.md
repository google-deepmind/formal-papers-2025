# Lean 4 Formalization of arXiv:2511.17232v1

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Two kinds of parametric piecewise rational interpolation kernels for image magnification*
- **Author(s)**: Bing Guo, Wanfeng Qi
- **Copyright**: Copyright © 2025 Bing Guo, Wanfeng Qi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.17232 (`arXiv:2511.17232v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical content of Sections 1–4 of `arXiv:2511.17232v1` (`elsarticle-template-numV20241216.tex`) **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

- **Included (Sections 1–4)**: normalized cardinal $\mathrm{sinc}_\pi$ interpolation, pointwise and almost-everywhere partition of unity, Strang–Fix polynomial approximation order $L$, full derivations and characterizations of the classical kernels ($S_0$, $S_1$, $S_3$), the rational cubic/linear family ($S_{3/1}$) and its special cases ($S_3(-2)$, $S_1$ uniform limit, $S_2$), the five quartic/linear rational families ($S_{4/1}^1$–$S_{4/1}^5$), the quartic polynomial family ($S_4$), alternative cubic kernel ($S_3^{\mathrm{alt}}$), higher regularity ($C^0$/$C^1$/$C^2$ and $C^3$ impossibility), and Table 1 summary theorems.
- **Out of scope (Section 5)**: empirical MATLAB image-magnification benchmarks (PSNR, SSIM, and FSIM tables over ten test images and discrete grid-search heatmaps).
- **Canonical library bridge**: `S3_eq_keysKernel` identifies $S_3(a_{02})$ with `CubicConvolution.keysKernel (-(3 + a02))` from `PaperLib.NumericalAnalysis.Approximation.CubicConvolution`, alongside `Mathlib`'s `Real.sinc`, `ContDiff`, `HasDerivAt`, `MeasureTheory.integral`, `HasSum`, and `Polynomial ℝ`.
- **Source discrepancies**: six mathematical discrepancies identified during formalization (documented in [Formalization Notes](#formalization-notes)) are accompanied by compiling counterexamples and sharp repaired theorems in [`Errata.lean`](Papers/arxiv_2511_17232/Errata.lean).

## Module Overview

| Module | Source Coverage | Key Definitions & Theorems |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2511_17232/Defs.lean) | Sections 1–2 & 4.3 foundations | `normSinc`, `HasSincInterp`, `HasPartitionOfUnity`, `HasAePartitionOfUnity`, `HasApproxOrder`, `radialKernel`, `radialDeriv`, `contDiff_one_radialKernel`, `contDiff_two_radialKernel`, `not_contDiff_three_of_thirdDeriv_jump`, `integral_radialKernel_eq_one_of_partition`, `hasApproxOrder_radialKernel_of_moments`, `moment_eq_zero_of_hasApproxOrder` |
| [`ClassicalKernels.lean`](Papers/arxiv_2511_17232/ClassicalKernels.lean) | Section 2 ($S_0$, $S_1$, $S_3$) | `S0`, `S1`, `S3Init`, `S3`, `S3Init_eq_S3_of_sincInterp_contDiff_one`, `S3_eq_keysKernel`, `contDiff_one_S3`, `not_contDiff_two_S3`, `hasApproxOrder_one_S0`, `hasApproxOrder_two_S1`, `hasApproxOrder_three_S3_iff`, `not_hasApproxOrder_four_S3` |
| [`CubicLinearKernel.lean`](Papers/arxiv_2511_17232/CubicLinearKernel.lean) | Section 3 ($S_{3/1}$, $S_2$) | `S31Init`, `S31Interp`, `S31C1`, `contDiff_one_S31C1`, `deriv_S31C1_one`, `S31PUSystem`, `S31C1_partition_iff_system`, `S31PUSystem_branches`, `S31`, `contDiff_one_S31`, `deriv_S31_one`, `not_contDiff_two_S31`, `hasPartitionOfUnity_S31`, `not_hasApproxOrder_two_S31`, `tendstoUniformly_S31_S1`, `S2`, `S31_neg_one_eq_S2`, `hasApproxOrder_two_S2` |
| [`QuarticZeroDeriv.lean`](Papers/arxiv_2511_17232/QuarticZeroDeriv.lean) | Section 4 intro & 4.1.1 ($S_{4/1}^1$) | `S41Init`, `S41Interp`, `S41Branch1`, `branch2Denom`, `branch2B11`, `S41Branch2`, `S41Interp_contDiff_one_branches`, `contDiff_one_S41Branch1`, `deriv_S41Branch1_one`, `contDiff_one_S41Branch2`, `deriv_S41Branch2_one`, `S41Branch1_partition_branches`, `S41_1`, `S41_1_neg_one_eq_S3`, `hasApproxOrder_three_S41_1_iff`, `not_hasApproxOrder_four_S41_1` |
| [`QuarticZeroSecond.lean`](Papers/arxiv_2511_17232/QuarticZeroSecond.lean) | Sections 4.1.2–4.1.3 ($S_{4/1}^2$, $S_3^{\mathrm{alt}}$, $S_{4/1}^3$) | `S41_2`, `S41Branch1_eq_S41_2`, `contDiff_one_S41_2`, `hasApproxOrder_two_S41_2_iff`, `not_hasApproxOrder_three_S41_2`, `S3Alt`, `S41_2_neg_one_eq_S3Alt`, `contDiff_one_S3Alt_iff`, `hasApproxOrder_two_S3Alt_iff`, `not_hasApproxOrder_three_S3Alt`, `S41_3`, `S41_3_eq_S41_2_neg_half`, `not_hasApproxOrder_two_S41_3` |
| [`QuarticNonzeroDeriv.lean`](Papers/arxiv_2511_17232/QuarticNonzeroDeriv.lean) | Section 4.2 first half ($S_4$, $S_{4/1}^4$) | `divLinearDeriv1`, `divLinearDeriv2`, `divLinearDeriv3`, `S4`, `contDiff_two_S4_iff`, `not_contDiff_three_S4`, `hasApproxOrder_two_S4_iff`, `hasApproxOrder_three_S4_iff`, `not_hasApproxOrder_four_S4`, `S41_4`, `S41Branch2_eq_S41_4`, `deriv_S41_4_one`, `S41_4_eq_S31`, `S41_4_eq_S3`, `contDiff_two_S41_4_iff`, `not_contDiff_three_S41_4`, `hasApproxOrder_two_S41_4_iff`, `hasApproxOrder_three_S41_4_iff`, `not_hasApproxOrder_four_S41_4` |
| [`QuarticNonzeroFifth.lean`](Papers/arxiv_2511_17232/QuarticNonzeroFifth.lean) | Section 4.2 second half & 4.3 ($S_{4/1}^5$, Branch 2 PU, Table 1) | `S41_5`, `S41Branch2_eq_S41_5`, `deriv_S41_5_one`, `S41_5_zero_eq_S4`, `S41_5_eq_S3`, `contDiff_two_S41_5_iff`, `not_contDiff_three_S41_5`, `hasApproxOrder_two_S41_5_iff`, `hasApproxOrder_three_S41_5_iff`, `not_hasApproxOrder_four_S41_5`, `S41Branch2_partition_branches`, `quarticLinearKernels_integral_one`, `quarticLinearKernels_rational_approxOrder_one`, `quarticLinearKernels_max_approxOrder_three`, `quarticLinearKernels_S41_2_max_approxOrder_two`, `quarticLinearKernels_regularity` |
| [`Errata.lean`](Papers/arxiv_2511_17232/Errata.lean) | Source discrepancies & counterexamples | `S3Printed`, `not_differentiableAt_S3Printed_neg_two_one`, `not_hasApproxOrder_two_S31_one`, `branch2B11Printed`, `S41Branch2Printed`, `not_differentiableAt_S41Branch2Printed_ex`, `S41_3Printed`, `not_hasPartitionOfUnity_S41_3Printed_ex`, `exists_root_poly1006_not_contDiff_two`, `S41_5_order_three_nonzero_a01` |

## Source-to-Module Map

- **Section 1 & Section 2 setup** (lines 206–213, 334–387): normalized `sinc`, approximation order, and partition of unity in `Defs.lean`; $S_0$ and $S_1$ in `ClassicalKernels.lean`.
- **Section 2 cubic kernel** (lines 359–406, `eqn:cubic interpolation kernel`): derivation from `S3Init` and properties of `S3` in `ClassicalKernels.lean`.
- **Section 3** (lines 446–730, `S_{3/1}` and `S_2`): `S31Init` → `S31Interp` → `S31C1` → 6-branch classification → `S31`, uniform convergence to `S1`, and `S2` in `CubicLinearKernel.lean`.
- **Section 4 intro & 4.1.1** (lines 734–882, $S_{4/1}^1$): `S41Init` → `S41Interp` → `S41Branch1` & `S41Branch2`, Branch 1 partition classification, and $S_{4/1}^1$ in `QuarticZeroDeriv.lean`.
- **Sections 4.1.2–4.1.3** (lines 883–934, $S_{4/1}^2$, $S_3^{\mathrm{alt}}$, $S_{4/1}^3$): `S41_2`, `S3Alt`, and `S41_3` in `QuarticZeroSecond.lean`.
- **Section 4.2** (lines 935–1039, $S_4$, $S_{4/1}^4$, $S_{4/1}^5$): $S_4$ and $S_{4/1}^4$ in `QuarticNonzeroDeriv.lean`; $S_{4/1}^5$ and full Branch 2 partition classification (`S41Branch2_partition_branches`) in `QuarticNonzeroFifth.lean`.
- **Section 4.3 & Table 1** (lines 1041–1075): summary theorems `quarticLinearKernels_*` in `QuarticNonzeroFifth.lean`.

## Verification

All modules build cleanly with zero `sorry`s and use only standard Lean axioms:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2511_17232'
lake exe module-system 'Papers.arxiv_2511_17232'
```

## Formalization Notes

This document records statement discrepancies found while formalizing Bing Guo and Wanfeng Qi, *"Two kinds of parametric piecewise rational interpolation kernels for image magnification"* (`arXiv:2511.17232v1`, `elsarticle-template-numV20241216.tex`). Each item is paired with a compiling counterexample on the source's own parameter domain and a sharp repaired theorem in [`Errata.lean`](Papers/arxiv_2511_17232/Errata.lean) and the main modules.

---

### 1. Outer sign of $S_3(t)$ (`eqn:cubic interpolation kernel`, line 396)

- **Source statement**: For $1 \le |t| < 2$, line 396 prints `-(3+a_{02})(2-|t|)^2(1-|t|)`.
- **Discrepancy**: Because $1 - |t| \le 0$ on $[1, 2)$, the printed minus sign gives $S_3^{\mathrm{printed}}(-2, t) \ge 0$ on $[1, 2)$ and right derivative $+1$ at $t = 1^+$, whereas the inner piece has left derivative $-1$ at $t = 1^-$. Consequently, at $a_{02} = -2$ (highlighted on lines 403–406), `S3Printed (-2)` is not $C^1$ at $t = 1$ and fails partition of unity at $t = 1/2$ (stencil sum $3/2 \ne 1$).
- **Lean counterexample & repair**:
  - Counterexamples: `not_differentiableAt_S3Printed_neg_two_one`, `not_contDiff_one_S3Printed_neg_two`, `not_hasPartitionOfUnity_S3Printed_neg_two` (`Errata.lean`).
  - Repair: using `+(3 + a02) * (2 - |t|) ^ 2 * (1 - |t|)` (equivalently `-(3 + a02) * (2 - |t|) ^ 2 * (|t| - 1)`), `S3_eq_keysKernel` matches Keys's cubic kernel, and `S3_repaired_at_neg_two` / `S3Init_eq_S3_of_sincInterp_contDiff_one` verify $C^1$ continuity, `deriv (S3 (-2)) 1 = deriv normSinc 1 = -1`, and partition of unity (`ClassicalKernels.lean`).

---

### 2. Approximation order, domain exclusion, and branch inclusion for $S_{3/1}(t)$ (Section 3 lines 512 & 581; Table 1 line 1054)

- **Source statements**:
  1. Table 1 (line 1054) lists $S_{3/1}$ as $C^1$ continuous with derivative $-1$ at $t = 1$ and approximation order `2`.
  2. Line 512 writes `a_{01} \ne 0, b_{12} \ne -1 or -1/2` alongside the $C^1$ form of $S_{3/1}$.
  3. Line 581 states that solutions `(i)`–`(iv)` of `eqn:several conditions unity partition` are all special cases of solution `(v)` ($a_{01} = b_{11} = 0$).
- **Discrepancies**:
  1. For every $a_{01} > -1$ (the entire $C^1$ rational parameter range of $S_{3/1}$), the first shift moment at $t = 1/4$ is `-3 * (a01 + 1) / (2 * (a01 + 4) * (3 * a01 + 4)) ≠ 0`, so the maximal approximation order of `S31 a01` on $a_{01} > -1$ is `1`, not `2`. Order `2` holds only at the non-$C^1$ polynomial endpoint $a_{01} = -1$ ($S_2$).
  2. In line 512, $a_{01} = 0$ is valid (corresponding to $1 + a_{01} \ne 0$ from line 500, and yielding $S_3(-2)$), while $b_{12}$ stands for $b_{11}$.
  3. In line 581, `(i)` ($a_{03} = 2, a_{13} = a_{01} = 0$) leaves $b_{11}$ unconstrained and `(iii)` ($a_{03} = -a_{01}, a_{13} = -2, b_{11} = 0$) leaves $a_{01}$ unconstrained, so neither is a parameter-space subset of `(v)`, though their kernels agree pointwise with $S_3(-3)$ and $S_3(-1)$.
- **Lean counterexamples & repairs**:
  - Counterexamples: `not_hasApproxOrder_two_S31_one` (generalized to all `a01 > -1` in `not_hasApproxOrder_two_S31`), `S31_zero_valid`, `S31_branch_i_not_branch_v`, `S31_branch_iii_not_branch_v` (`Errata.lean`, `CubicLinearKernel.lean`).
  - Repairs: `hasApproxOrder_one_S31` (`CubicLinearKernel.lean`), `hasApproxOrder_two_S2` (`CubicLinearKernel.lean`), and `S31_branch_i_iii_eq_S3` / `S31C1_eq_S3_or_S31_of_partition` (`Errata.lean`, `CubicLinearKernel.lean`).

---

### 3. Missing `+ 3 * a_{10}` term in Branch 2's $b_{11}$ formula (`eqn: derivative  nonzero  4/1 solution`, lines 812 & 948)

- **Source statement**: Lines 812 and 948 print
  $$b_{11} = \frac{-16 - 12 a_{01} - 8 a_{02} - 4 a_{03} + 3 a_{01} a_{10} + a_{11} + a_{01} a_{11}}{4(4 + 3 a_{01} + 2 a_{02} + a_{03})}.$$
- **Discrepancy**: Solving `(4 + 3 a_{01} + 2 a_{02} + a_{03})(1 + b_{11}) = \frac{1 + a_{01}}{8}(17 a_{10} + 10 a_{11} + 4 a_{12})` together with `a_{12} = (-11 a_{10} - 8 a_{11})/4` yields numerator `-16 - 12 a_{01} - 8 a_{02} - 4 a_{03} + 3 a_{10} + 3 a_{01} a_{10} + a_{11} + a_{01} a_{11}`, which includes `+ 3 * a_{10}`. Without `+ 3 * a_{10}`, `S41Branch2Printed` can violate $C^1$ continuity at $t = 1$ even when every denominator on $[0, 1]$ and $[1, 2]$ is constant and the nonvanishing condition of lines 818–825 holds. (In addition, line 804 duplicates `3 a_{01} b_{11}` in the Branch 1 denominator polynomial, and lines 965 and 1017 cite `eqn: 1st C1` rather than the Branch 2 $C^1$ form.)
- **Lean counterexample & repair**:
  - Counterexample at `(0, 0, 0, 4, 16)`: `S41Branch2Printed_ex_denoms` (`branch2B11Printed 0 0 0 4 16 = 0`, 23-term denominator polynomial equals `560 ≠ 0`) together with `not_differentiableAt_S41Branch2Printed_ex` (left slope `-4` vs. right slope `-7` at $t = 1$) and `not_contDiff_one_S41Branch2Printed_ex` (`Errata.lean`).
  - Repair: `branch2B11` includes `+ 3 * a10`; `S41Interp_contDiff_one_branches` derives it uniquely from `ContDiff ℝ 1` (`QuarticZeroDeriv.lean`), and `differentiableAt_S41Branch2_ex` / `deriv_S41Branch2_ex_one` verify $C^1$ continuity with slope `-4` at `(0, 0, 0, 4, 16)` (`Errata.lean`).

---

### 4. Inner quadratic coefficient of $S_{4/1}^3(t)$ (Section 4.1, line 929)

- **Source statement**: Line 929 prints `(2 a_{01} + 4)|t|^2` in the inner numerator of $S_{4/1}^3(t)$ on $0 \le |t| < 1$, with $a_{02}$ on $1 \le |t| < 2$ and Table 1 listing `1` parameter.
- **Discrepancy**: When $a_{01} \ne a_{02}$, substituting $a_{01} = -1/2$ into the Branch 1 form requires `(2 * a_{02} + 4)|t|^2`; using `(2 * a_{01} + 4)|t|^2` violates partition of unity.
- **Lean counterexample & repair**:
  - Counterexample at `(a01, a02) = (0, -3)`: `not_hasPartitionOfUnity_S41_3Printed_ex` proves the stencil sum at $t = 1/2$ equals `3/2 ≠ 1` (`Errata.lean`).
  - Repair: `S41_3` uses `(2 * a02 + 4) * |t| ^ 2`, giving `S41_3_eq_S41_2_neg_half`, `contDiff_one_S41_3`, and `hasPartitionOfUnity_S41_3` (`QuarticZeroSecond.lean`, `S41_3_repaired_ex` in `Errata.lean`).

---

### 5. Non-existence of $C^3$ specializations for $S_{4/1}^4(t)$ (lines 1006–1007; Table 1 line 1058; Section 4.3 line 1069)

- **Source statement**: Lines 1006–1007 state that if `a_{02} = -3(94 + 2 a_{01} - 4 a_{01}^2 + 3 a_{01}^3)/136` and $a_{01}$ is the real root of `-12 + 10 x + 26 x^2 + 14 x^3 + 3 x^4`, then $S_{4/1}^4(t)$ is $C^3$ continuous (and Table 1 / line 1069 list $S_{4/1}^4$ as achieving $C^3$ continuity).
- **Discrepancy**: For every $a_{01} > -1$ (the entire singularity-free parameter range of $S_{4/1}^4$) and every $(a_{02}, a_{03}) \in \mathbb{R}^2$, $S_{4/1}^4(a_{01}, a_{02}, a_{03})$ cannot be $C^3(\mathbb{R})$: global $C^2(\mathbb{R})$ continuity uniquely determines $(a_{02}, a_{03})$ as on line 1005, and along that unique $C^2$ locus the left third derivative at $t = 2^-$ equals `18 / ((a01 + 1) * (a01 + 6)) > 0` while the right third derivative for $t \ge 2$ is $0$. Moreover, at the positive root $r_0 \in (0, 1)$ of `-12 + 10 x + 26 x^2 + 14 x^3 + 3 x^4`, the $a_{02}$ expression on line 1006 disagrees with the $C^2$ locus, so the resulting kernel is not even $C^2$ for any $a_{03}$. (Line 1013 also repeats $S_{4/1}^4$ in the subsubsection title for $S_{4/1}^5$.)
- **Lean counterexample & repair**:
  - Counterexample & global theorem: `exists_root_poly1006_not_contDiff_two` (`Errata.lean`) and `not_contDiff_three_S41_4` (`QuarticNonzeroDeriv.lean`).
  - Sharp repair: `contDiff_two_S41_4_iff` and `S41_4_C2_not_C3_all` characterize the exact maximal $C^2(\mathbb{R})$ family of $S_{4/1}^4$ for `a01 > -1` (`QuarticNonzeroDeriv.lean`, `Errata.lean`).

---

### 6. Approximation order $> 1$ for $S_{4/1}^5(t)$ when $a_{01} \ne 0$ (Section 4.2, lines 1035–1037)

- **Source statement**: Lines 1035–1037 state that if $S_{4/1}^5(t)$ has approximation order $> 1$, it degenerates into the quartic polynomial $S_4(t)$ (`a_{01} = 0`), and that parameter selection for orders 2 and 3 adds `a_{01} = 0` to that of $S_4(t)$.
- **Discrepancy**: While `S41_5` cannot remain genuinely rational with order $> 1$, setting `(a_{02}, a_{03}) = (-5/2, 3/2 - 5 a_{01}/2)` cancels the linear denominators on both $[0, 1]$ and $[1, 2]$ for every $a_{01} > -1$ (including $a_{01} \ne 0$), collapsing $S_{4/1}^5$ directly to Keys's cubic kernel `S3 (-5 / 2)` with approximation order `3` (as reflected in Section 4.3, line 1072).
- **Lean counterexample & repair**:
  - Counterexample: `S41_5_order_three_nonzero_a01` shows `(a01, a02, a03) = (1, -5/2, -1)` has `a01 = 1 > -1`, `a01 ≠ 0`, `S41_5 1 (-5 / 2) (-1) = S3 (-5 / 2)`, and attains approximation order `3` and `2` (`Errata.lean`).
  - Sharp repair: `hasApproxOrder_two_S41_5_iff`, `hasApproxOrder_three_S41_5_iff`, and `S41_5_order_three_line` classify both degeneration families (`a01 = 0 ∧ a03 = (-7 - 4 * a02) / 2` to `S4`, or `a02 = -5 / 2 ∧ a03 = 3 / 2 - 5 * a01 / 2` to `S3 (-5 / 2)`) (`QuarticNonzeroFifth.lean`, `Errata.lean`).
