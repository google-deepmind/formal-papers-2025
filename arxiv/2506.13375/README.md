# Formalization of *Meeting a Challenge raised by Ekhad and Zeilberger related to Stern's Triangle* (`arXiv:2506.13375`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Jinlong Tang and Guoce Xin, *"Meeting a Challenge raised
by Ekhad and Zeilberger related to Stern's Triangle"* (`arXiv:2506.13375`), developed in namespace
`Papers.«arxiv-2506.13375»` and exported via [arxiv-2506.13375.lean](Papers/arxiv_2506_13375/).

## Source & Attribution

- **Title**: *Meeting a Challenge raised by Ekhad and Zeilberger related to Stern's Triangle*
- **Author(s)**: Jinlong Tang, Guoce Xin
- **Copyright**: Copyright © 2025 Jinlong Tang, Guoce Xin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.13375 (`arXiv:2506.13375v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: All definitions, structural lemmas, constant-term identities,
  conditional transfer matrix recurrences (including boundary sharpness at $n = 1, m = 3$), initial
  values $\omega(0), \dots, \omega(20)$, bivariate rational reduction, quadratic generating series
  analysis, partial fraction extraction, second-order linear ODE and 14th-order P-recurrence with
  uniqueness for $u_{j, k}$, 5th-order linear recurrence with uniqueness for $v_k$, and generalized
  identities in Sections 1–6 of `stern_s_triangle6.tex` are proved.
- **Repaired source discrepancies**: Four local algebraic/indexing discrepancies in Section 4.2 of
  `stern_s_triangle6.tex` are formally disproved by explicit counterexamples and proved in their
  repaired forms, feeding directly into the main folded representation
  `Papers.«arxiv-2506.13375».omegaSeq_10000_eq_foldedUVSum`; see [Formalization Notes](#formalization-notes).
- **Large numerical evaluation note**: Section 5 / Appendix A reports a 30-hour Maple computation
  evaluating the recurrence scheme to display the 6,591-digit integer value of $\omega(10000)$. This
  formalization proves the exact folded formula, recurrences, and uniqueness theorems reducing
  $\omega(10000)$ to $u_{j, 9986 - i}$ and $v_{9986 - i + j}$, without executing the 6,591-digit
  Maple computation inside Lean's kernel.

---

## Module Architecture

| File | Role |
| :--- | :--- |
| [../arxiv-2506.13375.lean](Papers/arxiv_2506_13375/) | Root export umbrella for `Papers.«arxiv-2506.13375»` |
| [SternTriangle.lean](Papers/arxiv_2506_13375/SternTriangle.lean) | Sections 1–3 & 6: $F_n(x)$, diatomic limit, $\nu(n)$ generating function, $G_n(x)$, $\omega(n)$, $\Psi_n$, $B$, generalized products |
| [ConditionalTransferMatrix.lean](Papers/arxiv_2506_13375/ConditionalTransferMatrix.lean) | Sections 1 & 3: $K(\!(u)\!)(\!(x)\!)(\!(v)\!)$, conditional recurrences for $A$ & $B$, sharpness, $\omega(10000)$ transfer reduction, $\omega(0)\dots\omega(20)$ |
| [RationalReduction.lean](Papers/arxiv_2506_13375/RationalReduction.lean) | Section 4.1: resolvent $(I - B t)^{-1}$, numerator $L(x, t)$, reciprocal denominator $H(x, t)$, symmetry, folded sum |
| [QuadraticSeries.lean](Papers/arxiv_2506_13375/QuadraticSeries.lean) | Section 4.2: $X(t)$, $S(t)$, $U_j(t)$, $V_j(t)$, $v_k$ recurrence, Errata 1 & 3 |
| [PartialFractionExtraction.lean](Papers/arxiv_2506_13375/PartialFractionExtraction.lean) | Sections 4.1–4.2: $H(x, t)$ partial fractions, $\mathrm{CT}_x[x^j H] = U_j + V_j$, repaired Eq. (`eq:ij`), $\omega(10000)$ UV sum, $v_k$ uniqueness, Discrepancies 2 & 4 |
| [PRecurrence.lean](Papers/arxiv_2506_13375/PRecurrence.lean) | Section 4.2: 2nd-order ODE and 14th-order P-recurrence for $u_{j, k}$ with uniqueness for $j \le 0$ |
| [Formalization Notes](#formalization-notes) | Counterexamples and sharp repairs for 4 source statement discrepancies |

---

## Source Correspondence

All source references refer to `stern_s_triangle6.tex`
(`arXiv:2506.13375`).

| Source Section / Label | Line(s) | Lean Declarations (`Papers.«arxiv-2506.13375».*`) | Module |
| :--- | :--- | :--- | :--- |
| §1: $F_n(x)$, $a(n,k)$, recursions | 109–132 | `sternPoly`, `sternCoeff`, `sternPoly_succ_left`, `sternPoly_succ_right` | [SternTriangle.lean](Papers/arxiv_2506_13375/SternTriangle.lean) |
| §1: $F(x)$, diatomic ratio property | 113–117 | `sternCoeff_eq_fusc_succ`, `sternSeries`, `existsUnique_fusc_ratio` | [SternTriangle.lean](Papers/arxiv_2506_13375/SternTriangle.lean) |
| §1: $\nu(n)$, Eq. (`eq:u-alpha`) | 119–127 | `nu`, `sternMoment` | [SternTriangle.lean](Papers/arxiv_2506_13375/SternTriangle.lean) |
| §1: Prized Problem $G_n(x)$, $\omega(n)$ | 136–140 | `modSternPoly`, `modSternCoeff`, `omegaSeq` | [SternTriangle.lean](Papers/arxiv_2506_13375/SternTriangle.lean) |
| §1: Initial table $\omega(0), \dots, \omega(20)$ | 145–151 | `omegaInitialTable`, `omegaSeq_eq_omegaInitialTable` | [ConditionalTransferMatrix.lean](Papers/arxiv_2506_13375/ConditionalTransferMatrix.lean) |
| §2: $\deg$, $\mathrm{ldeg}$, $\mathrm{CT}_x$, P1, P2 | 166–180 | `constTerm`, `laurentDegree_eq_coe_iff`, `exists_laurentDegree_of_ne_zero`, `laurentLdeg`, `constTerm_mul_invert`, `constTerm_invert`, `constTerm_eq_zero_of_degree_lt_zero`, `constTerm_eq_zero_of_laurentLdeg_gt_zero` | [SternTriangle.lean](Papers/arxiv_2506_13375/SternTriangle.lean) |
| §2: Eq. (`res`), $\nu(n), \nu^{(1)}(n)$, $M$, $\sum \nu(n) x^n$ | 182–226 | `laurentLdeg_sternLaurent_shift`, `nu_succ_eq_constTerm`, `nuAux`, `nu_succ`, `nuAux_succ`, `gammaVec`, `nuTransMatrix`, `nuResolventMatrix`, `nuGenSeries_eq`, `nuAuxGenSeries_eq` | [SternTriangle.lean](Papers/arxiv_2506_13375/SternTriangle.lean) |
| §2: $\deg G_n(x) = 2^{n+1} - 2 + n$ | 232–235 | `natDegree_modSternPoly` | [SternTriangle.lean](Papers/arxiv_2506_13375/SternTriangle.lean) |
| §3: $K_n(u, x)$, $G_n(x) = K_n(x, x)$ | 243–247 | `auxKPoly`, `diagProduct_auxKPoly`, `auxKUX`, `auxKInvVX` | [ConditionalTransferMatrix.lean](Papers/arxiv_2506_13375/ConditionalTransferMatrix.lean) |
| §3: $K(\!(u)\!)(\!(x)\!)(\!(v)\!)$, Lemma `P-x,u` | 249–274 | `IteratedLaurent2`, `IteratedLaurent3`, `iterVarU`/`X`/`V`, `ctV`–`ctUVX`, `inv_one_sub_iterVarX_div_iterVarU`, `inv_one_sub_iterVarV_div_iterVarX`, `substUX`, `ctU3_mul_inv_eq_substUX`, `ctU3_powerSeries_mul_inv`, `ctV_mul_inv_eq_sum_support` | [ConditionalTransferMatrix.lean](Papers/arxiv_2506_13375/ConditionalTransferMatrix.lean) |
| §3: Lemma ($\omega(n)$ via $\mathrm{CT}_{u, v, x}$) | 276–287 | `omegaSeq_eq_ctUVX` | [ConditionalTransferMatrix.lean](Papers/arxiv_2506_13375/ConditionalTransferMatrix.lean) |
| §3: Proposition `Recurrence-Matrix-uv` ($\Phi_n, A$) | 289–353 | `phiState`, `transferMatrixA`, `ctUVX_phiState_add`, `ctUVX_phiState_add_real` | [ConditionalTransferMatrix.lean](Papers/arxiv_2506_13375/ConditionalTransferMatrix.lean) |
| §3: $\Psi_n$, $B$, Theorem `Recurrence-Matrix` & sharpness | 355–369 | `psiIdx`, `psiState`, `constTerm_psiState_two`, `transferMatrixB`, `invert_transferMatrixB`, `constTerm_psiState_add`, `constTerm_psiState_ne_at_boundary` | [SternTriangle.lean](Papers/arxiv_2506_13375/SternTriangle.lean), [ConditionalTransferMatrix.lean](Papers/arxiv_2506_13375/ConditionalTransferMatrix.lean) |
| §3: $\omega(10000) = \mathrm{CT}_x (B^{9986} \Psi_{14})_3$ | 370–374 | `omegaSeq_10000_eq_constTerm_psiState`, `omegaSeq_10000_eq_constTerm_transferMatrixB` | [ConditionalTransferMatrix.lean](Papers/arxiv_2506_13375/ConditionalTransferMatrix.lean) |
| §4.1: $(I - Bt)^{-1} \Psi_{14}$, $L(x, t)$, $H(x, t)$ | 382–418 | `ctXT`, `ctXT_eq_coeff_map_constTerm`, `transferMatrixBQ`, `resolventMatrixB`, `denomHPoly`, `denomHSeries`, `det_resolventMatrixB_eq`, `seriesH`, `polyLInt`, `polyL`, `inv_resolventMatrixB_mulVec_psiState14`, `inv_resolventMatrixB_mulVec_unitShiftVec14_two`, `natDegree_polyLInt_le`, `coeff_zero_polyLInt`, `coeff_polyLInt_one_eq_zero_of_abs_gt`, `coeff_polyLInt_eq_zero_of_abs_gt` | [RationalReduction.lean](Papers/arxiv_2506_13375/RationalReduction.lean) |
| §4.1: Bivariate CT, expansion, $H(x^{-1},t)=H(x,t)$, Eq. (`eq:omega`) | 421–449 | `constTerm_transferMatrixB_9986_eq_ctXT`, `coeffC`, `coeffC_eq_zero_of_gt`, `constTerm_transferMatrixB_9986_eq_expandedSum`, `hCoeff`, `invert_seriesH`, `invert_hCoeff`, `ctXT_T_neg`, `coeff_hCoeff_eq_zero_of_abs_gt`, `constTerm_hCoeff_mul_T_neg_eq_zero`, `coeff_hCoeff_self`, `constTerm_hCoeff_mul_T_neg_self`, `foldedCoeffA`, `constTerm_transferMatrixB_9986_eq_foldedSum`, `omegaSeq_10000_eq_foldedSum` | [RationalReduction.lean](Papers/arxiv_2506_13375/RationalReduction.lean), [PartialFractionExtraction.lean](Papers/arxiv_2506_13375/PartialFractionExtraction.lean) |
| §4.2: Eq. (`eq:X`) (repaired + Discrepancy 1) | 452–458 | `polyA`, `polyB`, `polyDelta`, `seriesX`, `seriesX_quad`, `eq_seriesX_of_quad`, `laurentX`, `seriesSqrtDelta`, `seriesS`, `laurentX_eq_quadratic_formula`, `erratum_eq_X_trailing_terms`, `erratum_eq_X_trailing_terms_nonvacuous` | [QuadraticSeries.lean](Papers/arxiv_2506_13375/QuadraticSeries.lean) |
| §4.2: Line 460 & Eq. (`eq:partial_fraction`) (repaired + Discrepancy 2) | 459–466 | `litDenom460`, `varX_sq_eq_litDenom460_mul_seriesH`, `erratum_H_line460_sign`, `erratum_H_line460_sign_nonvacuous`, `pfdC1`–`pfdC4`, `invXSubT`, `invOneSubTX`, `invXSubX`, `invOneSubXX`, `seriesH_partial_fraction` | [PartialFractionExtraction.lean](Papers/arxiv_2506_13375/PartialFractionExtraction.lean) |
| §4.2: Eq. (`eq:CT_result`), $U_j(t)$, $V_j(t)$ | 467–481 | `seriesU`, `seriesV`, `uCoeff`, `vCoeff`, `seriesU_eq_zpow_mul_zero`, `seriesV_eq_zpow_mul_zero`, `seriesU_zero_eq_div_seriesS`, `seriesV_zero_eq_rational`, `ctXSeries_T_mul_seriesH`, `ctXT_single_T_mul_seriesH_eq_coeff_seriesU_add_seriesV` | [QuadraticSeries.lean](Papers/arxiv_2506_13375/QuadraticSeries.lean), [PartialFractionExtraction.lean](Papers/arxiv_2506_13375/PartialFractionExtraction.lean) |
| §4.2: ODE & 14th-order P-recurrence for $u_{j,k}$ | 482–510 | `derivative_laurentX`, `derivative_seriesS_inv`, `polyF0`/`polyF1`/`polyF2`, `odeCoeffF0`/`odeCoeffF1`/`odeCoeffF2`, `seriesU_ode`, `pRecCoeff`, `pRecCoeff_zero_eq`, `pRecCoeff_one_eq`, `pRecCoeff_fourteen_eq`, `uCoeff_recurrence`, `pRecCoeff_zero_ne_zero`, `uCoeff_lt`, `uCoeff_lead`, `uCoeff_init_vanish`, `uCoeff_unique_of_recurrence`, `uCoeff_zero_zero`, `uCoeff_zero_one` | [QuadraticSeries.lean](Papers/arxiv_2506_13375/QuadraticSeries.lean), [PRecurrence.lean](Papers/arxiv_2506_13375/PRecurrence.lean) |
| §4.2: $V_0(t)$ expansion, recurrence & uniqueness (repaired + Discrepancy 3) | 511–515 | `vCoeff_lt_neg_one`, `vCoeff_neg_one`, `vCoeff_zero`, `vCoeff_recurrence`, `erratum_V0_starts_at_neg_one`, `vCoeff_unique`, `vCoeff_one`, `vCoeff_two` | [QuadraticSeries.lean](Papers/arxiv_2506_13375/QuadraticSeries.lean), [PartialFractionExtraction.lean](Papers/arxiv_2506_13375/PartialFractionExtraction.lean) |
| §4.2: Eq. (`eq:ij`) & folded UV sum (repaired + Discrepancy 4) | 518–524 | `ctT_shift_seriesV`, `ctXT_single_T_mul_seriesH_eq_uCoeff_add_vCoeff`, `erratum_eq_ij_sign`, `omegaSeq_10000_eq_foldedUVSum` | [PartialFractionExtraction.lean](Papers/arxiv_2506_13375/PartialFractionExtraction.lean) |
| §6: Generalized product & $u_3(n) = \mathrm{CT}_{x,y} F(x) F(y) F(x^{-1} y^{-1})$ | 536–544 | `genModSternLaurent`, `sternMoment_three_eq_bivar_constTerm` | [SternTriangle.lean](Papers/arxiv_2506_13375/SternTriangle.lean) |

## Formalization Notes

This file documents mathematical statement discrepancies found in the compiled LaTeX source
`stern_s_triangle6.tex` (`arXiv:2506.13375`, dated June 10, 2025)
during Lean 4 formalization. Each discrepancy is local and repairable: for every item below, a
formal counterexample refuting the literal source formula and a formal proof of the repaired
statement are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### Summary Table

| # | Source Location | Discrepancy | Formal Counterexample | Repaired Formalization |
| :--- | :--- | :--- | :--- | :--- |
| 1 | Section 4.2, `stern_s_triangle6.tex:454-455` (Eq. `eq:X`) | Extraneous trailing `+ 5t - 1` in numerator of $X(t)$ | `Papers.«arxiv-2506.13375».erratum_eq_X_trailing_terms` | `Papers.«arxiv-2506.13375».laurentX_eq_quadratic_formula` |
| 2 | Section 4.2, `stern_s_triangle6.tex:460` | Extraneous leading minus sign in factored formula for $H(x, t)$ | `Papers.«arxiv-2506.13375».erratum_H_line460_sign` | `Papers.«arxiv-2506.13375».varX_sq_eq_litDenom460_mul_seriesH` |
| 3 | Section 4.2, `stern_s_triangle6.tex:513` | Expansion of $V_0(t)$ written starting at $k \ge 0$, omitting $t^{-1}$ | `Papers.«arxiv-2506.13375».erratum_V0_starts_at_neg_one` | `Papers.«arxiv-2506.13375».vCoeff_neg_one`, `vCoeff_unique` |
| 4 | Section 4.2, `stern_s_triangle6.tex:509, 521` (Eq. `eq:ij`) | Missing minus signs on index $-9986+i$ and $+j$ in $u_{j, \cdot} + v_{\cdot}$ | `Papers.«arxiv-2506.13375».erratum_eq_ij_sign` | `Papers.«arxiv-2506.13375».ctXT_single_T_mul_seriesH_eq_uCoeff_add_vCoeff` |

---

### Detailed Notes

### 1. Extraneous trailing terms `+ 5t - 1` in Eq. (`eq:X`) (`stern_s_triangle6.tex:454-455`)

In Section 4.2 (`stern_s_triangle6.tex:454-455`), the quadratic power series $X(t) = t + 2 t^2 +
O(t^3)$ solving $A(t)(1 + X^2) + B(t) X = 0$ with $A(t) = t^3 - 3t^2 + t$ and $B(t) = 2t^3 - 6t^2 +
5t - 1$ is written as

$$X(t) = \frac{1 - 2t^3 + 6t^2 - 5t - \sqrt{12t^4 - 40t^3 + 33t^2 - 10t + 1} + 5t - 1}{2t(1 - 3t + t^2)}.$$

Because $-B(t) = 1 - 2t^3 + 6t^2 - 5t$, the trailing $+ 5t - 1$ appears to be leftover from an
intermediate edit and cancels the $1 - 5t$ terms of $-B(t)$, leaving $-2t^3 + 6t^2 - \sqrt{\Delta(t)}
= -1 + O(t)$. Dividing by $2A(t) = 2t + O(t^2)$ produces a Laurent series beginning with
$-\frac{1}{2} t^{-1}$ rather than $t + 2t^2 + O(t^3)$.

- **Counterexample**: `Papers.«arxiv-2506.13375».erratum_eq_X_trailing_terms` in
  [QuadraticSeries.lean](Papers/arxiv_2506_13375/QuadraticSeries.lean) proves that for any formal square root $W \in
  \mathbb{Q}(\!(t)\!)$ satisfying $W^2 = \Delta(t)$ and $[t^0] W = 1$, the literal formula `X_lit`
  satisfies $[t^{-1}] X_{\mathrm{lit}} = -1/2$, $X_{\mathrm{lit}} \ne X$, $X_{\mathrm{lit}} \notin
  \mathbb{Q}[\![t]\!]$, and $A X_{\mathrm{lit}}^2 + B X_{\mathrm{lit}} + A \ne 0$.
- **Repair**: Omitting the trailing $+ 5t - 1$ gives the true quadratic root
  $X(t) = (-B(t) - \sqrt{\Delta(t)}) / (2A(t))$ (`laurentX_eq_quadratic_formula`), matching
  $t + 2t^2 + 6t^3 + 21t^4 + O(t^5)$ (`seriesX_quad`, `eq_seriesX_of_quad`).

### 2. Sign in the factored formula for $H(x, t)$ (`stern_s_triangle6.tex:460`)

In Section 4.1 (`stern_s_triangle6.tex:416`), $H(x, t)$ is defined by

$$H(x, t) := -\frac{1}{(t/x - 1)(tx - 1)\big((t^3 - 3t^2 + t)x + (2t^3 - 6t^2 + 5t - 1) + (t^3 - 3t^2 + t)/x\big)},$$

which satisfies $H(x, 0) = 1$. Using $(x - t) = -x(t/x - 1)$ and $A(t)(x - X)(x - X^{-1}) =
x(A(t)x + B(t) + A(t)x^{-1})$, the minus sign in $x - t = -x(t/x - 1)$ absorbs the leading minus
sign in line 416, giving $+x^2$ in the numerator. However, `stern_s_triangle6.tex:460` retains the
leading minus sign:

$$H(x, t) = -\frac{x^2}{(x - t)(t^3 - 3t^2 + t)(x - X)(x - X^{-1})(tx - 1)}.$$

- **Counterexample**: `Papers.«arxiv-2506.13375».erratum_H_line460_sign` in
  [PartialFractionExtraction.lean](Papers/arxiv_2506_13375/PartialFractionExtraction.lean) proves that any series
  $H_{\mathrm{lit}} \in (\mathbb{Q}[x, x^{-1}])(\!(t)\!)$ satisfying
  $\mathrm{litDenom460} \cdot H_{\mathrm{lit}} = -x^2$ equals $-H(x, t)$, has $[t^0 x^0]
  H_{\mathrm{lit}} = -1 \ne 1 = [t^0 x^0] H(x, t)$, and satisfies $\mathrm{denom}(H) \cdot
  H_{\mathrm{lit}} = -1$.
- **Repair**: Changing the numerator to $+x^2$ (`varX_sq_eq_litDenom460_mul_seriesH`) reconciles line
  460 with both line 416 and the partial fraction decomposition in Eq. (`eq:partial_fraction`) at
  line 461 (`seriesH_partial_fraction`).

### 3. Polar term $v_{-1} t^{-1}$ omitted in the expansion of $V_0(t)$ (`stern_s_triangle6.tex:513`)

In Section 4.2 (`stern_s_triangle6.tex:474, 513`), $V_0(t)$ simplifies to

$$V_0(t) = \frac{1}{t(t^2 - 1)(t^3 - t^2 - 4t + 2)} = -\frac{1}{2} t^{-1} - 1 - \frac{11}{4} t - \frac{23}{4} t^2 + \cdots,$$

which has a simple pole at $t = 0$ with residue $v_{-1} = -1/2$, just as $U_0(t)$ begins at $t^{-1}$
(noted explicitly on line 482). Line 513 writes $V_0(t) = \sum_{k \ge 0} v_k t^k$, omitting the
$k = -1$ term (which is required as the initial value of the 5th-order linear recurrence referenced on
line 515).

- **Counterexample**: `Papers.«arxiv-2506.13375».erratum_V0_starts_at_neg_one` in
  [QuadraticSeries.lean](Papers/arxiv_2506_13375/QuadraticSeries.lean) proves `vCoeff (-1) = -1 / 2` and shows that
  `seriesV 0` does not lie in the image of `PowerSeries ℚ →+* LaurentSeries ℚ`.
- **Repair**: Writing $V_0(t) = \sum_{k \ge -1} v_k t^k$ (`vCoeff_lt_neg_one`, `vCoeff_neg_one`)
  provides the exact initial data needed for the 5th-order recurrence (`vCoeff_recurrence`) to
  uniquely determine all coefficients $v_k$ (`vCoeff_unique`), giving $v_0 = -1$, $v_1 = -11/4$,
  and $v_2 = -23/4$.

### 4. Index signs in Eq. (`eq:ij`) (`stern_s_triangle6.tex:509, 521`)

In Section 4.2 (`stern_s_triangle6.tex:509, 521`), after decomposing $\mathrm{CT}_x(x^j H(x, t)) =
U_j(t) + V_j(t)$ for $j \le 0$ and noting $V_j(t) = t^{-j} V_0(t)$, the paper extracts the $t^0$
coefficient of $t^{-9986 + i}(U_j(t) + V_j(t))$ and writes

$$\mathrm{CT}_{x, t}\, t^{-9986 + i} H(x, t) x^j = u_{j, -9986 + i} + v_{-9986 + i - j}.$$

Because $\mathrm{CT}_t(t^{-m} F(t)) = [t^m] F(t)$ (the sign of the exponent is negated when taking
the constant term), we instead have

$$\mathrm{CT}_t\big(t^{-9986 + i} U_j(t)\big) = [t^{9986 - i}] U_j(t) = u_{j, 9986 - i},$$

$$\mathrm{CT}_t\big(t^{-9986 + i} V_j(t)\big) = \mathrm{CT}_t\big(t^{-9986 + i - j} V_0(t)\big) = [t^{9986 - i + j}] V_0(t) = v_{9986 - i + j}.$$

Under the literal signs of Eq. (`eq:ij`), $u_{j, -9986 + i} = 0$ identically for all $0 \le i \le 4$
and $-9986 + i \le j \le 0$ (since $U_j$ starts at $t^{-j-1}$ and $-9986 + i < -j - 1$), whereas
$v_{-9986 + i - j}$ is nonzero only at $j = -9986 + i$ (and $j = -9985 + i$).

- **Counterexample**: `Papers.«arxiv-2506.13375».erratum_eq_ij_sign` in
  [PartialFractionExtraction.lean](Papers/arxiv_2506_13375/PartialFractionExtraction.lean) checks the valid summation index
  pair $(i, j) = (0, -9986)$ ($0 \in [0, 4]$, $-9986 \in [-9986, 0]$), proving that the true
  constant term $\mathrm{CT}_{x, t}[t^{-9986} x^{-9986} H(x, t)]$ equals $9987$ whereas the literal
  expression $u_{-9986, -9986} + v_0$ equals $-1$.
- **Repair**: Replacing the indices with $u_{j, 9986 - i} + v_{9986 - i + j}$
  (`ctXT_single_T_mul_seriesH_eq_uCoeff_add_vCoeff`) yields the exact identity for $\omega(10000)$
  (`omegaSeq_10000_eq_foldedUVSum`).
