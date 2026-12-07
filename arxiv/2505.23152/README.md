# Provable Benefit of Random Permutations over Uniform Sampling in Stochastic Coordinate Descent

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Donghwa Kim, Jaewook Lee, and Chulhee Yun, *Provable Benefit of Random Permutations over Uniform Sampling in Stochastic Coordinate Descent* (`arXiv:2505.23152`, ICML 2025).

## Formalization Notes

All main results of `arXiv:2505.23152`—Lemma 1 (`lem:diagonalizable`), Theorem 1 (`thm:rcdlb`), Theorem 2 (`thm:rpcdub`), and Theorem 3 (`thm:rcdlbpi`)—hold as stated and are formalized verbatim. Four localized discrepancies in intermediate formulas and Appendix G were encountered during formalization and are recorded below together with formal witnesses and repaired proofs.

### 1. Non-asymptotic RCD lower bound for block-diagonal Hessians ($k < n$) and eigenvector orthonormality (Appendix G)

- **Source location**: `arXiv:2505.23152`, `secg.tex`, lines 6, 12–16, 66, and 84.
- **Note**: Line 66 states the uniform finite-iteration lower bound
  $$\frac{\mathbb{E}[\|x_T^{\mathrm{RCD}}\|^2]}{\|x_0\|^2} \ge \frac{1}{2}\left(1 - \frac{1}{n} + \frac{(1 - \sigma)^2}{n}\right)^T$$
  for $A \in \mathcal{A}_\sigma$. For a block-diagonal Hessian $A = \mathrm{diag}(\sigma I_k + (1 - \sigma)\mathbf{1}_k\mathbf{1}_k^\top, I_{n-k}) \in \mathcal{A}_\sigma$ with $2 \le k < n$, an initial vector $x_0$ supported on the last $n - k$ coordinates yields $\mathbb{E}[\|x_T^{\mathrm{RCD}}\|^2] / \|x_0\|^2 = (1 - 1/n)^T$, which is strictly smaller than the right-hand side for large $T$. In addition, lines 16 and 84 assume that eigenvectors of the non-symmetric $2 \times 2$ matrices $M_A^{\mathrm{RCD}}$ and $M_A^{\mathrm{RPCD}}$ form an orthonormal basis.
- **Formal counterexample**: `nonasymptotic_rcd_uniform_half_counterexample` (`GeneralAndNonAsymptotic.lean`) constructs $n = 3, k = 2, \sigma = 1/2$, $A = \mathrm{blockPiMatrix}\, 3\, 2\, (1/2) \in \mathcal{A}_{1/2}$ (unit-diagonal positive definite with $\lambda_{\min}(A) = 1/2$), $x_0 = (0, 0, 1)$, and $T = 6$, proving $\mathbb{E}[\|x_6^{\mathrm{RCD}}\|^2]/\|x_0\|^2 = (2/3)^6 < \frac{1}{2}(3/4)^6$.
- **Amended formalization**:
  - For $k = n$ (with arbitrary sign flips), `nonasymptotic_rcd_lower_bound_full` (`GeneralAndNonAsymptotic.lean`) proves the uniform lower bound with constant $1$ (stronger than $1/2$) directly from entrywise nonnegativity of $M_A^{\mathrm{RCD}}$, avoiding any eigenvector-orthonormality assumption.
  - For general $2 \le k \le n$, `nonasymptotic_rcd_lower_bound_block` and `nonasymptotic_rcd_block_prefactor_pos_ae` prove the finite-step lower bound with prefactor $(\sum_{i < k} x_0(i)^2)/\|x_0\|^2$, which is strictly positive for Lebesgue-almost every $x_0$.
  - For RPCD, `nonasymptotic_rpcd_upper_bound_rowSums` and `nonasymptotic_rpcd_upper_bound` (`GeneralAndNonAsymptotic.lean`, `RpcdUpperBound.lean`) prove the finite-epoch bound with factor $(1 + k) \le \sqrt{2(n^2 + 1)}$ for all $A \in \mathcal{A}_\sigma$ via $\|M_{A_k}^{\mathrm{RPCD}}\|_\infty$ without assuming orthonormal eigenvectors.
  - `nonasymptotic_rpcd_beats_rcd_full` and `nonasymptotic_rpcd_beats_rcd_ae` (`RpcdUpperBound.lean`) establish finite-epoch superiority of RPCD over RCD uniformly for $k = n$ and for Lebesgue-almost every $x_0$ across all $A \in \mathcal{A}_\sigma$.

### 2. Transposed $2 \times 2$ matrix representation $M_A^{\mathrm{RCD}}$ (Appendix B.3)

- **Source location**: `arXiv:2505.23152`, `secb.tex`, lines 1385, 1430–1445, and 1531–1534.
- **Note**: Lines 1380–1381 correctly compute
  $$\mathcal{M}_A^{\mathrm{RCD}}(I) = \frac{n - 1 + (1 - \sigma)^2}{n} I + \frac{(1 - \sigma)^2(n - 2)}{n} \mathbf{1}\mathbf{1}^\top, \qquad
  \mathcal{M}_A^{\mathrm{RCD}}(\mathbf{1}\mathbf{1}^\top) = \frac{\sigma^2}{n} I + \frac{\sigma^2(n - 2)}{n} \mathbf{1}\mathbf{1}^\top,$$
  so under the column-vector convention $M_A [a, b]^\top = [a', b']^\top$ (lines 1393–1401), the $(1, 2)$ entry is $\sigma^2/n$ and the $(2, 1)$ entry is $(1 - \sigma)^2(n - 2)/n$. The matrices displayed at lines 1385, 1430, and 1531 swap these two off-diagonal entries (giving the transpose).
- **Formal counterexample**: `rcdMat2x2_printed_ne_actual` (`RcdStrongLowerBound.lean`) evaluates both matrices on the unit-diagonal positive-definite Hessian $A = \mathrm{piMatrix}\, 3\, (1/3)$ acting on $[1, 0]^\top$, showing that the displayed matrix gives $\mathbf{1}\mathbf{1}^\top$-coefficient $1/27$ rather than $4/27$.
- **Amended formalization**: `rcdMat2x2`, `rcdOp_piMatrix_span`, `rcdOp_pow_one_piMatrix`, and `rcdMat2x2Printed_spectral_invariants` (`RcdStrongLowerBound.lean`) use the exact matrix representation and note that trace, determinant, and characteristic polynomial are invariant under transposition, leaving Theorem 3 (`thm:rcdlbpi`) unaffected.

### 3. Complementary permutation in the proof of Lemma 1 (Appendix A)

- **Source location**: `arXiv:2505.23152`, `seca.tex`, lines 47 and 56–61.
- **Note**: Line 47 defines the complementary permutation by value reversal $p'(i) = (n + 1) - p(i)$ and asserts $P' \Gamma_{P'} P'^\top = (P \Gamma_P P^\top)^\top$. Under the paper's convention $P e_j = e_{p(j)}$ (`sec2.tex:152`), the $(i, j)$ entry of $P \Gamma_P P^\top$ equals $a_{ij}$ iff $p^{-1}(i) \ge p^{-1}(j)$ (as used in `secb.tex:407`). Transposing $P \Gamma_P P^\top$ therefore requires reversing the update order (right reversal $p'(i) = p((n + 1) - i)$) rather than left reversal.
- **Formal counterexample**: `left_reversal_counterexample` (`Diagonalizability.lean`) witnesses $A = \mathrm{piMatrix}\, 3\, (1/2)$ (unit-diagonal positive definite) and the transposition $p = (0\ 1) \in S_3$, proving that $p_{\mathrm{left}}(i) = (n - 1) - p(i)$ satisfies neither $P_{\mathrm{left}} \Gamma_{P_{\mathrm{left}}} P_{\mathrm{left}}^\top = (P \Gamma_P P^\top)^\top$ nor $\widetilde{T}_{A, p_{\mathrm{left}}}^{\mathrm{RPCD}} = (\widetilde{T}_{A, p}^{\mathrm{RPCD}})^\top$.
- **Amended formalization**: `revPerm`, `rpcdPermMatrix_revPerm_gamma_transpose`, `tildeRpcdEpoch_revPerm`, and `rpcdOp_isDiagonalizable` (`Diagonalizability.lean`) use right reversal $p'(i) = p(\mathrm{rev}(i))$, establishing Lemma 1 (`lem:diagonalizable`) verbatim.

### 4. Extra normalization factor in the Appendix C verification script and $m = 3$ Sturm example

- **Source location**: `arXiv:2505.23152`, `secc.tex`, lines 67–69, 119, 129, 139, and 153–196.
- **Note**: In the SymPy listing, `tau(n, s)` (lines 67–69) already returns $T_1(n, \sigma)/(n(n-1))$ and $T_2(n, \sigma)/(n(n-1))$, while the loops for Cases 2–4 (lines 119, 129, 139) multiply `tau_k[m][i]` by `1 / (m * (m - 1))` a second time. Consequently, the worked $m = 3$ example at line 153 prints $-\frac{\sigma^6}{9} + \frac{2\sigma^5}{9} - \frac{\sigma^4}{9} - \frac{\sigma^2}{18} + \frac{\sigma}{9} + \frac{7}{36}$—which equals $\frac{1}{4} - \frac{T_2(3, \sigma)}{36}$—while labeling it $\frac{1}{4} - \frac{T_2(3, \sigma)}{6}$.
- **Formal counterexample**: `m3SeccPrintedPoly_ne_m3SturmPoly_zero` (`RpcdPolynomials.lean`) evaluates both expressions at $\sigma = 0$, proving that the printed polynomial equals $7/36$ whereas $\frac{1}{4} - \frac{T_2(3, 0)}{6} = -1/12$.
- **Amended formalization**: `m3SturmPoly` and `T2_m3_le_quarter_of_sturm` (`RpcdPolynomials.lean`) apply Sturm's theorem (`prop:sturm`) to the true polynomial $\frac{1}{4} - \frac{T_2(3, \sigma)}{6} = -\frac{2\sigma^6}{3} + \frac{4\sigma^5}{3} - \frac{2\sigma^4}{3} - \frac{\sigma^2}{3} + \frac{2\sigma}{3} - \frac{1}{12}$ on $[3/5, 1]$ (which likewise has $V_{3/5} = V_1 = 3$), and `T1_small_le_rcd`, `T2_small_le_rcd`, `T1_mid_le_quarter`, `T1_large_le_quarter`, and `T2_mid_large_le_quarter` formally verify all four Appendix C inequality families for the true normalized $T_i(m, \sigma)/(m(m-1))$.

## Source & Attribution

- **Title**: *Provable Benefit of Random Permutations over Uniform Sampling in Stochastic Coordinate Descent*
- **Author(s)**: Donghwa Kim, Jaewook Lee, Chulhee Yun
- **Copyright**: Copyright © 2025 Donghwa Kim, Jaewook Lee, Chulhee Yun (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2505.23152> (`arXiv:2505.23152v1`, ICML 2025 / arXiv math.OC 2025).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>, legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint (with the localized proof/formula adjustments documented in `## Formalization Notes`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled mathematical definitions, lemmas, propositions, theorems, conjectures, and theoretical appendices (Sections 2–4 and Appendices A, B, C, D, E, and G) are formalized in `namespace Papers.arxiv_2505_23152` and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

- **Main results proved unconditionally under standard Lean axioms**:
  - **Lemma 1 (`lem:diagonalizable`)**: `rcdOp_isDiagonalizable`, `rpcdOp_isDiagonalizable` (`Diagonalizability.lean`)
  - **Theorem 1 (`thm:rcdlb`)**: `rcd_lower_bound`, `rcd_lower_bound_quadObj` (`RcdLowerBound.lean`)
  - **Theorem 2 (`thm:rpcdub`)**: `rpcd_upper_bound`, `rpcd_upper_bound_quadObj` (`RpcdUpperBound.lean`)
  - **Theorem 3 (`thm:rcdlbpi`)**: `rcd_strong_lower_bound`, `rcd_strong_lower_bound_quadObj` (`RcdStrongLowerBound.lean`)
  - **Strict asymptotic & finite-epoch separation**: `rpcd_strictly_faster_than_rcd`, `nonasymptotic_rpcd_beats_rcd_full`, `nonasymptotic_rpcd_beats_rcd_ae` (`RpcdUpperBound.lean`)
  - **Conjecture 1 (`conj:general`)**: stated as `def rpcdGeneralConjecture : Prop` (`GeneralAndNonAsymptotic.lean`)
- **Out of scope**: Empirical plots and numerical experiments in Section 4.2 and Appendix F (`secf.tex`), as well as uncompiled commented draft material.
- **Discrepancies documented & repaired**: Four localized proof/formula discrepancies identified during formalization (none affecting Theorems 1–3 or Lemma 1) are documented with formal counterexamples and repaired proofs in `## Formalization Notes`.

## Module Map

| Module | Paper Sections & Main Declarations |
| --- | --- |
| `Papers/arxiv_2505_23152.lean` | Top-level entrypoint re-exporting all submodules |
| `Papers/arxiv_2505_23152/Defs.lean` | Section 2.1–2.3, 3.2: `quadObj`, `IsUnitDiag`, `scaledHessian`, `sigmaParam`, `rcdStepMatrix`, `gammaMatrix`, `rpcdEpochMatrix`, `rcdIterate`, `rpcdIterate`, `rcdExpNormSq`, `rpcdExpNormSq`, `rcdOp`, `rpcdOp`, `piMatrix`, `blockPiMatrix`, `hessianClassPI`, `hessianClass` |
| `Papers/arxiv_2505_23152/Operators.lean` | Section 2.2–2.3, 3.3: `cdStep_argmin_unique`, `rpcdEpochStep_eq_mulVec`, `rcdExpNormSq_hadamard_signFlip`, `rpcdExpNormSq_hadamard_signFlip`, `rcdExpQuad_eq`, `rpcdExpQuad_eq`, `rcdOp_eq_of_isUnitDiag`, `vec_rcdOp_eq`, `vec_rpcdOp_eq`, `quadObj_bounds_of_isUnitDiag` |
| `Papers/arxiv_2505_23152/Diagonalizability.lean` | Section 2.3, Appendix A, Appendix E.2: `tildeRcdOp`, `tildeRpcdOp`, `revPerm`, `left_reversal_counterexample`, `rcdOp_isDiagonalizable`, `rpcdOp_isDiagonalizable` (`lem:diagonalizable`), `tildeRpcdEpoch_eq_foldl_proj` (`eq:matrixamgm2`), `rcd_asymp_rate_exists` |
| `Papers/arxiv_2505_23152/RcdLowerBound.lean` | Section 3.1, Appendix B.1: `posSemidef_le_card_smul_diagPart` (`lem:diagineq`), `rcdHatOp_pow_le_rcdOp_pow` (`eq:rcdhat`), `rcd_lower_bound` (`thm:rcdlb`), `rcd_lower_bound_quadObj` |
| `Papers/arxiv_2505_23152/RpcdReduction.lean` | Appendix B.2 (`secb.tex:120-505`): `expected_perm_conj` (`lem:expectedperm`), `piGammaInv`, `piCMatrix` (`eq:cij`), `rpcdAlpha`–`rpcdDelta`, `rpcdMat2x2`, `rpcdMat2x2_nonneg` (`lem:taunonnegative`), `gelfand_formula` (`lem:gelfand`), `rpcd_perm_block_eq` (`lem:rpcdperm`), `rpcd_asymp_rate_exists_and_le_rowSums` |
| `Papers/arxiv_2505_23152/RpcdPolynomials.lean` | Appendix B.2 (`secb.tex:505-662, 975-985`), Appendix C: `alphaVal`–`T2Val`, `aCoeff`–`t2Coeff`, `one_add_div_pow_mono` (`lem:increasing`), `sturm_theorem` (`prop:sturm`), `T2_m3_le_quarter_of_sturm`, `m3SeccPrintedPoly_ne_m3SturmPoly_zero`, kernel-verified Bernstein bounds `T1_small_le_rcd`, `T2_small_le_rcd`, `T1_mid_le_quarter`, `T1_large_le_quarter`, `T2_mid_large_le_quarter` |
| `Papers/arxiv_2505_23152/RpcdSmallSigma.lean` | Appendix B.2 (`secb.tex:671-1038`), Appendix D: `T1Val_le_partial_sum` (`eq:t1ub`), `T2Val_le_partial_sum` (`eq:t2ub`), `choose_two_mul_div_pow_antitone` (`lem:binom`), `binom_partial_sum_le_pow` (`eq:binomlb`), `caseI_T1_bound`, `caseI_T2_bound`, `caseII_T1_bound`, `caseII_T2_bound`, `T1_fourth_order_bound`, `T2_fourth_order_bound` |
| `Papers/arxiv_2505_23152/RpcdLargeSigma.lean` | Appendix B.2 (`secb.tex:1039-1360`): `log_one_add_ge_div` (`lem:logineq1`), `log_one_add_div_ge` (`lem:logineq2`), `log_one_add_ge_sub_half_sq` (`lem:logineq3`), `maxEigPi_mul_sSum_sub_bounds` (`lem:gammaub1`), `rnSeq_sq_div_le_exp_neg_two`, `rpow_sub_rpow_le_exp_neg_four_log_two`, `div_pow_sub_inv_le_exp_neg_one`, `caseIII_T1_bound`, `caseIII_T2_bound` |
| `Papers/arxiv_2505_23152/RcdStrongLowerBound.lean` | Section 3.3, Appendix B.3: `rcdMat2x2`, `rcdMat2x2_printed_ne_actual`, `rcdBlockMat2x2`, `rcd_strong_lower_bound` (`thm:rcdlbpi`), `rcd_strong_lower_bound_quadObj`, `strict_gap_rcd_vs_rpcd_threshold` |
| `Papers/arxiv_2505_23152/GeneralAndNonAsymptotic.lean` | Section 4, Appendices E, G: `rpcdGeneralConjecture` (`conj:general`), `rpcdOp_almostPi_closed` (`lem:almostpi`), `krausMap_l2_opNorm_le`, `rpcdKronMat`, `rpcdKronMat_spectralRadius_le_l2_opNorm`, `rpcdKronMat_perronRoot_le_l2_opNorm`, `rpcdOp_eigenvalue_le_l2_opNorm` (`eq:normupperbound2`), `perron_frobenius_positive` (`lem:perronfrob`), `nonasymptotic_rcd_uniform_half_counterexample`, `nonasymptotic_rcd_lower_bound_full`, `nonasymptotic_rcd_lower_bound_block`, `nonasymptotic_rpcd_upper_bound_rowSums`, `intended_domain_nonvacuity` |
| `Papers/arxiv_2505_23152/RpcdUpperBound.lean` | Section 3.2–3.3, Appendix G: `rpcdMat2x2_rowSums_le_threshold`, `rpcdMat2x2_perronRoot_le_threshold`, `rpcd_upper_bound` (`thm:rpcdub`), `rpcd_upper_bound_quadObj`, `rpcd_strictly_faster_than_rcd`, `nonasymptotic_rpcd_upper_bound`, `nonasymptotic_rpcd_beats_rcd_full`, `nonasymptotic_rpcd_beats_rcd_ae` |
