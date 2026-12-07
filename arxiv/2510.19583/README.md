# Robust Rank Estimation for Noisy Matrices (`arXiv:2510.19583v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Subhrajyoty Roy, Abhik Ghosh, and Ayanendranath Basu, *"Robust Rank
Estimation for Noisy Matrices"*, `arXiv:2510.19583v1` (`stat.ME`, 2025). Theorem 2
(Section 4.1, `main.tex:287-307`) is refuted under i.i.d.
standard Gaussian pure noise by `Papers.arxiv_2510_19583.not_thm_rank_selection_consistency_zero`
and `Papers.arxiv_2510_19583.rank_selection_consistency_zero_refuted`, while all sound
definitions, intermediate identities, criterion/completion formulas, rank-one consistency
(Theorem 1), first-order B-robustness (Theorem 3), and rank breakdown-point results are
formalized under standard Lean axioms; see [Formalization Notes](#formalization-notes)
for details.

## Source & Attribution

- **Title**: *Robust Rank Estimation for Noisy Matrices*
- **Author(s)**: Subhrajyoty Roy, Abhik Ghosh, Ayanendranath Basu
- **Copyright**: Copyright © 2025 Subhrajyoty Roy, Abhik Ghosh, Ayanendranath Basu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.19583 (`arXiv:2510.19583v1`); arXiv stat.ME (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All modules build cleanly with zero `sorry`s strictly **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero imported external megatheorems and zero conjecture
axioms.

All sound definitions, intermediate identities, criterion comparisons, block-completion and
normalization formulas, rank-one selection consistency theorems, first-order B-robustness theorems,
and discrete rank breakdown-point theorems of `arXiv:2510.19583v1` are formalized on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers (`Matrix.CompactSVD`, `Matrix.Norms.Frobenius`,
`LinearMap.moorePenroseInverse`, `ProbabilityTheory.gaussianPDFReal`, `gaussianReal`,
`iIndepFun`, `HasLaw`). Theorem 2 (Section 4.1, `main.tex:287-307`)
is refuted under pure standard Gaussian noise (`rank_selection_consistency_zero_refuted`), and
additional compiled formula discrepancies are documented with verified counterexamples and repairs in
[Formalization Notes](#formalization-notes). Sections 5 and 6 numerical simulations and microarray PANCAN data experiments
(`main.tex:351-500`, `655-1155`) are empirical studies whose underlying linear-algebraic completion,
rescaling, and relative RMSE identities are formalized in `Criterion.lean`.

## Module Map

| Module | Sections / Contents | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2510_19583.lean` | Umbrella export | Re-exports all 11 submodules |
| `Defs.lean` | Sec. 1, Sec. 3: LSN model, DPD, DICMR, Gaussian integrals | `lsnMatrix`, `NoisyCompactSVD`, `dpdObjective`, `dpdPopulationObjective`, `bhhj_integrand_nonneg`, `dpdObjectiveZero`, `dicmr`, `dicmrNormal`, `dicmr_gaussianPDFReal_eq_dicmrNormal` |
| `Criterion.lean` | Sec. 2, Sec. 3, Sec. 6: Criteria, $\alpha \to 0$ limit, BHHJ-C, Moore–Penrose imputation | `penalizedCriterion`, `thresholdCriterion`, `gabrielGenInv`, `broRescaledPredictor`, `tendsto_dpdObjective_sub_self_gaussianPDFReal_zero`, `not_tendsto_dpdObjective_gaussianPDFReal_zero`, `dicmr_eq_avg_row_col_penalty`, `matrixMoorePenrose`, `imputedBlock22_eq_of_factor`, `columnRescale_columnNormalize`, `relativeRmse` |
| `ConsistencyOne.lean` | Sec. 4.1, App. A.1: Theorem 1 rank-1 selection consistency | `dicmr_zero_sub_dicmr_one`, `IsBoundedSymmDensity`, `tendsto_measureReal_abs_avg_rpow_sub_densityPowerIntegral`, `rank_selection_consistency_one`, `rank_selection_consistency_one_normal`, `rank_selection_consistency_one_of_consistent`, `exists_gaussian_rank_one_consistency_witness` |
| `Robustness.lean` | Sec. 4.2, App. A.3: Influence function, Theorem 3, breakdown point | `HasCriterionInfluence`, `IsFirstOrderBRobust`, `dicmrFunctional_eq_T1_T2`, `ModelDensityAssumptionsA`, `IntegralFiniteAssumption`, `dicmr_isFirstOrderBRobust`, `exists_gaussian_dicmr_B_robust_witness`, `rank_single_entry_perturbation_not_mem_boundary`, `exists_rank_one_two_three_single_entry_perturbations` |
| `ScaleMoments.lean` | Sec. 4.1, App. A.2: $A_\alpha^f, B_\alpha^f, t_\alpha$, Fig. 1 formula, Chebyshev bound | `dpdScaleFirstMoment_gaussianPDFReal`, `dpdScaleSecondMoment_gaussianPDFReal`, `dpdScaleSecondMoment_gaussianPDFReal_ne_printed`, `dicmrZeroThresholdRatio_gaussianPDFReal`, `dicmrZeroThresholdRatio_gaussianPDFReal_ne_line313`, `gaussianReal_zero_prob_gt_le`, `integral_sum_mul_pow_four_le` |
| `ConsistencyZeroScale.lean` | Sec. 4.1 / App. A.2 helper: Population scale objective & uniform convergence | `gaussRankZeroPopObj_one_lt`, `exists_gap_gaussRankZeroPopObj`, `gaussEmpObj`, `tendsto_unif_gaussEmpObj` |
| `ConsistencyZeroRate.lean` | Sec. 4.1 / App. A.2 helper: $(np)^{-5/12}$ scale rate & rank-1 consistency | `tendsto_rank_zero_box_scale_rate`, `tendsto_rank_one_box_scale_consistency` |
| `ConsistencyZeroConstruct.lean` | Sec. 4.1 / App. A.2 helper: Row-0 score pair $(u, v)$ & cubic/MVT bounds | `gauss_rpow_sub_ge_cubic`, `abs_gauss_shift_rpow_diff_sub_one_le`, `sum_gaussScoreW_mul_rowScoreUnitU_mul_rowZeroUnitV`, `prob_rowZeroEnergy_lt_half_le` |
| `ConsistencyZeroEnergy.lean` | Sec. 4.1 / App. A.2 helper: Fourth-moment & quadratic residual concentration | `integral_rowScoreY_pow_four_le`, `prob_sum_rowScoreY_pow_four_ge_le`, `prob_rowScoreEnergy_abs_diff_le`, `prob_exists_rowResidual_ge_le` |
| `ConsistencyZeroBounds.lean` | Sec. 4.1 / App. A.2 helper: Perturbation error decay & deterministic comparison | `basisCol_isOrthonormalCols`, `measurable_ae_copy_iid_gaussian`, `rankZeroPerturbErr`, `tendsto_zero_rankZeroPerturbErr`, `dicmrNormal_rank1_lt_rank0_of_good` |
| `ConsistencyZero.lean` | Sec. 4.1, App. A.2: Refutation of Theorem 2 and Gaussian witness | `dicmrZeroLowerBoundFormula_ge_half`, `rank_selection_consistency_zero_refuted`, `not_dicmrNormal_rank_zero_lower_bound`, `exists_gaussian_rank_zero_estimator_witness`, `not_thm_rank_selection_consistency_zero` |

## Formalization Notes

This document records verified discrepancies between the compiled source text
(`main.tex`, `arXiv:2510.19583v1`) of Subhrajyoty Roy, Abhik Ghosh,
and Ayanendranath Basu, *"Robust Rank Estimation for Noisy Matrices"*, and the faithful Lean 4
formalization in `Papers/arxiv-2510.19583/`. Every refutation and counterexample theorem below is
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s.

### 1. Theorem 2 (Section 4.1, `main.tex:287-307`, `311-315`, `555-620`, Figure 1)

- **Source claim**: For a pure-noise matrix ($\mathbf{L} = \mathbf{0}$) with $n/p \to c \in
  (0, \infty)$ and fixed $\alpha > 0$, Theorem 2 claims
  $$\lim P\bigl(\mathrm{DICMR}_\alpha(0) < \mathrm{DICMR}_\alpha(1)\bigr) \ge \frac{1}{2} +
  \frac{1}{2} \max\{0, 1 - t_\alpha^{-2}\} \ge \frac{1}{2},$$
  with normal specialization illustrated in Figure 1 (`correct_rank_prob_normal.pdf`).
- **Discrepancy**: In Appendix A.2 (`main.tex:567`), the data-dependent rank-1 minimizer
  $(\widehat{\lambda}_1, \widehat{\mathbf{u}}_1, \widehat{\mathbf{v}}_1)$ is treated as
  independent of the noise entries $X_{ij}$, replacing the fitted rank-1 matrix entry inside the
  expectation over $X_{ij}$ as if it were deterministic and leading to $\widehat{\lambda}_1 \to_P 0$
  without capturing the $O(\sqrt{n})$ aligned noise singular component.
- **Disproof and witness**: Under i.i.d. standard Gaussian noise with $\sigma_0^2 = (np)^{-1/2}$,
  whenever $\alpha > 0$, $c > 0$, and $1 < \alpha c$, aligning a rank-one candidate with the row-0
  score vector $\psi_\alpha(E_{0,\cdot})$ decreases the empirical DPD objective by
  $\frac{1 + \alpha}{2p} \frac{c_2(\alpha)}{c_1(\alpha)} + o_P(1/p)$, strictly outweighing the
  rank-1 DICMR penalty $\frac{1 + 1/c}{2p} \frac{c_2(\alpha)}{c_1(\alpha)} + o_P(1/p)$.
  Consequently $P(\mathrm{DICMR}_\alpha^\phi(0) < \mathrm{DICMR}_\alpha^\phi(1)) \to 0$,
  refuting the claimed lower bound ($\ge 1/2$):
  - `Papers.arxiv_2510_19583.not_thm_rank_selection_consistency_zero`
  - `Papers.arxiv_2510_19583.not_dicmrNormal_rank_zero_lower_bound`
  - `Papers.arxiv_2510_19583.rank_selection_consistency_zero_refuted`
  - `Papers.arxiv_2510_19583.exists_gaussian_rank_zero_estimator_witness` (joint non-vacuity
    witness constructing genuine $(np)^{3/8}$ / $[\sigma_0/2, 2\sigma_0]$ compact-box DPD minimizers on standard Gaussian product spaces)
  - `Papers.arxiv_2510_19583.dicmrZeroLowerBoundFormula_ge_half`
- **Downstream impact**: No subsequent theorem in `arXiv:2510.19583v1` depends on Theorem 2.

### 2. Gabriel Generalized Inverse Matrix Shape (`main.tex:133`)

- **Source text**: Section 2.2 (`main.tex:129`) forms $\mathbf{X}_{R_b, C_b^c}
  (\mathbf{X}_{R_b^c, C_b^c})^{(r), +} \mathbf{X}_{R_b^c, C_b}$, which requires the generalized
  inverse of an $n_1 \times p_1$ matrix to have dimensions $p_1 \times n_1$. Line 133 prints
  $\sum_{k=1}^r \widehat{\lambda}_{k,0}^{-1} \widehat{\mathbf{u}}_{k,0}
  \widehat{\mathbf{v}}_{k,0}^{\mathsf{T}} \in \mathbb{R}^{n_1 \times p_1}$ (`gabrielGenInvDisplay`)
  instead of its transpose $\sum_{k=1}^r \widehat{\lambda}_{k,0}^{-1} \widehat{\mathbf{v}}_{k,0}
  \widehat{\mathbf{u}}_{k,0}^{\mathsf{T}} \in \mathbb{R}^{p_1 \times n_1}$.
- **Repair and counterexample**: `Papers.arxiv_2510_19583.gabrielGenInv_eq_matrixMoorePenrose`
  establishes `gabrielGenInv D = matrixMoorePenrose D.eval`, while
  `Papers.arxiv_2510_19583.gabrielGenInvDisplay_ne_matrixMoorePenrose_two` gives an explicit
  $2 \times 2$ rank-1 SVD instance where `gabrielGenInvDisplay D ≠ matrixMoorePenrose D.eval`.

### 3. Uncentered $\alpha \to 0^+$ Gaussian DPD Objective Limit (Eq. (8), `main.tex:166`)

- **Source text**: Eq. (8) (Section 3, `main.tex:166`) writes
  $\lim_{\alpha \to 0} H_\alpha^{(r),\phi}(\boldsymbol{\theta}) =
  (2\sigma^2)^{-1} \frac{1}{np} \sum_{i,j} (X_{ij} - \sum_{k=1}^r \lambda_k u_{ki} v_{kj})^2$.
- **Discrepancy and repair**: For fixed $\boldsymbol{\theta}$ with $\sigma > 0$, the raw objective
  contains $\sigma^{-\alpha} (\int \phi^{1+\alpha} - (1 + 1/\alpha)\phi(0)^\alpha)$, which diverges
  to $-\infty$ as $\alpha \to 0^+$. Subtracting the $(\mathbf{U}, \boldsymbol{\lambda}, \mathbf{V},
  \mathbf{X})$-independent baseline $H_\alpha^{(r),\phi}(\boldsymbol{\theta};
  \widehat{\mathbf{L}}^{(r)})$ cancels the divergent constant and yields the quadratic Frobenius
  objective:
  - `Papers.arxiv_2510_19583.tendsto_dpdObjective_gaussianPDFReal_zero_atBot` and
    `Papers.arxiv_2510_19583.not_tendsto_dpdObjective_gaussianPDFReal_zero`
  - `Papers.arxiv_2510_19583.tendsto_dpdObjective_sub_self_gaussianPDFReal_zero`

### 4. DIC Penalty Exponent in Eq. (9) vs Table 1 (`main.tex:171` vs `main.tex:251`)

- **Source text**: Eq. (9) (Section 3, `main.tex:171`) writes exponent $3/2$ on
  $(1+\alpha)/(1+2\alpha)$ in $\mathrm{DIC}_\alpha(r)$ (`dicCriterion`), whereas Table 1
  (Section 3, `main.tex:251`) writes exponent $1 + r/2$
  (`dicTableCriterion`).
- **Verification**: They agree at $r = 1$ (`dicTableCriterion_one_eq_dicCriterion_one`) and differ
  strictly at $r = 2, \alpha = 1$ (`Papers.arxiv_2510_19583.dicCriterion_two_ne_dicTableCriterion_two`).

### 5. Sign Error in Second Scale Score Moment $B_\alpha^f$ (Eq. (18), `main.tex:305`)

- **Source text**: Eq. (18) (Section 4.1, `main.tex:305`) expands
  $\int (f(|x|) + |x| f'(|x|))^2 f^{\alpha-1}(|x|)\,dx$ with `- 2` before the cross-term integral
  $\int |x| f'(|x|) f^\alpha(|x|)\,dx$ (`dpdScaleSecondMomentPrinted`) instead of `+ 2`
  (`dpdScaleSecondMoment`).
- **Counterexample and evaluation**: For `gaussianPDFReal 0 1` and every $\alpha > -1$,
  `Papers.arxiv_2510_19583.dpdScaleSecondMoment_gaussianPDFReal` evaluates to
  $(2\pi)^{-\alpha/2}(1+\alpha)^{-5/2}(2+\alpha^2)$, while
  `Papers.arxiv_2510_19583.dpdScaleSecondMoment_gaussianPDFReal_ne_printed` proves strict
  inequality against `dpdScaleSecondMomentPrinted`.

### 6. Normal Specialization of $t_\alpha$ Denominator (`main.tex:313`)

- **Source text**: Line 313 displays the normal specialization of $t_\alpha$ with fraction
  $\frac{2 + \alpha^2}{(1 + \alpha)^{7/2}}$ (`dicmrZeroThresholdRatioLine313`), whereas substituting
  $C_{2\alpha}^\phi$, $C_\alpha^\phi$, $\|\phi\|_{1+\alpha}^{1+\alpha}$, $A_\alpha^\phi$, and
  (repaired) $B_\alpha^\phi$ into Eq. (16) gives denominator $(1 + \alpha)^{1/2} (1 + 2\alpha)^{3/2}$.
- **Counterexample and repair**: `Papers.arxiv_2510_19583.dicmrZeroThresholdRatio_gaussianPDFReal`
  proves the exact Gaussian formula for Eq. (16), and
  `Papers.arxiv_2510_19583.dicmrZeroThresholdRatio_gaussianPDFReal_ne_line313` proves it differs
  strictly from line 313 for all $\alpha > 0, c > 0$.

### 7. Attribution of the $1/(2t^2)$ Normal Tail Bound (`main.tex:605`)

- **Source text**: Appendix A.2 (`main.tex:605`) attributes the $1/(2t^2)$ upper bound on the
  one-sided normal tail probability $\mathbb{P}(Z > t\sqrt{v})$ to the Berry–Esseen inequality.
- **Formalization note**: For a centered Gaussian variable, $1/(2t^2)$ holds by symmetry around $0$
  and Chebyshev's inequality (`Papers.arxiv_2510_19583.gaussianReal_zero_prob_gt_le`).

### 8. Sign Error in $T_1(G)$ Bracket in Eq. (21) (`main.tex:626`)

- **Source text**: Line 625 writes `+` before the DICMR penalty $\frac{r(n+p)}{2np}
  \frac{C_{2\alpha}^f}{C_\alpha^f}$, while Eq. (21) (Appendix A.3, `main.tex:626`)
  writes `-` inside the bracket multiplying $T_1(G)$.
- **Counterexample and repair**: `Papers.arxiv_2510_19583.dicmrFunctional_eq_T1_T2` verifies the
  `+` decomposition, and `Papers.arxiv_2510_19583.dicmrFunctional_ne_paperEq20Display` refutes the
  `-` display for $n = p = r = 1$, $\alpha = 1$, $\sigma = 1$.

### 9. Omitted Factor $\alpha$ and Absolute Values in Eqs. (22)–(24) (`main.tex:641-646`)

- **Source text**: In Appendix A.3, Eq. (22) (`main.tex:641`) omits the factor $\alpha$ from
  differentiating $f^\alpha((x-\mu)/\sigma)$, Eqs. (23)–(24) (`main.tex:642-646`) omit absolute
  values around $(\partial_\epsilon \sigma)|_{\epsilon=0}$ and $(\partial_\epsilon \mu)|_{\epsilon=0}$
  inside upper bounds, and line 644 prints `= \leq`.
- **Formalization**: `Papers.arxiv_2510_19583.hasDerivAt_dicmrT2`,
  `Papers.arxiv_2510_19583.dicmrT2Deriv`, `Papers.arxiv_2510_19583.abs_dicmrT2Deriv_le`, and
  `Papers.arxiv_2510_19583.dicmr_isFirstOrderBRobust` supply the exact Leibniz derivative and
  quantitative absolute-value bounds.

### 10. Single-Entry Perturbation Rank Set for Rank-2 Matrices (`main.tex:349`)

- **Source text**: Section 4.2 (`main.tex:349`) states that modifying a single entry of a rank-$2$
  matrix can only change its rank to $1$ or $3$, omitting rank $2$.
- **Formalization and witness**: `Papers.arxiv_2510_19583.rank_single_entry_perturbation_not_mem_boundary`
  proves that for $\min(n,p) \ge 4$ and $\mathrm{rank}(A) = 2$, every single-entry perturbation $B$
  satisfies $\mathrm{rank}(B) \in \{1, 2, 3\}$ and avoids `rankBoundary n p = {0, min n p}`, while
  `Papers.arxiv_2510_19583.exists_rank_one_two_three_single_entry_perturbations` constructs an
  explicit $4 \times 4$ rank-$2$ witness attaining all three ranks $1, 2, 3$ (with $B_2 \ne A$).
