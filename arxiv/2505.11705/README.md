# Consistency of Bayes Factors for Linear Models (`arXiv:2505.11705v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Elías Moreno, J. J. Serrano-Pérez, and F. Torres-Ruiz, *Consistency of Bayes factors for linear models*, `arXiv:2505.11705v1` (*Rev. Real Acad. Cienc. Exactas Fis. Nat. Ser. A-Mat.* 119, 20 (2025)), inside `namespace Papers.arxiv_2505_11705` using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All sound definitions, constructions, asymptotic lemmas, posterior-probability identities, boundary inclusions/limits, and consistency/inconsistency regions from Sections 2–6 and Appendices A–C are proved on canonical linear-model, Gaussian, chi-squared, and incomplete-gamma carriers. Where formal verification identified discrepancies in the source text—including **refuted Theorem 1(i)** (Liang's scaled Bayes factor $B_{p0}^L$ is in fact null-consistent whenever $p_k / n_k \to 0$) and repaired pseudo-distance / Laplace boundaries—both explicit counterexamples/disproofs and repaired theorems are formalized and detailed in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Consistency of Bayes factors for linear models*
- **Author(s)**: Elías Moreno, J. J. Serrano-Pérez, F. Torres-Ruiz
- **Copyright**: Copyright © 2025 Elías Moreno, J. J. Serrano-Pérez, F. Torres-Ruiz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.11705 (`arXiv:2505.11705v1`); DOI: https://doi.org/10.1007/s13398-024-01685-x; Rev. Real Acad. Cienc. Exactas Fis. Nat. Ser. A-Mat. 119, 20 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Module Map

Root re-export module: [Papers/arxiv_2505_11705.lean](Papers/arxiv_2505_11705/)

| Module | Lines | Mathematical Content |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_2505_11705/Defs.lean) | 1,486 | Linear-model sampling laws (`linearModelLaw`, `nullModelLaw`), orthogonal projection matrices (`interceptProjMatrix`, `hatMatrix`), sufficient statistic `residualRatioStat`, all six mixture priors and nine Bayes factors (`bayesFactorIP`, `bayesFactorIPH`, `bayesFactorZS`, `bayesFactorFS`, `bayesFactorLiangUnscaled`, `bayesFactorLiang`, `bayesFactorCG`, `bayesFactorBayarri`, `bayesFactorRobust`), pseudo-distances (`paperPseudoDistance`, `noncentralityPseudoDistance`), Laplace formulas, consistency predicates, and proportional boundaries |
| [BoundariesAndPosterior.lean](Papers/arxiv_2505_11705/BoundariesAndPosterior.lean) | 1,489 | Section 5 posterior null probability (`posteriorProbNull` monotonicity and probability-limit transfer) and Section 6 proportional boundary properties: strict antitonicity of `boundaryIP`, `boundaryIPH`, `paperBoundaryZS`, `trueBoundaryZS`; non-antitonicity of `trueBoundaryBayarri`; $r \to 1^+$ and $r \to \infty$ limits; strict inclusions `trueInconsistencySetBayarri ⊂ inconsistencySetIP ⊂ inconsistencySetIPH ⊂ trueInconsistencySetZS`; quantitative separation lemmas at $r = 2, 5$ |
| [DeterministicLaplace.lean](Papers/arxiv_2505_11705/DeterministicLaplace.lean) | 783 | Antitonicity of all nine Bayes factors in $\mathcal{B}_{p0}$, integral identity for `bayesFactorIP`, closed-form $g$-prior integrals, Lemma 2(i) (`liangLowerBoundFormula_le_bayesFactorLiang`), Discrepancy 2 counterexample along $b = 1 - n^{-1}$ (`bayesFactorLiang_lt_liangLowerBoundFormula_nullScale`), and Lemma 2(ii) (`tendsto_bayesFactorBayarri_div_bayarriApproxFormula`) |
| [ResidualRatioBounds.lean](Papers/arxiv_2505_11705/ResidualRatioBounds.lean) | 788 | Canonical sequence product laws (`seqMeasure`, `nullSeqMeasure`), `canonicalDesignMatrix`, `canonicalBeta`, non-central/central $\chi^2$ projection laws (`hasLaw_norm_sq_designSubspace_orthogonal_linearModel`, `hasLaw_norm_sq_designSubspace_inf_linearModel_null`), sub-gamma tail bounds for `residualRatioStat` and $1 - \mathcal{B}_{p0}$ |
| [ResidualRatioAsymptotics.lean](Papers/arxiv_2505_11705/ResidualRatioAsymptotics.lean) | 926 | Tightness of $n_k (1 - \mathcal{B}_{p0})$ and $\mathcal{B}_{p0}^{-(n_k-1)/2}$ under $M_0$, Lemma 1 (`tendstoInMeasure_residualRatioStat_sublinear`, `tendstoInMeasure_residualRatioStat_proportional`) on `noncentralityPseudoDistance`, and Discrepancy 1 counterexamples (`discrepancy1_sublinear_counterexample`, `discrepancy1_proportional_counterexample`) |
| [SublinearBounds.lean](Papers/arxiv_2505_11705/SublinearBounds.lean) | 1,088 | Deterministic upper/lower bounds on all Bayes factors at null and alternative scales in the $p_k / n_k \to 0$ regime, plus class-$\mathcal{R}$ baseline bounds (`robustNullBaseline_le_bayesFactorRobust`, `bayesFactorRobust_le_rpow_mul_baseline`) |
| [SublinearNull.lean](Papers/arxiv_2505_11705/SublinearNull.lean) | 991 | Null-model consistency (`IsConsistentUnderNull`, `posteriorProbNull → 1`) for `FS`, `IPH`, `IP`, `Bayarri`, `ZS`, and `Liang` under $p_k / n_k \to 0$; Discrepancy 3 disproofs (`appendix_a2_null_rate_refuted`, `theorem1_part_i_refuted`) |
| [SublinearAlt.lean](Papers/arxiv_2505_11705/SublinearAlt.lean) | 834 | Theorem 1(ii) (`not_isConsistentUnderNull_bayesFactorRobust_classR`, `not_tendstoInProbToInfty_bayesFactorRobust_classR`), Corollary 1 (`corollary1_not_isConsistentUnderNull_bayesFactorCG`), and unscaled Liang boundedness (`not_tendstoInProbToInfty_bayesFactorLiangUnscaled`) under fixed/bounded $p_k \le C$; alternative-model consistency for all six Bayes factors; Theorem 1(iii) (`theorem1_part_iii_consistency`); and joint non-vacuity witness (`sublinearRegime_nonvacuity_witness`) |
| [ProportionalLaplaceCore.lean](Papers/arxiv_2505_11705/ProportionalLaplaceCore.lean) | 857 | Saddle-point / log-rate infrastructure for $b = 1$ ($n_k / p_k \to r > 1$): `bayesFactorFS` convergence to `0`, full `bayesFactorIPH` zero/infinity/drift dichotomies |
| [ProportionalLaplaceLimits.lean](Papers/arxiv_2505_11705/ProportionalLaplaceLimits.lean) | 1,050 | Deterministic Laplace limits for `bayesFactorIP`, `bayesFactorBayarri` (exact saddle-point dichotomy at `trueBoundaryBayarri`), and `bayesFactorZS` (exact minimax/Laplace dichotomy at `trueBoundaryZS`) in the proportional regime |
| [ProportionalRegime.lean](Papers/arxiv_2505_11705/ProportionalRegime.lean) | 1,201 | Theorem 2 (`theorem2_asymptoticb1`, parts i–v across `FS`, `IP`, `IPH`, `ZS`, `Bayarri` under $M_0$ and $M_p$), Discrepancies 4 & 5 separation counterexamples (`discrepancy4_zs_proportional_counterexample`, `discrepancy5_bayarri_proportional_counterexample`), boundary sensitivity at `boundaryIPH 2` (`iph_boundary_drift_counterexample`), and joint proportional non-vacuity witness (`proportionalRegime_nonvacuity_witness`) |

---

## Paper-to-Lean Correspondence

- **Section 2 (Normal Linear Models $M_0, M_p$)**: `linearModelLaw`, `nullModelLaw`, `designSubspace`, `interceptSubspace`, `hatMatrix`, `interceptProjMatrix`, `residualRatioStat`, `exists_beta_nullModelLaw_eq_linearModelLaw`.
- **Section 3 (Priors and Bayes Factors)**:
  - Section 3.1: `bayesFactorIP`, `intervalIntegrable_bayesFactorIP`, `bayesFactorIP_pos`.
  - Section 3.2 (Homoscedastic IP): `bayesFactorIPH`, `bayesFactorIPH_pos`.
  - Section 3.3.1–3.3.6: `gPriorZS` / `bayesFactorZS`, `bayesFactorFS`, `gPriorLiangUnscaled` / `bayesFactorLiangUnscaled`, `gPriorLiang` / `bayesFactorLiang`, `gPriorCG` / `bayesFactorCG`, `gPriorBayarri` / `bayesFactorBayarri`, `gPriorRobust` / `bayesFactorRobust`, together with normalization integrals (`integral_gPrior*`) and specialization identities (`bayesFactorRobust_eq_*`).
- **Section 4 (Asymptotics)**:
  - Lemma 1: `tendstoInMeasure_residualRatioStat_sublinear`, `tendstoInMeasure_residualRatioStat_proportional` (using `noncentralityPseudoDistance`, with `paperPseudoDistance` counterexamples `discrepancy1_sublinear_counterexample`, `discrepancy1_proportional_counterexample`).
  - Lemma 2 (Appendix A): `liangLowerBoundFormula_le_bayesFactorLiang`, `tendsto_bayesFactorBayarri_div_bayarriApproxFormula`, and null-scale failure `bayesFactorLiang_lt_liangLowerBoundFormula_nullScale`.
  - Theorem 1 (Appendix B):
    - Part (i) **refuted**: `isConsistentUnderNull_bayesFactorLiang_sublinear`, `appendix_a2_null_rate_refuted`, `theorem1_part_i_refuted`.
    - Part (ii) & Corollary 1 (fixed/bounded dimension $p_k \le C$): `not_isConsistentUnderNull_bayesFactorRobust_classR`, `not_tendstoInProbToInfty_bayesFactorRobust_classR`, `corollary1_not_isConsistentUnderNull_bayesFactorCG`, plus `not_tendstoInProbToInfty_bayesFactorLiangUnscaled`.
    - Part (iii) & Section 4.1 consistency: `isConsistentUnderNull_sublinear_nullModel` (all six under $p_k / n_k \to 0$), `isConsistentUnderAlt_bayesFactor{IP,IPH,Bayarri}_sublinear` ($p_k / n_k \to 0$), `isConsistentUnderAlt_bayesFactor{FS,ZS,Liang}_sublinear` ($p_k \log n_k / n_k \to 0$, covering all $p_k = O(n_k^b)$ with $0 \le b < 1$ via `isConsistentUnderAlt_FS_ZS_Liang_poly`), and `theorem1_part_iii_consistency`.
  - Theorem 2 (Appendix C): `theorem2_asymptoticb1` and per-Bayes-factor theorems `isConsistentUnderNull_bayesFactor*_proportional`, `isConsistentUnderAlt_bayesFactor*_proportional`, `theorem2_part_iv_FS_inconsistent`, plus `discrepancy4_zs_proportional_counterexample` and `discrepancy5_bayarri_proportional_counterexample`.
- **Section 5 (Posterior Model Probability & Figure 1, `Fig1.eps`–`Fig9.eps`)**: `posteriorProbNull`, `strictAntiOn_posteriorProbNull`, `posteriorProbNull_anti`, `tendstoInMeasure_posteriorProbNull_one_of_tendstoInMeasure_zero`, `tendstoInMeasure_posteriorProbNull_zero_of_tendstoInProbToInfty`, and posterior probability convergence clauses across `SublinearNull.lean`, `SublinearAlt.lean`, and `ProportionalRegime.lean`. (Figures `Fig1`–`Fig9` plot these curves $P^C(M_0 \mid \mathcal{B}_{p0})$ at illustrative finite $(p, n)$ values, which are monotone increasing in $\mathcal{B}_{p0}$ because `posteriorProbNull` is antitone in $B_{p0}^C$ and each $B_{p0}^C$ is antitone in $\mathcal{B}_{p0}$.)
- **Section 6 (Concluding Remarks & Figure 2, `Fig10.eps`–`Fig13.eps`)**: `strictAntiOn_{boundaryIP,boundaryIPH,paperBoundaryZS,trueBoundaryZS}`, `trueInconsistencySetBayarri_ssubset_inconsistencySetIP`, `inconsistencySetIP_ssubset_inconsistencySetIPH`, `inconsistencySetIPH_ssubset_trueInconsistencySetZS`, `tendsto_*_atTop`, `tendsto_*_nhdsGT_one`, `one_div_log_two_sub_one_mem_Ioo` ($\approx 0.4427$), `two_div_log_three_sub_one_mem_Ioo` ($\approx 0.8205$), `trueBoundaryBayarri_not_antitone`, and `tendsto_trueBoundaryBayarri_nhdsGT_one` (noting `Fig11` and `Fig13` depict the paper's unadjusted formulas `paperInconsistencySetBayarri` and `paperInconsistencySetZS`; the Bayarri et al. 2012 counterexample narrative referencing $B_{p0}^L$ is refuted).

---

## Verification

Verified on the target module graph using scoped commands:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2505_11705
lake exe axioms --module Papers.arxiv_2505_11705
```

## Formalization Notes

This document records mathematical statement discrepancies and formalization scope notes identified while formalizing:

- **Source**: Elías Moreno, J. J. Serrano-Pérez, F. Torres-Ruiz, *Consistency of Bayes factors for linear models*, `arXiv:2505.11705v1` (`Consistency_of_Bayes_factors_for_linear_models.tex`, published in *Rev. Real Acad. Cienc. Exactas Fis. Nat. Ser. A-Mat.* 119, 20 (2025), DOI `https://doi.org/10.1007/s13398-024-01685-x`).

Every counterexample, disproof, and repaired theorem below is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on genuine canonical linear-model probability spaces (`canonicalDesignMatrix`, `linearModelLaw`, `nullModelLaw`, `seqMeasure`, `nullSeqMeasure`) satisfying all standing hypotheses of Section 2.

---

### 1. Summary of Verified Discrepancies

| # | Source location (`arXiv:2505.11705v1`) | Issue summary | Resolution in Lean (`Papers.arxiv_2505_11705`) |
| :--- | :--- | :--- | :--- |
| 1 | Lemma 1 (`Consistency_of_Bayes_factors_for_linear_models.tex:479–482`) | Missing factor of `2` in $\delta_{p0}$ (writes $\frac{1}{2\sigma_p^2}$ instead of $\frac{1}{\sigma_p^2}$) | Literal `paperPseudoDistance` and exact `noncentralityPseudoDistance` both formalized; counterexamples `discrepancy1_sublinear_counterexample`, `discrepancy1_proportional_counterexample`; Lemma 1 and Theorems 1–2 proved on `noncentralityPseudoDistance` |
| 2 | Lemma 2(i) (`Consistency_of_Bayes_factors_for_linear_models.tex:524–531`, Appendix A, lines `731–774`) | Inequality fails along the null-scale rate $\mathcal{B}_{p0} = 1 - n^{-1}$ used in Appendix B | Fixed-$(p, b)$ lower bound proved (`liangLowerBoundFormula_le_bayesFactorLiang`); failure along $b = 1 - n^{-1}$ proved (`bayesFactorLiang_lt_liangLowerBoundFormula_nullScale`) |
| 3 | Theorem 1(i) (`555`), Section 6 (`665–673`), Appendix B (`811–829`), and Section 3.3.3 (`394`) | Falsely claims $B_{p0}^L$ is null-inconsistent (via $1 - \mathcal{B}_{p0} = O_{P_{M_0}}(n^{-2})$ at $p = 1$) and serves as a counterexample to Bayarri et al. (2012); Section 3.3.3 claims $B_{p0}^{\pi^L(g)} \to \infty$ in $[P_{M_0}]$ | Refuted under standard Lean axioms (`theorem1_part_i_refuted`, `appendix_a2_null_rate_refuted`, `isConsistentUnderNull_bayesFactorLiang_sublinear`); boundedness in probability for fixed/bounded $p_k \le C$ proved (`not_tendstoInProbToInfty_bayesFactorLiangUnscaled`, `not_tendstoInProbToInfty_bayesFactorRobust_classR`) |
| 4 | Theorem 2(iii) (`610–615`), Section 6 (`692`, `712–713`, `720`), `Fig13.eps`, Appendix C (`999–1026`) | $S^{ZS}$ boundary formula `paperBoundaryZS` differs from the true exponential saddle-point boundary `trueBoundaryZS` | Genuine-carrier separation counterexample (`discrepancy4_zs_proportional_counterexample`); Theorem 2(iii) and Section 6 properties proved for `trueBoundaryZS` / `trueInconsistencySetZS` |
| 5 | Theorem 2(v) (`620–625`), Section 6 (`712`, `720`, `725–727`), `Fig11.eps`, Appendix C (`1093–1141`) | $S^{B}$ boundary formula (`paperInconsistencySetBayarri`) replaces truncated $\gamma$ by $\Gamma$, giving wrong region, non-antitonicity, and $\lim_{r \to 1^+} \delta^B(r) = \infty$ | Genuine-carrier separation counterexample (`discrepancy5_bayarri_proportional_counterexample`); sharp boundary `trueBoundaryBayarri` proved for Theorem 2(v); Section 6 claims refuted (`trueBoundaryBayarri_not_antitone`, `tendsto_trueBoundaryBayarri_nhdsGT_one`, `trueInconsistencySetBayarri_ssubset_inconsistencySetIP`) |

---

### 2. Detailed Notes and Counterexamples

### Discrepancy 1: Factor of `1/2` in $\delta_{p0}$ (Lemma 1, `Consistency_of_Bayes_factors_for_linear_models.tex:479–482`)

In Lemma 1 (lines `479–482`), the paper defines the pseudo-distance between $M_p$ and $M_0$ as
$$
\delta_{p0} = \frac{1}{2\sigma_p^2} \frac{\boldsymbol{\beta}_{p+1}' \mathbf{X}' (\mathbf{H} - \frac{1}{n}\mathbf{1}_n\mathbf{1}_n') \mathbf{X} \boldsymbol{\beta}_{p+1}}{n}.
$$
Under $\mathbf{y} \sim N_n(\mathbf{X}\boldsymbol{\beta}_{p+1}, \sigma_p^2 \mathbf{I}_n)$, the quadratic form in the numerator of $1 - \mathcal{B}_{p0}$ has expectation $(p + \lambda)\sigma_p^2$ where the noncentrality parameter is $\lambda = \|\mathbf{P}_{\mathcal{C}(\mathbf{X}) \cap \mathbf{1}_n^\perp} \mathbf{X}\boldsymbol{\beta}_{p+1}\|_2^2 / \sigma_p^2$ (without a factor of `1/2`), whereas the denominator residual sum of squares concentrates around $(n - p - 1)\sigma_p^2$. Thus the ratio $\mathcal{B}_{p0}$ converges in probability to $(1 + \delta)^{-1}$ (for $p_k / n_k \to 0$) and $(1 - 1/r)(1 + \delta)^{-1}$ (for $n_k / p_k \to r > 1$) when $\delta = \lim_{n \to \infty} \lambda / n$, i.e. using `noncentralityPseudoDistance` $= 2 \cdot \mathrm{paperPseudoDistance}$ (`noncentralityPseudoDistance_eq_two_mul_paperPseudoDistance`).

- **Counterexamples**:
  - `Papers.arxiv_2505_11705.discrepancy1_sublinear_counterexample` (`ResidualRatioAsymptotics.lean:847`): $p = 1$, $n_k = k + 3$, canonical full-rank design `canonicalDesignMatrix`, $\sigma = 1$, $\boldsymbol{\beta}_k = (0, \sqrt{n_k})$. Here `paperPseudoDistance → 1/2`, yet `residualRatioStat → 1/2 ≠ (1 + 1/2)⁻¹ = 2/3` in probability.
  - `Papers.arxiv_2505_11705.discrepancy1_proportional_counterexample` (`ResidualRatioAsymptotics.lean:885`): $p_k = k + 2$, $n_k = 2(k + 2)$, where `paperPseudoDistance → 1/2`, yet `residualRatioStat → 1/4 ≠ (1 - 1/2)(1 + 1/2)⁻¹ = 1/3` in probability.
- **Repair**: Lemma 1 (`tendstoInMeasure_residualRatioStat_sublinear`, `tendstoInMeasure_residualRatioStat_proportional`) and all downstream results in Theorems 1(iii) and 2 are proved using `noncentralityPseudoDistance`.

### Discrepancy 2: Non-uniformity of Lemma 2(i) along the Null Scale (`Consistency_of_Bayes_factors_for_linear_models.tex:524–531`, Appendix A, lines `731–774`)

In Lemma 2(i) (lines `528–530`), the lower bound
$$
B_{p0}^L(\mathcal{B}_{p0}) \geq \frac{1}{2} n^{-(p+3)/2} \mathcal{B}_{p0}^{-(n-1)/2} \left(\frac{1-\mathcal{B}_{p0}}{2\mathcal{B}_{p0}}\right)^{-(p+1)/2} \Gamma\left(\frac{p+1}{2}\right)
$$
is derived in Appendix A (`758–767`) by taking a pointwise $n \to \infty$ limit of the $y$-integrand for fixed $\mathcal{B}_{p0}$. For any fixed $p$ and fixed $b \in (0, 1)$, the inequality holds for all sufficiently large $n$ (`Papers.arxiv_2505_11705.liangLowerBoundFormula_le_bayesFactorLiang`, `DeterministicLaplace.lean:382`; similarly Lemma 2(ii) holds pointwise for fixed $(p, b) \in \mathbb{N} \times (0, 1)$ in `tendsto_bayesFactorBayarri_div_bayarriApproxFormula`). However, Appendix B applies Lemma 2(i) to $1 - \mathcal{B}_{p0} \to 0$ under $M_0$, where the approximation fails because the dominant mass of the $y$-integral lies near $y \sim (1 - b)/(2b) = O(n^{-1})$ while $(y + 1/n)^{-(p+3)/2}$ is cut off at $1/n$.

- **Counterexample**: `Papers.arxiv_2505_11705.bayesFactorLiang_lt_liangLowerBoundFormula_nullScale` (`DeterministicLaplace.lean:411`) proves strictly that at $p = 3$ and $b_n = 1 - n^{-1}$, `bayesFactorLiang n 3 (1 - n⁻¹) < liangLowerBoundFormula n 3 (1 - n⁻¹)` for every $n \ge 4$.

### Discrepancy 3: Refutation of Theorem 1(i), Bayarri et al. (2012) Counterexample Claim, Appendix B Null Rate, and Unscaled Limit (`Consistency_of_Bayes_factors_for_linear_models.tex:394, 555, 665–673, 811–829`)

Theorem 1(i) (line `555`) states that $B_{p0}^L(\mathcal{B}_{p0})$ is inconsistent under the null model $M_0$ for any $p$, and Section 6 (`667–673`) concludes from this that $B_{p0}^L$ (which corresponds to $\pi^R(g \mid 1/2, n, 1/2)$) provides a counterexample to the consistency conditions (i)–(iv) of Bayarri et al. (2012). Appendix B (`821–829`) obtains this conclusion from two flawed ingredients: (a) applying Lemma 2(i) at the null scale $b \to 1$ (Discrepancy 2), and (b) asserting that $1 - \mathcal{B}_{p0}$ converges to `0` in probability $[P_{M_0}]$ at rate $O(n^{-2})$ when $p = 1$ (line `828–829`, also used at `876–877` for $\mathcal{R}$).

In fact:
1. Under $M_0$, for any fixed $p \ge 1$ (including $p = 1$), $1 - \mathcal{B}_{p0} = \frac{Q_W}{Q_W + Q_R}$ where $Q_W \sim \sigma_0^2 \chi^2_p$ and $Q_R \sim \sigma_0^2 \chi^2_{n-p-1}$, so $n(1 - \mathcal{B}_{p0}) \Rightarrow \chi^2_p$ and $n^2(1 - \mathcal{B}_{p0}) \to +\infty$ in probability (rather than staying $O_{P_{M_0}}(1)$).
2. For Liang's scaled prior $\pi^L(g \mid n) = \frac{1}{2n}(1 + g/n)^{-3/2}$, $B_{p0}^L$ **is** consistent under $M_0$ whenever $p_k / n_k \to 0$ (covering both fixed $p$ and growing $p_k = o(n_k)$), and $P(M_0 \mid \mathcal{B}_{p0}) \to 1$ in probability; hence $B_{p0}^L$ does not refute Bayarri et al. (2012)'s conditions.
3. In Section 3.3.3 (`Consistency_of_Bayes_factors_for_linear_models.tex:394`), the paper also states that for the unscaled prior $\pi^L(g) = \frac{1}{2}(1+g)^{-3/2}$, $B_{p0}^{\pi^L(g)}$ has limit in probability $+\infty$ under $M_0$. For any fixed or bounded dimension ($p_k \le C$), while $B_{p0}^{\pi^L(g)}$ is indeed null-inconsistent (bounded away from `0`), it remains tight (bounded in probability) under $M_0$ and does **not** converge to $+\infty$ in probability—and the same holds for bounded-$p$ ($p_k \le C$) under every prior in the subclass $\mathcal{R}$ and for $B_{p0}^{CG}$ (`not_tendstoInProbToInfty_bayesFactorLiangUnscaled`, `not_tendstoInProbToInfty_bayesFactorRobust_classR`, `not_tendstoInProbToInfty_bayesFactorCG`; when $p_k \to \infty$ with $p_k / n_k \to 0$, fixed-$(a,d)$ priors such as $B_{p0}^{CG}$ can recover null consistency).

- **Disproofs & Formalizations (standard Lean axioms)**:
  - `Papers.arxiv_2505_11705.isConsistentUnderNull_bayesFactorLiang_sublinear` (`SublinearNull.lean:476`): proves `IsConsistentUnderNull` for `bayesFactorLiang` whenever $p_k / n_k \to 0$ under `linearModelLaw` with null projection.
  - `Papers.arxiv_2505_11705.isConsistentUnderNull_bayesFactorLiang_sublinear_nullSeqMeasure` (`SublinearNull.lean:752`): specialization to `nullSeqMeasure`.
  - `Papers.arxiv_2505_11705.appendix_a2_null_rate_refuted` (`SublinearNull.lean:808`): at $p = 1$, $n_k = k + 3$, proves `TendstoInProbToInfty P (fun k ω ↦ (n_k : ℝ)^2 * (1 - residualRatioStat (X_k) (ω k))) atTop` and `¬ TendstoInMeasure ... 0`.
  - `Papers.arxiv_2505_11705.theorem1_part_i_refuted` (`SublinearNull.lean:907`): concrete genuine-carrier witnesses for both fixed $p = 1$ ($n_k = k + 3$) and growing $p_k = k + 2$ ($n_k = (k+2)^2$) showing null consistency of `bayesFactorLiang`, `posteriorProbNull → 1`, `¬ TendstoInProbToInfty`, and alignment with Bayarri et al. (2012) parameters $(a = 1/2, d = n_k, \rho = 1/2)$ satisfying $n_k \ge p + 1 + 2a$ and $\rho(d + n_k) \to \infty$. Joint standing-hypothesis non-vacuity is verified by `Papers.arxiv_2505_11705.sublinearRegime_nonvacuity_witness`.
  - `Papers.arxiv_2505_11705.not_tendstoInProbToInfty_bayesFactorLiangUnscaled` (`SublinearAlt.lean:210`), `not_tendstoInProbToInfty_bayesFactorRobust_classR` (`SublinearAlt.lean:117`), and `not_tendstoInProbToInfty_bayesFactorCG` (`SublinearAlt.lean:192`), each proved for fixed/bounded dimension $p_k \le C$ and $n_k \to \infty$.
- **Downstream Impact**: No numbered theorem, lemma, or corollary in the paper relies on Theorem 1(i): Corollary 1 (`574–582`) explicitly derives from Theorem 1(ii) (`class ℛ`) and is formalized in `Papers.arxiv_2505_11705.corollary1_not_isConsistentUnderNull_bayesFactorCG` (under bounded $p_k \le C$). Only the Section 6 narrative (`Consistency_of_Bayes_factors_for_linear_models.tex:665-673`) citing $B_{p0}^L$ as a counterexample to Bayarri et al. (2012) is omitted as a positive theorem.

### Discrepancy 4: Proportional Consistency Boundary $S^{ZS}$ (Theorem 2(iii), `Consistency_of_Bayes_factors_for_linear_models.tex:610–615`, `Fig13.eps`, Appendix C, lines `999–1026`)

In Theorem 2(iii), the paper describes the inconsistency set of $B_{p0}^{ZS}$ under $b = 1$ ($n_k / p_k \to r > 1$) as $S^{ZS}$ (`paperInconsistencySetZS`), bounded by $\delta_{\mathrm{paper}}^{ZS}(r) = (r e)^{1/(r-1)} (1 - 1/r) - 1$ (`paperBoundaryZS`). This formula originates in Appendix C (`999–1003`) from substituting an asymptotic expansion valid for fixed $p$ into the integral defining $B_{p0}^{ZS}$ while $p$ grows proportionally with $n$. Because $(1 + g)^{(n-p-1)/2} (1 + g \mathcal{B}_{p0})^{-(n-1)/2} e^{-n/(2g)}$ has a $p$-dependent exponent in both the rational factor and the exponential factor, the true exponential rate is governed by $\sup_{g > 0} \mathrm{laplaceExpZS}(r, \delta, g)$, where
$$
\mathrm{laplaceExpZS}(r, \delta, g) = (r - 1)\log(1 + g) - r \log\!\left(1 + g \frac{r - 1}{r(1 + \delta)}\right) - \frac{r}{g}.
$$
The true threshold `trueBoundaryZS` separates the inconsistency and consistency regions strictly (`isConsistentUnderNull_bayesFactorZS_proportional`, `isConsistentUnderAlt_bayesFactorZS_proportional`), and neither contains nor is contained in `paperBoundaryZS` across all $r > 1$:
- At $r = 2$: `trueBoundaryZS 2 < 3/2 ≤ paperBoundaryZS 2` (`e - 1 ≈ 1.718`).
- At $r = 5$: `paperBoundaryZS 5 < 54/100 < trueBoundaryZS 5`.

- **Counterexample**: `Papers.arxiv_2505_11705.discrepancy4_zs_proportional_counterexample` (`ProportionalRegime.lean:683`) constructs canonical linear-model sequences showing that `(2, 3/2) ∈ paperInconsistencySetZS` diverges in probability to `+∞` (`IsConsistentUnderAlt`, `posteriorProbNull → 0`), whereas `(5, 54/100) ∉ paperInconsistencySetZS` converges in probability to `0` (`IsConsistentUnderNull`, `posteriorProbNull → 1`).
- **Repair**: Theorem 2(iii) (`theorem2_asymptoticb1`) and the Section 6 inclusions/limits (`inconsistencySetIPH_ssubset_trueInconsistencySetZS`, `strictAntiOn_trueBoundaryZS`, `tendsto_trueBoundaryZS_nhdsGT_one_atTop`, `tendsto_trueBoundaryZS_atTop`) are proved for `trueBoundaryZS` / `trueInconsistencySetZS`.

### Discrepancy 5: Proportional Consistency Boundary $S^B$ and Section 6 Boundary Behavior (Theorem 2(v), `Consistency_of_Bayes_factors_for_linear_models.tex:620–625`, Section 6 `712, 720, 725–727`, `Fig11.eps`, Appendix C, lines `1093–1141`)

In Appendix C (`1097–1141`), the proof of Theorem 2(v) inserts Lemma 2(ii) (`bayarriApproxFormula`) into the proportional regime $n/p \to r > 1$ and replaces the lower incomplete gamma function $\gamma\bigl(\frac{p+1}{2}, \frac{1-\mathcal{B}_{p0}}{\mathcal{B}_{p0}} \frac{p+1}{2}\bigr)$ by the complete gamma function $\Gamma\bigl(\frac{p+1}{2}\bigr)$ together with Stirling's formula, obtaining $\bigl(\frac{r}{r-1}\bigr)^{r-1} \frac{(1+\delta)^r}{1+\delta r} e^{-1} \le 1$ (`paperInconsistencySetBayarri`). Two distinct failures occur:
1. **Non-uniformity of Lemma 2(ii) in the proportional regime (even when $c > 1$)**: Lemma 2(ii) was derived for fixed $p$ and $n \to \infty$ (Appendix A `790–795`) by approximating $(1 + ny)^{-(p+3)/2} \approx (ny)^{-(p+3)/2}$ and $(1 + \frac{b-1}{1+nyb})^{(n-1)/2} \approx \exp(-\frac{1-b}{2yb})$. In the proportional regime $n/p \to r$, near the lower integration endpoint $y \approx \frac{1}{p+1}$, we have $ny \approx r = O(1)$ rather than $ny \to \infty$, so Lemma 2(ii)'s fixed-$p$ integrand substitution fails even when $c > 1$ (e.g., at $(r, \delta) = (2, 1)$ where $c = 3$, and as $r \to 1^+$).
2. **Incomplete gamma truncation below the peak ($\delta < 1 - 2/r$)**: Under $\frac{1-\mathcal{B}_{p0}}{\mathcal{B}_{p0}} \to \frac{1 + \delta r}{r - 1}$, the ratio between the second and first arguments of $\gamma$ is $c = \frac{1 + \delta r}{r - 1}$, which satisfies $c < 1$ whenever $r > 2$ and $\delta < 1 - \frac{2}{r}$ (such as $(r, \delta) = (5, 18/100)$). On this domain the truncation point lies strictly below the peak $(p+1)/2$ of $t^{(p-1)/2} e^{-t}$, so replacing $\gamma$ by $\Gamma$ overestimates by an exponential factor.

Evaluating the true Laplace rate of the truncated integral on $g \in \bigl(\frac{1+n}{1+p}-1, \infty\bigr)$ directly (`ProportionalLaplaceLimits.lean`) shows that for $\delta < (r-1)/r$ the integrand attains its exponential maximum at the lower endpoint $g = r - 1$, yielding the exact sharp boundary
$$
\delta_{\mathrm{true}}^B(r) = \frac{(r - 1)^2}{r\left(r^{(r-1)/r} - 1\right)} - 1
$$
(`trueBoundaryBayarri`, `trueInconsistencySetBayarri`).

- **Counterexample**: `Papers.arxiv_2505_11705.discrepancy5_bayarri_proportional_counterexample` (`ProportionalRegime.lean:736`) proves on canonical linear-model sequences that `(2, 1) ∈ paperInconsistencySetBayarri` converges to `+∞` in probability (`IsConsistentUnderAlt`), whereas `(5, 18/100) ∉ paperInconsistencySetBayarri` converges to `0` in probability (`IsConsistentUnderNull`).
- **Consequences for Section 6 (`Consistency_of_Bayes_factors_for_linear_models.tex:712–727`, `Fig11.eps`)**:
  - Instead of $\lim_{r \to 1^+} \delta^B(r) = +\infty$ (line `720`, plotted in `Fig11.eps`), the true boundary satisfies $\lim_{r \to 1^+} \delta_{\mathrm{true}}^B(r) = 0$ (`Papers.arxiv_2505_11705.tendsto_trueBoundaryBayarri_nhdsGT_one`, `BoundariesAndPosterior.lean:1039`).
  - Rather than being decreasing and spreading far from the null for $r \approx 1$, `trueBoundaryBayarri` is not antitone (`Papers.arxiv_2505_11705.trueBoundaryBayarri_not_antitone`, `BoundariesAndPosterior.lean:800`), and satisfies the strict inclusion `trueInconsistencySetBayarri ⊂ inconsistencySetIP` (`Papers.arxiv_2505_11705.trueInconsistencySetBayarri_ssubset_inconsistencySetIP`, `BoundariesAndPosterior.lean:1258`) for all $r > 1$.

---

### 3. Formalization Notes on Scope and Boundary Sensitivity

- **Bounded-$p$ scope in Theorem 1(ii) and Corollary 1**: Appendix B (`831–878`) performs a fixed-$p$ Laplace evaluation for the class $\mathcal{R}$ (`ρ_n = d/(d+n)`). In Lean (`not_isConsistentUnderNull_bayesFactorRobust_classR`, `Papers.arxiv_2505_11705.corollary1_not_isConsistentUnderNull_bayesFactorCG`), null inconsistency and boundedness in probability are proved under bounded dimension $p_k \le C$ and $n_k \to \infty$ (since fixed finite $p$ is arbitrary, covering "for any $p$" in the sense of any fixed dimension).
- **Sublinear alternative consistency rate**: Under $M_p$ with $\delta_k \to \delta > 0$, `IP`, `IPH`, and `Bayarri` are proved consistent under the full condition $p_k / n_k \to 0$ (`SublinearAlt.lean:426–515`), while `FS`, `ZS`, and `Liang` are proved consistent under $p_k \log n_k / n_k \to 0$ (`SublinearAlt.lean:548–600`), which strictly encompasses every polynomial growth rate $p_k = O(n_k^b)$ with $0 \le b < 1$ (`isConsistentUnderAlt_FS_ZS_Liang_poly`, `SublinearAlt.lean:624`).
- **Extension to $\delta \ge 0$ in Theorem 2**: Theorem 2 (`591–593`) writes $\delta > 0$, while Section 6 (`726`) includes $\delta \ge 0$; the Lean theorems cover all $\delta \ge 0$ in the inconsistency regions (including $\delta = 0$).
- **Boundary points $\delta = \delta^C(r)$**: While Theorem 2 in the paper writes $\le 1$ in the definitions of $S^C$, behavior on the exact boundary $\delta = \delta^C(r)$ depends on sub-leading $o(1)$ perturbations of $\delta_k$. `Papers.arxiv_2505_11705.iph_boundary_drift_counterexample` (`ProportionalRegime.lean:921`) exhibits two canonical linear-model sequences converging to `boundaryIPH 2` at rate $O(p_k^{-1/4})$ whose `bayesFactorIPH` limits diverge to $+\infty$ and converge to `0` respectively. Theorem 2 therefore uses strict inequalities `δ < boundary r` (inconsistency) vs `boundary r < δ` (consistency).
