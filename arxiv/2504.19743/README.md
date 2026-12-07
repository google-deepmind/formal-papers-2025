# Generalized Hilbert Matrix Operators Acting on Weighted Sequence Spaces

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Generalized Hilbert matrix operators acting on weighted sequence spaces*
- **Author(s)**: Jianjun Jin
- **Copyright**: Copyright © 2026 Jianjun Jin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.19743 (`arXiv:2504.19743v5`, source file `GH-25-R-2-sub.tex`); Proc Edinb Math Soc (2), 69(3), 2026, pp. 1148-1167
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of Jianjun Jin's paper *"Generalized Hilbert matrix operators acting on weighted sequence spaces"* (`arXiv:2504.19743`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

For a positive finite Borel measure $\mu$ on $(0, 1)$ and parameters $\alpha, \beta > -1$ with $\beta - \alpha > -1$, the generalized Hilbert matrix operator $H_\mu^{\alpha, \beta}$ acts on sequences $a = \{a_m\}_{m=0}^\infty$ via

$$H_\mu^{\alpha, \beta}(a)(n) = \sum_{m=0}^\infty \int_{(0,1)} \frac{\Gamma(n + m + \beta + 1)}{\Gamma(m + \alpha + 1)\Gamma(n + \beta - \alpha + 1)} t^m (1 - t)^n a_m \, d\mu(t), \qquad n \in \mathbb{N}_0.$$

All definitions and theorems are stated on canonical `Mathlib` Banach sequence spaces (`lp`), real Gamma functions (`Real.Gamma`), Bochner/Lebesgue integrals on `(0, 1)` (`MeasureTheory`), and analytic functions on the open unit disk (`AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1)`), and are isolated inside `namespace Papers.arxiv_2504_19743`.

## Section-to-Module Mapping

| Paper Section / Result | Source Label | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| §1 Weighted sequence spaces $\ell_w^p, \ell_w^\infty$ | Lines 145–150 | `Papers/arxiv_2504_19743/WeightedSeq.lean` | `WeightedSeqLp`, `WeightedSeqLInfty`, `IsBoundedWeightedLpOp`, `IsBoundedWeightedLInftyOp` |
| §1 Classical Hilbert matrix specialization | Lines 121–122 | `Papers/arxiv_2504_19743/OperatorDefs.lean` | `athanasiouOp`, `classicalHilbertOp`, `athanasiouOp_volume` |
| §1 Theorem 1.2 / Remark 1.6 (Athanasiou's theorem) | `\label{ath}` | `Papers/arxiv_2504_19743/LInftyAndCorollaries.lean` | `athanasiouOp_bounded_lp_iff`, `norm_athanasiouOp_lp_eq`, `athanasiouOp_bounded_linfty_iff`, `norm_athanasiouOp_linfty_eq` |
| §1 Theorem 1.3 (Boundedness & norm on $\ell_{w_1}^p \to \ell_{w_2}^p$) | `\label{main}` | `Papers/arxiv_2504_19743/LpTheorem.lean` | `genHilbertOp_bounded_lp_iff`, `norm_genHilbertOp_lp_eq` |
| §1 Theorem 1.4 (Boundedness & norm on $\ell_{\overline{w}_1}^\infty \to \ell_{\overline{w}_2}^\infty$) | `\label{main-2}` | `Papers/arxiv_2504_19743/LInftyAndCorollaries.lean` | `genHilbertOp_bounded_linfty_iff`, `norm_genHilbertOp_linfty_eq` |
| §1 Corollary 1.5 (Specialization $\alpha = 0$ for $H_\mu^\beta$) | `\label{cor}` | `Papers/arxiv_2504_19743/LInftyAndCorollaries.lean` | `genHilbertOpBeta_bounded_lp_iff`, `norm_genHilbertOpBeta_lp_eq`, `genHilbertOpBeta_bounded_linfty_iff`, `norm_genHilbertOpBeta_linfty_eq` |
| §2 Lemma 2.1 (Binomial / Pochhammer kernel identities) | `\label{l-1}` | `Papers/arxiv_2504_19743/KernelLemmas.lean` | `genHilbertKernel_eq_choose_left`, `genHilbertKernel_eq_choose_right` |
| §2 Lemma 2.2 (Generating series identities) | `\label{l-2}` | `Papers/arxiv_2504_19743/KernelLemmas.lean` | `hasSum_genHilbertKernel_mul_pochhammer_left`, `hasSum_genHilbertKernel_mul_pochhammer_right` |
| §2 Lemma 2.3 (Exponential bound on $[0, 1)$) | `\label{l-5}` | `Papers/arxiv_2504_19743/KernelLemmas.lean` | `exp_neg_mul_div_one_sub_le` |
| §2 Lemma 2.4 (Gamma-integral representation of $y^{-z}$) | `\label{l-4}` | `Papers/arxiv_2504_19743/KernelLemmas.lean` | `rpow_neg_eq_inv_Gamma_mul_integral` |
| §2 Lemma 2.5 (Constantine's Pochhammer inequalities) | `\label{l-3}` | `Papers/arxiv_2504_19743/KernelLemmas.lean` | `pochhammerReal_le_of_neg`, `pochhammerReal_le_of_nonneg` |
| §2 Lemma 2.6 (Tail concentration of $(n + \beta + 1)^{-1 - p\varepsilon}$) | `\label{l-6}` | `Papers/arxiv_2504_19743/KernelLemmas.lean` | `exists_eps_tail_rpow_series_ge` |
| §3 Proposition 3.1 (Sufficiency & upper norm bound in $\ell^p$) | `\label{i}` | `Papers/arxiv_2504_19743/LpBoundedness.lean` | `isBoundedWeightedLpOp_genHilbertOp`, `norm_genHilbertOp_le_constMeasLpReal` |
| §3 Claim 3.3 (Asymptotic lower bound for test sequence) | `\label{cla}` | `Papers/arxiv_2504_19743/LpLowerBound.lean` | `testSeqLp`, `memWeightedSeqLp_testSeqLp`, `claim_lower_bound_majorantIntegral` |
| §3 Proposition 3.2 (Necessity & lower norm bound in $\ell^p$) | `\label{ii}` | `Papers/arxiv_2504_19743/LpTheorem.lean` | `constMeasLp_lt_top_and_le_norm_of_bounded` |
| §5 Theorem 5.1 (Dirichlet-type spaces $\mathcal{D}_{1 - \beta}$, $\mathcal{D}$, and $H^2$) | Lines 585–594 | `Papers/arxiv_2504_19743/DirichletSpaces.lean` | `DirichletTypeSpace`, `DirichletSpace`, `HardySpaceH2`, `dirichletGenHilbertOp_bounded_iff`, `norm_dirichletSpace_genHilbertOp_one_eq`, `norm_hardySpaceH2_genHilbertOp_zero_eq` |
