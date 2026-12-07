# Sub-Poisson Distributions: Concentration Inequalities, Optimal Variance Proxies, and Closure Properties

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Missing Factor `1/2` in the Sparse Bernoulli Sub-Gaussian Asymptotic

- **Source location**: `Manuscript-Revision1-arxiv-journal-reference.tex` (`arXiv:2508.12103`, Revision 1, 16 July 2026), Section 7, Example 7.1, lines 984–987.
- **Note**: Immediately after quoting the exact Buldygin–Moskvichova formula
  $$\sigma_{\mathrm{SG}}^2(X) = \frac{\tfrac{1}{2} - p}{\log(1/p) + \log(1 - p)} \qquad \bigl(p \in (0, 1) \setminus \{\tfrac{1}{2}\}\bigr)$$
  for a $\mathrm{Bernoulli}(p)$ random variable $X$, the text states that $\sigma_{\mathrm{SG}}^2(X) \sim \frac{1}{\log(1/p)}$ as $p \to 0$. Under standard asymptotic equivalence ($f(p) \sim g(p) \iff f(p)/g(p) \to 1$), the leading constant is $\frac{1}{2}$ rather than $1$: as $p \to 0^+$, the numerator tends to $\frac{1}{2}$ while $\log(1 - p) / \log(1/p) \to 0$, so
  $$\frac{\sigma_{\mathrm{SG}}^2(X)}{1 / \log(1/p)} \longrightarrow \frac{1}{2} \neq 1, \qquad \sigma_{\mathrm{SG}}^2(X) \sim \frac{1}{2 \log(1/p)}.$$
  The qualitative conclusion of Example 7.1—that $\sigma_{\mathrm{SP}}^2(X) = p(1 - p) \sim p$ is an order of magnitude smaller than $\sigma_{\mathrm{SG}}^2(X)$ in sparse regimes—is unaffected.
- **Formalized counterexample**: In [Examples.lean](Papers/arxiv_2508_12103/Examples.lean), `Papers.arxiv_2508_12103.bernoulli_optSubGaussianVarProxy_toReal_not_tendsto_one` directly refutes the asymptotic equivalence $\sigma_{\mathrm{SG}}^2(X) \sim 1 / \log(1/p)$ on the canonical $\mathrm{Bernoulli}(p)$ family `Ber((1 : ℝ), 0, p)` as $p \to 0^+$, proving
  $$\neg\,\Bigl(\frac{\sigma_{\mathrm{SG}}^2(X)}{1 / \log(1/p)} \longrightarrow 1\Bigr)$$
  by showing via `Papers.arxiv_2508_12103.bernoulli_optSubGaussianVarProxy_toReal_sparse_ratio_tendsto` that the ratio converges to $1/2 \neq 1$. In addition, `Papers.arxiv_2508_12103.bernoulli_optSubGaussianVarProxy_sparse_counterexample` and `Papers.arxiv_2508_12103.bernoulli_optSubGaussianVarProxy_sparse_witness` provide a concrete numerical separation at $p = e^{-10} \in (0, 1)$, where $\sigma_{\mathrm{SG}}^2(X) < \frac{3}{5} \cdot \frac{1}{\log(1/p)}$.
- **Formalized statement**: For $X \sim \mathrm{Bernoulli}(p)$ with $p \in (0, 1)$,
  $$\lim_{p \to 0^+} \frac{\sigma_{\mathrm{SG}}^2(X)}{1 / \log(1/p)} = \frac{1}{2},$$
  i.e., $\sigma_{\mathrm{SG}}^2(X) \sim \frac{1}{2 \log(1/p)}$ as $p \to 0^+$. Both the exact formula (`bernoulli_optSubGaussianVarProxy_of_ne_half`) and this sharp sparse asymptotic (`bernoulli_optSubGaussianVarProxy_toReal_sparse_ratio_tendsto` and `bernoulli_optSubGaussianVarProxy_sparse_ratio_tendsto`) are proved in [Examples.lean](Papers/arxiv_2508_12103/Examples.lean).

## Source & Attribution

- **Title**: *Sub-Poisson distributions: Concentration inequalities, optimal variance proxies, and closure properties*
- **Author(s)**: Lasse Leskelä, Ian Välimaa
- **Copyright**: Copyright © 2026 Lasse Leskelä, Ian Välimaa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.12103 (`arXiv:2508.12103v3`, Revision 1, 16 July 2026); DOI: https://doi.org/10.1007/s13171-026-00444-x; *Sankhya A* (2026).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This directory formalizes the complete mathematical content of `arXiv:2508.12103` (Revision 1, `Manuscript-Revision1-arxiv-journal-reference.tex`, Sections 2–7 and Appendix A) in Lean 4 inside `namespace Papers.arxiv_2508_12103`.

- **Axioms**: Every theorem is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
- **Canonical carriers**: Random variables are modeled as real- or integer-valued measurable functions on arbitrary probability spaces `(Ω, P)` (`MeasureTheory.Measure Ω`, `[IsProbabilityMeasure P]`), using Mathlib's `ProbabilityTheory.mgf`, `ProbabilityTheory.variance`, `ProbabilityTheory.HasSubgaussianMGF`, `ProbabilityTheory.HasLaw`, and canonical distributions (`Ber((1 : ℝ), 0, p)`, `Bin(ℝ, n, p)`, `Po(ℝ, r)`, `gaussianReal`, `expMeasure`, `TauCeti.Probability.rademacherMeasure`, `TauCeti.Probability.skellamMeasure`), together with `ProbabilityTheory.bennettPhi`, `ProbabilityTheory.bennettRate`, `Real.lambertW`, and `ProbabilityTheory.psiOrliczNorm`.
- **Formalization notes**: One asymptotic constant discrepancy in Example 7.1 (`\label{exa:Bernoulli}`, sparse regime $p \to 0^+$) is documented with a verified counterexample and sharp limit in `## Formalization Notes`.

## Section-to-Module Map

| Source section / item | Lean module | Key declarations |
|---|---|---|
| Section 2 (`\label{sec:Definitions}`, Eqs. (2.1)–(2.3), Remark 2.1) | [Defs.lean](Papers/arxiv_2508_12103/Defs.lean) | `eMgf`, `leMgfOrder`, `HasUpperSubPoissonMGF`, `HasLowerSubPoissonMGF`, `HasSubPoissonMGF`, `IsUpperSubPoisson`, `IsLowerSubPoisson`, `IsSubPoisson`, `has*SubPoissonMGF_iff_leMgfOrder_poisson`, `ae_sub_le_of_eMgf_le_bennettPhi_nonpos` |
| Appendix A | [Defs.lean](Papers/arxiv_2508_12103/Defs.lean) | `bennettPhi_le_bennettPhi_abs`, `cosh_sub_one_le_bennettPhi_abs`, `bennettPhi_abs_le_two_mul_cosh_sub_one`, `sq_div_two_le_bennettPhi` |
| Section 3 (`\label{the:Chernoff}`, Eqs. (3.1)–(3.3)) | [Concentration.lean](Papers/arxiv_2508_12103/Concentration.lean) | `exp_neg_mul_bennettRate_eq`, `exp_neg_bennett_le_bernstein`, `exp_neg_bernstein_le_exp_min`, `Has*SubPoissonMGF.measureReal_*_ge_le_*`, `Has*SubPoissonMGF.measureReal_*_ge_eq_zero` |
| Section 4 (Eqs. (4.1)–(4.2)) | [Defs.lean](Papers/arxiv_2508_12103/Defs.lean), [VarianceProxy.lean](Papers/arxiv_2508_12103/VarianceProxy.lean) | `optUpperSubPoissonVarProxy`, `optLowerSubPoissonVarProxy`, `optSubPoissonVarProxy`, `opt*SubPoissonVarProxy_le_coe_iff`, `isLeast_has*SubPoissonMGF`, `memLp_two_of_has*SubPoissonMGF`, `ofReal_variance_le_opt*SubPoissonVarProxy`, `isConst_ae_tfae_subPoissonVarProxy` |
| Section 5 | [Closure.lean](Papers/arxiv_2508_12103/Closure.lean) | `opt*SubPoissonVarProxy_convex_comb_le`, `optSubPoissonVarProxy_const_mul_le`, `opt*SubPoissonVarProxy_sum_le`, `Is*SubPoisson.sum_of_iIndepFun`, `HasSubPoissonMGF.abs_sub_mean`, `optUpperSubPoissonVarProxy_abs_sub_mean_le` |
| Section 6.1 (`\label{the:SPBounded}` (i)–(v)) | [RelatedClasses.lean](Papers/arxiv_2508_12103/RelatedClasses.lean) | `optSubPoissonVarProxy_le_of_ae_mem_Icc`, `optSubPoissonVarProxy_le_integral_of_ae_mem_Icc_zero_one`, `optUpperSubPoissonVarProxy_le_lintegral_sq_of_ae_le_one`, `optSubPoissonVarProxy_le_integral_sq_of_ae_abs_le_one`, `opt*SubPoissonVarProxy_eq_integral_sq_of_ae_*`, `HasSubPoissonMGF.mul_of_indepFun_of_ae_abs_le_one`, `optSubPoissonVarProxy_mul_le_of_indepFun_of_ae_abs_le_one` |
| Section 6.2 (`\label{the:SubGaussianComparisonQualitative}`, Eqs. (6.1)–(6.3)) | [RelatedClasses.lean](Papers/arxiv_2508_12103/RelatedClasses.lean) | `Has*SubGaussianMGF`, `hasTwoSidedSubGaussianMGF_iff_hasSubgaussianMGF`, `opt*SubGaussianVarProxy`, `opt*SubPoissonVarProxy_le_opt*SubGaussianVarProxy`, `Is*SubGaussian.is*SubPoisson` |
| Section 6.3 | [OrliczBounds.lean](Papers/arxiv_2508_12103/OrliczBounds.lean) | `mul_lambertW_le_lambertW_mul`, `psiOrliczNorm_one_le_exp_div_lambertW`, `psiOrliczNorm_one_le_three_div_two_sqrt_lambertW`, `psiOrliczNorm_one_le_four_mul_min_inv_lambertW`, `IsSubPoisson.memOrliczPsi_one` |
| Section 7, Examples 7.1–7.4 (`\label{exa:Bernoulli}`, Scaled Rademacher) | [Examples.lean](Papers/arxiv_2508_12103/Examples.lean) | `bernoulli_opt*SubPoissonVarProxy`, `bernoulli_optSubGaussianVarProxy_of_ne_half`, `bernoulli_optSubGaussianVarProxy_toReal_sparse_ratio_tendsto`, `bernoulli_optSubGaussianVarProxy_toReal_not_tendsto_one`, `binomial_opt*SubPoissonVarProxy`, `rademacher_opt*SubPoissonVarProxy`, `rademacher_optSubGaussianVarProxy`, `scaledRademacher_opt*` |
| Section 7, Examples 7.5–7.9 | [UnboundedExamples.lean](Papers/arxiv_2508_12103/UnboundedExamples.lean) | `poisson_opt*`, `poisson_not_isTwoSidedSubGaussian`, `skellam_opt*`, `scaledSkellam_opt*`, `scaledSkellam_not_isSubPoisson_of_one_lt`, `gaussian_optSubGaussianVarProxy`, `gaussian_optUpperSubGaussianVarProxy`, `gaussian_optLowerSubGaussianVarProxy`, `gaussian_opt*SubPoissonVarProxy`, `exponential_opt*`, `exists_isSubPoisson_not_isSubPoisson_const_mul`, `exists_isSubPoisson_not_isTwoSidedSubGaussian`, `exists_isLowerSubPoisson_not_isUpperSubPoisson` |
| Umbrella re-export | [../arxiv-2508.12103.lean](Papers/arxiv_2508_12103/) | Re-exports all eight modules above |
