# Gaussian and non-Gaussian fluctuations in mean field stable matchings (`arXiv:2510.22701v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Gaussian and non-Gaussian fluctuations in mean field stable matchings*
- **Author(s)**: Daniel Ahlberg, Maria Deijfen, Tiffany Y. Y. Lo
- **Copyright**: Copyright © 2026 Daniel Ahlberg, Maria Deijfen, Tiffany Y. Y. Lo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.22701 (`arXiv:2510.22701v2`); arXiv math.PR
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes all mathematical definitions, lemmas, propositions, theorems, corollaries, remarks, and benchmark density/scale examples in `matching_rev_11092026.tex` (`arXiv:2510.22701v2`), placed inside `namespace Papers.arxiv_2510_22701` and proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external megatheorems.

- **All three fluctuation regimes and Subsection 1.2 scale transfers**: Formalizes general-density typical cost (`Theorem 1.1`, $d > 0$), mean and LLN (`Theorem 1.2`, $d > 1$), super-critical CLT (`Theorem 1.3`, $d > 2$), sub-critical Weibull$(d)$ non-Gaussian and non-stable fluctuations (`Theorem 1.4`, $1 < d < 2$, explicit limit $\xi_d$), critical Weibull$(2)$ $\log n$ variance and Gaussian CLT (`Theorem 1.5`, $d = 2$), and all Subsection 1.2 scale-parameter ($a > 0$) transfers (including scaled Weibull Theorems 1.4 and 1.5).
- **Sharpness companions for Section 3**: Formalizes both `Lemma 3.2` and `Proposition 3.3` directly as stated in `arXiv:2510.22701v2`, along with sharpness theorems in `ExpTailBounds.lean` and `VarianceProxyCounterexample.lean` showing necessity of $a \le (n - k + 1)^{1/6}$ in `Lemma 3.2` and the additive $\mathbb{E} V_{n,k}$ error term in `Proposition 3.3`.
- **Figures**: The source archive contains two numerical illustration PDFs (`gamma_d.pdf`, plotting the variance constant $\gamma(d)$ for $d > 2$, and `sm_dlessthan1.pdf`, plotting simulated normalized total costs for $d < 1$). Both are illustrative numerical plots rather than diagram-defined mathematical statements; the analytic formula and positivity of $\gamma(d)$ for $d > 2$ (along with the typical matched edge cost limit for all $d > 0$ in `Theorem 1.1` / `Theorem 2.1`) are formalized directly, while total-cost asymptotics for $0 < d < 1$ remain open in Subsection 1.4 of the paper.

## Reusable `PaperLib` Module Added

- `PaperLib/Probability/CentralLimitTheorem/McLeishOptional.lean` (`ProbabilityTheory.tendstoInDistribution_sum_Icc_one_of_optionalQuadVar`): McLeish's (1974) Theorem 2.3 martingale central limit theorem under the optional quadratic variation condition and uniform integrability of the maximal increment, proved under standard Lean axioms.

## Module Map (`Papers/arxiv_2510_22701/`)

- `Papers/arxiv_2510_22701.lean`: Umbrella module re-exporting all 33 leaf modules below.
- `Defs.lean`: Complete bipartite graph $K_{n,n}$, stable matchings, greedy edge selection, matched costs $W_k$, total cost $C_n$, typical limit law, pseudo-dimension-$d$ and CDF-rate density conditions (unit-scale and $a$-rescaled), exponential resampling space, cheap/bulk/expensive decomposition $(W_{n,1}, W_{n,2}, W_{n,3})$, martingale differences $\widehat{\Delta}_{n,k}$, variance proxy $V_{n,k}$, incomplete beta function $I_a(t)$, variance constant $\gamma(d)$, and quantile coupling space.
- `StableMatching.lean`: Equivalence with `SimpleGraph.Subgraph.IsPerfectMatching`, greedy existence and uniqueness of the stable matching, measurability, invariance under strictly increasing transforms, exchangeability, and typical-limit moment formulas.
- `ExpConcentration.lean`: Exponential greedy increment laws, independence, resampling symmetries, and `Lemma 3.7` (uncentered Gamma-domination moment bounds for $Y_k$).
- `ExpTailBounds.lean`: MGF bounds, `Lemma 3.2` (`measureReal_abs_expMatchedCost_sub_ge_le` for $0 \le a \le (n - k + 1)^{1/6}$), high-probability concentration bound for $\mathcal{A}_{n,k}^c$, and sharpness theorem `not_exists_const_unreverted_lemma_3_2` showing necessity of $a \le (n - k + 1)^{1/6}$.
- `IncompleteBeta.lean`: Exact mean formulas for $Y_k$, incomplete beta identities, positivity of $\gamma(d)$, `Lemma 3.4` ($\Xi_k$ upper and two-sided integral bounds), and `Lemma 3.5` ($V_{n,k}$ moment bounds).
- `BulkVarianceProxy.lean`: `Lemma 7.1` and `Lemma 4.7` (Riemann-sum convergence for the incomplete beta integral and bulk variance proxy asymptotics $\sum_{k=\lambda_n}^{m_n} \mathbb{E} V_{n,k} / n^{1 - 2/d} \to \gamma(d)$ for $d > 2$).
- `BulkVarianceProxyCrit.lean`: Critical $d = 2$ cases of `Lemma 7.1` and `Lemma 4.7` ($\sum_{k=\lambda_n}^{m_n} \mathbb{E} V_{n,k} / \log n \to 1/9$).
- `EfronSteinResampling.lean`: Efron–Stein variance inequality on the exponential resampling space.
- `VarianceProxyResampling.lean`: Uncentered proxy companion $\widetilde{V}_{n,k}$ and resampling decomposition for `Proposition 3.3`.
- `VarianceProxyApprox.lean`: `Proposition 3.3` (`exists_tendsto_zero_abs_martingaleDiff_sub_le`, `exists_tendsto_zero_martingaleDiff_sq_approx`, `exists_tendsto_zero_martingaleDiff_sq_indicator_approx`, `exists_tendsto_zero_abs_integral_indicator_martingaleDiff_sq_sub_le`).
- `VarianceProxyCounterexample.lean`: Sharpness bounds (`not_ae_indicator_concEvent_martingaleDiff_sq_le_mul_varianceProxy`, `not_exists_tendsto_zero_ae_martingaleDiff_sq_le_one_add_mul_varianceProxy`) demonstrating necessity of the additive $\mathbb{E} V_{n,k}$ error term in `Proposition 3.3`.
- `MartingaleDecomp.lean`: Filtration $(\mathcal{F}_k)$, conditional expectation representation of $\widehat{\Delta}_{n,k}$, and bulk variance sum identity.
- `MartingaleDiffBounds.lean`: `Lemma 3.1` (general $r$-th moment bound for resampled bulk cost increments) and `Lemma 3.6` (general $r$-th moment bound on $\widehat{\Delta}_{n,k}$).
- `WeibullGreedyLaw.lean`: Exponential memoryless greedy recursion and exact distributional identity for $\mathrm{Weibull}(d, 1)$ matched costs via partial sums of independent exponentials.
- `WeibullTypicalDist.lean`: Typical matched edge cost distributional convergence (`Theorem 2.1` distribution part).
- `WeibullTypicalMoments.lean`: `Theorem 2.1` ($L^p$ and moment convergence for $\mathrm{Weibull}(d, 1)$) and `Corollary 2.2` (mean total cost asymptotics).
- `WeibullTailVariance.lean`: Three-part decomposition $C_n = W_{n,1} + W_{n,2} + W_{n,3}$, `Lemma 4.3` (cheap-edge variance bound $\mathrm{Var}(W_{n,1}) = o(n^{1-2/d})$), global expensive-edge variance bound, positive association of $(W_k)$, and Cauchy–Schwarz variance transfer.
- `WeibullExpensiveVariance.lean`: `Lemma 4.5` (single expensive edge variance decay $\mathrm{Var}(\widetilde{Y}_{n-r+1}) \le C r^{-1-2/d}$ for $1 \le r \le n/3$) and sharp `Lemma 4.4` (three-regime upper bounds on $\mathrm{Var}(W_{n,3})$ for $1 < d < 2$, $d = 2$, and $d > 2$).
- `WeibullVariance.lean`: `Lemma 4.2` (three-regime bulk variance upper bound), Remark on $\mathrm{Var}(W_{n,2}) \to 0$ for $1 < d < 2$, `Lemma 4.6` for $d > 2$, and `Proposition 4.1(iii)` (total variance asymptotics for $d > 2$, plus $O((\log n)^{8(1-1/d)})$ upper bound for $1 < d \le 2$).
- `WeibullCritVariance.lean`: Critical $d = 2$ `Lemma 4.6` ($\mathrm{Var}(W_{n,2}) / \log n \to 1/9$) and `Proposition 4.1(ii)` ($\mathrm{Var}(C_{n,n}^{\mathrm{Wei}}) / \log n \to 1/9$).
- `InfExpSpace.lean`: Infinite i.i.d. $\mathrm{Exp}(1)$ coupling space `(E_i)` (Eq. (1.15)–Eq. (1.16)), exact identification of `infTotalWeibullCost` with $C_{n,n}^{\mathrm{Wei}}$, $L^2$ convergence of $S_{n,r}^{1/d} \to T_r^{1/d}$, and stability/Gaussianity criterion (`isGaussian_of_memLp_of_hasStableDistribution`).
- `WeibullNonGaussian.lean`: Limiting variable $\xi_d$ (Eq. (1.17)), `Proposition 4.8` ($L^2$ convergence $(C_{n,n}^{\mathrm{Wei}} - \mathbb{E} C_{n,n}^{\mathrm{Wei}}) \to \xi_d$), `Proposition 4.1(i)` ($\mathrm{Var}(C_{n,n}^{\mathrm{Wei}}) \to \mathrm{Var}(\xi_d) < \infty$), `Proposition 5.4` (stretched exponential upper-tail lower bound for $\xi_d$), non-Gaussianity and non-stability of $\xi_d$, and `Theorem 1.4` for $1 < d < 2$.
- `BenchmarkDensities.lean`: Verification of Section 1 density examples: $\mathrm{Weibull}(d, \lambda)$, $\max\{U_1, \dots, U_d\}$, and $\chi^2_k$ (including sharp failure of $\zeta > d/2$ for $k \ge 4$).
- `QuantileCoupling.lean`: Quantile coupling between $\mathrm{Weibull}(d, 1)$ and general pseudo-dimension-$d$ (or CDF-rate) densities, order preservation, and pointwise comparison bounds.
- `CouplingConcentration.lean`: High-probability quantile-coupling event $\mathcal{A}_n$ and maximum matched edge moment bounds.
- `CouplingMomentBounds.lean`: `Lemma 6.1` (general $p$-th moment bounds on coupled edge-cost differences).
- `WeibullBulkMeanVar.lean`: Bulk mean/variance ratio asymptotics for `Theorem 5.3` across $d > 2$ and $d = 2$.
- `WeibullBulkQuadVar.lean`: Optional quadratic variation variance decay for `Theorem 5.3` across $d > 2$ and $d = 2$.
- `WeibullBulkCLT.lean`: `Theorem 5.3` (Gaussian CLT for the bulk total cost $W_{n,2}$ via McLeish's martingale CLT for $d > 2$ and $d = 2$).
- `WeibullLimitTheorems.lean`: `Theorem 5.1` (LLN for $\mathrm{Weibull}(d, 1)$ total cost, $d > 1$), `Theorem 5.2` (Gaussian CLT for $\mathrm{Weibull}(d, 1)$ total cost, $d \ge 2$), and `Theorem 1.5` (critical $\mathrm{Weibull}(2)$ $\log n$ variance asymptotic and Gaussian CLT).
- `GeneralTypicalCost.lean`: `Theorem 1.1` (typical matched edge cost convergence in distribution, $L^p$, and moments for general pseudo-dimension-$d$ densities, $d > 0$).
- `GeneralDistribution.lean`: `Theorem 1.2` (total cost mean asymptotic and LLN for $d > 1$), `Lemma 6.2` (general-density mean and variance transfer under `Theorem 1.3` hypotheses), and `Theorem 1.3` (variance asymptotics and Gaussian CLT for $d > 2$).
- `ScaledDistribution.lean`: Subsection 1.2 scale-parameter ($a > 0$) transfers of `Theorem 1.1`, `Theorem 1.2`, and `Theorem 1.3` under rescaled pseudo-dimension and CDF-rate conditions, together with scaled $\mathrm{Weibull}(d, a^{-1/d})$ extensions of `Theorem 1.4` ($1 < d < 2$) and `Theorem 1.5` ($d = 2$).

## Formalization Notes

None. `matching_rev_11092026.tex` (`arXiv:2510.22701v2`) incorporates the bounded range $a \le (n - k + 1)^{1/6}$ in `Lemma 3.2` and the additive $\mathbb{E} V_{n,k}$ error term in `Proposition 3.3`, and every definition, lemma, proposition, theorem, and scale transfer in `arXiv:2510.22701v2` is formalized faithfully under standard Lean axioms.
