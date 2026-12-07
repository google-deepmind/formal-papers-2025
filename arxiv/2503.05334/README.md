# Formalization of `arXiv:2503.05334v4`

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ziyang Ye, Josef Dick, and Xiaoqun Wang, *"A median QMC method for
unbounded integrands over $\mathbb{R}^{s}$ in weighted unanchored Sobolev spaces"*
(`arXiv:2503.05334v4`, `median_main.tex`), **under standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A median QMC method for unbounded integrands over $\mathbb{R}^{s}$ in weighted unanchored Sobolev spaces*
- **Author(s)**: Ziyang Ye, Josef Dick, Xiaoqun Wang
- **Copyright**: Copyright © 2026 Ziyang Ye, Josef Dick, Xiaoqun Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.05334 (`arXiv:2503.05334v4`); DOI: https://doi.org/10.1007/s00211-026-01548-0; *Numerische Mathematik*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable mathematical definitions, constructions, lemmas, propositions, theorems,
corollaries, theoretical remarks, and analytical setup/convergence instantiations for Examples 1–3
in `median_main.tex` are formalized **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`). Three statement/proof discrepancies uncovered during
formalization—boundary equality in `Theorem 3.4` and `Theorem 3.5`, the
composite-$N$ totient-exponent step in the proof of `Corollary 3.6`, and the
three-integral split `Eq. (2.6)` under exponential weights—are documented in
[Formalization Notes](#formalization-notes) alongside constructive Lean counterexamples and sharp repairs.

In Section 4 (`Numerical experiments`), the mathematical models, weight specifications, explicit
product/POD formulas, `WeightedSobolevSpace` membership proofs, and Section 4.1–4.3 QMC convergence
instantiations are formalized in Lean (`Example1.lean`, `AsianOption*.lean`,
`RandomEllipticPDE.lean`). Empirical Monte Carlo / histogram / nested scrambled Sobol' simulation
runs, external CBC vector searches (`qmc4pde`), Gauss–Legendre 200-node quadrature runs, and the
empirical plots in `Ex1_distribution.pdf`, `Ex2_option_L1.pdf`, and `Ex3_ranPDE_L1.pdf` are
empirical numerical experiments rather than mathematical theorems.

## Module Architecture

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2503_05334.SobolevSpace` | Probability density measures, inverse CDF transport `Eq. (1.2)`, stronger condition `Eq. (2.1)`, RKHS `WeightedSobolevSpace`, Gilbert–Kuo–Sloan $L^2$ embedding `Eq. (2.2)`, integral Riesz representer |
| `Papers.arxiv_2503_05334.SobolevDerivative` | Explicit mixed-partial Sobolev norm `sobolevDerivNormSq`, boundary decay, 1D/multivariate IBP ANOVA reproducing identity (`anova_reproducing`) |
| `Papers.arxiv_2503_05334.SobolevFeature` | Explicit $L^2$ direct-sum feature space `SobolevFeatureSpace`, isometric equivalence `sobolevFeatureEquiv`, smooth embedding `exists_weightedSobolevSpace_of_anova_reproducing` |
| `Papers.arxiv_2503_05334.LatticeFourier` | Admissible generating vectors $G_N$, $G_N^s$, uniform probability measures, divisor/totient bounds (`div_totient_le_divisorRpowBoundConst_mul_rpow`, `not_exists_div_totient_le_const`), modular orthogonality, `UnitAddCircle` Parseval series for `shiftWindow` |
| `Papers.arxiv_2503_05334.LatticeRule` | Randomly shifted rank-1 lattice rules $Q_{P_{s,\bm{z},\bm{\Delta}}}(f)$ (`Eq. (1.3)`), unbiasedness, variance bound, error representer, shift-averaged worst-case error `Eq. (2.4)` |
| `Papers.arxiv_2503_05334.ThetaKernel` | Regularized kernel `thetaKernel`, conditional 3-integral split (`Eq. (2.6)`), product formula `Eq. (2.5)`, Fourier expansion (`Lemma 3.1`, `Eq. (3.2)`), CBC construction (`Algorithm 1`) |
| `Papers.arxiv_2503_05334.WorstCaseMoments` | $\lambda$-th moment upper bound (`Theorem 3.2`, `Eq. (3.4)`) and worst-case error tail bound (`Corollary 3.3`, `Eq. (3.7)`) |
| `Papers.arxiv_2503_05334.GaussianSobolev` | Standard Gaussian density, exponential weights, `StrongerCondition`, explicit Fourier decay constant (`gaussianExpFourierConst`), exponential mixed-derivative embedding |
| `Papers.arxiv_2503_05334.MedianQMC` | Single-sample bound (`Theorem 3.4`, `Eq. (3.8)`), median QMC estimator `medianQMC` (`Eq. (3.1)`), joint independence of $(Z_l, \Delta_l)$, median tail bound (`Theorem 3.5`, `Eq. (3.11)`) |
| `Papers.arxiv_2503_05334.MedianConvergence` | Simplified probabilistic bounds (`Corollary 3.6`), $L^1$ MAE bounds (`Theorem 3.7`, `Eq. (3.14)`), optimal $\mathcal{O}(N^{-r+\varepsilon})$ rate (`Corollary 3.8`), Remarks 1–3, Errata 1–2 counterexamples |
| `Papers.arxiv_2503_05334.Example1` | Section 4.1 product-weight kernel formula, Gaussian–exponential weights `Eq. (4.1)`, Remark 4 (in Section 4.1) `sInf` simplification, $s = 30$, $k = 11$, $N \in \{257, 2053\}$ bounds, dimension-independent verification, Erratum 3 counterexamples |
| `Papers.arxiv_2503_05334.AsianOption` | Section 4.2 PCA Brownian motion model `pcaMatrix`, average price `asianOptionAvgPrice`, threshold `asianOptionThreshold`, Fubini pre-integration (`Eqs. (4.2)–(4.3)`), GKSS weights |
| `Papers.arxiv_2503_05334.AsianOptionThreshold` | `ContDiff.isMixedSmoothReal` bridge, `ContDiff` standard Gaussian PDF/CDF, closed-form put identity, implicit-function smoothness of $\xi(x, \tilde{\bm{y}})$, `preIntegratedOptionCDF`, `preIntegratedOptionPut` |
| `Papers.arxiv_2503_05334.AsianOptionSobolev` | `WeightedSobolevSpace` membership of `preIntegratedOptionCDF` and `preIntegratedOptionPut`, $L^2([0,1]^d)$ transport remark, `asianBenchmarkPrimes`, $K, x \in \{90, 110\}$, $k = 11$ QMC bounds |
| `Papers.arxiv_2503_05334.RandomEllipticPDE` | Section 4.3 random coefficient `pdeCoeff`, explicit solution `pdeSolution` (`Eq. (4.5)`), ODE/BC verification & uniqueness, exponential derivative bounds, Graham et al. parameters (`Eq. (4.6)`), Sobolev membership, $s = 30$, $x_0 \in \{1/3, 2/3\}$, $k = 11$, $N \in \{2^4,\dots,2^{15}\}$ bounds |

## Source Correspondence

| Source Reference (`median_main.tex`) | Lean Declaration(s) |
| :--- | :--- |
| `Eqs. (1.1)–(1.2)`, `Eq. (1.3)` | `sobolevIntegralCLM`, `invTransform`, `integral_prodDensityMeasure_eq_unitCube`, `shiftedLatticeQMC`, `integral_shiftedLatticeQMC` |
| Section 2.1 (`Eqs. (2.1)–(2.3)`) | `StrongerCondition`, `sobolevL2Const`, `WeightedSobolevSpace`, `sobolevL2EmbeddingConst`, `l2_norm_sq_le_weightedSobolev`, `sobolevDerivNormSq`, `sobolevFeatureEquiv` |
| Section 2.2 (`Eq. (2.4)`, `Algorithm 1`, `Eqs. (2.5)–(2.6)`) | `shiftAvgWorstCaseError`, `cbcGeneratingVector`, `cbcGeneratingVector_minimizer`, `thetaKernel`, `thetaKernel_eq_three_integrals`, `shiftAvgWorstCaseErrorSq_eq_sum_thetaKernel` |
| `Eq. (3.1)` (Section 3) | `medianQMC`, `exists_eq_medianQMC`, `measurable_medianQMC` |
| `Lemma 3.1` (`Eq. (3.2)`) | `thetaFourierCoeff`, `thetaFourierCoeff_ne_zero`, `shiftAvgWorstCaseErrorSq_eq_tsum_fourier` |
| `Theorem 3.2` (`Eq. (3.4)`) | `momentUpperBound`, `avg_shiftAvgWorstCaseErrorSq_rpow_le`, `integral_shiftAvgWorstCaseErrorSq_rpow_le` |
| `Corollary 3.3` (`Eq. (3.7)`) | `cor1Eps`, `prob_shiftAvgWorstCaseError_le_cor1Eps`, `hasLaw_prob_shiftAvgWorstCaseError_le_cor1Eps` |
| `Theorem 3.4` (`Eq. (3.8)`) | `prob_abs_shiftedLatticeQMC_sub_gt_le`, `prob_abs_shiftedLatticeQMC_sub_ge_le` (repaired; counterexamples `erratum_thm2_ge_at_zero`, `erratum_thm2_ge_dim_zero`) |
| `Theorem 3.5` (`Eq. (3.11)`) | `prob_abs_medianQMC_sub_gt_le`, `prob_abs_medianQMC_sub_ge_le` (repaired; counterexample `erratum_thm3_ge_at_zero`) |
| `Corollary 3.6` (`Eq. (3.12)`) | `cor2PrimeConst`, `cor2Const`, `prob_abs_medianQMC_sub_gt_cor2_prime_le`, `prob_abs_medianQMC_sub_gt_cor2_le`, `sSup_prob_abs_medianQMC_sub_*` (composite-$N$ repair; counterexample `erratum_cor2_totient_rpow`) |
| `Theorem 3.7` (`Eq. (3.14)`) | `mae_medianQMC_sub_le_prime`, `mae_medianQMC_sub_le`, `sSup_mae_medianQMC_sub_*` |
| `Corollary 3.8` | `mae_medianQMC_sub_rate_le`, `sSup_mae_medianQMC_sub_rate_le` |
| Remarks 1–3 (including `Eq. (3.13)`) | `prob_abs_medianQMC_sub_gt_cor2_*_dimIndep`, `mae_medianQMC_sub_rate_le_*_dimIndep`, `mae_medianQMC_sub_rate_le_of_r_le_one`, `mae_medianQMC_sub_rate_le_of_tendsto` |
| Section 4.1 (`Eq. (4.1)`, Remark 4 of Section 4.1) | `shiftAvgWorstCaseErrorSq_prodWeights`, `ex1Weight`, `ex1Gamma`, `thetaFourierCoeff_ex1Weight_le`, `sInf_logb_cor1Eps_ex1_eq`, `prob_abs_medianQMC_sub_gt_cor2_prime_ex1_s30_k11_{257,2053}`, `mae_medianQMC_sub_ex1_s30_k11_{257,2053}`, `*_ex1_dimIndep`, `not_integrableOn_ex1_thetaKernel_term{1,2,3}` |
| Section 4.2 (`Eqs. (4.2)–(4.3)`, Remark 5 of Section 4.2) | `pcaMatrix`, `asianOptionAvgPrice`, `asianOptionThreshold`, `integral_asianPutPayoff_eq_preIntegrated`, `prob_asianAvgPrice_le_eq_preIntegrated`, `contDiff_asianOptionThreshold`, `preIntegratedOption{Put,CDF}_mem_weightedSobolevSpace`, `preIntegratedOption{Put,CDF}_comp_invTransform_memLp_two`, `asian{Put,CDF}_benchmark_medianQMC_bound` |
| Section 4.3 (`Eqs. (4.5)–(4.6)`) | `pdeCoeff`, `pdeSolution`, `pdeSolution_ode`, `eq_pdeSolution_of_ode`, `exists_exp_bound_mixedPartialDeriv_pdeSolution`, `pdeSolution_mem_weightedSobolevSpace`, `pdeBenchmark_medianQMC_prob_{gt,ge}_le` |

## Formalization Notes

### Statement and Proof Discrepancies (`arXiv:2503.05334v4`)

This document records mathematical statement and proof discrepancies identified while formalizing
Ziyang Ye, Josef Dick, and Xiaoqun Wang, *"A median QMC method for unbounded integrands over
$\mathbb{R}^s$ in weighted unanchored Sobolev spaces"*
([arXiv:2503.05334v4](https://arxiv.org/abs/2503.05334),
[DOI: 10.1007/s00211-026-01548-0](https://doi.org/10.1007/s00211-026-01548-0),
*Numerische Mathematik*; source file `median_main.tex`), together
with constructive counterexamples proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) and the sharp repairs used in the formalization.

---

### 1. Boundary Equality in Single-Sample and Median Probabilistic Bounds

* **Source locations**: `Theorem 3.4` (`Eq. (3.8)`, `median_main.tex:309–315`) and
  `Theorem 3.5` (`Eq. (3.11)`, `median_main.tex:347–360`).
* **Discrepancy**: Both theorems state tail bounds using the non-strict inequality $\ge$:
  $$\mathbb{P}\!\left[\left|Q(f) - I_{\bm{\phi}}(f)\right| \ge \frac{\varepsilon(\delta_2,\lambda)\lVert f\rVert_{\mathcal{F}}}{\sqrt{\delta_1}}\right] \le \delta_1 + \delta_2,$$
  and analogously for the median estimator $M_k(f)$ in `Theorem 3.5` with upper bound
  $2^{k-1}(\delta_1+\delta_2)^{(k+1)/2}$. When $f = 0$, the threshold vanishes so the event reduces
  to $0 \ge 0$, which has probability $1$ regardless of $\delta_1, \delta_2$. (Additionally, in the
  degenerate boundary case $s = 0$—outside the paper's standing $s \ge 1$ convention—every weighted
  unanchored Sobolev function is constant on a singleton domain, so
  $\left|Q(f) - I_{\bm{\phi}}(f)\right| = 0$ and $\varepsilon(\delta_2,\lambda) = 0$ even when
  $f \neq 0$, which explains why the non-strict $\ge$ Lean statements carry an explicit $1 \le s$
  guard.)
* **Formal counterexamples and boundary witnesses (`MedianConvergence.lean`, standard Lean axioms)**:
  * `Papers.arxiv_2503_05334.erratum_thm2_ge_at_zero`: takes $s = 1$, $N = 2$, standard normal
    density, exponential weight $\psi_1(t) = e^{-|t|}$, $\gamma_u = 1$, $\delta_1 = \delta_2 = 1/4$,
    and $f = 0$, proving $\delta_1 + \delta_2 = 1/2 < 1 = \mathbb{P}[\lvert Q(f) - I_{\bm{\phi}}(f)\rvert \ge 0]$.
  * `Papers.arxiv_2503_05334.erratum_thm3_ge_at_zero`: takes $s = 1$, $N = 2$, $k = 3$,
    $\delta_1 = \delta_2 = 1/16$ (so $\delta_1 + \delta_2 = 1/8 < 1/4$), and $f = 0$, proving
    $2^{k-1}(\delta_1 + \delta_2)^{(k+1)/2} = 1/16 < 1 = \mathbb{P}[\lvert M_k(f) - I_{\bm{\phi}}(f)\rvert \ge 0]$.
  * `Papers.arxiv_2503_05334.erratum_thm2_ge_dim_zero`: degenerate $s = 0$ boundary witness
    ($N = 2$, $\delta_1 = \delta_2 = 1/4$, $f = K(\cdot, \mathrm{elim}_0) \neq 0$) showing why
    $1 \le s$ is needed alongside $f \neq 0$ for the weak $\ge$ inequality.
* **Repair**: Replacing $\ge$ by strict inequality $>$ holds for all $s \in \mathbb{N}$ and all
  $f \in \mathcal{F}$ (`Papers.arxiv_2503_05334.prob_abs_shiftedLatticeQMC_sub_gt_le`,
  `Papers.arxiv_2503_05334.prob_abs_medianQMC_sub_gt_le`). The non-strict $\ge$ versions also
  hold whenever $1 \le s$ and $f \neq 0$ (`Papers.arxiv_2503_05334.prob_abs_shiftedLatticeQMC_sub_ge_le`,
  `Papers.arxiv_2503_05334.prob_abs_medianQMC_sub_ge_le`).

---

### 2. Composite-$N$ Totient Exponent in `Corollary 3.6`

* **Source locations**: `Corollary 3.6` and proof (`median_main.tex:365–383`),
  propagating to `Theorem 3.7` (`median_main.tex:406–417`).
* **Discrepancy**: The proof sets $\lambda = \frac{1}{2(r - \epsilon)}$ in `Eq. (3.11)`, obtaining
  a bound involving $\varphi(N)^{-(r-\epsilon)}$ in `Eq. (3.12)` (`median_main.tex:376`),
  and invokes Rosser--Schoenfeld's bound $1/\varphi(N) \le \frac{1}{N}(e^\gamma \log\log N +
  2.50637/\log\log N)$ (`median_main.tex:378–383`) to conclude an upper bound of the form
  $c(r,\bm{\gamma},\epsilon,\phi,\bm{\psi}) \rho^{-(1/2 + r - \epsilon)} N^{-r + \epsilon}$ with
  $c$ independent of $N$. Because $N/\varphi(N) = \prod_{p \mid N} (1 - 1/p)^{-1}$ grows
  unboundedly like $\log\log N$ along primorials (`not_exists_div_totient_le_const`), for any
  fixed exponent $p > 0$ there is no $N$-independent constant $C$ such that
  $\varphi(N)^{-p} \le C N^{-p}$ over all composite $N \ge 2$.
* **Formal counterexample (`MedianConvergence.lean`, standard Lean axioms)**:
  * `Papers.arxiv_2503_05334.erratum_cor2_totient_rpow`: for every $p > 0$,
    $\neg\,\exists C \in \mathbb{R},\;\forall N \ge 2,\; \varphi(N)^{-p} \le C N^{-p}$.
* **Repair**:
  * For **prime $N$**, $\varphi(N) = N - 1 \ge N/2$, so $\lambda = \frac{1}{2(r - \epsilon)}$ yields
    the exact $\rho^{-(1/2 + r - \epsilon)}$ dependence with $c$ independent of $N$
    (`Papers.arxiv_2503_05334.prob_abs_medianQMC_sub_gt_cor2_prime_le`,
    `Papers.arxiv_2503_05334.mae_medianQMC_sub_le_prime`).
  * For **general $N \ge 1$**, selecting $\lambda = \frac{1}{2(r - \epsilon/2)}$ and absorbing the
    sub-polynomial divisor factor $N / \varphi(N) \le C_\delta N^\delta$
    (`div_totient_le_divisorRpowBoundConst_mul_rpow` with $\delta = \frac{\epsilon/2}{r - \epsilon/2}$)
    recovers the full $N^{-r + \epsilon}$ convergence rate with an $N$-independent constant, with
    $\rho$-exponent $\rho^{-(1/2 + r - \epsilon/2)}$
    (`Papers.arxiv_2503_05334.prob_abs_medianQMC_sub_gt_cor2_le`,
    `Papers.arxiv_2503_05334.mae_medianQMC_sub_le`).
  * Setting $\rho = 1/2$ yields the $\mathcal{O}(N^{-r + \epsilon})$ MAE bound of
    `Corollary 3.8` (`Papers.arxiv_2503_05334.mae_medianQMC_sub_rate_le`) for all $N \ge 1$.

---

### 3. Three-Integral Kernel Split `Eq. (2.6)` Under Exponential Weights

* **Source location**: `Eq. (2.6)` (`median_main.tex:213`).
* **Discrepancy**: The component kernel $\theta_j(u)$ is written as a linear combination of three
  improper integrals:
  $$\theta_j(u) = \int_{\Phi^{-1}(u)}^{\infty}\frac{\Phi(t)-u}{\psi_j^2(t)}\,dt + \int_{\Phi^{-1}(1-u)}^{\infty}\frac{\Phi(t)-1+u}{\psi_j^2(t)}\,dt - \int_{-\infty}^{\infty}\frac{\Phi^2(t)}{\psi_j^2(t)}\,dt.$$
  While the standing condition `Eq. (2.1)` ensures $\int_c^\infty (1 - \Phi(t))/\psi_j^2(t)\,dt < \infty$, it does **not** ensure $\int_0^\infty \psi_j^{-2}(t)\,dt < \infty$. Whenever $\psi_j^{-2}$ fails to be integrable on $[0, \infty)$—as in Example 1 ($\phi$ standard Gaussian, $\psi_j(t) = e^{-|t|/16}$) and Example 3 ($\psi_j(t) = e^{-\alpha_j|t|}$)—each of the three separate integrands approaches $+\infty$ as $t \to +\infty$, so all three individual integrals in `Eq. (2.6)` diverge.
* **Formal counterexamples (`Example1.lean`, standard Lean axioms)**:
  * `Papers.arxiv_2503_05334.not_integrableOn_ex1_thetaKernel_term1`: first improper integral in
    `Eq. (2.6)` is not integrable for any $u \in (0, 1)$.
  * `Papers.arxiv_2503_05334.not_integrableOn_ex1_thetaKernel_term2`: second improper integral in
    `Eq. (2.6)` is not integrable for any $u \in (0, 1)$.
  * `Papers.arxiv_2503_05334.not_integrableOn_ex1_thetaKernel_term3`: third improper integral in
    `Eq. (2.6)` is not integrable on $\mathbb{R}$.
* **Repair**: Combining the three integrands before integrating gives the regularized kernel
  `thetaKernel φ (ψ j) u = ∫ t, shiftWindow (Φ t) u / (ψ j t)^2` (`ThetaKernel.lean`), which
  remains integrable on $\mathbb{R}$ for every $u \in [0, 1]$ solely under `StrongerCondition`
  (`integrable_thetaKernel_integrand`, `integrable_ex1_thetaKernel_integrand`), satisfies the exact
  series expansion `Eq. (2.5)` (`shiftAvgWorstCaseErrorSq_eq_sum_thetaKernel`) and Fourier
  coefficients of `Lemma 3.1`, and agrees with the three-integral expression `Eq. (2.6)`
  whenever $\psi_j^{-2}$ is integrable on $[0, \infty)$ (`thetaKernel_eq_three_integrals`).
