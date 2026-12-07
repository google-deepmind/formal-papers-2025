# $L_2$-Approximation Using Median Lattice Algorithms (`arXiv:2501.15331v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *"$L_2$-approximation using median lattice algorithms"* by
Zexin Pan, Peter Kritzer, and Takashi Goda (`arXiv:2501.15331v3`).

## Formalization Notes

Display (22) and both bullets of Theorem 13 in `arXiv:2501.15331v3` omit the exponent `2` on
$\|f\|_{d,\alpha,\boldsymbol{\gamma}}$ when bounding the squared $L_2$ error. The printed
inequality holds verbatim on the closed unit ball $\|f\|_{d,\alpha,\boldsymbol{\gamma}} \le 1$,
whereas general $f \in \mathcal{H}_{d,\alpha,\boldsymbol{\gamma}}$ requires
$\|f\|_{d,\alpha,\boldsymbol{\gamma}}^2$.

### 1. Omitted Exponent `2` on `\|f\|_{d,\alpha,\boldsymbol{\gamma}}` in Display (22) and Theorem 13

### Compiled source location
- `L2_approximation_median_lattice_v2.tex` (`arXiv:2501.15331v3`), Section 4:
  - Display (22) (lines 738–741);
  - Theorem 13, first bullet (lines 774–779) and second bullet (lines 782–788).

### Mathematical explanation
At the beginning of Section 4 (lines 715–722), the paper quotes Corollary 12 for a fixed function
$f \in \mathcal{H}_{d,\alpha,\boldsymbol{\gamma}}$, writing the squared $L_2$-approximation error
bound with the squared Korobov norm $\|f\|_{d,\alpha,\boldsymbol{\gamma}}^2$:
$$
\bigl[\mathrm{err}\bigl(f, L_2, A^{\mathrm{rand}}_{N,\boldsymbol{z}_{\{1:R\}},\boldsymbol{\Delta}_{\{1:R\}},\mathcal{A}_d(N_*)}\bigr)\bigr]^2
  \le \|f\|_{d,\alpha,\boldsymbol{\gamma}}^2 \frac{C_N(\tau,\delta,\alpha)}{M^{2\alpha}}
      \exp(2\alpha\tau^{-1}) \bigl(P_N(\tau,d,\boldsymbol{\gamma})\bigr)^{2\alpha}.
$$
After substituting $\tau = G_d^{-1}\eta$ and the upper bound
$P_N(\tau,d,\boldsymbol{\gamma}) \le \exp(G_d)\,N^\eta$ (lines 729–736), display (22) (line 740)
and both bullets of Theorem 13 (lines 777 and 785) write unsquared
$\|f\|_{d,\alpha,\boldsymbol{\gamma}}$ instead of $\|f\|_{d,\alpha,\boldsymbol{\gamma}}^2$ on the
right-hand side.

Because the coordinatewise complex median estimator and the resulting trigonometric polynomial
operator $A^{\mathrm{rand}}$ are homogeneous with respect to real scalars
(`Papers.arxiv_2501_15331.medianLatticeAlg_real_smul`), the left-hand side
$\bigl[\mathrm{err}(c f, L_2, A^{\mathrm{rand}})\bigr]^2$ scales quadratically as $c^2$ for
$c \in \mathbb{R}$, whereas $\|c f\|_{d,\alpha,\boldsymbol{\gamma}}$ scales linearly as $|c|$.
- On the **closed unit ball** $\|f\|_{d,\alpha,\boldsymbol{\gamma}} \le 1$, one has
  $\|f\|_{d,\alpha,\boldsymbol{\gamma}}^2 \le \|f\|_{d,\alpha,\boldsymbol{\gamma}}$, so the printed
  unsquared inequality holds verbatim (proved in
  `Papers.arxiv_2501_15331.exists_prime_odd_err_bound_weightSum_unitBall`,
  `Papers.arxiv_2501_15331.thm_error_bound_summable_unitBall`, and
  `Papers.arxiv_2501_15331.thm_error_bound_limsup_div_log_unitBall`).
- For **general $f \in \mathcal{H}_{d,\alpha,\boldsymbol{\gamma}}$** of arbitrary norm, the bound
  requires $\|f\|_{d,\alpha,\boldsymbol{\gamma}}^2$. Under all standing assumptions of the paper
  ($\alpha = 1 > 1/2$ and strictly positive non-increasing product weights
  $\gamma_j = 4^{-(j+1)} \in (0, 1]$ satisfying both $1 \ge \gamma_1 \ge \gamma_2 \ge \cdots > 0$
  and $\sum_{j=1}^\infty \gamma_j^{1/(2\alpha)} < \infty$), a single-frequency function supported at
  $(N, 0, \dots, 0) \notin \mathcal{A}_d(N_*)$ (since $N_* < N$) has deterministic squared $L_2$
  error at least $|a|^2$ for every lattice-shift realization, so for large $|a|$ the unsquared
  inequality holds with probability $0 < 1 - \delta$. Even if $(N, R)$ in the first bullet of
  Theorem 13 is allowed to depend on a dimension-indexed family $(f_d)_{d \ge 1}$ while remaining
  independent of $d$, choosing $f_d$ at frequency $(d, 0, \dots, 0)$ with amplitude $d^2$ violates
  the unsquared bound for all sufficiently large $d \ge N$.

### Formal counterexamples (`Tractability.lean`)
- Standing-assumption witness: `Papers.arxiv_2501_15331.exampleSummableWeights`,
  `Papers.arxiv_2501_15331.exampleSummableWeights_mem_Ioc`,
  `Papers.arxiv_2501_15331.antitone_exampleSummableWeights`,
  `Papers.arxiv_2501_15331.summable_exampleSummableWeights_rpow`,
  `Papers.arxiv_2501_15331.limsup_exampleSummableWeights_lt_top`.
- Fixed-dimension counterexample for arbitrary prime $N$ and odd $R$:
  `Papers.arxiv_2501_15331.counterexample_unsquared_norm_any_prime_odd`.
- Dimension-indexed family counterexample for arbitrary dimension-independent prime $N$ and odd $R$:
  `Papers.arxiv_2501_15331.counterexample_unsquared_norm_thm_error_bound_summable_family`.

### Repaired formal statements (`TractabilityBase.lean`, `Tractability.lean`)
- Repaired display (22):
  `Papers.arxiv_2501_15331.exists_prime_odd_err_bound_weightSum` (with unit-ball specialization
  `Papers.arxiv_2501_15331.exists_prime_odd_err_bound_weightSum_unitBall`).
- Repaired Theorem 13, first bullet:
  `Papers.arxiv_2501_15331.thm_error_bound_summable` (with unit-ball specialization
  `Papers.arxiv_2501_15331.thm_error_bound_summable_unitBall`).
- Repaired Theorem 13, second bullet:
  `Papers.arxiv_2501_15331.thm_error_bound_limsup_div_log` (with unit-ball specialization
  `Papers.arxiv_2501_15331.thm_error_bound_limsup_div_log_unitBall`).

## Source & Attribution

- **Title**: *$L_2$-approximation using median lattice algorithms*
- **Author(s)**: Zexin Pan, Peter Kritzer, and Takashi Goda
- **Copyright**: Copyright © 2026 Zexin Pan, Peter Kritzer, and Takashi Goda (retained under CC BY 4.0). Retained open-access notice from the manuscript: *"For open access purposes, the authors have applied a CC BY public copyright license to any author accepted manuscript version arising from this submission."*
- **Source**: <https://arxiv.org/abs/2501.15331> (`arXiv:2501.15331v3`); DOI: <https://doi.org/10.1007/s00365-026-09763-6>; *Constructive Approximation* (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided "as is", without warranties or conditions of any kind (Section 5 of `CC BY 4.0`; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules under `Papers/arxiv_2501_15331/`, `Papers/arxiv_2501_15331.lean`, and `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope and Foundations

Every theorem, proposition, lemma, corollary, and quantitative remark in `arXiv:2501.15331v3` is
formalized **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no
external megatheorem axioms and no unproven conjecture hypotheses:

- **Function-space and quadrature carriers**: Weighted Korobov reproducing kernel Hilbert spaces
  $\mathcal{H}_{d,\alpha,\boldsymbol{\gamma}}$ (`QMC.KorobovSpace d α γ` equipped with its canonical
  `RKHS ℂ` structure and continuous embedding `QMC.KorobovSpace.toL2` into
  $L^2([0, 1]^d)$) and product probability laws of $R$ independent randomly shifted $N$-point
  rank-1 lattice rules (`Papers.arxiv_2501_15331.medianLatticeMeasure R N d`).
- **Numerical experiments section (`Section 5`)**: The two periodic multivariate benchmark functions
  $f_1$ and $f_2$ (`anc/func.m`), their exact $L^2([0, 1]^d)$ norms and Fourier coefficients, sharp
  Korobov smoothness thresholds ($\alpha < 3/2$ for $f_1$ and $\alpha < 5/2$ for $f_2$), exact
  analytical Parseval squared $L_2$-error decompositions (`anc/main.m`), and two-dimensional
  intended-domain non-vacuity witnesses ($\gamma_1 = \gamma_2 = 1$, $\delta = 0.01$) are proved
  analytically in Lean. Empirical log-log convergence plots (`f1_result.pdf`, `f2_result.pdf`,
  `f1_Nstar.pdf`, `f2_Nstar.pdf`, `Nstar_vs_M.pdf`) are floating-point illustrations outside formal
  theorem scope.

---

## Module Overview

### Reusable Quasi-Monte Carlo Foundations (`PaperLib/NumericalAnalysis/QuasiMonteCarlo/`)

- `FourierBasis.lean` (`namespace QMC`): multivariate exponential Fourier characters on $[0, 1]^d$
  and $[0, 1)^d$, complete `HilbertBasis` structures (`fourierHilbertBasis`,
  `fourierHilbertBasisHalfOpen`), general-$L^2$ Parseval decompositions for trigonometric
  polynomials (`norm_sub_trigPolyLp_sq`), and continuous $1$-periodic Fourier uniqueness
  (`eq_of_continuous_periodic_fourierCoeffCube_eq`).
- `RankOneLattice.lean` (`namespace QMC`): real Riemann zeta series `realZeta` and subset-weighted
  Korobov worst-case error foundations.
- `ShiftedLattice.lean` (`namespace QMC`): candidate generator sets $\{1,\dots,N-1\}^d$
  (`latticeGenSet`), cube lattice point sets (`cubeLatticePoint`, `cubeLatticeRule`), randomly
  shifted lattice rules (`shiftedLatticeRule`), lattice Fourier coefficient estimators, dual-lattice
  character orthogonality (`sum_exp_cubeLattice_eq_ite`), exact aliasing series, shift-averaged
  mean-square error identity (14), weighted Cauchy–Schwarz estimator bound, and prime-generator
  dual-lattice hit bound $\Pr(\boldsymbol{\ell} \in P_{N,\boldsymbol{z}}^\perp) \le 1/(N - 1)$ for
  $\boldsymbol{\ell} \notin N \cdot \mathbb{Z}^d$.
- `KorobovSpace.lean` (`namespace QMC`): partial zeta sums `partialZeta`, Korobov product weights
  `korobovProdWeight` ($r_{2\alpha,\boldsymbol{\gamma}}(\boldsymbol{h})$) and closed-form
  reciprocal sums, `KorobovSpace d α γ` (`InnerProductSpace ℂ`, `CompleteSpace`, `RKHS ℂ`, continuous
  $1$-periodic Fourier inversion `ofCoeff_fourierCoeffCube_apply`, reproducing kernel series and
  diagonal trace), and hyperbolic cross integer-box inclusion and cardinality bounds in terms of
  `realZeta` and `partialZeta`.

### Paper Formalization (`Papers/arxiv_2501_15331/`, `namespace Papers.arxiv_2501_15331`)

| Paper Section | Module | Key Formalized Results |
|:--- |:--- |:--- |
| Section 2.2 & Section 3.1–3.2 (Algorithm 1, Lemma 5, Corollary 6) | `Algorithm.lean` | `worstCaseApproxError`, `randomizedApproxError`, `IsEpsDeltaApprox`; `realSampleMedian` and `complexSampleMedian` with odd-$R$ pigeonhole concentration and Euclidean disk preservation (`norm_complexSampleMedian_sq_le`); `korobovProdFactor`, `korobovNStar`, `medianLatticeMeasure`, `medianFourierEstimator`, `medianLatticeAlg`; `card_korobovHyperbolicCross_le_korobovProdFactor`, `card_korobovHyperbolicCross_korobovNStar_le`, `one_le_korobovNStar_iff`; partial-zeta objective derivatives, Cauchy–Schwarz convexity, $d = 1$ endpoint optimality (`isMinOn_partialZetaObjective_one_of_dim_one`), global minimizer existence (`exists_tau_isMinOn_partialZetaObjective_Ici`), and threshold localization (`exists_nat_partialZeta_bound_one_add_half_tau_lt`). |
| Section 3.2 (Lemma 8, Lemma 9, Theorem 10, Remark 11, Corollary 12) | `ErrorAnalysis.lean` | `fourierErrorTolSq`, `fourierErrorTol`; `singleLatticeMeasure_fourierEstimator_error_gt_le`; `medianLatticeMeasure_medianFourierEstimator_error_gt_le`; `medianLatticeAlg_error_sq_gt_prob_le` and `medianLatticeAlg_error_sq_prob_ge`; `less_than_c_of_exp_bound`, `korobovNStar_lt_half`, `choose_R_first_of_choose_R_c`, `exists_odd_repetitions_coro`; `korobovRateConst`, `cor_error_bound_of_params`, anchored `exists_prime_odd_medianLatticeAlg_error_bound`, and anchored `exists_prime_odd_isEpsDeltaApprox`. |
| Section 4 (Display (22), Theorem 13) | `TractabilityBase.lean`, `Tractability.lean` | `korobovWeightSum` ($G_d$), `korobovWeightSumInf` ($G_\infty$), `korobovProdFactor_eta_div_le`, `err_bound_weightSum_of_params`; repaired anchored `exists_prime_odd_err_bound_weightSum`, `thm_error_bound_summable` (dimension-independent $N, R$), and `thm_error_bound_limsup_div_log` (polynomial $N$ and logarithmic $R$ in $d$), plus unit-ball specializations and counterexamples to unsquared $\|f\|$ scaling; `exists_const_korobovProdFactor_le_rpow` (uniform $O(N^\eta)$ bound for arbitrary $\tau > 0$). |
| Section 4 (Remark 16, Displays (23)–(25)) | `BudgetOptimization.lean` | Budget-constrained $\tau_* = \max(\tau'_0, \tau_1)$ optimization: `korobovExpProdObjective`, `korobovExpProdLogDeriv`, `hasDerivAt_log_korobovExpProdObjective`, `existsUnique_korobovExpProdLogDeriv_eq_zero`, `korobovExpProdObjective_mono_and_min`, `exists_korobovFeasibleInterval`, and `budget_tau_star_error_bound`. |
| Section 5 (Numerical experiments) | `TestFunctions.lean`, `DiscussionBase.lean` | `periodizedKinkFun` ($f_1$) and `periodizedSmoothSinFun` ($f_2$), exact unit-cube $L^2$ norms and Fourier coefficients, sharp Korobov membership characterizations `summable_kinkFun_korobovProdWeight_iff` ($\alpha < 3/2$) and `summable_smoothSinFun_korobovProdWeight_iff` ($\alpha < 5/2$), canonical inhabitants `periodizedKinkKorobov` and `periodizedSmoothSinKorobov`, closed-form `medianLatticeAlg` error decompositions, and 2D non-vacuity witnesses (`intendedDomain_nonvacuity_periodizedKink_dim2`, `intendedDomain_nonvacuity_periodizedSmoothSin_dim2`). |
| Section 6 (Discussion, asymptotic failure-probability bound) | `DiscussionBase.lean`, `Discussion.lean` | Strengthened failure-probability bound `medianLatticeAlg_error_sq_gt_prob_le_asym`, `failure_base_le_of_nStar_max`, and $\tau'_0(N)$ monotonicity/limit asymptotics (`strictAntiOn_korobovExpProdMinTau_nat`, `tendsto_korobovExpProdMinTau_atTop`, `tendsto_korobovExpProdMinTau_four_exp_atTop`, `tendsto_korobovExpProdMinTau_one_atTop`); deterministic bounds `norm_toL2_sq_le_norm_sq`, `norm_latticeFourierEstimator_korobov_sq_le`, `norm_medianFourierEstimator_korobov_sq_le`, and worst-realization bound `norm_toL2_sub_medianLatticeAlg_le_worstRealization`; randomized $L_2$-error decomposition `randomizedApproxError_medianLatticeAlg_le` and near-optimal $O(M^{-\alpha + \varepsilon})$ convergence theorems `exists_arbitrarily_large_randomizedApproxError_rate`, `exists_dimIndependent_randomizedApproxError_rate`, `exists_polyDim_randomizedApproxError_rate`, and `exists_polyDim_bounded_prime_randomizedApproxError_rate`. |

---
