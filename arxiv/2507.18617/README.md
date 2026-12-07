# Diffusion as a Signature of Chaos (`arXiv:2507.18617v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory and analytical examples in Nachiket Karve, Nathan Rose, and David Campbell, *"Diffusion as a Signature of Chaos"* (`arXiv:2507.18617v2`).

## Source & Attribution

- **Title**: *Diffusion as a Signature of Chaos*
- **Author(s)**: Nachiket Karve, Nathan Rose, David Campbell
- **Copyright**: Copyright © 2025 Nachiket Karve, Nathan Rose, David Campbell (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.18617 (`arXiv:2507.18617v2`); arXiv nlin.CD (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, theorems, counterexamples, and repaired bounds compile without `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2507_18617` and are exported through [`Papers/arxiv-2507.18617.lean`](Papers/arxiv_2507_18617/).

### Formalized Scope vs. Numerical/Expository Material

- **Core framework & ergodic theory (Sections 2–3, Appendices A–E)**:
  - All discrete-time and continuous-time definitions (time averages, observable drift, drift variance, ensemble mean drift variance, diffusion exponent, Frobenius–Perron measure pushforwards, autocorrelations, Devaney/global SDIC, OLS slope estimator, and the `0-1` test MSD) and their analytical theorems are proved in Lean.
  - Three minor statement discrepancies in `main.tex` (`main.tex:652` in Appendix B.1, `main.tex:738` in Appendix C, and `main.tex:770` in Appendix C.1) are documented in [Formalization Notes](#formalization-notes), with formal counterexamples and sharp repairs preserving every downstream conclusion.
  - In the `0-1` test (`ZeroOneTest.lean`), polynomial autocorrelation decay $C_{\phi,\phi}(j) = A / j^\alpha$ is proved using `Complex.polylog` ($\mathrm{Li}_\alpha(e^{\pm i c})$) for $\alpha > 1$ (`zeroOneMSD_poly_decay_tendsto_of_one_lt`), and via Dirichlet partial summation and Cesàro summation for $\alpha > 0$ (including $0 < \alpha \le 1$) whenever $\sin(c/2) \neq 0$ (`zeroOneMSD_poly_decay_tendsto_of_pos`, covering $c \in (0, 2\pi)$ via `sin_half_ne_zero_of_mem_Ioo`).
- **Discrete-map examples (Section 4)**:
  - **Tent map (`TentMap.lean`, Section 4.1)**: uniform (`ProbabilityTheory.unitUniformMeasure`) and narrow (`TauCeti.Probability.uniformMeasure`) ensembles, global contraction and $\gamma(N) \to -1$ for $0 < r < 1$, disjoint two-band strange attractor persistence for $1 < r < \sqrt{2}$, strong mixing and exact variance $\frac{N(N+2)}{72(N+1)}$ ($\gamma(N) \to 1$) at $r = 2$.
  - **Logistic map (`LogisticMap.lean`, Section 4.2)**: contraction and $\gamma(N) \to -1$ for $0 < r < 1$, stable fixed point $x^* = 1 - 1/r$ for $1 < r < 3$ (with basin convergence proved for $1 < r \le 2$), attracting period-$2$ cycle $\{x_-, x_+\}$ and $\gamma \to 0$ for $3 < r < 1 + \sqrt{6}$, and strong mixing with exact autocorrelations ($C_0 = 17/128$, $C_1 = -1/32$, $C_{n \ge 2} = 0$) and $\gamma(N) \to 1$ at $r = 4$ for $O(x) = x^2$.
  - **Chirikov standard map (`StandardMap.lean`, Section 4.3 & Supplementary Material)**: quotient torus map $\mathbb{T}^2 = (\mathbb{R}/2\pi\mathbb{Z})^2$, product Haar preservation, unit Jacobian determinant and trace via exact monotone twist structure, fixed-point stability classification at $(0, 0)$ and $(\pi, 0)$, fundamental-domain observable $O(x, p) = x p$, `main.tex:432` time-averaged drift variance $\bar{\sigma}_N^2$ with $\gamma = 0$ on periodic orbits and integrable $K = 0$ rational trajectories, and the initial point $(x_0, p_0) = (5.490807, 0)$.
- **Expository and empirical/numerical portions not carrying analytical theorem proofs**:
  - Motivational physics/quantum AGP background in Section 1 and Section 3 ("Chaos in the Adiabatic Sense"), and numerical trajectory/parameter-scan simulations (computed crossover-time vs. Lyapunov-time plots in Section 4.1, numerical scans across the Feigenbaum accumulation threshold $r_\infty \approx 3.56994\dots$ and period-$3$ window at $r = 1 + \sqrt{8}$ in Section 4.2, and the $K = 1$ / $K = 1.05$ phase-space grid and supplementary sticky-trajectory simulation in Section 4.3 and the Supplementary Material).

## Module Map

| Module | Source Sections / Equations | Key Declarations |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2507_18617/Defs.lean) | Sec. 2–3, App. A, C, D, E | `observableTimeAvg`, `observableDrift`, `observableDriftVar`, `meanDriftVar`, `diffusionExponent`, `evolvedMeasure`, `transientMeasureAvg`, `observableAutocorrelation`, `averagedAutocorrelation`, `HasDevaneySDIC`, `HasGlobalSDIC`, `linearRegressionSlope`, `zeroOneStepP`, `zeroOneStepQ`, `zeroOneMSD` |
| [`MixingSDIC.lean`](Papers/arxiv_2507_18617/MixingSDIC.lean) | Sec. 2, App. A (Prop. 1, Fig. 6) | `isWeaklyMixing_hasGlobalSDIC`, `isStronglyMixing_hasGlobalSDIC`, `hasGlobalSDIC_hasDevaneySDIC`, `isWeaklyMixing_hasDevaneySDIC`, `irrationalRotation_ergodic_and_not_hasGlobalSDIC`, `circleRotation_not_isWeaklyMixing` |
| [`NonChaoticAttractors.lean`](Papers/arxiv_2507_18617/NonChaoticAttractors.lean) | App. B.1, B.2 | `tendsto_observable_exp_of_fixedPt`, `tendsto_observableDrift_exp`, `observableDriftVar_fixedPt_bound`, `observableDriftVar_fixedPt_tendsto_zero`, `observableTimeAvg_periodTwo`, `observableDriftVar_periodTwo_bound`, `observableDriftVar_periodTwo_tendsto` |
| [`FluctuationDissipation.lean`](Papers/arxiv_2507_18617/FluctuationDissipation.lean) | Sec. 3 (`main.tex:272`), App. C (`main.tex:727`) | `fdrWeight`, `fluctuation_dissipation_relation` |
| [`QuasiPeriodic.lean`](Papers/arxiv_2507_18617/QuasiPeriodic.lean) | Sec. 3 (Table 1), App. C.1 | `quasiPeriodic_driftVar_exact`, `quasiPeriodic_driftVar_asymptotics`, `quasiPeriodic_driftVar_asymptotics_sq`, `quasiPeriodic_meanDriftVar_tendsto`, `quasiPeriodic_diffusionExponent_tendsto_zero`, `boolFlip_meanDriftVar_tendsto`, `quasiPeriodic_eq770_counterexample` |
| [`HarmonicDecay.lean`](Papers/arxiv_2507_18617/HarmonicDecay.lean) | App. C.2 (`main.tex:787–800`) | `abs_averagedAutocorrelation_le`, `fdr_eq_averagedAutocorrelation`, `genHarmonic_tendsto_tsum_of_one_lt`, `genHarmonic_one_div_log_tendsto_one`, `genHarmonic_tendsto_rpow_of_lt_one`, `weaklyMixing_poly_decay_bound` |
| [`DecayRegimes.lean`](Papers/arxiv_2507_18617/DecayRegimes.lean) | Sec. 3 (Table 1), App. C.2 | `strongChaos_linear_asymptotics_of_poly_decay`, `weakChaos_linear_bound_of_averaged_decay_one`, `weakChaos_superlinear_bound_of_poly_decay`, `exponential_decay_linear_asymptotics`, `tendsto_diffusionExponent_neg_one_of_bounds`, `tendsto_diffusionExponent_zero_of_tendsto_pos`, `tendsto_diffusionExponent_one_of_linear`, `weakChaos_diffusionExponent_eventually_le` |
| [`MixingCorrelations.lean`](Papers/arxiv_2507_18617/MixingCorrelations.lean) | Sec. 2 (`main.tex:134–158`), Sec. 3 (`main.tex:282–286`), App. C.2 | `measure_map_eq_of_tendsto_transientMeasureAvg`, `isStronglyMixing_tendsto_autocorrelation`, `isWeaklyMixing_tendsto_cesaro_abs_autocorrelation`, `isWeaklyMixing_tendsto_averagedAutocorrelation`, `continuousDrift`, `continuousDriftVar` |
| [`NumericalRegression.lean`](Papers/arxiv_2507_18617/NumericalRegression.lean) | App. B.1 (`main.tex:652–659`), App. C (`main.tex:738`), App. E (`main.tex:935`) | `linearRegressionSlope_eq_timeAvg_add_drift`, `tendsto_linearRegressionSlope_of_tendsto_birkhoffAverage`, `observableDriftVar_fixedPt_lower_bound`, `meanDriftVar_exp_lower_bound_and_exponent`, `finiteSeqMean_sq_drift_sub_asymptotic_repair`, `eq652_counterexample`, `lagPairCount_neg_repair`, `lagCount_neg_counterexample` |
| [`ZeroOneTest.lean`](Papers/arxiv_2507_18617/ZeroOneTest.lean) | Sec. 3 (`main.tex:290–299`), App. D (`main.tex:872–907`) | `zeroOneAutocorrelation`, `zeroOneMSD_eq_sum_autocorr`, `zeroOneMSD_quasiPeriodic_exact`, `zeroOneMSD_quasiPeriodic_bounded`, `zeroOneMSD_exp_decay_tendsto`, `zeroOneMSD_poly_decay_tendsto_of_one_lt`, `zeroOneMSD_poly_decay_tendsto_of_pos` |
| [`TentMap.lean`](Papers/arxiv_2507_18617/TentMap.lean) | Sec. 4.1 | `tentMapFamily_dissipative_driftVar_and_exponent`, `tentBand_disjoint_and_invariant`, `uniformMeasure_evolved_mem_bands`, `isStronglyMixing_tentMap`, `tentMap_autocorrelation_id`, `tentMap_meanDriftVar_exact_and_exponent` |
| [`LogisticMap.lean`](Papers/arxiv_2507_18617/LogisticMap.lean) | Sec. 4.2, App. E | `logisticMap_dissipative_small_r`, `logisticMap_fixedPt_stable`, `logisticMap_dissipative_mid_r`, `logisticMap_periodTwo_cycle_and_driftVar`, `isStronglyMixing_fullLogisticMap`, `fullLogisticMap_autocorrelation_sq`, `fullLogisticMap_meanDriftVar_and_exponent` |
| [`StandardMap.lean`](Papers/arxiv_2507_18617/StandardMap.lean) | Sec. 4.3, Supp. Mat. | `chirikovTorusMap`, `measurePreserving_chirikovTorusMap`, `chirikovStandardMap_jacobian_det_one`, `chirikovJacobianTrace_pi_elliptic`, `chirikovJacobianTrace_zero_hyperbolic`, `stickyInitialPoint`, `timeAvgDriftVar`, `timeAvgDiffusionExponent_tendsto_zero_of_periodic`, `timeAvgDriftVar_chirikovTorusMap_zero_rat_le` |

## Formalization Notes

This document records minor mathematical statement discrepancies identified in the compiled LaTeX source (`main.tex`, `arXiv:2507.18617v2`) during Lean 4 formalization, together with formalized counterexamples and sharp repairs in `Papers/arxiv-2507.18617/` proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Quadratic Dependence on $C$ in Shifted Drift Squared Mean Bound (Appendix B.1, `main.tex:652`)

- **Location**: `main.tex:652` (`arXiv:2507.18617v2`, Appendix B.1).
- **Source statement**: Given $|O(f^n(x)) - O(x^*)| < C \lambda^n$ with $C > 0$ and $\lambda \in (0, 1)$, so that $|\tilde{\Delta}_n(x)| = |\Delta_n(x) - \Delta_\infty(x)| \le \frac{C \lambda^{n+1}}{1 - \lambda}$, `main.tex:652` writes
  $$\left|\frac{1}{N+1}\sum_{n=0}^N \tilde{\Delta}_n^2(x)\right| \leq \frac{C\lambda^2}{(1-\lambda)^2(1-\lambda^2)(N+1)}.$$
- **Discrepancy**: Squaring $|\tilde{\Delta}_n(x)| \le \frac{C \lambda^{n+1}}{1 - \lambda}$ produces $C^2$, rather than $C$, in the numerator.
- **Formal counterexample**: `Papers.arxiv_2507_18617.eq652_counterexample` (`NumericalRegression.lean`). Taking $f(y) = y / 2$, $O(y) = 10 y$, $x^* = 0$, $x = 1$, $C = 11$, $\lambda = 1/2$, and $N = 0$ satisfies $|O(f^n(x)) - O(x^*)| = 10 \cdot 2^{-n} < C \lambda^n$ for all $n \ge 0$, with $\Delta_0(1) = 10$ and $\Delta_\infty(1) = 20$, giving mean squared shifted drift $(10 - 20)^2 = 100$, whereas the linear-in-$C$ expression evaluates to $\frac{11 \cdot (1/2)^2}{(1/2)^2 (3/4) \cdot 1} = \frac{44}{3} < 100$.
- **Repaired statement**: Replacing $C$ by $C^2$ gives the sharp bound
  $$\frac{1}{N+1}\sum_{n=0}^N (\Delta_n(x) - \Delta_\infty(x))^2 \leq \frac{C^2\lambda^2}{(1-\lambda)^2(1-\lambda^2)(N+1)},$$
  proved in `Papers.arxiv_2507_18617.finiteSeqMean_sq_drift_sub_asymptotic_repair` and used in `observableDriftVar_fixedPt_bound` (`NonChaoticAttractors.lean`) and `meanDriftVar_exp_lower_bound_and_exponent` (`NumericalRegression.lean`), preserving the $\mathcal{O}(1/N)$ fixed-point scaling.

---

### 2. Negative-Lag Pair Count in the Fluctuation-Dissipation Derivation (Appendix C, `main.tex:738`)

- **Location**: `main.tex:738` (`arXiv:2507.18617v2`, Appendix C).
- **Source statement**: In expanding $\langle \Delta_{N_1}(x) \Delta_{N_2}(x) \rangle = \sum_{n_1=0}^{N_1} \sum_{n_2=0}^{N_2} C_{n_1 - n_2}(O, O)$ with $r = n_1 - n_2$, the text states that the number of $C_r(O, O)$ terms is $\min(N_1 + 1 - |r|, N_2 + 1)$ for $r \ge 0$ and $\min(N_1 + 1, N_2 - |r|)$ for $r < 0$.
- **Discrepancy**: Because both indices $n_1 \in \{0, \dots, N_1\}$ and $n_2 \in \{0, \dots, N_2\}$ are $0$-based, for $r < 0$ the constraint $n_2 = n_1 + |r| \le N_2$ yields $0 \le n_1 \le \min(N_1, N_2 - |r|)$, which contains $\min(N_1 + 1, N_2 + 1 - |r|)$ pairs rather than $\min(N_1 + 1, N_2 - |r|)$ (an off-by-one shift on $N_2$).
- **Formal counterexample**: `Papers.arxiv_2507_18617.lagCount_neg_counterexample` (`NumericalRegression.lean`). For $N_1 = 1$, $N_2 = 1$, and $r = -1$, the pair $(n_1, n_2) = (0, 1)$ satisfies $n_1 - n_2 = -1$, so the true cardinality is $1$, whereas $\min(N_1 + 1, N_2 - |r|) = 0$.
- **Repaired statement**: The exact cardinality for $r < 0$ is $\min(N_1 + 1, N_2 + 1 - |r|)$, proved in `Papers.arxiv_2507_18617.lagPairCount_neg_repair` (`NumericalRegression.lean`). All downstream summed expressions in `main.tex:739–755` and the fluctuation-dissipation identity (`main.tex:272, 727`, Proposition 4, formalized as `fluctuation_dissipation_relation` in `FluctuationDissipation.lean`) hold verbatim.

---

### 3. Oscillatory Phase and $\mathcal{O}(N^{-3})$ Remainder in Quasi-Periodic Drift Variance (Appendix C.1, `main.tex:770`)

- **Location**: `main.tex:770` (`arXiv:2507.18617v2`, Appendix C.1).
- **Source statement**: For a pure point-spectrum autocorrelation $C_r(O, O) = \sum_\omega A_\omega \cos(\omega r)$ ($\sin(\omega/2) \ne 0$), `main.tex:770` writes
  $$\langle \sigma^2_N \rangle = \sum_\omega A_\omega \left[ \frac{1}{4 \sin^2(\omega/2)} - \frac{1 - \cos(N\omega)}{8 N^2 \sin^4(\omega/2)} \right] + \mathcal{O}\!\left(\frac{1}{N^3}\right).$$
- **Discrepancy**: Because the drift variance averages over the $N + 1$ indices $n \in \{0, \dots, N\}$, the exact fluctuation-dissipation sum evaluates to
  $$\sum_{r=-N}^N w_N(r) \cos(\omega r) = \frac{1}{4 \sin^2(\omega/2)} - \frac{1 - \cos((N+1)\omega)}{8 (N+1)^2 \sin^4(\omega/2)}$$
  (`Papers.arxiv_2507_18617.quasiPeriodic_driftVar_exact` in `QuasiPeriodic.lean`). Replacing $(N+1)^2$ by $N^2$ introduces only an $\mathcal{O}(N^{-3})$ difference, whereas shifting $\cos((N+1)\omega)$ to $\cos(N\omega)$ introduces a $\Theta(N^{-2})$ discrepancy whenever $\cos((N+1)\omega) \neq \cos(N\omega)$.
- **Formal counterexample**: `Papers.arxiv_2507_18617.quasiPeriodic_eq770_counterexample` (`QuasiPeriodic.lean`). On the ergodic non-weakly-mixing two-state flip system `(Bool, Bool.not, uniformBoolMeasure)` with `boolFlipObservable` ($\Omega = \{\pi\}$, $A_\pi = 1$, $C_r = \cos(\pi r)$), at every even $N$ one has $1 - \cos(N\pi) = 0$ while $1 - \cos((N+1)\pi) = 2$, so the difference between $\langle \sigma_N^2 \rangle$ and the literal `main.tex:770` leading term equals $\frac{1}{4(N+1)^2}$ and is not $\mathcal{O}(N^{-3})$.
- **Repaired statements**:
  - Keeping the exact phase $(N+1)\omega$ yields the $\mathcal{O}(N^{-3})$ expansion in `Papers.arxiv_2507_18617.quasiPeriodic_driftVar_asymptotics` (`QuasiPeriodic.lean`).
  - Keeping $N\omega$ as written in `main.tex:770` holds at the $\mathcal{O}(N^{-2})$ convergence rate (`Papers.arxiv_2507_18617.quasiPeriodic_driftVar_asymptotics_sq`), preserving the saturation limit $\sum_\omega \frac{A_\omega}{4\sin^2(\omega/2)}$ and $\gamma(N) \to 0$ (`quasiPeriodic_meanDriftVar_tendsto`, `quasiPeriodic_diffusionExponent_tendsto_zero`, `boolFlip_meanDriftVar_tendsto`).
