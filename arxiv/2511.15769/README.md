# Models with Accelerated Failure Conditionals

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jared N. Lakhani, *"Models with Accelerated Failure Conditionals"* (`arXiv:2511.15769v1`), compiled from `main.tex`.

## Formalization Notes

The items below document mathematical discrepancies verified in the compiled LaTeX source `main.tex` (`arXiv:2511.15769v1`) under the paper's standing assumptions, together with compiling Lean counterexamples and amended formulations proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Unconditional non-increasing density remark (`main.tex:147-149`)**:
   - *Source statement*: For distributions with $f_1'(t) \le 0$, states that $S(t) = \frac{f_1(t)}{[t f_1(t)]'} \ge 1$ for $t \ge 0$, *"hence $\beta'(x) \le h_0(x)\beta(x)$"*.
   - *Counterexamples (`Exponential.lean`, `Gamma.lean`)*:
     - `expDensity_one_deriv_neg`, `expDensity_one_strictAntiOn`, and `expDensity_one_scaleScore_counterexample` show that `expDensity 1` satisfies $f_1'(t) = -e^{-t} < 0$ everywhere on $(0, \infty)$, yet `[t f₁(t)]'(1) = 0` with `afcScaleScore (expDensity 1) 1 = 0 < 1` and `[t f₁(t)]'(2) = -e^{-2} < 0` with `afcScaleScore (expDensity 1) 2 = -1 < 1`.
     - Sufficiency fails without $0 \le \beta'(x)$: `exp_beta_le_hazard_mul_not_sufficient_counterexample` shows $\beta(x) = e^{-2x}$ satisfies $\beta'(1) \le h_0(1)\beta(1)$ while `afcJointDensity (expSurvival 1) (expDensity 1) (expDensity 1) β β' 1 (2 * Real.exp 2) = -Real.exp (-5) < 0`.
     - Necessity fails when $c^* > 1$: `gammaDensity_one_half_deriv_neg` and `gamma_half_deriv_neg_exceeds_one_mul_hazard` show `gammaDensity 1 (1 / 2)` is strictly decreasing with $f_1'(t) < 0$ everywhere on $(0, \infty)$, yet $c^* = \inf_{t \in (0, 1/2)} S(t) = 2$, `0 < gammaJointDensity 1 1 (1 / 2) 1 1 x y` for all $x, y > 0$, and `deriv (gammaAccel 1 1 1 (1 / 2) 1) x = 2 h₀(x) β(x) > h₀(x) β(x)` for all $x > 0$.
   - *Repair (`HazardBounds.lean`)*: `one_le_afcScaleScore_of_deriv_nonpos` and `one_le_sInf_afcScaleScore_of_deriv_nonpos` restrict to the positive-derivative locus `{t > 0 | 0 < [t f₁(t)]'}`, proving $1 \le c^*$; `afcJointDensity_nonneg_of_deriv_nonpos_of_nonneg_le` proves joint-density nonnegativity under the sharp two-sided bound `0 ≤ β'(x) ≤ (f₀(x) / S₀(x)) * β(x)`.

2. **Free vs. universally quantified $\tau$ in Theorem 2 (part (1), `main.tex:216-222`)**:
   - *Source statement*: Conditions $A$ (`0 \le r(x,\tau) \le 1` for all `x > 0`) and $B$ (`\tau \in (0, 1]`) are written with a single free parameter $\tau$, and part (1) states $(A \wedge B) \Rightarrow C$ ($\phi(x) = x h_0(x)$ non-decreasing on $(0, \infty)$). In the proof (`main.tex:231`), $\tau := y/x$ varies over $(0, 1]$ depending on $0 < y < x$.
   - *Counterexample (`HazardBounds.lean`)*: `exists_smoothLifetimePair_abc_fixed_tau_counterexample` exhibits a smooth lifetime pair `(abcCounterexampleSurvival, abcCounterexampleDensity)` satisfying `IsSmoothLifetimePair`, `0 < h₀ x`, fixed $\tau = 1/100 \in (0, 1]$, and `0 ≤ hazardRatio h₀ x (1/100) ≤ 1` for all `x > 0`, yet `¬ MonotoneOn (scaledHazard h₀) (Ioi 0)` (in fact `scaledHazard h₀ 2 < scaledHazard h₀ 1`).
   - *Repair (`HazardBounds.lean`)*: `scaledHazard_monotoneOn_of_forall_tau_Ioc` and `scaledHazard_monotoneOn_of_forall_tau_Icc` prove the universal-$\tau$ form: if $0 \le r(x,\tau) \le 1$ holds for all $\tau \in (0,1]$ (or $[0,1]$) and all $x > 0$, then `scaledHazard h₀` is non-decreasing on `(0, ∞)`.

3. **Degenerate $p = 0$, constant-$g$ case in Theorem 4 (`main.tex:1342-1376`)**:
   - *Source statement*: Assumes `h₀(x) = C x^{p-1} g(x)` with $C > 0$, $p \ge 0$, and $g : (0,\infty) \to (0,\infty)$ non-decreasing, and claims `0 ≤ r(x, τ) ≤ 1` iff `0 ≤ τ ≤ 1`. The proof (`main.tex:1373`) writes $\tau^p > 1$ when $\tau > 1$, which fails at $p = 0$ (where $\tau^0 = 1$) if $g$ is constant.
   - *Counterexample (`HazardBounds.lean`)*: `factor_hazard_p_zero_const_counterexample` takes $C = 1$, $p = 0$, $g(x) = 1$, $h_0(x) = x^{-1}$, and $\tau = 2$, yielding `hazardRatio h₀ x 2 = 1 ∈ [0, 1]` for all $x > 0$ even though $2 \notin [0, 1]$. (This hazard function `x⁻¹` does not come from a genuine `IsSmoothLifetimePair`, since `not_scaledHazard_const_of_isSmoothLifetimePair` rules out constant `x h₀(x)` on any smooth lifetime distribution.)
   - *Repair (`HazardBounds.lean`)*: `hazardRatio_bounds_iff_of_factor_hazard` proves equivalence under the non-degeneracy hypothesis `0 < p ∨ ∃ x₁ > 0, ∃ x₂ > 0, g x₁ ≠ g x₂`; `hazardRatio_bounds_iff_of_factor_hazard_smoothLifetime` removes the non-degeneracy hypothesis whenever `h₀` arises from an `IsSmoothLifetimePair`.

4. **Lomax first-marginal density exponent (`main.tex:350`)**:
   - *Source statement*: Prints $f_X(x) = \alpha\lambda (\alpha x + 1)^{-(\alpha + 1)}$, replacing the shape parameter $\lambda$ in the exponent with the rate parameter $\alpha$.
   - *Counterexample (`Lomax.lean`)*: `lomax_printed_fst_density_not_unit_integral` proves at $\alpha = 1$, $\lambda = 2$ that the true marginal density is `-deriv (lomaxSurvival 1 2) 1 = 1/4 ≠ 1/2`, and the printed formula integrates over `(0, ∞)` to $2 \neq 1$.
   - *Repair (`Lomax.lean`)*: `lomaxDensity` uses exponent `-(\lambda + 1)`, matching `-S_0'(x)` and `generalizedParetoMeasure (1 / (α * lam)) (1 / lam)`.

5. **Monotonicity of $g(x) = (\alpha x + 1)^{-1}$ in the Lomax hazard factorization (`main.tex:357`)**:
   - *Source statement*: Writes $h_0(x) = C x^{p-1} g(x)$ with $C = \alpha \lambda$, $p = 1$, and $g(x) = 1 / (\alpha x + 1)$, stating that $g(x)$ is non-decreasing for $x > 0$.
   - *Counterexample (`Lomax.lean`)*: `lomax_factor_g_strictAntiOn` proves that for every $\alpha > 0$, `fun x ↦ 1 / (α * x + 1)` is strictly decreasing (`StrictAntiOn` and `¬ MonotoneOn`) on `(0, ∞)`.
   - *Repair (`Lomax.lean`)*: The intended admissibility conclusion $\tau \in [0, 1]$ remains true because `scaledHazard` for the Lomax hazard equals $\alpha\lambda x / (\alpha x + 1)$, which is strictly increasing on `(0, ∞)` (`strictMonoOn_scaledHazard_lomax`); `lomax_hazardRatio_bounds_iff` establishes the equivalence directly via Theorem 2.

6. **Monotonicity of $g(x) = ((\alpha x)^\lambda + 1)^{-1}$ in the Log-Logistic hazard factorization (`main.tex:498-499`)**:
   - *Source statement*: Writes $h_0(x) = C x^{p-1} g(x)$ with $C = \lambda \alpha^\lambda$, $p = \lambda$, and $g(x) = 1 / ((\alpha x)^\lambda + 1)$, stating that $g(x)$ is non-decreasing for $x > 0$.
   - *Counterexample (`LogLogistic.lean`)*: `logLogistic_factor_g_strictAntiOn` proves that for all $\alpha, \lambda > 0$, `fun x ↦ 1 / ((α * x) ^ lam + 1)` is strictly decreasing (`StrictAntiOn` and `¬ MonotoneOn`) on `(0, ∞)`.
   - *Repair (`LogLogistic.lean`)*: The intended conclusion $\tau \in [0, 1]$ holds directly because the scaled hazard $\lambda (\alpha x)^\lambda / ((\alpha x)^\lambda + 1)$ is strictly increasing on `(0, ∞)` (`strictMonoOn_scaledHazard_logLogistic`), proved in `logLogistic_hazardRatio_bounds_iff`.

7. **Omitted factor $\beta(x)$ in the Gamma extreme acceleration ODE (`main.tex:596`)**:
   - *Source statement*: Prints $\beta'(x) = \frac{1}{\nu}\frac{\alpha^\lambda}{\Gamma(\lambda,\alpha x)} x^{\lambda - 1} e^{-\alpha x}$, omitting the factor $\beta(x)$ present in the upper bound on `main.tex:594` and solved to $\beta(x) = \gamma [\Gamma(\lambda)/\Gamma(\lambda,\alpha x)]^{1/\nu}$.
   - *Counterexample (`Gamma.lean`)*: `gamma_printed_ode_missing_beta_counterexample` proves at $(\alpha, \lambda, \gamma, \nu, x) = (1, 1, 2, 1, 1)$ that `deriv (gammaAccel 1 1 2 1 1) 1 = 2 * Real.exp 1`, whereas the printed RHS without $\beta(1)$ evaluates to $1 \neq 2 e$.
   - *Repair (`Gamma.lean`)*: `hasDerivAt_gammaAccel_one` proves the exact ODE including the multiplicative factor `gammaAccel α lam γ ν 1 x`.

8. **Independence boundary $\tau = 0$ singularity in the Exponential Lambert-$W_{-1}$ simulator (`main.tex:608-611`)**:
   - *Source statement*: Section 2 allows $\tau \in [0, 1]$ (`main.tex:303`), yet `main.tex:609` divides by $\tau$ in $Y = -\frac{\tau W((U-1)e^{-1/\tau}/\tau) + 1}{\gamma \tau e^{\alpha\tau x}}$.
   - *Counterexample (`Exponential.lean`)*: `expCondInvTransform_tau_zero_counterexample` proves `expCondInvTransform α γ 0 x u = 0` for all $\alpha, \gamma, x, u$, disagreeing with `(expMeasure γ).quantile u = -Real.log (1 - u) / γ > 0` for all $\gamma > 0$ and $u \in (0, 1)$.
   - *Repair (`Exponential.lean`)*: `expCondMeasure_tau_zero` shows `expCondMeasure α γ 0 x = expMeasure γ`, `map_neg_log_one_sub_div_uniform` pushes forward `Uniform(0, 1)` via `u ↦ -Real.log (1 - u) / γ` to `expMeasure γ`, and `map_expCondSim_uniform` proves the piecewise simulator `expCondSim` (`if τ = 0 then -Real.log (1 - u) / γ else expCondInvTransform α γ τ x u`) recovers `expCondMeasure α γ τ x` for all $\tau \in [0, 1]$.

9. **Insufficient $M_1, M_2 > 0$ condition for consistent asymptotically normal MMEs (`main.tex:1272`)**:
   - *Source statement*: Appendix B (`main.tex:1272`) states that *"If $M_1, M_2 > 0$, consistent asymptotically normal method of moment estimates (m.m.e's) are acquired"*.
   - *Counterexamples (`Lomax.lean`, `Exponential.lean`)*:
     - `lomax_pos_mean_infinite_var_counterexample` proves that `lomaxJointMeasure 1 (3 / 2) (3 / 2) 1 (1 / 2)` has positive finite marginal means $\mathbb{E}[X] = \mathbb{E}[Y] = 2 > 0$, yet `¬ MemLp Prod.fst 2 P` and `¬ MemLp Prod.snd 2 P` (so marginal variances fail to exist, and $\lambda, \nu \le 4$ also precludes finite fourth moments for sample variance asymptotic normality).
     - `expMMETau_sampleCov_zero_counterexample` exhibits the positive constant sample `![(1, 1), (1, 1)]` with $M_1 = M_2 = 1 > 0$, where $S_1 = S_2 = S_{12} = 0$ and `expMMETau obs = -1 ≠ 0`.
   - *Repair*: Second-moment / fourth-moment regularity ($2 < \lambda, \nu$ for Lomax and Log-Logistic variances and MME recovery) and non-degenerate dispersion / covariance handling (`expMMETauRepaired`) are required.

10. **Second-coordinate variance printed for $S_1$ in Appendix B (`main.tex:1278`, affecting `main.tex:1295, 1303`)**:
    - *Source statement*: Defines $S_1 = \frac{1}{n}\sum_{i=1}^n (x_{2i} - M_2)^2$ (duplicating the definition of $S_2$ on `main.tex:1279`) and uses $S_1$ in $\tilde{\lambda} = 2 S_1 / (S_1 - M_1^2)$.
    - *Counterexample (`Lomax.lean`)*: `printed_sampleVarFst_mismatch_counterexample` gives both a three-point positive-quadrant sample `![(1, 1), (1, 1), (10, 16)]` where replacing $S_1$ with $S_2$ disagrees with `lomaxMMELambda`, and a population witness under `lomaxJointMeasure 2 3 4 1 0` where $M_1^2 < S_2$ holds yet $2 S_2 / (S_2 - M_1^2) = 64/23 \neq 3 = \lambda$.
    - *Repair (`Defs.lean`, `Lomax.lean`)*: `sampleVarFst` uses `(obs i).1 - sampleMeanFst obs` and `lomaxMME_recovery` proves exact recovery of $(\lambda, \alpha, \nu, \gamma)$ from `(sampleMeanFst, sampleVarFst, sampleMeanSnd, sampleVarSnd)`.

11. **Parameter symbol typo and $\tau = 0$ / $S_{12} = 0$ singularity in the Exponential MME (`main.tex:1286, 1290`)**:
    - *Source statement*: `main.tex:1286` prints $\tilde{\lambda} = \frac{1}{M_2}$ instead of $\tilde{\gamma} = \frac{1}{M_2}$, and `main.tex:1290` sets $\tilde{\tau} = -1 / (M_1 M_2 / S_{12} + 1)$ over $\tau \in [0, 1]$, dividing by $S_{12}$.
    - *Counterexample (`Exponential.lean`)*: `expMMETau_sampleCov_zero_counterexample` proves that whenever `sampleCov obs = 0` (the independence boundary $\tau = 0$), `expMMETau obs = -1 ≠ 0`.
    - *Repair (`Exponential.lean`)*: `expMMEGamma` uses rate $\gamma$, `expMMETauRepaired` assigns `0` when `sampleCov obs = 0` and `expMMETau obs` otherwise, `expMME_recovery_all` proves exact parameter recovery for all $\tau \ge 0$, and `exists_pos_sample_expMME_Icc` supplies a positive-quadrant sample witness across the closed interval $\tau \in [0, 1]$.

## Source & Attribution

- **Title**: *Models with Accelerated Failure Conditionals*
- **Author(s)**: Jared N. Lakhani
- **Copyright**: Copyright © 2025 Jared N. Lakhani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.15769 (`arXiv:2511.15769v1`); arXiv stat.ME (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Status

All formalized definitions, constructions, lemmas, theorems, joint densities, log-likelihoods, marginal laws, moments, covariances, Pearson correlations, global correlation extrema, Student-$t$ copula / Sklar density / quantile-simulation / MH acceptance identities, and method-of-moments recovery results across Sections 1–8.1 and Appendices A–C of `arXiv:2511.15769v1` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2511_15769` with zero `sorry`s. Eleven statement discrepancies observed in the preprint are documented with verified counterexamples and adjusted formulations in `## Formalization Notes`.

Empirical Monte Carlo output tables (Section 8.2), the two empirical data applications (TikTok and VIX/GC datasets in Section 9), qualitative discussion of heterogeneous mixture extensions (Section 10), and the numerical grid search reporting $\lambda^* \approx 5.06$ and $\rho_{\min} \approx -0.54076$ (`main.tex:550`) are empirical/numerical artifacts rather than mathematical theorems; the analytical $\nu \to \infty$ correlation limit `logLogisticRhoLim` and its universal bounds `-1 ≤ logLogisticRhoLim lam < 0` are proved formally in `LogLogistic.lean`.

## Module Map

| Module | Source Coverage | Key Formalized Contents |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_2511_15769/Defs.lean) | Section 1, 8.1, App B | `HasAcceleratedFailureConditionals`, `IsSmoothLifetimePair`, `afcScaleScore`, `afcJointDensity`, `afcJointMeasure`, `hazardRatio`, `scaledHazard`, `afcAccel`, sample moments, `mhAcceptRatio` |
| [JointMeasure.lean](Papers/arxiv_2511_15769/JointMeasure.lean) | Section 1 | Normalization of `afcJointMeasure`, `HasBivariatePDF`, `jointSurvival` identity, `HasAcceleratedFailureConditionals` realization, marginal laws, $L^1$ tail-subfactorized Hoeffding covariance |
| [DependenceSimulation.lean](Papers/arxiv_2511_15769/DependenceSimulation.lean) | Section 1 (Theorem 1), Section 8.1 | Positive-quadrant Hoeffding covariance integrals ($L^2$ and $L^1$ NQD), NQD/PQD and covariance signs, `bivariateTMeasure`, `studentTCopula`, `studentTCopulaDensity`, `hasDerivAt_studentTCopula_mixed`, Sklar joint density, `pearsonCorr_studentTCopula_quantile`, Step 3 marginal/copula simulation (`sklarCopula_studentTCopula_quantile_simulation`), MH log-acceptance ratio |
| [HazardBounds.lean](Papers/arxiv_2511_15769/HazardBounds.lean) | Section 1 (Theorem 2, Remarks 1–2), App C (Theorems 3–4) | Mixed-partial bounds (`S(t)`), repaired non-increasing density upper bound (`one_le_sInf_afcScaleScore_of_deriv_nonpos`, `afcJointDensity_nonneg_of_deriv_nonpos_of_nonneg_le`), extreme-bound ODE `β(x) = γ [F̄₀(x)]^{-c*}`, Theorem 2 equivalence & fixed-$\tau$ counterexample, Theorems 3–4 & $p=0$ counterexample |
| [Exponential.lean](Papers/arxiv_2511_15769/Exponential.lean) | Section 2, 8.1, App A.1, App B.1 | `expMeasure` marginals, `[-1/2, 0]` correlation, `expDensity 1` counterexamples, conditional CDF, Lambert-$W_{-1}$ simulator & repaired $\tau \in [0, 1]$ `map_expCondSim_uniform`, `expMMETauRepaired` & `expMME_recovery_all` |
| [Lomax.lean](Papers/arxiv_2511_15769/Lomax.lean) | Section 3, App A.2, App B.2 | `generalizedParetoMeasure` marginals, ${}_2F_1$ covariance (`1 < λ, ν`) & correlation (`2 < λ, ν`), sharp `[-1/2, 0]` range, MME recovery, `main.tex:350, 357, 1272, 1278` counterexamples (`lomax_pos_mean_infinite_var_counterexample`) |
| [Weibull.lean](Papers/arxiv_2511_15769/Weibull.lean) | Section 4, App A.3, App B.3 | `weibullMeasure` marginals, Gamma moments, correlation range `[-\sqrt{6}/\pi, 0]`, `tendsto_weibullRhoMin_one_atTop`, global lower bound `neg_sqrt_six_div_pi_le_weibullRhoMin`, MME scale/`τ` recovery |
| [LogLogistic.lean](Papers/arxiv_2511_15769/LogLogistic.lean) | Section 5, App A.4, App B.4 | `logLogisticMeasure` marginals, trigonometric moments, ${}_2F_1$ covariance (`1 < λ, ν`) & correlation (`2 < λ, ν`), `ν → ∞` limit `logLogisticRhoLim`, `-1 ≤ ρ < 0`, MME scale/`τ` uniqueness, `main.tex:498` counterexample |
| [HalfCauchy.lean](Papers/arxiv_2511_15769/HalfCauchy.lean) | Section 6, App A.5, App C (Theorem 5) | `halfCauchyMeasure` marginals, non-integrable expectations, Theorem 5 (`strictMonoOn_scaledHazard_halfCauchy`), joint density positivity, NQD, independence at `τ = 0` |
| [Gamma.lean](Papers/arxiv_2511_15769/Gamma.lean) | Section 7, App A.6, App C (Theorem 6) | `gammaMeasure` marginals, moments, Theorem 6 (`strictMonoOn_scaledHazard_gamma`), joint density positivity, NQD, `main.tex:147, 596` counterexamples (`gamma_half_deriv_neg_exceeds_one_mul_hazard`) |
