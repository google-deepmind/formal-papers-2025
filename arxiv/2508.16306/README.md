# A Sharp KL-Convergence Analysis for Diffusion Models under Minimal Assumptions (`arXiv:2508.16306v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Sharp KL-Convergence Analysis for Diffusion Models under Minimal Assumptions*
- **Author(s)**: Nishant Jain, Tong Zhang
- **Copyright**: Copyright © 2025 Nishant Jain, Tong Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.16306 (`arXiv:2508.16306v1`); arXiv stat.ML (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of the mathematical theory in Nishant Jain and Tong Zhang, *A Sharp KL-Convergence Analysis for Diffusion Models under Minimal Assumptions* (`arXiv:2508.16306v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axiomatized theorems or open-conjecture assumptions.

All definitions, intermediate lemmas (Appendix A, Lemmas A.1–A.19), main KL-convergence guarantees (Theorem 3.1 and Corollary 3.2), a sharp `d = 1` counterexample (`exists_counterexample_main_theorem_dim_one` and `not_main_theorem_non_smooth_dim_one`) to the literal `d = 1` statement of Theorem 3.1 together with its repaired `d ≥ 1` form, and a joint non-vacuity witness on a non-Gaussian two-dimensional distribution are formalized on canonical Euclidean, Gaussian, ODE-flow, and Kullback–Leibler divergence carriers (`EuclideanSpace ℝ (Fin d)`, `ProbabilityTheory.stdGaussian`, `ProbabilityTheory.multivariateGaussian`, `TauCeti.Probability.multivariateGaussianPDFReal`, `InformationTheory.klDiv`, and `ODE.nonautFlowGlobal`) inside `namespace Papers.arxiv_2508_16306`. Minor discrepancies identified during formalization (each repairable without changing the main asymptotic complexity) are documented below under `## Formalization Notes`.

## Module Map

Modules: [`Papers/arxiv_2508_16306/`](Papers/arxiv_2508_16306/)

| Module | Contents & Source Correspondence |
|---|---|
| [`Defs.lean`](Papers/arxiv_2508_16306/Defs.lean) | Forward OU and rescaled Gaussian-smoothed processes (`ouMarginal`, `rescaledMarginal`, `ouDensity`, `rescaledDensity`), posterior measure, true and rescaled scores/Jacobians/Laplacians, Probability Flow ODE fields/flows (`pfFlow`, `rescaledPFFlow`), Algorithm 1 transition kernels and marginals (`algMarginal`), grid/schedule predicates (`IsValidGrid`, `IsStepSchedule`), Assumptions 2.1–2.2 (`ScoreEstimationBound`, `HasSecondMoment`), and `laplacianConstant`. |
| [`GaussianSmoothing.lean`](Papers/arxiv_2508_16306/GaussianSmoothing.lean) | Pushforward and `withDensity` bridges between `(p_t, s)` and `(q_t, s_r)`, joint `C^∞` space-time smoothness and positivity of densities, and differentiation under the data integral. |
| [`PosteriorTweedie.lean`](Papers/arxiv_2508_16306/PosteriorTweedie.lean) | Bayes posterior disintegration `P_{Y \| Z = z}`, standardized Gaussian residual law, rescaled Fokker–Planck equation `∂_t q_t = e^{2t} Δ q_t`, first- and second-order Tweedie identities (Lemmas A.5 and A.6), and density-Laplacian ratio identities (Lemma A.14). |
| [`ScoreMoments.lean`](Papers/arxiv_2508_16306/ScoreMoments.lean) | Gaussian and chi-squared moment bounds (Lemma A.7), rescaled score and Jacobian moment bounds including sharp combined Jacobian–quartic bounds (Lemma A.8), and Gaussian-smoothed integration-by-parts identities. |
| [`KLDecomposition.lean`](Papers/arxiv_2508_16306/KLDecomposition.lean) | Forward OU semigroup property, conditional Gaussian KL identity (Lemma A.1), data-processing and chain-rule KL decomposition along Algorithm 1 (Lemma A.2), squared `L²` midpoint split and original-to-rescaled algebraic bridge (Lemma A.3), and forward-OU Gaussian initialization bounds (`e^{-2T}` and `e^{-T}`). |
| [`ProbabilityFlowGrowth.lean`](Papers/arxiv_2508_16306/ProbabilityFlowGrowth.lean) | Linear spatial growth of the rescaled score and PF-ODE field, smooth radial cutoffs, and global `C^∞`-diffeomorphism well-posedness of the rescaled and forward OU Probability Flow ODEs without moment assumptions. |
| [`ProbabilityFlow.lean`](Papers/arxiv_2508_16306/ProbabilityFlow.lean) | Pushforward marginal invariance of `rescaledMarginal` and `ouMarginal` under the Probability Flow ODE (via Liouville's determinant formula and Jacobian change of variables), Taylor remainder, and rescaled/original discretization error bounds (Lemma A.4). |
| [`ScoreFPE.lean`](Papers/arxiv_2508_16306/ScoreFPE.lean) | Score Fokker–Planck equation `∂_t s_r = e^{2t}(Δ s_r + ∇ ‖s_r‖²)` (Lemma A.9) and pointwise spatial formula for the material score derivative `s'_r(t, z)`. |
| [`ScoreEnvelope.lean`](Papers/arxiv_2508_16306/ScoreEnvelope.lean) | Gaussian-convolved data majorant `convGaussPDF`, posterior cubic moment envelope `posteriorCubeMoment`, and higher-order spatial partial identities for `q_t` and `s_r`. |
| [`ScoreDomination.lean`](Papers/arxiv_2508_16306/ScoreDomination.lean) | Uniform `[a, b] ⊂ (0, ∞)` pointwise polynomial-envelope bounds and `L¹(volume)` domination for `q_t`, `s_r`, `∇ s_r`, and their derivatives. |
| [`ScoreRegularity.lean`](Papers/arxiv_2508_16306/ScoreRegularity.lean) | Reusable Leibniz differentiation rule under `rescaledMarginal pData t` and the spatial expansion of `E_{q_t}[‖s'_r(t, z)‖²]` (Lemma A.10). |
| [`ScoreIdentities.lean`](Papers/arxiv_2508_16306/ScoreIdentities.lean) | Exact time derivatives of `E_{q_t}[‖s_r‖²]` (Lemma A.11) and `E_{q_t}[‖s_r‖^m]` for `m ≥ 2` (Lemma A.12), and upper bounds on `X_m`, `X'_m`, and `E_{q_t}[‖(∇ s_r) s_r‖²]` (Lemma A.13). |
| [`SpatialChiSquared.lean`](Papers/arxiv_2508_16306/SpatialChiSquared.lean) | Pointwise posterior norm bound on `‖∇ s_r‖_F²`, chi-squared combined moment inequality, and the Young–Jensen bound on `∫ Δ q_t ‖∇ s_r‖_F²` for `d ≥ 2`, `d = 1`, and unified `d ≥ 1` (Lemma A.15). |
| [`JacobianFourthOrder.lean`](Papers/arxiv_2508_16306/JacobianFourthOrder.lean) | Fourth-order spatial Gaussian derivatives, third-order score partial quotient rule, and uniform `[a, b]` posterior quartic moment bounds supporting Lemma A.16. |
| [`JacobianDeriv.lean`](Papers/arxiv_2508_16306/JacobianDeriv.lean) | Exact time-derivative identity for `t ↦ E_{q_t}[‖∇ s_r(t, z)‖_F²]` and `q_t`-integrability of `⟪Δ s_r, ∇‖s_r‖²⟫`. |
| [`ScoreLaplacianTrace.lean`](Papers/arxiv_2508_16306/ScoreLaplacianTrace.lean) | Exact integration-by-parts identity for `E_{q_t}[⟪Δ s_r, (∇ s_r) s_r⟫]`, pointwise posterior covariance bound on `tr((∇ s_r)³)`, and chi-squared pairing moment bounds supporting Lemma A.16. |
| [`ScoreLaplacianBounds.lean`](Papers/arxiv_2508_16306/ScoreLaplacianBounds.lean) | Literal spatial Laplacian score bound with exact `6 / 13` fourth-moment coefficient and unified `1 ≤ d` dependence (Lemma A.16), plus sharp and literal material-derivative bounds (Lemma A.17). |
| [`MomentDerivIntegrability.lean`](Papers/arxiv_2508_16306/MomentDerivIntegrability.lean) | Interval integrability on `[a, b] ⊂ (0, ∞)` of `u ↦ e^{4u} E_{q_u}[‖s'_r‖²]` and the three moment time derivatives used to integrate Lemma A.17. |
| [`SpatialBounds.lean`](Papers/arxiv_2508_16306/SpatialBounds.lean) | Telescoping potentials `discretizationPotentialR` (`R(t)`) and `discretizationPotentialR1` (`R₁(t)`), their inverse-variance upper bounds, literal Lemma A.18 with exact `e^{h'_k}` and `e^{h'_k} - 1` factors (`rescaled_discretization_error_bound`), and its companion `e^{2 h'_k}` bound (`rescaled_discretization_error_bound_exp_two`). |
| [`ScheduleUtility.lean`](Papers/arxiv_2508_16306/ScheduleUtility.lean) | Utility calculus functions `f, g` and factor-of-two companions (Lemma A.19), strict monotonicity and Mean Value Theorem bounds, and grid/step-size comparison inequalities. |
| [`ScheduleCalculus.lean`](Papers/arxiv_2508_16306/ScheduleCalculus.lean) | Two-step increments `twoStepSize`, all-regime telescoping-coefficient bounds (`telescopingCoeffR`, `telescopingCoeffR1`), IVT existence of the step schedule `h_k = c min(1, t_k)`, rate bounds on `c`, and uniform upper bound `laplacianConstant d ≤ e^{18}`. |
| [`DiscretizationTelescoping.lean`](Papers/arxiv_2508_16306/DiscretizationTelescoping.lean) | `e^{2 h'_k}`-weighted telescoping weights `telescopingCoeffR2` and `telescopingCoeffR1_2`, `O(c³)` step-two difference bounds, two-step summation-by-parts inequality, and absorption of `d² c²` into `(d + m₂) e^{-2T} + d² c³ K`. |
| [`DiscretizationAggregation.lean`](Papers/arxiv_2508_16306/DiscretizationAggregation.lean) | Per-step original-to-rescaled discretization translation and grid-wide summation `sum_step_discretization_le` yielding `O(d² c² + d² c³ K)`. |
| [`TheoremCounterexample.lean`](Papers/arxiv_2508_16306/TheoremCounterexample.lean) | Explicit `d = 1` counterexample (`exists_counterexample_main_theorem_dim_one`) and direct negation (`not_main_theorem_non_smooth_dim_one`) showing that Theorem 3.1 fails as literally stated at `d = 1` under `K > d(log(1/δ) + T)`. |
| [`MainTheorem.lean`](Papers/arxiv_2508_16306/MainTheorem.lean) | Fixed-schedule `e^{-2T}` convergence bound (`klDiv_ouMarginal_algMarginal_le_of_stepSchedule`), repaired `d ≥ 1` Theorem 3.1 (`exists_stepSchedule_klDiv_le`), literal `d ≥ 2` Theorem 3.1 (`main_theorem_non_smooth`), Corollary 3.2 (`corollary_iteration_complexity` and `exists_iteration_complexity_klDiv_le`), and joint non-vacuity witness on a non-Gaussian `d = 2` two-point mixture (`non_vacuity_main_theorem_twoPointMixture`). |

## Key Formalized Statements

- **Theorem 3.1 (literal `d ≥ 2` form)**: `Papers.arxiv_2508_16306.main_theorem_non_smooth`
- **Theorem 3.1 (repaired `d ≥ 1` form)**: `Papers.arxiv_2508_16306.exists_stepSchedule_klDiv_le`
- **Theorem 3.1 (general fixed-schedule `e^{-2T}` form)**: `Papers.arxiv_2508_16306.klDiv_ouMarginal_algMarginal_le_of_stepSchedule`
- **Theorem 3.1 (`d = 1` literal counterexample & negation)**: `Papers.arxiv_2508_16306.exists_counterexample_main_theorem_dim_one` and `Papers.arxiv_2508_16306.not_main_theorem_non_smooth_dim_one`
- **Corollary 3.2 (iteration complexity)**: `Papers.arxiv_2508_16306.corollary_iteration_complexity` and `Papers.arxiv_2508_16306.exists_iteration_complexity_klDiv_le`
- **Joint non-vacuity witness**: `Papers.arxiv_2508_16306.non_vacuity_main_theorem_twoPointMixture`

## Formalization Notes

During formalization of `arXiv:2508.16306v1` (`main.tex`), the following minor discrepancies were identified and resolved without affecting the paper's main asymptotic complexity guarantees:

1. **Algorithm 1 (`main.tex:143-160`, `arXiv:2508.16306v1`) — reverse-loop indexing**:
   - The pseudocode in Algorithm 1 initializes $\hat{p}'_{t_K} = \mathcal{N}(0, I_d)$ (`main.tex:147`) and writes the reverse loop over $k = K, K - 1, \ldots, 1$ (`main.tex:149`), which at $k = 1$ would reference $h_0 = t_0 - t_{-1}$ and produce $\hat{x}'_0$.
   - However, the paper's problem setup (`main.tex:140`), output and joint-density lines (`main.tex:156, 158`), Figure 1 (`main.tex:190`), and KL chain-rule proof (`main.tex:239-242, 1136-1143`) all specify the grid $0 < \delta = t_0 < t_1 < \cdots < t_K < t_{K+1} = T$, initialize at $\hat{p}_{t_{K+1}} = \mathcal{N}(0, I_d)$, iterate $k = K + 1, K, \ldots, 2$, and output $\hat{x}'_1$ at $t_1$ with joint law on $(\hat{x}'_1, \ldots, \hat{x}'_{K+1})$.
   - `Papers.arxiv_2508_16306.algMarginal` (`Defs.lean`) implements this consistent $k = K + 1, \ldots, 2$ recursion from $t_{K+1}$ down to $t_1$.

2. **Theorem 3.1 (`main.tex:206-216`, `arXiv:2508.16306v1`) — `d = 1` boundary case and grid guards**:
   - The source statement assumes `K > d (log(1/δ) + T)` and asserts existence of a step-size schedule `h_k = c min(1, t_k)` with `c < (log(1/δ) + T) / K` satisfying $\mathrm{KL}(p_{t_1} \Vert \hat{p}_{t_1}) \lesssim (d + m_2) e^{-T} + d^2 c^3 K + T \varepsilon_{\mathrm{score}}^2$.
   - When `d = 1`, `K > 1 · (log(1/δ) + T)` only implies `c < 1` rather than `c < 1/2`. In the exponential step-size regime `t_{k-1} = (1 - c) t_k`, letting `c = 1 - η → 1⁻` forces `h_{k-1} = O(η)` while `h'_k = h_k + h_{k-1} = Ω(1)`, causing the score-error weight `(e^{-2 h_{k-1}} / (1 - e^{-2 h_{k-1}})) (e^{h'_k} - 1)^2` to diverge as `Ω(1 / η)`.
   - **Formal counterexample & disproof**: `Papers.arxiv_2508_16306.exists_counterexample_main_theorem_dim_one` and `Papers.arxiv_2508_16306.not_main_theorem_non_smooth_dim_one` (`TheoremCounterexample.lean`, proved under standard Lean axioms) exhibit, for every `C : ℝ` and `εScore > 0`, explicit `δ ∈ (0, 1)`, `T ≥ 1`, `K : ℕ`, `c ∈ (0, 1)` with `K > 1 · (log(1/δ) + T)`, `pData = Measure.dirac 0` (`m₂ = 0`), and a score estimator `sHat` satisfying `ScoreEstimationBound`, whose KL error strictly exceeds `C * ((1 + 0) e^{-T} + 1^2 c^3 K + T εScore^2)`.
   - **Repair & boundary conditions**: The literal Theorem 3.1 holds verbatim for all `d ≥ 2` (`Papers.arxiv_2508_16306.main_theorem_non_smooth`), where `K > d (log(1/δ) + T)` implies `c < 1 / d ≤ 1 / 2`. For all `d ≥ 1`, strengthening the step-count hypothesis to `max 2 d * (log(1/δ) + T) < K` (or fixing `c ∈ (0, 1/2)` with `d (log(1/δ) + T) ≤ K`) yields the full bound (`Papers.arxiv_2508_16306.exists_stepSchedule_klDiv_le` and `Papers.arxiv_2508_16306.klDiv_ouMarginal_algMarginal_le_of_stepSchedule`). The formal statements also make explicit the boundary conditions `δ < T` (forced by `0 < δ = t_0 < ... < t_{K+1} = T` at `main.tex:209`) and `0 < δ ≤ 1` (implicitly assumed by `δ = (1 - c)^M` at `main.tex:1110`).

3. **Lemma A.15 (`main.tex:841-872`, `arXiv:2508.16306v1`) — `C_d` at `d = 1`**:
   - The constant $C_d = \frac{(1 + 2 (\log d) / d + 6 / d)^{\log d + 3}}{1 + \log d}$ (`main.tex:847`) arises from taking $l = 1 + \log d$ and $m = 1 + 1 / \log d$ in Young's inequality (`main.tex:868`), where $1 / \log d$ is singular at $d = 1$.
   - For `d ≥ 2`, the literal Lemma A.15 inequality is proved verbatim in `Papers.arxiv_2508_16306.integral_scalarLaplacian_rescaledDensity_mul_jacobian_sq_le` (`SpatialChiSquared.lean`). At `d = 1`, taking `l = m = 2` gives `integral_scalarLaplacian_rescaledDensity_mul_jacobian_sq_le_one`, and both cases are unified for all `1 ≤ d` in `integral_scalarLaplacian_rescaledDensity_mul_jacobian_sq_le_unified` via `laplacianConstant d` (uniformly bounded by `e^{18}` in `ScheduleCalculus.laplacianConstant_le_exp_eighteen`).

4. **Lemma A.16 (`main.tex:878-931`, `arXiv:2508_16306v1`) — proof-step adjustment**:
   - The stated inequality of Lemma A.16 holds verbatim for all `d ≥ 2` (and for all `1 ≤ d` with `laplacianConstant d` as above), while the proof sketch at `main.tex:912, 928` has a minor algebraic slip in expanding `-2 ‖a‖² - 6 ⟪a, b⟫ - 4 ‖b‖²` and drops `C_d` on line 928.
   - `Papers.arxiv_2508_16306.integral_norm_vecLaplacian_rescaledScore_sq_le` (`ScoreLaplacianBounds.lean`, using `ScoreLaplacianTrace.lean`) proves the literal Lemma A.16 inequality verbatim with the exact `6 / 13` fourth-moment coefficient and `(8 C_d d²) / (13 (e^{2t}-1)³)` spatial term via integration by parts (`integral_vecLaplacian_inner_jacobian_mul_score`) and the posterior covariance trace bound on `tr((∇ s_r)³)` (`trace_rescaledScoreJacobian_cube_le`); Lemma A.17 (`integral_norm_rescaledScoreMaterialDeriv_sq_le` and `integral_norm_rescaledScoreMaterialDeriv_sq_le_sharp`) likewise holds verbatim.

5. **Lemma A.18 (`main.tex:960-993`, `arXiv:2508.16306v1`) — proof-step adjustment for `e^{h'_k}`**:
   - In the proof of Lemma A.18 (`main.tex:974`), the factor `e^{-2 t_{k-2}} e^{2 t}` on `[t_{k-2}, t_k]` is bounded by `e^{h'_k}` (`h'_k = t_k - t_{k-2}`), whereas `t - t_{k-2} ≤ h'_k` directly gives `e^{2(t - t_{k-2})} ≤ e^{2 h'_k}`.
   - Integrating by parts directly before bounding the boundary terms shows that the literal statement of Lemma A.18 with exact `e^{h'_k}` and `e^{h'_k} - 1` factors still holds verbatim (`Papers.arxiv_2508_16306.rescaled_discretization_error_bound`, `SpatialBounds.lean`), alongside the companion `e^{2 h'_k}` bound (`rescaled_discretization_error_bound_exp_two`) used in `DiscretizationAggregation.sum_step_discretization_le`.

6. **Corollary 3.2 (`main.tex:224-227`, `arXiv:2508.16306v1`) — `e^{-2T}` initialization rate, `K` scaling, and boundary guards**:
   - Substituting `T = log((d + m_2) / ε_score)` (`main.tex:225`) into `(d + m_2) e^{-T}` gives `ε_score` rather than `ε_score²`; achieving `Õ(ε_score²)` uses the sharper forward-OU bound `(d + m_2) e^{-2T}` (proved under Assumption 2.2 in `toReal_klDiv_ouMarginal_stdGaussian_le_exp_neg_two_mul`, `KLDecomposition.lean`).
   - In addition, `main.tex:226` writes $K = \Theta(d (\log(1/\delta))^{3/2} / \varepsilon_{\mathrm{score}})$ (omitting $+ T$) and `main.tex:338` writes $K = \Theta(d \log^{3/2}(T/\delta) / \varepsilon)$ alongside $c \lesssim (\log(1/\delta) + T)/K$, whereas bounding $d^2 c^3 K \le \varepsilon_{\mathrm{score}}^2$ with $c \le (\log(1/\delta) + T)/K$ requires $K \ge d (\log(1/\delta) + T)^{3/2} / \varepsilon_{\mathrm{score}}$.
   - `Papers.arxiv_2508_16306.klDiv_ouMarginal_algMarginal_le_of_stepSchedule` preserves the `e^{-2T}` initialization term, and `Papers.arxiv_2508_16306.corollary_iteration_complexity` / `exists_iteration_complexity_klDiv_le` (`MainTheorem.lean`) prove `KL(p_{t_1} ‖ p̂_{t_1}) ≤ C log((d + m_2) / ε_score) ε_score²` at `T = log((d + m_2) / ε_score)` and `K = Θ(d (log(1/δ) + T)^{3/2} / ε_score)`, making explicit the natural regime guards `e * ε_score ≤ d + m_2` (ensuring `T ≥ 1`), `0 < δ < 1` (ensuring `δ < T` and `δ ≤ 1`), and `2 ≤ d`, `ε_score ≤ 1` in `exists_iteration_complexity_klDiv_le`.

## Verification

All modules compile without `sorry` and depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), verified by:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2508_16306'
```
