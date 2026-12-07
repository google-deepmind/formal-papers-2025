# Formalization of *A Data Augmentation Strategy for Deep Neural Networks with Application to Epidemic Modelling* (`arXiv:2502.21033v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the compartmental differential equations, nonlinear and cumulative incidence functions, parameter and incidence estimation problems, explicit-Euler optimal control and logistic regularization operators, and feed-forward and nonlinear autoregressive neural network forecasting architectures of Awais, Ali, Dimarco, Ferrarese, and Pareschi (`arXiv:2502.21033v2`).

## Formalization Notes

- **Paper**: Muhammad Awais, Abu Safyan Ali, Giacomo Dimarco, Federica Ferrarese, and Lorenzo Pareschi, *"A data augmentation strategy for deep neural networks with application to epidemic modelling"*, `arXiv:2502.21033v2` (`https://arxiv.org/abs/2502.21033v2`, LaTeX source `draft_arxiv_SIRNN.tex`, dated `2025-05-27`).

Two minor typographical discrepancies appear in the displayed discrete time-stepping and one-step control equations of Section 3.1. Both are straightforward sign, exponent, and time-index slips whose intended mathematical formulations are clear from the surrounding equations and proved in `Papers/arxiv_2502_21033/Estimation.lean`.

---

### 1. Sign in the Explicit-Euler Susceptible Update (Eq. (3.10))

- **Source location**: `draft_arxiv_SIRNN.tex`, Section 3.1, Eq. (3.10) (line 204), in `arXiv:2502.21033v2` (`2025-05-27`).
- **Note**: Eq. (3.10) writes the explicit time discretization of the generalized SIR dynamics in Eq. (2.2) as
  $$S^{n+1} = S^n + \Delta t\,\beta I^n S^n H^n, \qquad I^{n+1} = I^n + \Delta t\bigl(\beta I^n S^n H^n - \gamma I^n\bigr), \qquad R^{n+1} = R^n + \Delta t\,\gamma I^n,$$
  with a `+` sign in the susceptible update instead of the `-` sign corresponding to $\frac{dS(t)}{dt} = -\beta S(t) I(t) H(t, I(t))$ in Eq. (2.2) (line 101). Under the printed `+` sign, summing the three compartments shifts the total population fraction by $+2\Delta t\,\beta I^n S^n H^n > 0$ at every positive epidemic step rather than conserving $S + I + R = 1$ (lines 96 and 149).
- **Lean counterexample on intended-domain parameters**: `Papers.arxiv_2502_21033.printedSocialSIREulerStepS_sum_eq` and `Papers.arxiv_2502_21033.erratum_discr_eqs_italy_counterexample` (`Papers/arxiv_2502_21033/Estimation.lean`), evaluated at the paper's calibrated Italy pre-lockdown parameters $(\beta, \gamma) = (0.3107, 0.0328) \in [0, 0.6] \times [0, 0.06]$, daily step $\Delta t = 1$, normalized state $(S^n, I^n, R^n) = (9/10, 1/20, 1/20)$ with $S^n + I^n + R^n = 1$, and incidence $H^n = 1/2 \in [0, 1]$.
- **Formalized statement**: `Papers.arxiv_2502_21033.socialSIREulerStep` uses $S^{n+1} = S^n - \Delta t\,\beta I^n S^n H^n$, conserving total population identically (`socialSIREulerStep_sum`, `socialSIREulerRollout_sum`), preserving the normalized simplex under $\Delta t\,\beta \le 1$ and $\Delta t\,\gamma \le 1$ (`inNormalizedSimplex_socialSIREulerStep`, `inNormalizedSimplex_socialSIREulerRollout`), and achieving first-order local truncation consistency with Eq. (2.2) (`socialSIREulerStep_localTruncation_tendsto`).

---

### 2. Squared Exponent and Target Time Index in the One-Step Control Formula (Eqs. (3.11)–(3.12))

- **Source location**: `draft_arxiv_SIRNN.tex`, Section 3.1, Eq. (3.11) (line 211) and Eq. (3.12) (line 215), in `arXiv:2502.21033v2` (`2025-05-27`).
- **Note**: Approximating the sub-interval $L^2$ functional $\int_t^{t+\Delta t} \lVert \hat{I}(s) - I(s)\rVert^2\,ds$ of Eq. (3.9) (line 199) by the rectangle rule, Eq. (3.11) prints the linear difference
  $$\mathcal{J}^{\Delta t}(\hat{I}, I) = \Delta t\bigl(\hat{I}^{n+1} - I^{n+1}\bigr)$$
  without squaring the residual, and Eq. (3.12) states that minimizing over $H^n \in [0, 1]$ yields
  $$H^n = \mathbb{P}_{[0,1]}\!\left(\frac{\hat{I}^n - I^n + I^n \gamma \Delta t}{I^n S^n \beta \Delta t}\right)$$
  with $\hat{I}^n$ rather than $\hat{I}^{n+1}$ in the numerator. When $\beta, \Delta t, S^n, I^n > 0$, the unsquared linear expression $\Delta t(\hat{I}^{n+1} - I^{n+1}(H))$ is strictly decreasing in $H$ and is uniquely minimized on $[0, 1]$ at $H = 1$ independently of the data; meanwhile, for the squared rectangle-rule objective $\Delta t(\hat{I}^{n+1} - I^{n+1}(H))^2$, matching $I^{n+1}(H) = I^n + \Delta t(\beta I^n S^n H - \gamma I^n)$ to $\hat{I}^{n+1}$ requires $\hat{I}^{n+1}$ (not $\hat{I}^n$) in the numerator.
- **Lean counterexamples on intended-domain parameters**: `Papers.arxiv_2502_21033.erratum_discr_functional_italy_counterexample` and `Papers.arxiv_2502_21033.erratum_H_instaneous_italy_counterexample` (`Papers/arxiv_2502_21033/Estimation.lean`), evaluated at $(\beta, \gamma) = (0.3107, 0.0328) \in [0, 0.6] \times [0, 0.06]$, $\Delta t = 1$, normalized compartments $(S^n, I^n, R^n) = (9/10, 1/20, 1/20)$, $\hat{I}^n = 1/20$, and $\hat{I}^{n+1} = 11/200 \in (0, 1)$, where `printedInstantaneousIncidence` yields strictly positive squared residual while `instantaneousIncidence` achieves exact zero residual, and `printedDiscreteStepLoss` is uniquely minimized at $H = 1$.
- **Formalized statement**: `Papers.arxiv_2502_21033.discreteStepLossSq` restores the squared residual $\Delta t(\hat{I}^{n+1} - I^{n+1})^2$, and `Papers.arxiv_2502_21033.instantaneousIncidence` defines
  $$H^n_* = \mathbb{P}_{[0,1]}\!\left(\frac{\hat{I}^{n+1} - I^n + I^n \gamma \Delta t}{I^n S^n \beta \Delta t}\right),$$
  which is proved to be the unique global minimizer on $[0, 1]$ whenever $\beta, \Delta t, S^n, I^n > 0$ (`discreteStepLossSq_strong_convexity`, `isMinOn_instantaneousIncidence`, `discreteStepLossSq_eq_min_iff`) and to interpolate $\hat{I}^{n+1}$ exactly if and only if $I^n(1 - \gamma\Delta t) \le \hat{I}^{n+1} \le I^n(1 + (\beta S^n - \gamma)\Delta t)$ (`infectedEulerNext_instantaneousIncidence_eq_iff`).

## Source & Attribution

- **Title**: *A data augmentation strategy for deep neural networks with application to epidemic modelling*
- **Author(s)**: Muhammad Awais, Abu Safyan Ali, Giacomo Dimarco, Federica Ferrarese, Lorenzo Pareschi
- **Copyright**: Copyright © 2025 Muhammad Awais, Abu Safyan Ali, Giacomo Dimarco, Federica Ferrarese, Lorenzo Pareschi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.21033v2 (`arXiv:2502.21033v2`, `2025-05-27`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers.arxiv_2502_21033` are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no custom axioms.

- **Formalized mathematical content**: Every mathematical model, differential and discrete evolution equation, incidence rate family, continuous $L^2$ and discrete one-step optimization formulation, closed-form unit-interval projection control formula (together with repaired typographical slips documented in `## Formalization Notes`), logistic smoothing operator, piecewise linear grid interpolation, multilayer feed-forward (`FNN`) and nonlinear autoregressive (`NAR`) neural network architecture, combined real-and-synthetic empirical MSE loss, and open-loop/closed-loop forecast error propagation bound across Sections 2–4.
- **Empirical numerical experiments outside deductive scope**: The numerical MATLAB benchmarks in Sections 3.1 and 4.1 (`fmincon` + RK4 parameter calibration, `feedforwardnet` and `narnet` training with the Levenberg–Marquardt optimizer over 500 epochs on external GitHub COVID-19 time series for Italy and Spain, and the resulting plots in Figures 1–6) are empirical computational experiments and are not claimed as formal theorems; the calibrated pre-lockdown parameter pairs `(0.3107, 0.0328)` (Italy) and `(0.2340, 0.0224)` (Spain) are formalized as concrete parameter witnesses inside the admissible constraint box `[0, 0.6] × [0, 0.06]`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Mathematical Highlights |
|:--- |:--- |:--- |
| Section 2 (Eqs. (2.1)–(2.6)) | `Papers/arxiv_2502_21033/SocialSIR.lean` | Classical SIR (`IsClassicalSIRSolution`) and social-SIR (`IsSocialSIRSolution`) ODEs, population conservation and normalization equivalences, integrating-factor positivity and normalized-simplex (`InNormalizedSimplex`) invariance, Grönwall uniqueness (`IsSocialSIRSolution.unique_on_Icc`), cumulative-infection incidence (`cumulativeIncidence`) and the Dimarco–Perthame–Toscani–Zanella power-law first integral (`IsSocialSIRSolution.S_eq_rpow_cumulative_integral`), Capasso–Serio and Monod–Haldane rates, and sharp `m ≤ k` boundedness (`bddAbove_saturatedIncidence_iff`). |
| Section 3 (Eqs. (3.1)–(3.13)) & Section 4.1 hybrid pipeline | `Papers/arxiv_2502_21033/Estimation.lean` | Pointwise error (`pointwiseError`), continuous $L^2$ objective (`l2Objective`), pre-lockdown box (`preLockdownParamBox`) with Italy/Spain parameter witnesses, unit-interval projection (`projUnitInterval`), explicit-Euler social-SIR rollout (`socialSIREulerStep`, `socialSIREulerRollout`) with CFL simplex invariance and first-order local truncation consistency, unique constrained one-step control minimizer (`instantaneousIncidence`, `isMinOn_instantaneousIncidence`, `discreteStepLossSq_eq_min_iff`), logistic smoothing (`smoothProjection`) with `(k / 4)`-Lipschitz oscillation damping (`2 / 5` contraction at `k = 1.6`), continuous range-preserving fine-grid linear interpolation (`linearInterpGrid`), and end-to-end hybrid social-SIR + `Real.tanh` NAR forecast bound (`hybrid_socialSIR_nar_forecast_bound`, `italy_hybrid_pipeline_nonvacuous`). |
| Section 4 (Eqs. (4.1)–(4.4) & FNN/NAR) | `Papers/arxiv_2502_21033/NeuralForecasting.lean` | Scalar-time FNN realizations (`fnnEval`) and Section 4.1 width-10 3-hidden-layer architecture (`threeLayerFNN`, 251 parameters), unactivated layer affine collapse (`realize_cons_comp`, `realize_single_comp`, `not_exists_unactivated_twoLayer_approx_sq_Icc`) and compact-interval approximation (`exists_fnn_tanh_approx_Icc`), empirical MSE and combined real-and-synthetic loss (`empiricalMSE`, `combinedLoss`, weight specializations `(1, 0)` and `(0, 1)`, synthetic-augmentation error transfer `empiricalMSE_true_le_combinedLoss_add_synthetic`), order-`d` NAR architecture (`narStepEval`, `threeLayerNAR2`, 261 parameters), `lagWindow`, `narOpenLoop`, and recursive `narClosedLoop` rollout, global Lipschitz continuity under `Real.tanh`, and discrete Grönwall multi-step forecast error bounds (`narClosedLoop_window_error_le`, `narClosedLoop_exactInit_error_le`). |
| Umbrella export | `Papers/arxiv_2502_21033.lean` | Re-exports `SocialSIR`, `Estimation`, and `NeuralForecasting`. |
