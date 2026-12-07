# Dual Control for Interactive Autonomous Merging with Model Predictive Diffusion (`arXiv:2502.09918v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jacob Knaup, Jovin D'sa, Behdad Chalaki, Hossein Nourkhiz Mahjoub, Ehsan Moradi-Pari, and Panagiotis Tsiotras, *Dual Control for Interactive Autonomous Merging with Model Predictive Diffusion* (`arXiv:2502.09918v1`, `main.tex`).

## Scope

All formalized definitions, theorems, counterexamples, non-vacuity witnesses, and amended statements in `Papers/arxiv-2502.09918/` are proved in Lean 4 strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external `megatheorem` axioms.

Several central theoretical results of Section III in `arXiv:2502.09918v1` do not hold as stated under the paper's own standing assumptions. Following the formalization policy for refuted claims, this repository proves all well-posed definitions, sound filtering and control theorems, exact score and entropy results, non-vacuity witnesses, and local Gaussian/Tweedie repairs, provides a formal counterexample to each refuted claim by a concrete counterexample theorem under standard Lean axioms, and omits strictly dependent downstream procedural algorithms (`alg:RHD`, `alg:DMPD`). Section IV-A (`sec:traffic_merge_experiment`, Table 1, Figs. 1, 5, and 6) reports F1-Tenth hardware experiments and Section V (`sec:conclusion`) is narrative conclusion prose without mathematical claims.

## Formalization Notes

The notes below record mathematical statement discrepancies and counterexample analyses verified in the compiled LaTeX source of Knaup, D'sa, Chalaki, Mahjoub, Moradi-Pari, and Tsiotras, *Dual Control for Interactive Autonomous Merging with Model Predictive Diffusion* (`arXiv:2502.09918v1`, `main.tex`). All counterexamples, disproof theorems, non-vacuity witnesses, and amended statements below are proved in Lean 4 strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All standing assumptions of Sections II–III are jointly inhabited on the canonical 1D linear-Gaussian system (`Papers.arxiv_2502_09918.nonvacuity_linearGaussianModel`), and all standing assumptions of Section IV are jointly inhabited on a 2-vehicle merge (`Papers.arxiv_2502_09918.nonvacuity_mergingModel`).

### 1. Predictive Belief Formula and Expected Posterior (`thm:predictive_belief`, `cor:expected_belief`)

* **Compiled source**: `thm:predictive_belief` (`eq:bayesian_predictive`, `main.tex:351-384`), `cor:expected_belief` (`eq:expected_belief`, `main.tex:386-413`), and the control-dependent belief claim for `prob:dual` (`main.tex:416-424`).
* **Note**:
  Under the paper's exact definition `eq:bayesian_approx` (`b̂_{k+1|t}(θ) = b(θ | ξ_{0:t}, u_{t+1:k})`, `main.tex:346`), `thm:predictive_belief` claims the recursive proportionality
  `b̂_{k+1|t}(θ) ∝ b̂_{k|t}(θ) E_{θ̄ ~ b_t}[f(x_{k+1} | x_t, u_{t:k}, θ) | x_t, u_{t:k}, θ̄]`
  via `main.tex:379-380`, which multiplies by `b_t(θ)` inside the expectation and drops the `x_{k+1}` integration variable. In `cor:expected_belief`, `eq:expected_belief` (`main.tex:390`) defines `b̂_{k+1|t}(θ) = E_{x_{t+1:k+1}}[b_{k+1}(θ) | ξ_{0:t}, u_{t+1:k}]`, and `main.tex:404` drops the observation-dependent Bayes normalization factor `Z(x_{t+1:k+1})` inside the expectation so as to recover `eq:bayesian_predictive`.
* **Formalization findings and standard-Lean-axioms disproofs**:
  1. **Exact posterior and tower collapse**: For any causal control kernel conditional only on observed history, the joint Bayesian posterior equals the history-only posterior almost surely (`Papers.arxiv_2502_09918.posterior_condIndep_control`), and exact marginalization of `b_{k+1}(θ)` over future trajectories `x_{t+1:k+1}` collapses identically to `b_t(θ)` independently of `u_{t+1:k}` (`Papers.arxiv_2502_09918.expectedFuturePosterior_eq_prior`). Consequently, `prob:dual` collapses literally to `prob:stoch` when `b̂_{k|t} = b_t` (`Papers.arxiv_2502_09918.dualControl_collapses_to_stochasticMPC`).
  2. **Non-vacuity and counterexample**: All standing assumptions of Sections II–III hold simultaneously on the 1D linear-Gaussian system (`b₀ = N(0, 1)`, `f(x' | x, u, θ) = N(x + u + θ, 1)`, verified by `Papers.arxiv_2502_09918.nonvacuity_linearGaussianModel`). On this system at `t = k = 0, x₀ = 0, u₀ = 0`, the right-hand factor `predictiveFactor` evaluates to `N(0, 3)(θ)` (`Papers.arxiv_2502_09918.predictiveFactor_linearGaussian`) rather than a `θ`-independent constant, so no proportionality constant `c` satisfies `eq:bayesian_predictive` (`Papers.arxiv_2502_09918.thm_predictive_belief_refuted`), nor does `eq:expected_belief` match `eq:bayesian_predictive` (`Papers.arxiv_2502_09918.cor_expected_belief_refuted`), nor is dropping `Z(x₁)` valid (`Papers.arxiv_2502_09918.dropping_bayes_denominator_refuted`). Under `f_ctrl(x' | x, u, θ) = N(x + u θ, 1)`, `predictiveFactor` depends on `u` (`N(0, 2)(0)` at `u = 0` vs `N(0, 3)(θ)` at `u = 1`), giving a counterexample to spurious control dependence (`Papers.arxiv_2502_09918.thm_predictive_belief_control_refuted`).
  3. **SAA surrogate distinction (`prob:saa`, `main.tex:837-859`)**: The sample-average approximation (`eq:predicted_weight_update`, `prob:saa`) replaces marginalization by a point evaluation at the ensemble mean state, which genuinely preserves control-dependent categorical belief entropy (`Papers.arxiv_2502_09918.saa_surrogate_dual_control_effect`) while differing from the exact Bayesian expectation (`expectedFuturePosterior_eq_prior`).

### 2. Literal DDPM/SGM Forward Drift Schedule (`main.tex:484, 490`)

* **Compiled source**: `eq:discrete_forward_sde` (`main.tex:484`), the DDPM/SGM schedule definitions (`main.tex:490`), and Remark 1 (`main.tex:517-520`).
* **Note**: With `y^{τ+1} = (I + Ã^τ) y^τ + B^τ z^τ`, `main.tex:490` defines `Ã^τ = √(1 - β_τ^d) I`, `B^τ = β_τ^d I` for DDPM (`β_τ^d ∈ (0, 1)`) and `Ã^τ = I`, `B^τ = σ_τ^s I` for SGM (instead of contracting `Ã^τ = (√(1 - β_τ^d) - 1) I` with `B^τ = √(β_τ^d) I`, and `Ã^τ = 0` for VE-SGM).
* **Formalization findings and repair**: Under the literal expression `Ã^τ = √(1 - β) I` (`β < 1`), the per-step multiplier `1 + √(1 - β) > 1` causes `forwardMean` to diverge away from `0` for every `y₀ ≠ 0` (`Papers.arxiv_2502_09918.literal_ddpm_schedule_diverges`). Under a contracting schedule `I + Ã^τ = c I`, `B^τ = √(1 - c²) I` (`0 ≤ c < 1`), Remark 1 convergence to `N(0, I)` is proved in `Papers.arxiv_2502_09918.contracting_forwardMean_tendsto_zero` and `Papers.arxiv_2502_09918.contracting_forwardCov_tendsto_one`.

### 3. Forward Diffusion and Receding-Prior Covariance Index Mismatch (`eq:proposed_forward_diffusion`, `eq:receding_horizon_prior`)

* **Compiled source**: `eq:proposed_forward_diffusion` (`main.tex:679`) and `eq:receding_horizon_prior` (`main.tex:738`), compared with `lem:sde_ddpm_equivalence` (`eq:sde_sigma_dynamics`, `main.tex:508-511`).
* **Note**: Under `y^{τ+1} = (I + Ã^τ) y^τ + B^τ z^τ` starting from `Σ^0 = 0`, `lem:sde_ddpm_equivalence` yields conditional covariance `Σ^{τ+1}` at step `τ + 1`. Both `eq:proposed_forward_diffusion` (`s^{τ+1}(· | u^0, x_t) = N(· | Ā^τ u^0, Σ^τ)`) and `eq:receding_horizon_prior` (`u^{N_d, j} ~ N(Ā^{N_d - 1} u^0, Σ^{N_d - 1})`) shift the covariance index back by `1`.
* **Formalization disproof**: On `EuclideanSpace ℝ (Fin 1)` at `τ = 0` (`N_d = 1`) with `Ã = 0`, `B = I`, `u₀ = 0`, the true step-1 forward distribution is `N(0, I)` (`forwardCov ... 1 = I`), whereas `proposedForwardDist ... 0` has covariance `Σ^0 = 0` (`δ₀`), disproved by `Papers.arxiv_2502_09918.proposed_forward_diffusion_cov_refuted` and `Papers.arxiv_2502_09918.proposed_receding_prior_refuted`.

### 4. Discrete Reverse SDE and Probability-Flow ODE (`prop:reverse_sde`, `thm:proposed_denoising`)

* **Compiled source**: `prop:reverse_sde` (`main.tex:531-557`) and `thm:proposed_denoising` (`eq:proposed_denoising_sde`, `eq:proposed_denoising_ode`, `main.tex:691-706`; see also Fig. `fig:generative_diffusion`, `figs/Proposed_Generative_Diffusion.drawio.png`).
* **Note**: The discrete reverse SDE `y^{τ-1} = (I - Ã^τ) y^τ + B^τ B^{τ⊤} ∇ log q^τ(y^τ) + B^τ z^τ` and ODE `y^{τ-1} = (I - Ã^τ) y^τ + (1/2) B^τ B^{τ⊤} ∇ log q^τ(y^τ)` replace `(I + Ã^{τ-1})⁻¹` by `(I - Ã^τ)`, evaluate step `τ` parameters instead of `τ - 1`, and omit discrete-step Bayes variance calibration.
* **Formalization disproofs and repair**:
  * On `EuclideanSpace ℝ (Fin 1)` with `q⁰ = N(0, I)` under the stationary VP-DDPM step `I + Ã = (1/2) I`, `B = √(3/4) I` (so `q¹ = q⁰`), `Papers.arxiv_2502_09918.prop_reverse_sde_vpddpm_refuted` proves `proposedReverseSDELaw` gives `N(0, (21/16) I) ≠ q⁰` and `proposedReverseODELaw` gives `N(0, (81/64) I) ≠ q⁰`.
  * Even with `Ã = 0`, `B = I` (`I - Ã = (I + Ã)⁻¹ = I`, `q¹ = N(0, 2I)`), `Papers.arxiv_2502_09918.thm_proposed_denoising_refuted` proves `proposedReverseSDELaw` gives `N(0, (3/2) I) ≠ q⁰` and `proposedReverseODELaw` gives `N(0, (9/8) I) ≠ q⁰`.
  * As a local Gaussian repair, `Papers.arxiv_2502_09918.exact_gaussian_reverse_sde_recovers_prior` proves that for `y¹ = (f I) y⁰ + (b I) z⁰` (`v₀ > 0, f ≠ 0, b ≠ 0`), the exact Bayes posterior transition (`gain = f v₀ / v₁`, `σ_post = √(v₀ b² / v₁)`, `v₁ = f² v₀ + b²`) recovers `q⁰ = N(0, v₀ I)` identically.

### 5. Importance-Sampling Proposal Covariance (`prop:score_function`, `thm:score_function`)

* **Compiled source**: `prop:score_function` (`eq:is_score_function`, `main.tex:608-613, 643`) and `thm:score_function` (`eq:is_score_function_control`, `eq:importance_sampling`, `main.tex:718-726`).
* **Note**: While the exact analytical integral formula (`eq:score_function`, `eq:score_function_control`) holds unconditionally for positive-definite `Σ` and nonnegative integrable `q⁰` with positive mass (`Papers.arxiv_2502_09918.prop_score_function`, `Papers.arxiv_2502_09918.thm_score_function`), the quadratic reparameterization step `main.tex:643` inverts the matrix exponent, drawing importance samples from `N(Ā^{τ⁻¹} y^τ, Ā^{τ⊤} Σ^{τ⁻¹} Ā^τ)` (`proposedISCov`) instead of the true change-of-variables covariance `Ā^{τ⁻¹} Σ^τ Ā^{τ⁻¹⊤}` (`reparamCov`). (In addition, `main.tex:613` and `728` write `i = N_d, \dots, 1` instead of `τ`.)
* **Formalization disproofs and repair**: `Papers.arxiv_2502_09918.multivariateGaussianPDFReal_reparam` and `Papers.arxiv_2502_09918.score_repaired_is_exact` prove the exact Gaussian reparameterization under `reparamCov` and exact Jacobian cancellation in the IS score ratio. Conversely, `Papers.arxiv_2502_09918.prop_score_function_is_refuted` and `Papers.arxiv_2502_09918.thm_score_function_is_refuted` prove on `Fin 1` (`Ā = I`, `Σ = 2 I`, `q⁰ = N(0, I)`, `y = (1)`) that `proposedISCov` equals `(1/2) I ≠ 2 I = reparamCov`, induces a distinct proposal measure, and produces the biased large-sample score limit `(-1/6) y ≠ (-1/3) y`.

### 6. Reduction to MPPI (`lem:mppi`, `main.tex:768-804`)

* **Compiled source**: Remark 2 (`lem:mppi`, `eq:mppi`, `main.tex:768-804`).
* **Note**: Under `N_d = 1`, `N_m = 1`, `Ã^τ = I`, Remark 2 claims `eq:proposed_denoising_ode` reduces to the MPPI policy `u^{0,1} = (∑ u^{0,1,i} s⁰(u^{0,1,i})) / (∑ s⁰(u^{0,1,i}))` with `u^{0,1,i} ~ N(u^{N_d,1}, (1/2) B Bᵀ)`. However: (i) `Ã^τ = I` makes `I - Ã^τ = 0` (`main.tex:779`) and `Ā = 2 I`, not `1` and `I` (`main.tex:786`); (ii) the algebra in `main.tex:797-803` drops `(1/2) u^{N_d,1}` and a `1/2` factor; and (iii) three distinct proposal covariances appear across `main.tex:725, 773, 794` (`Āᵀ Σ⁻¹ Ā`, `(1/2) B Bᵀ`, and `B Bᵀ`).
* **Formalization disproofs and repair**: On `Fin 1` with `B = I`, `s⁰ = N(0, I)`, `u = (1)`:
  * Under literal `Ã = I`, `Papers.arxiv_2502_09918.lem_mppi_literal_refuted` proves that the exact ODE step (`-(1/10) u`), IS-score ODE step (`-(2/5) u`), `(1/2) B Bᵀ` MPPI (`(2/3) u`), and `B Bᵀ` MPPI (`(1/2) u`) are four pairwise distinct vectors.
  * Even after changing `Ã = I` to `Ã = 0`, `Papers.arxiv_2502_09918.lem_mppi_A_zero_refuted` proves the ODE step yields `(3/4) u`, whereas `(1/2) B Bᵀ` MPPI yields `(2/3) u` and `B Bᵀ` MPPI yields `(1/2) u`.
  * `Papers.arxiv_2502_09918.tweedie_posteriorMean_identity` and `Papers.arxiv_2502_09918.tweedie_denoiser_eq_mppi` prove the exact repair: for `Ã = 0` (`Ā = I`) and `S = B Bᵀ ≻ 0`, replacing the `1/2` ODE step by Tweedie's posterior-mean step `u + (B Bᵀ) ∇ log s¹(u)` reproduces `mppiLargeSampleLimit s0 u (B Bᵀ)` identically for every nonnegative integrable `s⁰` with positive mass.

### 7. Minor Typographical Notes in Sections III–IV

* `main.tex:951` prints `\delta_{\mathrm{min}} \leq \delta_t \leq a_{\mathrm{max}}` (using `a_{\mathrm{max}}` for the steering upper bound `\delta_{\mathrm{max}}`); `ControlBounds` preserves independent `steerMin`/`steerMax` fields.
* `main.tex:937-938` prints lowercase `\psi_t^i` for the heading state `\Psi_t^i` introduced at `main.tex:910, 936`.
* `main.tex:962` writes `\ell_k(x_k)` on the left-hand side while including `u_k^\top R u_k` on the right-hand side; `mergingStageCost` retains both `x` and `u` as arguments, matching Eq. (2) (`main.tex:253`).

Downstream results not formalized (depend on `thm:predictive_belief`, `eq:proposed_forward_diffusion`, `eq:receding_horizon_prior`, `thm:proposed_denoising`, and `eq:is_score_function_control`/`eq:importance_sampling` — negated in `Papers.arxiv_2502_09918.thm_predictive_belief_refuted`, `Papers.arxiv_2502_09918.proposed_forward_diffusion_cov_refuted`, `Papers.arxiv_2502_09918.proposed_receding_prior_refuted`, `Papers.arxiv_2502_09918.thm_proposed_denoising_refuted`, and `Papers.arxiv_2502_09918.thm_score_function_is_refuted`): `alg:RHD` (`main.tex:748-766`) and `alg:DMPD` (`main.tex:868-900`).

## Source & Attribution

- **Title**: *Dual Control for Interactive Autonomous Merging with Model Predictive Diffusion*
- **Author(s)**: Jacob Knaup, Jovin D'sa, Behdad Chalaki, Hossein Nourkhiz Mahjoub, Ehsan Moradi-Pari, Panagiotis Tsiotras
- **Copyright**: Copyright © 2025 Jacob Knaup, Jovin D'sa, Behdad Chalaki, Hossein Nourkhiz Mahjoub, Ehsan Moradi-Pari, Panagiotis Tsiotras (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.09918 (`arXiv:2502.09918v1`); arXiv cs.RO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Contents | Source lines |
|:--- |:--- |:--- |
| [Papers/arxiv-2502.09918.lean](Papers/arxiv_2502_09918/) | Root export importing all seven submodules | — |
| [BayesianFiltering.lean](Papers/arxiv_2502_09918/BayesianFiltering.lean) | Densities, horizon cost, `lem:recursive_bayesian`, causal posterior invariance, exact tower collapse (`eq:expected_belief`) | `main.tex:252-395` |
| [PredictiveBeliefRefutation.lean](Papers/arxiv_2502_09918/PredictiveBeliefRefutation.lean) | Linear-Gaussian non-vacuity and disproofs of `thm:predictive_belief` and `cor:expected_belief` | `main.tex:351-413` |
| [DualControlCollapse.lean](Papers/arxiv_2502_09918/DualControlCollapse.lean) | `prob:ce`, `prob:stoch`, `prob:dual`, collapse to stochastic MPC, causality proposition | `main.tex:307-428` |
| [ForwardDiffusion.lean](Papers/arxiv_2502_09918/ForwardDiffusion.lean) | Gibbs target `eq:score_dist`, `lem:sde_ddpm_equivalence`, Remark 1 limit, DDPM & prior-covariance disproofs | `main.tex:451-520, 679, 738` |
| [ScoreIdentity.lean](Papers/arxiv_2502_09918/ScoreIdentity.lean) | Exact `prop:score_function` & `thm:score_function`, IS covariance repair `reparamCov`, IS disproofs | `main.tex:602-646, 711-732` |
| [ReverseDiffusionAndMPPI.lean](Papers/arxiv_2502_09918/ReverseDiffusionAndMPPI.lean) | `prop:reverse_sde`, `thm:proposed_denoising`, and `lem:mppi` disproofs plus Tweedie/Gaussian Bayes repairs | `main.tex:531-557, 691-706, 768-804` |
| [SamplingAndMerging.lean](Papers/arxiv_2502_09918/SamplingAndMerging.lean) | Particle weights (`eq:particle_sampling`, `eq:particle_weight_update`), SAA entropy theorem (`prob:saa`), §IV kinematic bicycle merge model & non-vacuity | `main.tex:815-859, 908-970` |
