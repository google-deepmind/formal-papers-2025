# Moment Constrained Optimal Transport for Thermostatically Controlled Loads

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Thomas Le Corre, Julien Cardinal, and Ana Bušić, *Moment Constrained Optimal Transport for Thermostatically Controlled Loads* (`arXiv:2508.20059v2`, `2025-10-01`, `main.tex`). All definitions, theorems, and counterexamples reside strictly inside `namespace Papers.arxiv_2508_20059` and are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and zero megatheorems.

## Formalization Notes

Formalization notes for `main.tex` (*Moment Constrained Optimal Transport for Thermostatically Controlled Loads*, Thomas Le Corre, Julien Cardinal, Ana Bušić, `arXiv:2508.20059v2`, `2025-10-01`). Each item cites the exact compiled location in `main.tex`, summarizes the mathematical discrepancy under the paper's stated assumptions, points to a compiling counterexample on genuine canonical carriers, and records the repaired formalization.

### 1. Discretization sign inversion in Eq. (2) (`main.tex:189`)

- **Compiled source**: `main.tex:181` (Eq. (1)) gives the water-heater ODE
  $$\frac{d\theta(t)}{dt} = -\rho(\theta(t) - \theta_{\mathrm{amb}}) + \sigma m(t) p - \sigma \epsilon(t),$$
  while `main.tex:189` (Eq. (2)) writes
  $$\theta_{t+1} = \theta_t - (\rho(\theta_t - \theta_{\mathrm{amb}}) + \sigma m_t p_{\max} - \sigma \epsilon_t)\delta t.$$
  Expanding the parenthesized minus sign flips the signs of both Joule heating (`-\sigma m_t p_{\max}\delta t`, cooling when On) and water drains (`+\sigma \epsilon_t \delta t`, heating during a cold-water draw). By contrast, the Section 5 nominal update (`main.tex:473`, Eq. (18)) restores the forward-Euler signs `+\sigma \delta t m_t p_{\max} - \sigma \epsilon_t` (note `main.tex:473` omits `\delta t` on `-\sigma \epsilon_t` relative to Eq. (1) when `\epsilon_t` is a power in Watts rather than energy per step).
- **Witnessed counterexample**: `erratum1_literalEqDiff_cools_when_heating` in `ErrataCounterexamples.lean` instantiates a physical cylindrical water heater (`volume = 0.2`, `height = 1.5`, `insulationThickness = 0.03`, `resistancePower = 2000` inside `[0.1, 0.3] × [0.8, 2] × [0.02, 0.05] × [1500, 2900]` from `main.tex:830`) at `54°C`, On (`m = true`), with zero drain (`drain = 0`), proving `literalEqDiffStep p 54 true 0 < 54 < tempStep p 54 true 0`.
- **Amended formalization**: `tempStep` (`WaterHeater.lean`) implements Forward Euler of Eq. (1) with consistent `\delta t` scaling (`tempStep_eq_expanded`, `tempStep_sub_literalEqDiffStep`).

### 2. Minimization wording and typos in Proposition 1 and Eq. (4) (`main.tex:234, 335, 348`)

- **Compiled source**: Eq. (8) (`main.tex:311-313`) defines `\varphi^*(\lambda)` as a minimum over `\pi \in \mathcal{U}(\mu_1)`, yet Proposition 1(ii) (`main.tex:335`) refers to `\pi^\lambda` as *"The maximizer"*. In addition, Proposition 1(iii) (`main.tex:348`, Eq. (10c)) prints `K(\mu_1)` in place of `\mathcal{U}(\mu_1)` (`main.tex:267`), and Eq. (4) (`main.tex:234`) prints `\sum_{i=1}^K f(Y^i) \le 0` (`K` in place of `N`).
- **Witnessed counterexample**: `erratum2_gibbsCoupling_not_maximizer` in `ErrataCounterexamples.lean` exhibits an admissible finite-KL empirical plan `\gamma \in \mathcal{U}(\mu_1)` on the two-initial-state `Trajectory 1` benchmark `whBenchmark` strictly exceeding `\pi^0` under `dualObj`, confirming `\pi^\lambda` minimizes rather than maximizes Eq. (8).
- **Amended formalization**: `prop1_gibbsCoupling_isDualMinimizer` (`Duality.lean`) proves `\pi^\lambda` is the unique minimizer of `dualObj` in `\mathcal{U}(\mu_1)`, `prop1_strong_duality` / `prop1_primal_dual_optimality` (`StrongDuality.lean`) optimize over `initPreservingPlans` (`\mathcal{U}(\mu_1)`), and `FiniteProblemAdmissible` (`WaterHeater.lean`) sums over `Fin N`.

### 3. Sufficiency of Assumptions `(A2)` and `(A3)` and atomless `\theta_0` (`main.tex:298-303, 345, 389, 487`)

### 3a. Marginal state covariance `(A3)` vs. conditional feature covariance (`main.tex:303, 345, 389`)

- **Compiled source**: Assumption `(A3)` (`main.tex:303`) imposes positive definiteness of `\Sigma^0 := \mathrm{Cov}(Y)` for `Y \sim \mu_2`, and Proposition 2 (`main.tex:389`) and Proposition 1(iii) (`main.tex:345`) conclude strict convexity of `\mathcal{J}` and uniqueness of `\lambda^* \in \mathbb{R}_+^A`. However, `\nabla^2 \mathcal{J}(\zeta)` in Eq. (13b) is the `\mu_1`-expectation of the conditional covariance of `f(Y)` given `X` under `\pi^\lambda`, which can be singular even when both `\mathrm{Cov}_{\mu_2}(Y) \succ 0` and `\mathrm{Cov}_{\mu_2}(f(Y)) \succ 0`.
- **Witnessed counterexample**: `erratum3a_marginal_cov_nonunique_dual` in `ErrataCounterexamples.lean` constructs a valid `MCOTRegularity` + `SlaterFeasible` instance on `Bool × Bool` satisfying `\mathrm{Cov}_{\mu_2}(Y) = I_2 \succ 0` and `\mathrm{Cov}_{\mu_2}(f(Y)) = I_2 \succ 0`, while `¬ CovNonDegenerate`, `rescaledDual` is not strictly convex on `\mathbb{R}_{\ge 0}^2`, and two distinct dual multipliers `(\tfrac{1}{2}\log 3, 0) \neq (0, \tfrac{1}{2}\log 3)` both achieve zero duality gap.

### 3b. Perturbation feasibility `(A2)` without finite relative entropy (`main.tex:298-300`)

- **Compiled source**: Assumption `(A2)` (`main.tex:298-300`) asks only that for every `r \in \mathcal{N}` there exist `\pi \in \mathcal{U}(\mu_1)` with `\pi_2 \in \mathcal{P}_{f,r}`, without requiring `D_{\mathrm{KL}}(\pi \| \mu_1 \otimes \mu_2) < \infty`. Without finite KL on the Slater witness, perturbation plans may place mass outside `\mathrm{supp}(\mu_2)` while `MCOT-C` itself has no finite-entropy feasible plan (`primalValue = \infty`).
- **Witnessed counterexample**: `erratum3b_a2_without_kl_infeasible` in `ErrataAlgCounterexamples.lean` takes `\mu_1 = \delta_0`, `\mu_2 = \frac{1}{2}\delta_1 + \frac{1}{2}\delta_2` (`\mathrm{Var}_{\mu_2}(Y) = 1/4 > 0`), and `f(y) = \max(-1, \min(2, y))`; then `\gamma_r = \delta_{(0,-1)}` satisfies literal `(A2)` for `r \in (-1/2, 1/2)`, yet `¬ SlaterFeasible` and `primalValue = \infty`.

### 3c. Atomless initial temperature `\theta_0 \sim \mathrm{Unif}([\theta_{\min}, \theta_{\max}])` (`main.tex:487`)

- **Compiled source**: Section 5.1 (`main.tex:487`) specifies an atomless continuous initial temperature `\theta_0 \sim \mathrm{Unif}([\theta_{\min}, \theta_{\max}])` (`[50, 65]`), while Section 3 penalizes plans against the independent product `\mu_1 \otimes \mu_2` via `D_{\mathrm{KL}}(\pi \| \mu_1 \otimes \mu_2)`. Under exact continuous `\theta_0`, every initial-state fiber `\{y : y_0 = x_0\}` has `\mu_2`-measure zero, so every initial-preserving plan `\pi \in \mathcal{U}(\mu_1)` is singular with respect to `\mu_1 \otimes \mu_2` (`D_{\mathrm{KL}}(\pi \| \mu_1 \otimes \mu_2) = \infty`, matching the continuous vs. discretized/conditioned formulation where finite entropy requires atomic initial temperatures or conditioning against disintegrated kernels).
- **Witnessed counterexample**: `erratum3c_atomless_init_kl_infinite` in `ErrataCounterexamples.lean` proves on `Trajectory T` that whenever `(\mu_2)_* (\theta_0) = \mathrm{Unif}([50, 65])` (inhabited by `whUnifInitMeasure T`), every `\gamma \in initPreservingPlans trajInit \mu_1` has `klDiv \gamma (\mu_1 \otimes \mu_2) = \infty`, `¬ SlaterFeasible`, and `primalValue = \infty`.
- **Amended formalization**: `SlaterFeasible` (`Defs.lean`) includes `klDiv γ₀ (μ₁.prod μ₂) ≠ ∞` (from which `ae_fiber_pos_of_klDiv_ne_top` and `integrable_log_fiber_of_klDiv_ne_top` in `DonskerVaradhan.lean` automatically derive `\mu_1`-a.e. positive fiber mass and `\mu_1`-integrability of `\log \mu_2(\{y' : y'_0 = x_0\})`), `MCOTRegularity.ae_fiber_pos` aligns with finite-KL feasibility, and `CovNonDegenerate` replaces `(A3)` in `rescaledDual_strictConvexOn_nonneg` (`Duality.lean`) and `prop1_strong_duality` / `prop1_primal_dual_optimality` (`StrongDuality.lean`).

### 4. Gradient sign in Proposition 2 and SGD update sign / cone projection (`main.tex:382, 458, 660, 861`)

- **Compiled source**: Since `\mathcal{J}(\zeta) := -\varepsilon^{-1}\varphi^*(\varepsilon\zeta) = \varepsilon^{-1}\langle \mu_1, B_{\varepsilon\zeta,\varepsilon}\rangle` (`main.tex:372`) with `\ell_0^\lambda(x, y) = -\lambda^\top f(y) - c(x, y)` (`main.tex:315`), differentiation yields `\nabla \mathcal{J}(\zeta) = -\langle \mu^{\varepsilon\zeta}, f \rangle`. Proposition 2 (`main.tex:382`, Eq. (13a)) omits the minus sign (`\nabla \mathcal{J}(\zeta) = \langle \mu^\lambda, f \rangle`), and Algorithm 1 (`main.tex:458`), Algorithm 2 (`main.tex:660`), and the online scalar update (`main.tex:861`) write `\lambda_{k+1} \gets \lambda_k - \rho_k G_k` with `G_k \approx +\langle \mu^\lambda, f \rangle`. This steps along `+\nabla \mathcal{J}` (uphill on `\mathcal{J}`, decreasing `\varphi^*`) rather than `-\nabla \mathcal{J}`, and omits projection onto `\mathbb{R}_{\ge 0}^A`.
- **Witnessed counterexamples**: In `ErrataAlgCounterexamples.lean`, `erratum4_prop2_sign_and_sgd_ascent` shows on `whBenchmark` that `rescaledDualGrad ... (fun _ ↦ 1) ≠ ∫ f dμ₀` and `sgdStepLiteral` strictly increases `rescaledDual` for small `\rho > 0`, while `erratum4_literal_sgd_exits_cone` shows on a valid `MCOTRegularity` + `SlaterFeasible` instance starting at `0` that `sgdStepLiteral` leaves `\mathbb{R}_{\ge 0}^1` for every `\rho > 0`.
- **Amended formalization**: `hasFDerivAt_rescaledDual` and `rescaledDualGrad_apply` (`DualCalculus.lean`, `Duality.lean`) formalize `\nabla \mathcal{J}(\zeta) = -\langle \mu^{\varepsilon\zeta}, f \rangle`; `sgdStepAscent` (`\zeta + \rho G`) and `sgdStepProjected` (`\max(0, \lambda + \rho G)`) in `DualSGD.lean` prove unconditional expected descent (`sgdStepAscent_expected_descent`, `sgdStepAscent_expected_descent_var`) and dual cone preservation (`sgdStepProjected_nonneg`), and `onlineScalarDualStepProjected` (`WaterHeater.lean`) provides the projected online scalar counterpart.

### 5. Optimal importance-sampling proposal in Eq. (17) (`main.tex:433`)

- **Compiled source**: Proposition 3(ii) (`main.tex:433`, Eq. (17)) states that variance Eq. (16) is minimized by choosing `\mu_2(y) / \mu^\lambda(y) = f(y) / \int f(s) \, \mu^\lambda(s) ds`. Because a Radon–Nikodym ratio `\mu_2 / \mu^\lambda` is nonnegative (and `\mathrm{supp}(\mu^\lambda) \subseteq \mathrm{supp}(\mu_2)` requires positive ratio where `\mu^\lambda > 0`), this formula requires `f > 0` `\mu^\lambda`-a.e. and `\int f \, d\mu^\lambda > 0`; it fails whenever `\int f \, d\mu^\lambda = 0` or `f` changes sign (including typical tracking/ramp constraints in Eq. (3)).
- **Witnessed counterexamples**: `erratum5_minG_zero_mean` and `erratum5_minG_sign_changing` in `ErrataAlgCounterexamples.lean` witness division by zero (`\int f = 0`) and negative RHS ratios (`\int f > 0` with `f(\mathrm{false}) < 0`) on `Bool`.
- **Amended formalization**: `prop3_optimal_proposal_zero_variance` (`MonteCarlo.lean`) states Eq. (17) with explicit positivity hypotheses (`f^{(a)} > 0` a.e. and `\int f^{(a)} \, d\mu^\lambda > 0`), while `prop3_variance_lower_bound_abs` and `prop3_optimal_abs_proposal` provide the valid `|f|` Cauchy–Schwarz lower bound and exact minimizer for general sign-changing `f`.

## Source & Attribution

- **Title**: *Moment Constrained Optimal Transport for Thermostatically Controlled Loads*
- **Author(s)**: Thomas Le Corre, Julien Cardinal, Ana Bušić
- **Copyright**: Copyright © 2025 Thomas Le Corre, Julien Cardinal, Ana Bušić (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.20059 (`arXiv:2508.20059v2`, `2025-10-01`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, constructions, propositions, algorithms, and discrete physical models in the compiled source `main.tex` under standard Lean axioms, subject to explicit standing mathematical hypotheses (`MCOTRegularity`, `SlaterFeasible`, `CovNonDegenerate`, fiber log-integrability `hlog`, `1 ≤ N` / `1 ≤ Z`, `L^2` importance-weight integrability `hL2`, and positivity `f > 0`, `\int f > 0` for Eq. (17)):

- **Sections 2 & 5–6 (`WaterHeater.lean`)**: Continuous ODE (1) and repaired Forward Euler discretization, nominal thermostatic relay dynamics (`0` interior switches), two-switch controlled policies (`≤ 2` interior switches), heterogeneous cylindrical tank geometry (`[0.1, 0.3] × [0.8, 2] × [0.02, 0.05] × [1500, 2900]`), finite-population problem (4) and constraints (3) linked to `TauCeti.Probability.empiricalFiniteMeasure` in `\mathcal{P}_f`, tracking/upper-bound/ramp constraints (Eqs. (20)–(22)), local costs (indicator Eq. (23), consumption diff, terminal temperature, switch count), Algorithms 2–3 (`evalTrajectoryWithSwitches`, `mpcRun_switchBudget_invariant`), projected online dual step, and joint non-vacuity on `(Trajectory 1, trajInit)` (`whBenchmark_joint_nonvacuity`, `whBenchmark_prod_not_initPreserving`).
- **Section 3 (`Defs.lean`, `DonskerVaradhan.lean`, `DualCalculus.lean`, `Duality.lean`, `StrongDuality.lean`)**: Mean-field MCOT-C primal and dual problems (7)–(8), Donsker–Varadhan variational formula (in the proof of Proposition 1) on `ProbabilityTheory.cgf` and `Measure.tilted`, automatic `\mu_1`-integrability of `\log \mu_2(\{y' : y'_0 = x_0\})`, Proposition 1 (closed-form dual value, unique minimizer `\pi^\lambda` in Eq. (10a)–(10b), weak duality, coercivity under Slater feasibility, KKT optimality, strong duality Eq. (10c), and uniqueness), and Proposition 2 (convexity, first/second Fréchet derivatives Eqs. (13a)–(13b), `C^1` regularity, PSD Hessian, and strict convexity on `\mathbb{R}_{\ge 0}^A`).
- **Section 4 (`DualSmoothness.lean`, `MonteCarlo.lean`, `DualSGD.lean`)**: Global Lipschitz and `L`-smoothness bounds for `\mathcal{J}`, Proposition 3 (unbiasedness, SLLN consistency, variance identity Eq. (16), and optimal importance-sampling proposal Eq. (17) plus its `|f|` extension), and Algorithm 1 SGD sign analysis and expected descent bounds.
- **Witnessed discrepancies (`ErrataCounterexamples.lean`, `ErrataAlgCounterexamples.lean`)**: Explicit counterexamples on canonical measure spaces demonstrating every statement discrepancy documented in `## Formalization Notes`.

Empirical GPU execution-time/memory measurements and simulation trajectory plots from SMACH/KLQ experiments (Table 1 and Figures 1–8 in Sections 5.2–6 of `main.tex`) are empirical numerical evaluations rather than mathematical theorems, and sit outside the scope of theorem verification (while all underlying mathematical constraint formulas, geometry-to-parameter maps, and algorithm updates are formalized; `evalPopulationGrad` is definition-only).

## Module Map

| Module | Contents |
|:--- |:--- |
| [Papers/arxiv_2508_20059.lean](Papers/arxiv_2508_20059/) | Umbrella module re-exporting all submodules |
| [Defs.lean](Papers/arxiv_2508_20059/Defs.lean) | MCOT-C primal/dual objectives, Gibbs coupling `\pi^\lambda`, `MCOTRegularity`, `SlaterFeasible`, `CovNonDegenerate` |
| [DualCalculus.lean](Papers/arxiv_2508_20059/DualCalculus.lean) | Convexity, first/second Fréchet derivatives `\nabla \mathcal{J}`, `\nabla^2 \mathcal{J}`, `C^1`, strict convexity |
| [DonskerVaradhan.lean](Papers/arxiv_2508_20059/DonskerVaradhan.lean) | Bounded Donsker–Varadhan duality (proof of Proposition 1) and fiber log-integrability |
| [Duality.lean](Papers/arxiv_2508_20059/Duality.lean) | Csiszár identity, Proposition 1(i)–(ii), and `rescaledDual` bridge |
| [StrongDuality.lean](Papers/arxiv_2508_20059/StrongDuality.lean) | Weak duality, coercivity, KKT conditions, Proposition 1(iii) strong duality and uniqueness |
| [DualSmoothness.lean](Papers/arxiv_2508_20059/DualSmoothness.lean) | Global `\ell_\infty`-Lipschitz and Euclidean `L`-smoothness quadratic upper bounds |
| [MonteCarlo.lean](Papers/arxiv_2508_20059/MonteCarlo.lean) | Importance weights, Proposition 3 unbiasedness, strong consistency, variance, and optimal proposal |
| [DualSGD.lean](Papers/arxiv_2508_20059/DualSGD.lean) | Algorithm 1 updates (`sgdStepLiteral`, `sgdStepAscent`, `sgdStepProjected`) and expected descent |
| [WaterHeater.lean](Papers/arxiv_2508_20059/WaterHeater.lean) | Water heater ODE/discretization, constraints, Algorithms 2–3, MPC invariant, joint non-vacuity |
| [ErrataCounterexamples.lean](Papers/arxiv_2508_20059/ErrataCounterexamples.lean) | Counterexamples for Eq. (2), Proposition 1(ii) maximizer phrasing, and Assumption `(A3)` |
| [ErrataAlgCounterexamples.lean](Papers/arxiv_2508_20059/ErrataAlgCounterexamples.lean) | Counterexamples for `(A2)` finite KL, Proposition 2 / Algorithm 1 signs, and Eq. (17) |

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via:

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system Papers.arxiv_2508_20059`
- `lake exe axioms --module Papers.arxiv_2508_20059`
