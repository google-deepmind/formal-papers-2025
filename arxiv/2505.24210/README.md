# STORK: Faster Diffusion And Flow Matching Sampling By Resolving Both Stiffness And Structure-Dependence (`arXiv:2505.24210v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *STORK: Faster Diffusion and Flow Matching Sampling by Resolving both Stiffness and Structure-Dependence*
- **Author(s)**: Zheng Tan, Weizhen Wang, Andrea L. Bertozzi, Ernest K. Ryu
- **Copyright**: Copyright © 2025 Zheng Tan, Weizhen Wang, Andrea L. Bertozzi, Ernest K. Ryu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.24210 (`arXiv:2505.24210v2`, `iclr2026_conference.tex`); arXiv cs.CV, cs.NA, math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

This formalization establishes mathematical definitions, stabilized Runge–Kutta tableau
constructions, Taylor and divided-difference approximations, algorithmic equivalences, diagram
properties, convergence theorems, and joint non-vacuity witnesses from `arXiv:2505.24210v2`
(`iclr2026_conference.tex`) inside `namespace Papers.arxiv_2505_24210` under
[`Papers/arxiv_2505_24210/`](Papers/arxiv_2505_24210/).

* **Axioms**: Every theorem and counterexample in this project and its reusable upstream
  stabilized-Runge–Kutta module
  [`GegenbauerStabilized.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/TimeIntegration/GegenbauerStabilized.lean)
  is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
* **Statement discrepancies**: Formula, indexing, and proof-mechanism discrepancies in the
  compiled LaTeX source (`arXiv:2505.24210v2`, `iclr2026_conference.tex`) are accompanied by
  machine-checked counterexamples and repaired cleanly; see [Formalization Notes](#formalization-notes).
* **Taylor expansion orders `n ∈ {1, 2, 3}` and `v2` single-Euler start-up**: Algorithms 1 and 2
  (`alg:SRK_sampling_2` and `alg:SRK_sampling_4` in `v2` Appendix E) support Taylor orders
  `n ∈ {1, 2, 3}` beginning with one full Euler step (`startUpEulerStep`, `startUpEulerTraj`)
  followed by `n - 1` AB2 start-up steps (`0` AB2 steps for `n = 1`, matching
  `fig:stork_pipeline`). This formalization models all three orders via `TaylorOrder` (`.one`,
  `.two`, `.three`) in `storkTaylorRollout`, proves `O(h^2)` convergence for every
  `order : TaylorOrder` in `stork_taylor_convergence_order_two`, `stork2_convergence`, and
  `stork4_convergence`, and verifies exact operational NFE count `M` (`stork_nfe_count`) for all
  `M ≥ 1` and `n ∈ {1, 2, 3}`.
* **Explicit regularity and quasi-uniform mesh constant `r`**: Theorem 1 (`thm:STORK_convergence`
  in `v2` Section 3.2 / Appendix F) leaves regularity and step-ratio assumptions implicit. The
  formalized convergence theorems supply explicit global `LipschitzWith`, `ContDiff`
  (`order.minContDiff`: `C^3` for `n ∈ {1, 2}` and `C^4` for `n = 3`), and quasi-uniform backward
  mesh (`r * h ≤ grid (i + 1) - grid i ≤ h` with `r > 0`) hypotheses.
* **ROCK4 arbitrary-`s` parameterization (`rock4Tableau5`)**: `Theorem 1` (`stork4_convergence`)
  and the noise-DM STORK-4 theorems take explicit order-`4` `ButcherTableau s` hypotheses,
  instantiated concretely at `s = 5` by the rational `5`-stage order-`4` tableau `rock4Tableau5`
  (`rock4Tableau5_isOrder_four`). The paper also cites Abdulle's published ROCK4 coefficient
  tables (`s ≥ 6` finishing parameters are parameterized explicitly in `rock4Tableau` rather than
  hardcoding all published tables).
* **Initial `v1` preprint noise-DM and start-up algorithms**: `NoiseAlg4.lean`,
  `NoiseAlg4Stability.lean`, `NoiseAlg4Convergence.lean`, and `storkNoise4Rollout` formalize the
  explicit noise-predicting diffusion model STORK-4 algorithm (`alg:STORK_noise_main` and
  `alg:stork_4_noise_step` from the initial `v1` preprint), which `arXiv:2505.24210v2`
  Appendix E (`app:alg`) summarizes in prose rather than separate pseudocode blocks.
* **Empirical benchmarks & auxiliary sections**: Section 4 (`sec:experiments`), Appendix A (LLM
  usage), and Appendix G (`app:experiments`, image/video FID scores, HPSv2, and ablation tables)
  contain no mathematical theorems or proofs and are outside the scope of this formalization.

---

## Module Architecture & Declaration Map

| File | Mathematical Contents |
| :--- | :--- |
| [`PaperLib/NumericalAnalysis/TimeIntegration/GegenbauerStabilized.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/TimeIntegration/GegenbauerStabilized.lean) | Paper-independent `s`-stage RKG2 theory (`rkg2W1`, `rkg2B`, `rkg2A`, `rkg2StabilityPoly`, `rkg2Stages`, `rkg2Tableau`), second-order consistency `R_s(0)=R_s'(0)=R_s''(0)=1`, quadratic stability interval `[-ℓ_s, 0]`, `ButcherTableau.IsOrder 2`, and linear-ODE equivalence. |
| [`ModelsAndStiffness.lean`](Papers/arxiv_2505_24210/ModelsAndStiffness.lean) | Diffusion drift `dmDrift`, state-explicit `dmRhs`, CFG `cfgField` & Lipschitz bound, autonomous time-augmentation bridge `augmentField` on `E × ℝ` (lifting `TauCeti.flowOfLipschitz` & Butcher `IsOrder`), `dx/dt = -20x` stiff ODE (`Appendix B`), and Euler stability-center / RKG2 / CFG discrepancy checks. |
| [`ROCK4AndErrata.lean`](Papers/arxiv_2505_24210/ROCK4AndErrata.lean) | Literal `eqn:rock4` & `w₄` disproofs, repaired `repairedRock4W4`, `s`-stage `rock4Tableau`, concrete rational `5`-stage order-`4` tableau `rock4Tableau5` (`rock4Tableau5_isOrder_four`), and `s = 1` Euler collapse (`Appendix D.1`). |
| [`AlgorithmsAndTaylor.lean`](Papers/arxiv_2505_24210/AlgorithmsAndTaylor.lean) | `TaylorOrder` (`.one`, `.two`, `.three`), `taylorVelocity1` / `taylorVelocity2` / `taylorVelocity3`, uniform FD (`fd2Deriv1`, `fd3Deriv*`, `fd4Deriv*`), variable-step Newton divided differences (`dd1`, `dd2`, `dd3`, `ddDeriv*`), `C^2`/`C^3`/`C^4` perturbation-truncation bounds, `v2` Euler start-up (`startUpEulerStep`, `startUpEulerTraj`) & `v1` half-step start-up (`startUpTraj`), `ButcherTableau.taylorStepNonauto` / `dmNoiseStepNonauto`, stage-by-stage equivalence (`rkg2Step_taylor_eq`, `rock4Step_taylor_eq`), `storkTaylorRollout`, and loop/FD/error-accumulation disproofs. |
| [`ConvergenceTheorem.lean`](Papers/arxiv_2505_24210/ConvergenceTheorem.lean) | Global `O(h^p)` non-Taylor convergence (`stork_exact_convergence_order`), order-`2` Taylor STORK convergence across all `order : TaylorOrder` (`n ∈ {1, 2, 3}`) to both `x(t₀)` and `storkExactRollout` (`stork_taylor_convergence_order_two`), and **Theorem 1** (`thm:STORK_convergence`) specializations `stork2_convergence`, `stork4_convergence`, and `stork4_rock4Tableau5_convergence`. |
| [`NoiseConvergenceAndWitnesses.lean`](Papers/arxiv_2505_24210/NoiseConvergenceAndWitnesses.lean) | Noise-DM STORK-4 convergence (`stork_noise_dm_convergence_order_two`, `stork4_rock4Tableau5_noise_dm_convergence`) and joint 2D non-autonomous nonlinear non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)` (`stork_convergence_nonvacuous_example`, `stork_noise_dm_nonvacuous_example`). |
| [`PipelineAndStiffBenchmarks.lean`](Papers/arxiv_2505_24210/PipelineAndStiffBenchmarks.lean) | Operational `(t, x)` evaluation-trace NFE accounting (`storkTaylorEvalList`, `storkExactEvalList`, `stork_nfe_count` proving `NFE = M`, `stork_nfe_lt_exact` proving `M < M * s`, `fig:stork_pipeline`), `Appendix D` `s = 1` Taylor Euler collapse & AB2 reduction (`not_literalSec4AB2_order_two`), and `Appendix B` quantitative stiff separation (`fig:app_stiff_demo`) & `Dahlquist.stabilityRegion` link (`rkg2StabilityPoly_mem_stabilityRegion`). |
| [`NoiseAlg4.lean`](Papers/arxiv_2505_24210/NoiseAlg4.lean) | Noise-DM STORK-4 rollouts (`storkNoise4Rollout` and `storkNoise4Alg4Rollout`, formalizing `v1` `alg:STORK_noise_main` summarized in `v2` Appendix E prose) with variable-step divided differences and exact algebraic recovery of uniform-grid finite differences (`storkNoise4Alg4Rollout_uniform_startUp_one`, `_two`, `_three`, `_main`). |
| [`NoiseAlg4Stability.lean`](Papers/arxiv_2505_24210/NoiseAlg4Stability.lean) | Backward divided-difference error (`norm_taylorVelocity2_dd_sub_le_neg`), half-step accuracy (`norm_startUpHalfStep_sub_sol_le`), stage consistency (`alg4_stage_consistency_bound`), DM-step stability (`alg4_dm_step_combine_le`), and backward Grönwall (`maxBackErrAlg4_gronwall_le`). |
| [`NoiseAlg4Convergence.lean`](Papers/arxiv_2505_24210/NoiseAlg4Convergence.lean) | Global `O(h^4)` exact and `O(h^2)` noise-DM convergence (`stork4_alg4_noise_dm_convergence`), concrete `rock4Tableau5` instantiation (`stork4_rock4Tableau5_alg4_noise_dm_convergence`), and 2D non-vacuity witness (`stork_alg4_noise_dm_nonvacuous_example`). |
| [Formalization Notes](#formalization-notes) | Consolidated catalog of verified `arXiv:2505.24210v2` (and `v1`-only) source discrepancies, counterexamples, and repairs. |

## Formalization Notes

This section documents literal formula, indexing, and proof-mechanism discrepancies encountered in
the compiled LaTeX source of Zheng Tan, Weizhen Wang, Andrea L. Bertozzi, and Ernest K. Ryu,
*STORK: Faster Diffusion and Flow Matching Sampling by Resolving both Stiffness and
Structure-Dependence* (`arXiv:2505.24210v2`, `iclr2026_conference.tex`), alongside machine-checked
Lean 4 counterexamples (under standard Lean axioms) and the exact repaired definitions used in the
formalization (`Papers.arxiv_2505_24210`). Where `v1`-only pseudocode or shorthand from the
initial `v1` preprint was removed or condensed in `v2`, that version scope is noted explicitly.

---

### 1. Euler Stability-Region Center, CFG Notation, and `v1` `F(ε, t)` Shorthand
(`iclr2026_conference.tex` Section 2 & Appendix B `app:stiffness`; `F(ε, t)` was `v1`-only)

* **Source wording**:
  1. Appendix B (`app:stiffness`) writes that `{z ∈ ℂ | |1 + z| < 1}` *"corresponds to a circle
     centered around `1` with radius `1` in the complex plane"*.
  2. Section 2 (Classifier-free guidance) defines `ε̃(x_t, t, c) = s ε(x_t, t, c) + (1 - s) ε(x_t, t, ∅)`
     and then writes *"replaces the noise `ε(x_t, t)` in (1) with `ε(x_t, t, ∅)`"* rather than
     `ε̃(x_t, t, c)` (and similarly `ṽ(x(t), t, c)` for flow matching).
  3. (Initial `v1` preprint only; removed in `v2`) `v1` Appendix D abbreviated the diffusion ODE
     right-hand side as `F(ε, t) = f(t) x(t) + (g(t)^2 / (2 σ_t)) ε`, omitting the state `x(t)`
     from `F`'s argument signature.
* **Formalized verification**:
  * `Papers.arxiv_2505_24210.eulerStabilityRegion_eq_closedBall` establishes exact equality with
    `Metric.ball (-1 : ℂ) 1` (and `Metric.closedBall (-1 : ℂ) 1` under `|1 + z| ≤ 1`), while
    `Papers.arxiv_2505_24210.not_eulerStabilityRegion_eq_ball_one` disproves equality with
    `Metric.ball (1 : ℂ) 1` (e.g. `1 ∈ Metric.ball 1 1` fails `|1 + 1| < 1`).
  * `Papers.arxiv_2505_24210.cfgField` formalizes the guided combination from Section 2, and
    `Papers.arxiv_2505_24210.cfgField_ne_uncond` confirms it differs from `uUncond x t` (`∅`)
    whenever `scale ≠ 0` and `uCond x t c ≠ uUncond x t`.
  * `Papers.arxiv_2505_24210.dmRhs` includes the explicit state argument `x`, and
    `Papers.arxiv_2505_24210.dmRhs_omitted_x_ne` proves state dependence whenever `f t • x ≠ 0`.

---

### 2. RKG2 Boundary Convention `b₀, b₁`, Appendix C Displays, and Algorithm 1 Stage-1 Weight `μ₁` vs `μ̃₁`
(`iclr2026_conference.tex` Section 3.1 `eqn:rkg2`, Appendix C `eqn:RKG2_original`, Appendix E `alg:SRK_sampling_2`)

* **Source wording**:
  1. Section 3.1 (`eqn:rkg2`) and Appendix C (`app:srk_derivation`) state
     `b_j = 4(j - 1)(j + 4) / (3j(j + 1)(j + 2)(j + 3))` without stating the boundary convention
     `b₀ = b₁ = b₂ = 1 / 15` needed in `μ_j = (2j + 1)/j · (b_j / b_{j-1})` and
     `ν_j = -(j + 1)/j · (b_j / b_{j-2})`. (Note also that Section 3.1 prints `w_1 = 6/((s+1)(s-1))`
     whereas Appendix C prints the correct `w_1 = 6/((s+4)(s-1))`.)
  2. Appendix E (`alg:SRK_sampling_2`, Algorithm 1 in `v2`) writes `Y₁ = x(t̃_i) + h_i μ₁ v(x(t̃_i), t̃_i)`
     instead of `μ̃₁ = μ₁ w₁(s)` matching `(eqn:rkg2)` in Section 3.1.
  3. In Appendix C (`app:srk_derivation`), the stability-polynomial recurrence omits the evaluation
     variable `z` on the `μ̃_j` and `γ̃_j` terms, and `(eqn:RKG2_original)` prints `Y₁` on the
     left-hand side instead of `Y_j` for `2 ≤ j ≤ s`.
* **Formalized verification & repair**:
  * `Papers.arxiv_2505_24210.literalRkg2B_zero_denom_eq_zero` proves the denominator of `b₀` in
    the literal formula vanishes (`3·0·1·2·3 = 0`) while its numerator equals `-16 ≠ 0`, and
    `literalRkg2B_one` establishes `literalRkg2B 1 = 0` (`0 / 72 = 0`). Consequently,
    `Papers.arxiv_2505_24210.literalRkg2MuTwo_undefined` proves neither `b₂ / b₁` nor
    `μ₂ = (5 / 2)(b₂ / b₁)` admits a real quotient (`literalRkg2B 2 = 1/15 ≠ 0`), whereas
    `Papers.arxiv_2505_24210.rkg2Mu_two_eq` gives `NumericalAnalysis.rkg2Mu 2 = 5/2` under the
    repaired boundary definition `NumericalAnalysis.rkg2B`.
  * `Papers.arxiv_2505_24210.literalAlg2Stage1` uses `rkg2Mu 1 = 1/5`; at `s = 4` on `dx/dt = -x`
    (`x(0) = 1`), `literalAlg2Stage1_ne_rkg2Stages_four` separates stage 1 (`4/5` vs `19/20`), and
    `Papers.arxiv_2505_24210.hasDerivAt_literalAlg2Step_four` proves that `literalAlg2Step 4` has
    slope `-8/5 ≠ -1` at `h = 0`, failing first-order consistency while `NumericalAnalysis.rkg2Step 4`
    has consistent slope `-1`.
  * `NumericalAnalysis.rkg2StagePoly_recurrence` and `NumericalAnalysis.rkg2Stages` formalize the
    exact algebraic recurrence with variable `z` and stage index `j + 2`.

---

### 3. Literal `eqn:rock4` Finishing Stages and `w₄(z)` Normalization
(`iclr2026_conference.tex` Section 3.1 `eqn:rock4`, Appendix C `app:srk_derivation`, Appendix E `alg:SRK_sampling_4`)

* **Source wording**:
  1. Section 3.1 (`eqn:rock4`) writes `Y_j = Y_{s-4} - h μ_j v(Y_{j-1}, t_{j-1})` for
     `j = s - 3, ..., s` (repeated in Appendix E, `alg:SRK_sampling_4`), rather than an explicit
     4-stage finishing Butcher tableau `Y_j = Y_{s-4} + h ∑_{k = s-4}^{j-1} a_{j,k} v(Y_k, t_k)` and
     final update `Y_s = Y_{s-4} + h ∑_{k = s-4}^{s-1} b_k v(Y_k, t_k)`.
  2. Appendix C (`app:srk_derivation`) omits the indeterminate `z` in `w₄(z)`, writing
     `(1 - 1/z₁)(1 - 1/\overline{z₁})(1 - 1/z₂)(1 - 1/\overline{z₂})`.
* **Formalized verification & repair**:
  * `Papers.arxiv_2505_24210.literalRock4Stages` / `literalRock4Step` formalize the literal
    `eqn:rock4` recursion. At `s = 5`, `literalRock4Step_five_monomial` shows that `v(t, x) = t^k`
    (`k ≥ 1`) collapses intermediate terms to `-(h μ₅)(-h c₄)^k`;
    `literalRock4Step_five_order_three_forces_two_ninths` proves that order-2 and order-3 monomial
    conditions force `μ₅ c₄³ = 2/9 ≠ 1/4`; and
    `Papers.arxiv_2505_24210.not_literalRock4Step_five_fourth_order` proves that for **all**
    parameter choices `μ, ν, κ, c : ℕ → ℝ`, `literalRock4Step 5` fails `O(h^5)` local accuracy
    on `{dx/dt = t^k : k ∈ {1, 2, 3}}`.
  * Repaired via `Papers.arxiv_2505_24210.rock4Tableau` and instantiated concretely by the rational
    5-stage fourth-order tableau `Papers.arxiv_2505_24210.rock4Tableau5`
    (`rock4Tableau5_isOrder_four`).
  * `Papers.arxiv_2505_24210.not_literalRock4W4_order_four` verifies that `literalRock4W4 2 2 0
    = 1/16 ≠ 1`, violating `w₄(0) = 1`, while `Papers.arxiv_2505_24210.repairedRock4W4` restores
    `repairedRock4W4_zero : w₄(0) = 1`.

---

### 4. Start-Up AB2 Count, Main-Loop Index Range, 3-Point 3rd Derivative, and `v1`-Only Displays
(`iclr2026_conference.tex` Section 3 `fig:stork_pipeline`, Appendix E `alg:SRK_sampling_2`–`alg:SRK_sampling_4` & Appendix F `app:proof`; `alg:preprocessing` and `alg:stork_4_noise_step` were `v1`-only)

* **Source wording**:
  1. Appendix E (`alg:SRK_sampling_2` and `alg:SRK_sampling_4`, Algorithms 1–2 in `v2`) writes
     `for i = M - 1 to M - n` (`n` AB2 steps after the initial Euler step) and then
     `for i = M - n - 1 to 0`, updating `x(t̃_{i-1})` on `0 ≤ i ≤ M - n - 1` rather than stepping
     from `i = M - n` down to `1` to output `x(t̃₀)`. Moreover, the Appendix E prose writes
     *"If Taylor expansion order is 1, then one more step of 2-step Adams-Bashforth method is used,
     and if Taylor expansion order is 2, two more step of 2-step Adams-Bashforth method is used"*
     (omitting `n = 3`), whereas `fig:stork_pipeline` (Section 3, for `n = 1`) uses one Euler step
     on `[T - h, T]` with zero AB2 steps and enters the main phase immediately at `T - h`.
  2. Appendix F (`app:proof`) invokes *"the three point forward velocity approximation"* for
     second-order accuracy, whereas 4-point formulas are required to approximate third derivatives
     in `order = 3` Taylor expansions (the initial `v1` preprint Section 3.2 explicitly wrote
     *"up to second or third order, we uniformly use the three-point forward difference
     approximations"*; that sentence was commented out in `v2`).
  3. (Initial `v1` preprint only; removed in `v2`) `v1` `alg:preprocessing` wrote
     `x_{M-1/2} = x_{M-1/2} - 0.5 h_M v(x_M, t_M)` (referencing `x_{M-1/2}` on the RHS), and
     `v1` `alg:stork_4_noise_step` wrote `Y₁ = Y₀ - h μ₁ ε(x_init, t_i)` without applying `F(·, t_i)`.
* **Formalized verification & repair**:
  * `storkTaylorRollout` uses one full Euler step (`startUpEulerStep`) followed by `n - 1`
    variable-step AB2 steps (`startUpEulerTraj`, i.e. `n` start-up steps total, giving `n + 1`
    history points for the `n`-th order Taylor polynomial across `n ∈ {1, 2, 3}`, matching
    `fig:stork_pipeline` at `n = 1`) and enters the main loop at `i + (n + 1) ≤ M` (`i ≤ M - n - 1`
    updating `grid i`, i.e. `i` from `M - n - 1` down to `0`, outputting `grid 0`);
    `Papers.arxiv_2505_24210.not_literalLoop_covers_M_sub_n` verifies `(M - n) ∉ Icc 0 (M - n - 1)`
    and `0 ∈ Icc 0 (M - n - 1)` for `n < M`.
  * `Papers.arxiv_2505_24210.not_threePoint_third_deriv` proves (via `X(X - 1)(X - 2)`) that no
    three-point linear combination at `{0, 1, 2}` recovers `(p''') (0)` for all cubics; repaired
    via 4-point formulas (`fd4Deriv3`, `ddDeriv3FourPt`).
  * `Papers.arxiv_2505_24210.not_literalAlg1HalfStep_consistent` shows `xHalf = literalAlg1HalfStep
    v tM hM xM xHalf` has no solution when `hM ≠ 0` and `v tM xM ≠ 0` (repaired by
    `startUpHalfStep` for `v1` `NoiseAlg4`), and
    `Papers.arxiv_2505_24210.not_literalAlg5Stage1_eq_repaired` separates `literalAlg5Stage1` from
    `y₀ - (h μ₁) • dmRhs f g σ eps₀ y₀ t₀` whenever `μ₁ ≠ 0`, `h ≠ 0`, and `dmRhs ≠ eps₀`.

---

### 5. Non-Uniform Meshes, Appendix F Error Accumulation, and `v1`-Only Algorithm 4 Displays
(`iclr2026_conference.tex` Section 3.2 `thm:STORK_convergence` & Appendix F `app:proof`; `alg:STORK_noise_main` was `v1`-only)

* **Source wording**:
  1. Section 3.2 (`thm:STORK_convergence`) states convergence on variable timesteps `{t_i}_{i=0}^M`,
     while Appendix F (`app:proof`) invokes uniform-spacing finite-difference errors (`O(h)`).
  2. Appendix F (`app:proof`) writes an `O(h)` Taylor velocity remainder inside each virtual NFE,
     concluding `O(h^2)` global error via multiplication by `h`.
  3. (Initial `v1` preprint only; removed in `v2`) `v1` `alg:STORK_noise_main` (Algorithm 4) set
     fixed `h = t̃_M - t̃_{M-1}`, used `x_{t̃_i + dt}` subscript notation, applied uniform-spacing
     finite-difference coefficients (`fd3Deriv1`, `fd3Deriv2`, `fd4Deriv1`–`fd4Deriv3`), and
     printed `ε''_{approx}` on the 4-point third-derivative line.
* **Formalized verification & repair**:
  * `Papers.arxiv_2505_24210.fd3Deriv1_nonuniform_err` evaluates `fd3Deriv1` on `t ↦ t` over
    `{0, h₁, 3h₁}` (`h₁ ≠ 0`), giving `1/2` instead of `1` (an `O(1)` error). Replaced on general
    quasi-uniform meshes by 3- and 4-point Newton divided differences (`ddDeriv1`, `ddDeriv2`,
    `ddDeriv1FourPt`, `ddDeriv2FourPt`, `ddDeriv3FourPt`), while
    `storkNoise4Alg4Rollout_uniform_startUp_one`, `_two`, `_three`, and `_main` in
    [`NoiseAlg4.lean`](Papers/arxiv_2505_24210/NoiseAlg4.lean) verify exact recovery of the uniform-grid finite
    differences when step sizes match.
  * `Papers.arxiv_2505_24210.euler_linear_perturbation_order_one_global` demonstrates that `O(h)`
    Euler stage perturbations `x ↦ x + h (0 + h)` accumulate to global error `M h^2 = 1/M` on
    `[0, 1]`, ruling out `O(h^2)` global convergence from an `O(h)` velocity approximation. Our
    formalized proofs (`norm_taylorVelocity2_dd_sub_le`, `norm_taylorVelocity2_dd_sub_le_neg`, and
    `norm_taylorVelocity3_dd_sub_le`) establish `O(h^3)` and `O(h^4)` Taylor remainders (`C^3` and
    `C^4` regularity) to obtain `O(h^2)` global convergence (`stork_taylor_convergence_order_two`,
    `stork_noise_dm_convergence_order_two`, and `stork4_alg4_noise_dm_convergence`).

---

### 6. Appendix D.2 Two-Step Adams–Bashforth Display
(`iclr2026_conference.tex` Appendix D.2)

* **Source wording**:
  Appendix D.2 (`app:comparison`) writes the two-step Adams–Bashforth comparison formula as
  `x(t - h) = x(t) - (h / 2) [f(x(t), t) + f(x(t + h), t + h)]`.
* **Formalized verification & repair**:
  `Papers.arxiv_2505_24210.not_literalSec4AB2_order_two` proves that on `dx/dt = 2t` (`x(t) = t^2`),
  `literalSec4AB2Step` produces `-2 h^2` at `t = h` (local truncation error `2 h^2`, ruling out
  `O(h^3)` local error), whereas the uniform reduction `Papers.arxiv_2505_24210.ab2VarStep_uniform`
  (`x_curr - (3h / 2) • f_t + (h / 2) • f_{t+h}`) is exact (`= 0`).

---

### 7. Appendix D.1 Unconditional `s = 1` Euler Reduction
(`iclr2026_conference.tex` Section 3.1 `eqn:rock4`, Appendix C `app:srk_derivation`, Appendix D.1)

* **Source wording**:
  Appendix D.1 (`app:comparison`) states unconditionally that *"When `s = 1`, STORK-2 and STORK-4
  both reduce to Euler's Method, which is a `1`-step Runge–Kutta (RK) method"*.
* **Formalized verification & repair**:
  * In RKG2/STORK-2, the step-scaling formula `w₁(s) = 6 / ((s + 4)(s - 1))` (Appendix C;
    `6 / ((s + 1)(s - 1))` in Section 3.1) has zero denominator at `s = 1`:
    `Papers.arxiv_2505_24210.not_rkg2W1_one_defined` proves `(1 + 4)(1 - 1) = 0` so no real `w₁`
    satisfies `w₁ · (1 + 4)(1 - 1) = 6`, and `Papers.arxiv_2505_24210.not_rkg2Weight_one_euler`
    shows any `1`-stage tableau with weight `(1/5) w₁` (`w₁ ≠ 5`) fails `IsOrderOne` and differs
    from `forwardEulerStep`.
  * In ROCK4/STORK-4, `eqn:rock4` (Section 3.1) splits at `j = s - 4` (`5 ≤ s`, failing at
    `s = 1`), and `Papers.arxiv_2505_24210.literalRock4Step_one_eq_euler_iff` proves
    `literalRock4Step 1` agrees with forward Euler `x₀ + h • v t₀ x₀` (resp. backward Euler
    `x₀ - h • v t₀ x₀`) iff `μ₁ = -1` (resp. `μ₁ = 1`).
  * Repaired via `forwardEulerTableau` and arbitrary order-`1` `1`-stage tableaus
    (`explicitStepNonauto_one_eq_euler`, `taylorStepNonauto_one_eq_euler`).
