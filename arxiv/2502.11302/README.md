# Formalization of `arXiv:2502.11302v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithm specification, intermediate
perturbation and merit-function lemmas, main convergence theorem, and appendix infeasibility
stationarity theorem from Frank E. Curtis, Shima Dezfulian, and Andreas Waechter, *"An
interior-point algorithm for continuous nonlinearly constrained optimization with noisy function
and derivative evaluations"* (`arXiv:2502.11302v1`).

## Formalization Notes

The notes below record mathematical statement and proof-step discrepancies encountered while
formalizing Frank E. Curtis, Shima Dezfulian, and Andreas Waechter, *"An interior-point algorithm
for continuous nonlinearly constrained optimization with noisy function and derivative
evaluations"*, `arXiv:2502.11302v1` (CORAL/ISE Technical Report `25T-002`, rev. 0, February 16,
2025; published in *Mathematical Programming*, DOI `https://doi.org/10.1007/s10107-026-02433-2`).

Every item below cites the compiled TeX location in the source archive, explains
the discrepancy under the paper's standing assumptions, points to a compiling counterexample in
`namespace Papers.arxiv_2502_11302`, and identifies the repaired Lean statement.

---

### 1. Fixed-Slack vs. Existential-Slack Infeasibility Stationarity (`body.tex:90-93`, Equation `(6)`)

- **Compiled source**: Following Equation `(5)` (`body.tex:90-93`), the text
  writes that if `s ≥ 0` and `\bar{c}_I(x) + s ≥ 0`, then `\bar{J}_I(x)^T \max\{\bar{c}_I(x), 0\}
  = 0` (Equation `(4)`) is equivalent to `\bar{J}_I(x)^T (\bar{c}_I(x) + s) = 0` and
  `S (\bar{c}_I(x) + s) = 0` (Equation `(6)`).
- **Note**: For a fixed vector `s` satisfying `s ≥ 0` and `\bar{c}_I(x) + s ≥ 0`, condition
  `(6)` implies `(4)`, because
  `S(\bar{c}_I(x) + s) = 0` forces `s = \max\{-\bar{c}_I(x), 0\}` and hence
  `\bar{c}_I(x) + s = \max\{\bar{c}_I(x), 0\}`. The converse fails for a general fixed `s ≥ 0` with
  `\bar{c}_I(x) + s ≥ 0` whenever `s` strictly exceeds `\max\{-\bar{c}_I(x), 0\}` on a negative
  constraint component; equivalence holds when `s` is existentially quantified (selecting
  `s = \max\{-\bar{c}_I(x), 0\}`).
- **Compiling counterexample**: `Papers.arxiv_2502_11302.exists_isInfeasStationary_not_slack_witness_fin2`
  (`Papers/arxiv_2502_11302/Assumptions.lean`).
- **Amended statements**: `Papers.arxiv_2502_11302.NlpProblem.IsSlackInfeasStationary.isInfeasStationary`
  (fixed-`s` forward implication) and
  `Papers.arxiv_2502_11302.NlpProblem.isInfeasStationary_iff_exists_isSlackInfeasStationary`
  (existential-`s` equivalence) in `Papers/arxiv_2502_11302/Problem.lean`.

### 2. Strict Positivity of Slack Iterates `s_0 > 0` (`s_k > 0`) vs. `s_0 ≥ 0` (`body.tex:98, 215, 291, 320`)

- **Compiled source**: `Algorithm 1` (`body.tex:215`) and the well-posedness
  lemma (`body.tex:320`) require only `s_0 ≥ 0` (`s_k ≥ 0`), whereas the barrier problem
  `(7)` (`body.tex:98`) requires `s > 0` and Section 3.1 (`body.tex:291`) states
  that `\bar{J}_k = [\bar{J}_I(x_k)\ S_k]` has full row rank for all `k ∈ ℕ` because `s_k` has
  positive components for all `k ∈ ℕ`.
- **Note**: If `s_0 ≥ 0` has a zero entry (`s_0^{(i)} = 0`), then `S_0 = \mathrm{diag}(s_0)`
  is singular, `[\bar{J}_I(x_0)\ S_0]` need not have full row rank when `\bar{J}_I(x_0)` is rank
  deficient, and neither the fraction-to-the-boundary rule `(1 - \eta_s) s_0 ≤ s_0 + \alpha S_0 d_0^s`
  nor the slack reset `s_1 = \max\{s_0 + \alpha_0 S_0 d_0^s, -c_I(x_1)\}` (when `c_I^{(i)}(x_1) > 0`)
  restores strict positivity `s_1^{(i)} > 0`. Requiring strict initialization `s_0 > 0` preserves
  `s_k > 0` inductively for all `k ∈ ℕ`.
- **Compiling counterexample**: `Papers.arxiv_2502_11302.erratum1_nonpositive_slack_counterexample`
  (`Papers/arxiv_2502_11302/ProblemCounterexamples.lean`).
- **Amended statements**: `IsAlgoRun.init_s_pos`, `IsAlgoRun.s_pos`, and `wellPosed_algo_step` in
  `Papers/arxiv_2502_11302/Algorithm.lean`.

### 3. Closed Interval `[0, ω]` vs. Half-Open `[0, ω)` in Cauchy Minimization (`body.tex:370`, `Lemma 4.3`)

- **Compiled source**: While `(26)` (`body.tex:314`) minimizes the scalar Cauchy
  model over the closed interval `[0, \omega]`, `Lemma 4.3` (`body.tex:370`)
  writes `z_* ∈ \arg\min_{z ∈ [0, \omega)} \Phi(z)` for `\Phi(z) = \frac{1}{2} a z^2 - b z` with
  `(a, b) ∈ ℝ × [0, \infty)` and `\omega ∈ (0, \infty)`.
- **Note**: Because `a ∈ ℝ` is unconstrained in `Lemma 4.3`, whenever
  `a ≤ 0` and `b > 0` the function `\Phi` is strictly decreasing on `[0, \omega]` and attains no
  minimum on the half-open interval `[0, \omega)`; on the closed interval `[0, \omega]`, a
  minimizer always exists and satisfies `\Phi(z_*) ≤ -(b / 2) \min\{b / |a|, \omega\}` (interpreted
  as `-(b / 2) \omega` when `a = 0`).
- **Compiling counterexample**: `Papers.arxiv_2502_11302.erratum2_prelimQuad_half_open_counterexample`
  (`Papers/arxiv_2502_11302/ProblemCounterexamples.lean`).
- **Formalized statement**: `Papers.arxiv_2502_11302.exists_isMinOn_prelimQuad_le`
  (`Papers/arxiv_2502_11302/Assumptions.lean`).

### 4. Missing Transpose in `Assumption 4.4` and Non-Vanishing `‖\bar{P}_k‖` (`body.tex:573, 625, 629-631`)

- **Compiled source**: `Assumption 4.4` (`body.tex:573`) writes
  `\|(\bar{J}_k \bar{\Gamma}_k^{-1} \bar{J}_k)^{-1}\|`, and in the proof of
  `Lemma 4.9` (`body.tex:605, 625, 629-631`) the text writes `Q_k =
  \Gamma_k^{-1} J_k^T (J \Gamma_k^{-1} J_k^T)^{-1} J_k` (missing subscript `k` on `J`) and states
  that the upper bounds on `\|\Gamma_k^{-1} g_k + \Gamma_k^{-1} W_k v_k\|` and
  `\|\bar{P}_k\| ≤ 1 + \|\bar{\Gamma}_k^{-1} \bar{J}_k^T\| \|(\bar{J}_k \bar{\Gamma}_k^{-1}
  \bar{J}_k^T)^{-1} \bar{J}_k\|` vanish as the noise bounds tend to zero.
- **Note**: Because `\bar{J}_k ∈ ℝ^{q × (n+q)}` and `\bar{\Gamma}_k^{-1} ∈ ℝ^{(n+q) × (n+q)}`,
  the product `\bar{J}_k \bar{\Gamma}_k^{-1} \bar{J}_k` is ill-dimensioned whenever `n > 0`; the
  intended weighted Schur complement (matching `(41)` at `body.tex:605-609`) is
  `\bar{J}_k \bar{\Gamma}_k^{-1} \bar{J}_k^T ∈ ℝ^{q × q}`. Moreover, whenever `\mathrm{null}(\bar{J}_k)
  ≠ \{0\}` (for instance whenever `n ≥ 1`), the complementary oblique projector `\bar{P}_k = I -
  \bar{Q}_k` onto `\mathrm{null}(\bar{J}_k)` is nonzero and idempotent even at zero noise, so
  `\|\bar{P}_k\| ≥ 1` cannot be bounded above by a quantity vanishing as `\epsilon_J \searrow 0`.
  The conclusion `\epsilon_u \to 0` of `Lemma 4.9` nevertheless holds because in
  `(40)` (`body.tex:602-603`) `\|P_k - \bar{P}_k\|` multiplies the uniformly bounded
  factor `\|\Gamma_k^{-1} g_k + \Gamma_k^{-1} W_k v_k\|` while the uniformly bounded factor
  `\|\bar{P}_k\|` multiplies `\|\Gamma_k^{-1}(g_k + W_k v_k) - \bar{\Gamma}_k^{-1}(\bar{g}_k + W_k
  \bar{v}_k)\|`, which vanishes as `(\epsilon_c, \epsilon_J, \epsilon_g) \searrow (0, 0, 0)`.
- **Compiling counterexample**: `Papers.arxiv_2502_11302.erratum3_oblique_proj_nonvanishing_counterexample`
  (`Papers/arxiv_2502_11302/ProblemCounterexamples.lean`).
- **Amended statements**: `Papers.arxiv_2502_11302.AssumptionNoiseLevel`
  (`Papers/arxiv_2502_11302/NoiseLevel.lean`) and `Papers.arxiv_2502_11302.exists_ub_epsku` /
  `Papers.arxiv_2502_11302.tendsto_epsUFormula_zero_within`
  (`Papers/arxiv_2502_11302/TangentialStep.lean`).

### 5. Trial-Segment Containment in the Open Convex Domain `X` (`body.tex:55, 765, 794, 919, 985`; `appendix.tex:3`)

- **Compiled source**: `Assumption 2.1` (`body.tex:55`) assumes only that the
  accepted iterate sequence `\{x_k\}` lies in the open convex set `\mathcal{X} \subseteq ℝ^n` on
  which `\bar{f}_0, \bar{c}_I` have Lipschitz derivatives and uniform noise bounds `(2)`.
  Subsequent line-search lemmas and theorems (`Lemma 4.14`,
  `Lemma 4.15`, `Lemma 4.21`, `Theorem 1`,
  and `Theorem 2`) apply Taylor's theorem and `(2)` at intermediate trial
  points `x_k + \alpha d_k^x` for `\alpha ∈ (0, \alpha_k^{\max}]`.
- **Note**: When backtracking rejects `\alpha = \alpha_k^{\max}` (`\alpha_k < \alpha_k^{\max}`),
  convexity of `\mathcal{X}` together with `\{x_k\} \subseteq \mathcal{X}` guarantees `x_k + [0,
  \alpha_k] d_k^x \subseteq \mathcal{X}` (since `x_{k+1} = x_k + \alpha_k d_k^x ∈ \mathcal{X}`),
  but does not prevent rejected larger trial steps `x_k + \alpha d_k^x` (`\alpha ∈ (\alpha_k,
  \alpha_k^{\max}]`) from leaving `\mathcal{X}`, outside which Lipschitz continuity and
  `(2)` are not assumed. Adding `TrialSegInDomain X zSeq dSeq alphaMaxSeq`
  (`x_k + [0, \alpha_k^{\max}] d_k^x \subseteq \mathcal{X}`) supplies the domain hypothesis needed
  on the full trial segment.
- **Compiling counterexample**: `Papers.arxiv_2502_11302.erratum4_trial_segment_domain_counterexample`
  (`Papers/arxiv_2502_11302/AlgorithmCounterexamples.lean`).
- **Amended statements**: `Papers.arxiv_2502_11302.TrialSegInDomain`
  (`Papers/arxiv_2502_11302/Assumptions.lean`), `dec_phi_delta_m_of_trialSeg`
  (`Papers/arxiv_2502_11302/MeritDecrease.lean`), `lb_on_alpha_hat_of_lipschitz` and `lb_on_alpha_bar`
  (`Papers/arxiv_2502_11302/StepSizeBounds.lean`), `thm_main1`
  (`Papers/arxiv_2502_11302/MainConvergence.lean`), and `thm_Jc`
  (`Papers/arxiv_2502_11302/InfeasibilityConvergence.lean`).

### 6. Noiseless Multiplier `\bar{y}_{k+1}` vs. Noisy Multiplier `y_{k+1}` in `Lemma 4.10` (`body.tex:667`)

- **Compiled source**: The concluding sentence of `Lemma 4.10` (`body.tex:667`) states
  that if `x_k` is not an infeasible stationary point, then `\Delta\bar{m}_k(\bar{d}_k,
  \bar{\tau}_k) = 0` if and only if `(x_k, y_{k+1})` satisfies the first-order optimality conditions
  `(8)` for the noiseless barrier problem `(7)`, whereas the
  proof (`body.tex:673`) establishes `\bar{g}_k + \bar{J}_k^T \bar{y}_{k+1} = 0` for the noiseless
  multiplier `\bar{y}_{k+1}`.
- **Note**: Under nonzero gradient or Jacobian noise, `\Delta\bar{m}_k(\bar{d}_k,
  \bar{\tau}_k) = 0` characterizes exact barrier KKT stationarity of `(x_k, s_k, \bar{y}_{k+1})`,
  while the noisy Newton multiplier `y_{k+1}` solves `W_k d_k + J_k^T y_{k+1} = -g_k` and need not
  satisfy `(8)` for the noiseless barrier problem.
- **Compiling counterexample**: `Papers.arxiv_2502_11302.erratum5a_noisy_multiplier_kkt_counterexample`
  (`Papers/arxiv_2502_11302/AlgorithmCounterexamples.lean`).
- **Amended statements**: `Papers.arxiv_2502_11302.delta_m_stat_meas_iff` and
  `Papers.arxiv_2502_11302.delta_m_stat_meas`
  (`Papers/arxiv_2502_11302/ModelReductionErrors.lean`).

### 7. `\xi_2(\tau_k)` vs. `\xi_2(\bar{\tau})` inside `\rho_{k,3}` in `Theorem 1` (`body.tex:997`)

- **Compiled source**: In `Theorem 1` (`body.tex:997`),
  `\rho_{k,3}` is written with `\xi_2(\bar{\tau})` in the first branch of the maximum, whereas in
  `Lemma 4.21` (`body.tex:930`) `\bar{\alpha}_k` is
  defined with `\xi_2(\tau_k)` in its denominator, and the proof (`body.tex:1025`) uses
  `\Delta\bar{m}_k(\bar{d}_k, \bar{\tau}) > \rho_{k,3}` to deduce `\Delta\bar{m}_k(\bar{d}_k,
  \bar{\tau}) > 4(4 + 2\zeta)\varepsilon_k / (\bar{\alpha}_k \eta_\phi)`.
- **Note**: The noisy merit parameter `\tau_k` and noiseless limit `\bar{\tau}` evolve
  independently; when `\tau_k > \bar{\tau}`, `\xi_2` is monotone nondecreasing in `\tau`, so
  `\xi_2(\bar{\tau}) < \xi_2(\tau_k)` can hold for all `k ≥ k_{\bar{\tau}}`, making the literal
  `\rho_{k,3}(\bar{\tau})` strictly smaller than `4(4 + 2\zeta)\varepsilon_k / (\bar{\alpha}_k
  \eta_\phi)`. Defining `\rho_{k,3}` with `\xi_2(\tau_k)` makes the algebraic identity exact.
- **Compiling counterexample**: `Papers.arxiv_2502_11302.erratum5b_thm_main1_xiTwo_tauBar_counterexample`
  (`Papers/arxiv_2502_11302/StepThresholdCounterexample.lean`).
- **Amended statements**: `Papers.arxiv_2502_11302.rhoThreeFormula`,
  `Papers.arxiv_2502_11302.rhoThree_div_eq_rhoThreeFormula`, and
  `Papers.arxiv_2502_11302.thm_main1` (`Papers/arxiv_2502_11302/MainConvergence.lean`).

### 8. `\max\{\tau_0, \bar{\tau}_0\} g_{\sup}` vs. `\tau_0 g_{\sup}` in `Corollary 4.3` (`body.tex:908, 913`)

- **Compiled source**: `Corollary 4.3` (`body.tex:908`) sets
  `c_2^{m,2} := \tau_0 g_{\sup}` by claiming in its proof (`body.tex:913`) that `\{\tau_k\}` and
  `\{\bar{\tau}_k\}` are monotonically nonincreasing and positive, so `|\varepsilon_k^\tau| =
  |\tau_k - \bar{\tau}_k| ≤ \tau_0` for all `k ∈ ℕ`.
- **Note**: Although both `\{\tau_k\}` and `\{\bar{\tau}_k\}` start from the same parameter
  `\tau_{-1} > 0`, iteration `k = 0` already updates `\tau_0` and `\bar{\tau}_0` using distinct
  noisy and noiseless trial values. When `\tau_0 < \bar{\tau}_0 = \tau_{-1}` (with `\bar{\tau}_0 >
  2\tau_0`), one has `|\tau_k - \bar{\tau}_k| = \bar{\tau}_0 - \tau_0 > \tau_0`, violating both
  `|\varepsilon_k^\tau| ≤ \tau_0` and `\mathcal{E}_k^{m,2} ≤ c_1^{m,2} + (\tau_0 g_{\sup})
  \|\bar{d}_k\|`. Since `0 ≤ \tau_k ≤ \tau_0 ≤ \tau_{-1}` and `0 ≤ \bar{\tau}_k ≤ \bar{\tau}_0 ≤
  \tau_{-1}`, one has `|\tau_k - \bar{\tau}_k| ≤ \max\{\tau_0, \bar{\tau}_0\} ≤ \tau_{-1}` for all
  `k ∈ ℕ`, repairing `c_2^{m,2}` to `\max\{\tau_0, \bar{\tau}_0\} g_{\sup}` (or `\tau_{-1} g_{\sup}`).
- **Compiling counterexample**: `Papers.arxiv_2502_11302.erratum6_cor_m1_m2_tau0_counterexample`
  (`Papers/arxiv_2502_11302/MeritBoundCounterexample.lean`).
- **Amended statements**: `Papers.arxiv_2502_11302.emTwoTwoFormula`,
  `Papers.arxiv_2502_11302.cor_m1_m2_bound`, and
  `Papers.arxiv_2502_11302.cor_m1_m2_bound_tauNegOne`
  (`Papers/arxiv_2502_11302/BoundedSteps.lean`).

### 9. `\max\{1, \eta_s^{-1} \|d_k^s\|\}` vs. `\eta_s^{-1} \|d_k^s\|` for `(\alpha_k^{\max})^{-1}` (`body.tex:1043`)

- **Compiled source**: In the third post-`Theorem 1` bullet (`body.tex:1043`), the
  text states that `(\alpha_k^{\max})^{-1} ≤ \eta_s^{-1} \|d_k^s\| ≤ \eta_s^{-1} d_{\sup}^s` for
  all `k ∈ ℕ`.
- **Note**: By `(19)` and line 8 of `Algorithm 1`,
  `\alpha_k^{\max} ∈ (0, 1]` equals `1` whenever `d_k^s ≥ -\eta_s e` componentwise (in particular
  whenever `\|d_k^s\| < \eta_s`, such as `d_k^s = 0`), in which case `(\alpha_k^{\max})^{-1} = 1 >
  \eta_s^{-1} \|d_k^s\|`. Accounting for the `\alpha_k^{\max} = 1` branch yields the sharp bound
  `(\alpha_k^{\max})^{-1} ≤ \max\{1, \eta_s^{-1} \|d_k^s\|\} ≤ \max\{1, \eta_s^{-1} d_{\sup}^s\}`.
- **Compiling counterexample**: `Papers.arxiv_2502_11302.erratum7_inv_alphaMax_zero_ds_counterexample`
  (`Papers/arxiv_2502_11302/MeritBoundCounterexample.lean`).
- **Amended statements**: `Papers.arxiv_2502_11302.inv_fracToBoundaryBound_le`
  (`Papers/arxiv_2502_11302/AlgorithmSteps.lean`) and
  `Papers.arxiv_2502_11302.exists_inv_alphaMaxSeq_le`
  (`Papers/arxiv_2502_11302/StationarityConsequences.lean`).

## Source & Attribution

- **Title**: *An interior-point algorithm for continuous nonlinearly constrained optimization with noisy function and derivative evaluations*
- **Author(s)**: Frank E. Curtis, Shima Dezfulian, Andreas Waechter
- **Copyright**: Copyright © 2025 Frank E. Curtis, Shima Dezfulian, Andreas Waechter (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.11302 (`arXiv:2502.11302v1`, CORAL/ISE Technical Report `25T-002`, rev. 0, February 16, 2025); DOI: https://doi.org/10.1007/s10107-026-02433-2; *Mathematical Programming*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical scope**: Covers Sections 1–4 (`body.tex:1-1045`) and Appendix A
  (`appendix.tex:1-63`) of `arXiv:2502.11302v1`, including the nonlinear programming and barrier
  problem formulations, infeasibility and KKT stationarity characterizations, Algorithm 1 and its
  single-step well-posedness, Gram square-root and oblique-projection perturbation bounds for
  normal and tangential search directions, linearized merit model-reduction error decompositions,
  relaxed Armijo step-size thresholds, `Theorem 1`, the post-theorem bounds on
  `\Delta\bar{m}_k(\bar{d}_k, \bar{\tau}_k)^{1/2}`, `\|d_k\|`, and `(\alpha_k^{\max})^{-1}`, and
  Appendix `Theorem 2`, together with non-degenerate `Fin 2` witnesses and compiling
  counterexamples for all items in `## Formalization Notes`.
- **Non-theorem empirical and concluding sections**: Section 5 (`body.tex:1049-1150`) and its eight
  performance profile figures report Matlab/CUTE/AMPL numerical experiments, and Section 6
  (`Conclusion and Future Work`, `body.tex:1154-1158`) summarizes future extensions in prose;
  neither section contains mathematical definitions, lemmas, propositions, or theorems.
- **Formalization conventions**: Standard vector-scalar shorthand such as `\alpha d_k^s \geq -\eta_s`
  is written coordinatewise (`\forall i, -\eta_s \leq \alpha * d_k^s i`). In `prelimBound`, the
  linear case `a = 0` explicitly returns `-(b / 2) * \omega` rather than relying on totalized
  division by zero; in step-size ratio formulas (`hatAlphaSeq`, `barAlphaSeq`, `checkAlphaSeq`),
  the proofs establish strict positivity of all denominators before applying algebraic division
  identities. In convergence theorems with derived uniform constants (`lb_on_alpha_bar`,
  `thm_main1`, `thm_Jc`), conclusions both witness positive valid constants and quantify universally
  over all valid Lipschitz and step-equivalence constants. Statement discrepancies and their
  compiling counterexamples are documented in `## Formalization Notes`.

## Module Map

All paper-specific declarations live inside `namespace Papers.arxiv_2502_11302` across the concrete
modules under `Papers/arxiv_2502_11302/`:

| Module | Contents |
|:--- |:--- |
| `BlockLinearAlgebra.lean` | Combined primal carrier `EuclideanSpace ℝ (Fin n ⊕ Fin q)`, `mkPrimal`, `diagMat`, `combinedGrad`, `combinedJac`, `unscaleDir`, `minRowSingularValue`, and Gram inverse norm bounds |
| `Problem.lean` | `NlpProblem`, `NoisyOracle`, `NoiseBounds`, `infeasObj` Fréchet gradient, `trueBarrier{Obj,Con,Grad,Jac}`, `barrier{Obj,Con,Grad,Jac}`, and `IsNlpKKT` / `IsInfeasStationary` / `IsSlackInfeasStationary` / `IsBarrierKKT` equivalences |
| `Assumptions.lean` | Scalar Cauchy quadratic `prelimQuad`/`prelimBound` (`exists_isMinOn_prelimQuad_le`), `AssumptionErr0`, `TrialSegInDomain`, `AssumptionSigmaJ`, `sigmaJ_bounds_of_assumptionSigmaJ`, and `Fin 2` witnesses |
| `Subproblems.lean` | `AlgoParams`, normal trust-region subproblem `IsNormalTRStep` (`existsUnique_isNormalTRStep`), `hessianBlock`, `kktMatrix`, and perturbed Newton system `IsPerturbedNewtonSol` |
| `AlgorithmSteps.lean` | `trueMerit`, `merit`, `modelRed`, `ModelRedCond`, `tauTrialVal`, `tauStep`, `fracToBoundaryBound`, `IsFracToBoundary`, `SatisfiesArmijo`, `exists_armijo_pow_two`, and `slackReset` (`merit_slackReset_le`) |
| `Algorithm.lean` | `AssumptionBounded`, `AssumptionSBounded`, `trueBarrierObj_bddBelow_of_assumptionSBounded`, `trueMerit_bddBelow_of_assumptionSBounded`, `trueGrad_trueJac_bdd_of_assumptionSBounded`, `IsAlgoRun`, and `wellPosed_algo_step` |
| `ErrorBounds.lean` | Iteration-wise error vectors (`epskv`, `epsku`, `epskd`, `epsktau`, `epsk`), Gram/sqrt perturbation bounds (`Lemma 4.2`), finite-termination bound (`body.tex:245`), and deterministic Cauchy decrease (`prelim_cauchy_det`) |
| `NormalStepEstimates.lean` | Explicit normal-step perturbation formula `epsVFormula`, TRS scaling helpers, and `norm_vBar_sub_v_le` |
| `NormalStep.lean` | `exists_ub_epskv`, zero-noise limit `tendsto_epsVFormula_zero_within` (`Lemma 4.5`), and `Fin 2` witness |
| `NullspaceFinsler.lean` | Oblique projector characterization (`prelim_tang_1`), augmented matrix `gammaMat`, Finsler/Debreu regularity and equivalent augmented system (`equiv_u_lambda`), and inverse perturbation (`gamma_diff`) |
| `NoiseLevel.lean` | `AssumptionNoiseLevel`, `assumptionNoiseLevel_of_epsJ_small`, and Stewart oblique-projector perturbation specialization |
| `TangentialStep.lean` | `epsUFormula`, `epsDFormula`, `exists_ub_epsku` (`Lemma 4.9`), `exists_ub_epskd` (`Corollary 4.1`), `exists_pos_ub_epskd`, dual residual bound (`dual_res_diff_le`, `body.tex:249`), and zero-noise limits |
| `ModelReductionErrors.lean` | Stationarity trichotomy `delta_m_stat_meas` (`Lemma 4.10`), `well_defined_run` (`Lemma 4.11`), and model-reduction error bounds `EkmOne`/`calEkmOne`, `EkmTwo`/`calEkmTwo`, `Ekm`/`calEkm` (`Lemma 4.12`, `Lemma 4.13`, `Corollary 4.2`) |
| `ModelReductionWitnesses.lean` | Non-vanishing merit-parameter discrepancy witness (`body.tex:748-750`) and `Fin 2` model-reduction witnesses |
| `MeritDecrease.lean` | Quadratic merit-decrease constant `xiTwo`, `dec_phi_delta_m` (`Lemma 4.14`), `dec_phi_delta_m_2` (`Lemma 4.15`), and step-norm equivalence `delta_m_1` (`Lemma 4.16`) |
| `BoundedSteps.lean` | `vBar_bnd` (`Lemma 4.17`), `uBar_bnd` (`Lemma 4.18`), `bounded_tauBar` (`Lemma 4.19`), `dBar_sq_le_delta_m` (`Lemma 4.20`), and `cor_m1_m2_bound` (`Corollary 4.3`) |
| `StepSizeBounds.lean` | `hatAlphaSeq`, `errCondZero`, `barAlphaSeq`, `errCondRhoOne`, `lb_on_alpha_hat_of_lipschitz`, `exists_dec_phi_delta_m_and_lb_on_alpha`, `lb_on_alpha_bar` (`Lemma 4.21`), `alphaSeq_ge_half_of_armijo`, `trueMerit_step_le_of_armijo`, and `false_of_trueMerit_step_drop` |
| `MainConvergence.lean` | `rhoOneFormula`, `rhoTwoFormula`, `rhoThreeFormula`, `thm_main1_part1`, `thm_main1_part2`, and `thm_main1` (`Theorem 1`) |
| `StationarityConsequences.lean` | Asymptotic KKT residual link (`(22)`) (`tendsto_jt_con_zero_of_delta_m`, `kkt_residual_sq_le_delta_m`, `tendsto_kkt_residual_zero_of_delta_m`) and post-`Theorem 1` bounds (`delta_m_sqrt_le_of_le_max_rhoOne_rhoTwo`, `exists_dSeq_norm_le`, `exists_inv_alphaMaxSeq_le`) |
| `InfeasibilityConvergence.lean` | `checkAlphaSeq`, `errCondJc`, `lb_on_alpha_check`, and `thm_Jc` (`Theorem 2`) |
| `MainConvergenceWitnesses.lean` | Non-degenerate `Fin 2` nonlinear problem, distinct noisy oracle, and infinite `IsAlgoRun` jointly satisfying all assumptions and instantiating `thm_main1`, `thm_Jc`, and `exists_inv_alphaMaxSeq_le` |
| `ProblemCounterexamples.lean` | Compiling counterexamples for boundary slack positivity, half-open Cauchy minimization, and non-vanishing complementary oblique projectors |
| `AlgorithmCounterexamples.lean` | Compiling counterexamples for trial-segment domain exit and noisy vs. noiseless barrier KKT multipliers |
| `StepThresholdCounterexample.lean` | Compiling infinite-run counterexample for `\xi_2(\tau_k)` vs. `\xi_2(\bar{\tau})` in `\rho_{k,3}` |
| `MeritBoundCounterexample.lean` | Compiling infinite-run counterexamples for `\max\{\tau_0, \bar{\tau}_0\} g_{\sup}` vs. `\tau_0 g_{\sup}` and `\max\{1, \eta_s^{-1} \|d_k^s\|\}` vs. `\eta_s^{-1} \|d_k^s\|` |

Reusable paper-independent matrix analysis developed alongside this formalization lives in:
- `PaperLib/Analysis/Matrix/SqrtPerturbation.lean` — constant-1 Birman–Koplienko–Solomyak
  operator-norm `CFC.sqrt` perturbation inequality and Gram square-root perturbation bounds.
- `PaperLib/Analysis/Matrix/ObliqueProjection.lean` — Euclidean Szyld oblique-projector
  complementarity identity, weighted Schur-complement inverse bounds, and Stewart's perturbation
  bound for oblique projectors.
