# Physics-informed Neural-operator Predictive Control for Drag Reduction in Turbulent Flows

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zelin Zhao, Zongyi Li, Kimia Hassibi, Kamyar Azizzadenesheli, Junchi Yan,
H. Jane Bae, Di Zhou, and Anima Anandkumar, *Physics-informed Neural-operator Predictive Control for
Drag Reduction in Turbulent Flows* (`arXiv:2510.03360v1`), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no external megatheorems.

## Formalization Notes

This note records mathematical omissions and typographical issues identified in the compiled LaTeX
source of Zelin Zhao, Zongyi Li, Kimia Hassibi, Kamyar Azizzadenesheli, Junchi Yan, H. Jane Bae,
Di Zhou, and Anima Anandkumar, *Physics-informed Neural-operator Predictive Control for Drag
Reduction in Turbulent Flows* (`arXiv:2510.03360v1`), together with explicit Lean 4
counterexamples and amended theorems.

### 1. Missing Policy Differentiability and Derivative Domination in Appendix B, Theorem 1

- **Source location**: `texts/6_appendix.tex`, lines 40–53
  (Theorem 1, *Deterministic policy gradient theorem for neural operators*) and proof lines 55–77
  (the ten displayed derivation steps of the policy-gradient proof) in `arXiv:2510.03360v1`.
- **Issue**: As literally printed, Condition 1 (`texts/6_appendix.tex:43`) assumes only joint
  continuity of $(x', x, a) \mapsto p(x' \mid x, a)$, $D_a Q^\mu(x, a)$, $\mu_\theta(x)$,
  $r(x, a)$, $D_a r(x, a)$, and $p_1(x)$, while Condition 2 (`texts/6_appendix.tex:44`) imposes
  uniform supremum bounds only on $p_1$, $p$, $r$, $D_a p$, and $D_a r$, omitting any hypothesis
  that $\theta \mapsto \mu_\theta(x)$ is differentiable or that its parameter derivative
  $D_\theta \mu_\theta(x)$ is locally uniformly bounded over $(\theta, x)$ on non-compact
  function-space state spaces. Theorem 1 nevertheless concludes (`texts/6_appendix.tex:46–52`)
  that $\nabla_\theta \mu_\theta(x)$ exists and satisfies the deterministic policy gradient
  integral formula, and the proof appeals to the chain rule and Leibniz integral rule without
  bounding $\|D_\theta \mu_\theta(x)\|$.
- **Verified counterexamples** (`Papers/arxiv_2510_03360/PolicyGradientCounterexamples.lean`,
  proved on `UnitIntervalFunc = C([0, 1], ℝ)` with non-atomic probability measures under standard
  Lean axioms):
  1. `Papers.arxiv_2510_03360.exists_nondiff_policy_counterexample_on_continuousMap`: sets
     $\mu_\theta(x)(t) = |\theta|$ with constant unit transition and initial densities and
     smooth bounded reward $r(x, a) = \sin(a(0))$. All literal continuity and supremum-bound
     hypotheses of Appendix B, Theorem 1 hold, yet both $\theta \mapsto \mu_\theta(x)$ and
     $\theta \mapsto J(\mu_\theta)$ fail to be differentiable at $\theta = 0$.
  2. `Papers.arxiv_2510_03360.exists_unbounded_policy_fderiv_counterexample_on_continuousMap`:
     sets $\mu_\theta(x)(t) = \theta \exp(x(0))$ under a non-atomic probability measure whose
     $x(0)$ pushforward has standard exponential probability density $e^{-s}$ on $[0, \infty)$
     (so $\exp(x(0))$ has Pareto density $u^{-2}$ on $[1, \infty)$ with infinite mean, while
     $\rho^{\mu_0} \equiv (1 - 1/2)^{-1} = 2$). Every literal
     hypothesis of Theorem 1 holds together with everywhere parameter differentiability of
     $\theta \mapsto \mu_\theta(x)$ and joint continuity of $(\theta, x) \mapsto D_\theta \mu_\theta(x)$,
     yet unboundedness of $\|D_\theta \mu_\theta(x)\|$ over $C([0, 1], \mathbb{R})$ causes the
     policy-gradient integrand to fail Bochner integrability at $\theta = 0$ and causes
     $J(\mu_\theta)$ to fail differentiability at $\theta = 0$.
- **Amended theorems**:
  - `Papers.arxiv_2510_03360.deterministic_policy_gradient_neural_operator` (and its global-bound
    specialization `deterministic_policy_gradient_of_global_bound` and Hilbert Riesz gradient
    corollary `gradient_performanceObjective_eq` in `PolicyGradientTheorem.lean`) add the exact
    missing hypotheses: parameter differentiability $\forall x, \mathrm{Differentiable}\;\mathbb{R}\;(\theta \mapsto \mu_\theta(x))$,
    joint continuity of $(\theta, x) \mapsto D_\theta \mu_\theta(x)$, and a local uniform bound
    $\forall \theta \in B(\theta_0, \varepsilon), \forall x, \|D_\theta \mu_\theta(x)\| \le M$.
    All ten steps of the policy-gradient derivation are then proved rigorously via
    uniform finite-horizon convergence and dominated parametric differentiation.
  - `Papers.arxiv_2510_03360.pinoPc_policyOperator_deterministic_policy_gradient` and
    `Papers.arxiv_2510_03360.exists_pinoPc_deterministic_policy_gradient_fullChannel_witness`
    (`PredictiveControl.lean`) verify that the full trainable neural-operator policy family
    `paramSinPolicyOperator` (trainable `Real.sin` FNO encoder, `L`-step Reynolds-conditioned
    MFN from width `d` to `d_m`, and FNO decoder) satisfies these strengthened regularity
    conditions uniformly over every bounded wall-pressure ball
    `Metric.closedBall (0 : C(WallTorus Lx Lz, ℝ)) R_p`, while
    `pinoPc_fixedEncoder_deterministic_policy_gradient` establishes global regularity over all
    unbounded boundary pressures `C(WallTorus Lx Lz, ℝ)` for the fixed-encoder slice
    `paramSinPolicyFixedEncOperator`.

### 2. Minor Typographical Bound-Variable Index in Appendix B, Condition 2

- **Source location**: `texts/6_appendix.tex`, line 44
  (`arXiv:2510.03360v1`).
- **Issue**: Condition 2 prints $\sup_s p_1(x) < b$, using $s$ instead of $x$ as the supremum
  variable. The formalization states the strictly more general pointwise hypothesis
  `(hp₁_bdd : ∀ x, p₁ x < b)` in `deterministic_policy_gradient_neural_operator`.

### 3. Finite Reference Measure and Non-Circular Action-Value Regularity in Appendix B, Theorem 1

- **Source location**: `texts/6_appendix.tex`, lines 32–45
  (MDP setup and Condition 1 of Appendix B, Theorem 1 in `arXiv:2510.03360v1`).
- **Clarifications**:
  1. **Finite underlying reference measure `ν`**: The informal statement defines $p_1(x)$ and
     $p(x' \mid x, a)$ as densities with respect to an implicit background measure $\mathrm{d}x$
     on the function space $\mathcal{X}$ while imposing constant supremum bounds
     $\sup p_1 < b$, $\sup p < b$, and $\sup \|D_a p\| < L$. On non-compact infinite-dimensional
     function spaces, constant bounds integrate to finite total mass only when the underlying
     reference measure $\nu$ is finite (`[IsFiniteMeasure ν]`), which is required for Bochner
     integrability of the discounted occupancy series and dominated parametric differentiation.
  2. **Non-circular primitive action-derivative hypotheses**: Condition 1
     (`texts/6_appendix.tex:43`) assumes continuity of $D_a Q^\mu(x, a)$ prior to concluding
     that $D_a Q^\mu(x, a)$ exists (`texts/6_appendix.tex:46`), and leaves implicit the
     differentiability and continuity of $a \mapsto p(x' \mid x, a)$ and $a \mapsto r(x, a)$.
     The formalization replaces the circular $D_a Q^\mu$ assumption with direct hypotheses on the
     MDP primitives: `hp_diff : ∀ x' x, Differentiable ℝ (p x' x)`, `hp_fderiv_cont` (joint
     continuity of $(x', x, a) \mapsto D_a p(x' \mid x, a)$), and `hr_diff : ∀ x, Differentiable ℝ (r x)`
     (alongside `hr_fderiv_cont`), from which differentiability and joint continuity of
     $D_a Q^\mu(x, a)$ follow unconditionally in `PolicyGradientMDP.lean`.

### 4. Neural-Operator Architecture and Trainable Parameterization (Sections 3.2–3.3)

- **Source location**: `texts/3_method.tex`, lines 97–160
  (Algorithm 1 and Policy Model $M_p$ in `arXiv:2510.03360v1`).
- **Design notes**:
  - **Full mode-coupling FNO layers**: `FourierLayer` carries full mode-to-mode spectral kernels
    `spectralWeight : Fin M → Fin M → Matrix (Fin d_out) (Fin d_in) ℝ`, subsuming both
    mode-diagonal weights (`diagSpectralWeight`) and complex `A_k + i B_k` `(cos, sin)` mode-pair
    cross-coupling (`complexPairSpectralWeight` and `fnoPreActivation_complexPairSpectralWeight`).
  - **Trainable encoder and arbitrary-depth MFN**: `PolicyWeightIndex M L d d_m` and
    `paramSinPolicyOperator` parameterize the full `Real.sin` FNO encoder, `L`-step
    Reynolds-conditioned MFN (`d → d_m`), and FNO decoder, matching Algorithm 1 (`PinoPcIterate`).
    Because `‖D_θ (enc_θ p_w)‖` scales linearly with `‖p_w‖`, uniform derivative bounds for
    the full trainable policy hold on every bounded wall-pressure ball
    `Metric.closedBall (0 : C(WallTorus Lx Lz, ℝ)) R_p`, whereas fixing the encoder
    (`paramSinPolicyFixedEncOperator`, parameter space `PolicyMfnDecIndex M L d d_m`) yields a
    global bound over all of `C(WallTorus Lx Lz, ℝ)`.

## Source & Attribution

- **Title**: *Physics-informed Neural-operator Predictive Control for Drag Reduction in Turbulent Flows*
- **Author(s)**: Zelin Zhao, Zongyi Li, Kimia Hassibi, Kamyar Azizzadenesheli, Junchi Yan, H. Jane Bae, Di Zhou, Anima Anandkumar
- **Copyright**: Copyright © 2025 Zelin Zhao, Zongyi Li, Kimia Hassibi, Kamyar Azizzadenesheli, Junchi Yan, H. Jane Bae, Di Zhou, Anima Anandkumar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.03360 (`arXiv:2510.03360v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Formalization Notes

- **Verified scope**: All compiled mathematical definitions, constructions, lemmas, theorems,
  and algorithms up to `\end{document}` in `sn-main.tex` are
  formalized inside `namespace Papers.arxiv_2510_03360` on canonical `Mathlib`, `TauCeti`,
  and `PaperLib` carriers (`EuclideanSpace ℝ (Fin 3)`, `AddCircle Lx × AddCircle Lz`,
  `ContinuousMap`, `TauCeti.PDE.IsClassicalNavierStokesOn`, `Matrix (Fin 3) (Fin 3) ℝ`).
  Note that `texts/4_results.tex` is 100% commented out in the
  source bundle, and empirical DNS training/testing tables, ablation metrics, and simulation
  plots (`Tables 1–2`, `Figures 2–7`) are non-theorem experimental evaluations outside the
  mathematical scope.
- **Appendix B Theorem 1 regularity repair**: As literally printed in `texts/6_appendix.tex`
  (lines 40–77), Appendix B Theorem 1 omits parameter differentiability of the deterministic policy
  $\theta \mapsto \mu_\theta(x)$ and local uniform boundedness of $\|D_\theta \mu_\theta(x)\|$
  over non-compact Banach state spaces. Both gaps are demonstrated by explicit zero-`sorry`
  counterexamples on $C([0, 1], \mathbb{R})$ with non-atomic probability measures in
  `PolicyGradientCounterexamples.lean`, and the sharp repaired deterministic policy gradient
  theorems are proved in `PolicyGradientTheorem.lean` (and instantiated on the smooth PINO-PC
  policy operator in `PredictiveControl.lean`). See `## Formalization Notes` for
  details.
- **Actuated-wall $Q$-criterion nuance**: In `texts/1_main.tex:198`, the discussion remarks that
  $Q$ vanishes at the wall (citing the no-slip boundary setting). Theorem
  `qCriterion_at_actuated_wall` proves the exact boundary identity
  $Q(x, y_{\mathrm{wall}}, z) = -(\partial_y u_0\,\partial_x \varphi + \partial_y u_2\,\partial_z \varphi)$
  for any incompressible field with normal wall actuation $\varphi$, showing that $Q = 0$ holds
  for no-slip/no-penetration walls (`qCriterion_eq_zero_at_noSlipNoPenetration_wall`) and
  spatially constant wall actuation (`qCriterion_eq_zero_at_const_actuated_wall`), whereas
  spatially varying normal blowing/suction generally yields nonzero wall $Q$.

## Module Map

- **`Papers/arxiv_2510_03360/ChannelFlow.lean`**:
  Driven 3D incompressible channel-flow PDE (`IsDrivenChannelNavierStokesOn` and equivalence
  `isDrivenChannelNavierStokesOn_iff_isClassicalNavierStokesOn`), minimal and full channel
  dimensions (`minimalChannelDims`, `fullChannelDims`), Reynolds numbers and drag-reduction
  rate (`frictionReynolds`, `bulkReynolds`, `dragReductionRate`), wall actuation and no-slip
  conditions (`IsWallActuationAt`, `IsNoSlipNoPenetrationAt`), Poiseuille laminar witness
  (`poiseuilleVelocity`, `isDrivenChannelNavierStokesOn_poiseuille`), $Q$-criterion tensor
  decomposition (`velocityGradMatrix`, `strainTensor`, `vorticityTensor`, `qCriterion`,
  `qCriterion_eq_neg_half_trace_sq`, wall identities, and rotational/strain witnesses), and
  observer losses (`dataLoss`, `pdeResidualR`, `pointwisePdeLoss`, `integratedPdeLoss`, and
  vanishing on Navier–Stokes solutions).
- **`Papers/arxiv_2510_03360/PolicyGradientMDP.lean`**:
  Continuous/Banach-space MDP foundations (`stepTransitionDensity`, `marginalStateDensity`,
  `discountedOccupancyDensity`, `occupancyMeasure`, `policyTransitionOp`, `finiteHorizonValue`,
  `stateValue`, `actionValue`, `performanceObjective`), Bellman fixed-point equations
  (`stateValue_bellman_eq`, `stateValue_eq_actionValue`), occupancy-measure integral identities,
  and existence, formula, norm bound, and joint continuity of $D_a Q^{\mu_\theta}(x, a)$.
- **`Papers/arxiv_2510_03360/PolicyGradientSeries.lean`**:
  Local stage policy-gradient operator (`stagePolicyGrad`) and Neumann-series value-gradient
  candidate (`stateValueGradSeries`), together with joint continuity, uniform norm bounds,
  summability, and Bellman fixed-point identity (`stateValueGradSeries_bellman_eq`).
- **`Papers/arxiv_2510_03360/PolicyGradientValueGrad.lean`**:
  Existence and uniform finite-horizon convergence of the state-value Fréchet derivative
  (`hasFDerivAt_stateValue_on_ball`, `hasFDerivAt_stateValue`), chain-rule expansion
  (`fderiv_stateValue_eq_actionValue_comp`), and recursive Leibniz integral equation
  (`fderiv_stateValue_bellman_eq`, `fderiv_stateValue_chain_rule`).
- **`Papers/arxiv_2510_03360/PolicyGradientTheorem.lean`**:
  Leibniz exchange and iterated-integral expansion for $D_\theta J(\mu_\theta)$
  (`hasFDerivAt_performanceObjective_integral_stateValue`,
  `fderiv_performanceObjective_iterated_integral`), the repaired Banach-space and global-bound
  Deterministic Policy Gradient Theorems (`deterministic_policy_gradient_neural_operator`,
  `deterministic_policy_gradient_of_global_bound`), and the Hilbert-space Riesz gradient
  corollary (`gradient_performanceObjective_eq`).
- **`Papers/arxiv_2510_03360/PolicyGradientCounterexamples.lean`**:
  Two genuine counterexamples on `UnitIntervalFunc` ($C([0, 1], \mathbb{R})$) with non-atomic
  probability measures (`exists_nondiff_policy_counterexample_on_continuousMap` and
  `exists_unbounded_policy_fderiv_counterexample_on_continuousMap`) refuting the unamended
  Appendix B Theorem 1 hypothesis set.
- **`Papers/arxiv_2510_03360/NeuralOperators.lean`**:
  Continuous-domain FNO spectral-convolution layers (`FourierLayer`, `diagSpectralWeight`,
  `complexPairSpectralWeight`, `fnoModalCoeff`, `fnoPreActivation`, `fnoLayer`), Multiplicative
  Filter Networks (`reynoldsScale`, `sinusoidalReynoldsFilter`, `MfnStep`, `mfnEval`),
  zero-net-mass-flux wall projection and $L^2$-optimality (`wallMean`, `zeroMeanSub`,
  `zeroMeanSubCLM`, `integral_sub_sq_zeroMeanSub`), general and smooth parameterized policy
  operators (`policyOperator`, `PolicyMfnDecIndex`, `PolicyWeightIndex`, `paramSinPolicyOperator`,
  `paramSinPolicyFixedEncOperator`), policy loss (`episodeStepPolicyLoss`, `policyLoss`), and
  observer architecture (`posEmbCoord`, `posEmb`, `inflateFeature`, `observerOperator`).
- **`Papers/arxiv_2510_03360/PolicyOperatorRegularity.lean`**:
  Joint continuity, parameter Fréchet differentiability, joint continuity of $D_\theta \mu_\theta$,
  and uniform operator-norm derivative bounds for both `paramSinPolicyOperator` (on every
  bounded wall-pressure ball) and `paramSinPolicyFixedEncOperator` (globally on `C(Γ, ℝ)`).
- **`Papers/arxiv_2510_03360/PredictiveControl.lean`**:
  Normalized wall-torus Haar measure and Fourier modes (`wallHaarMeasure`, `wallFourierModes`),
  Algorithm 1 state and rollout transitions (`ReplayObservation`, `ObserverWeights`,
  `PinoPcIterate`, `rolloutStep`, `rolloutEpisode`), combined observer objective
  (`observerCombinedLoss`), alternating updates and frozen-observer policy invariant
  (`observerUpdateStep`, `policyUpdateStep`, `epochUpdate`, `runEpisode`), end-to-end
  Deterministic Policy Gradient instantiations (`pinoPc_policyOperator_deterministic_policy_gradient`,
  `pinoPc_fixedEncoder_deterministic_policy_gradient`), and the non-degenerate full-channel joint
  witness (`exists_pinoPc_deterministic_policy_gradient_fullChannel_witness`).

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via:

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system`
- `lake exe axioms --module Papers.arxiv_2510_03360.PredictiveControl`
