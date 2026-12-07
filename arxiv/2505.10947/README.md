# Formalization of `arXiv:2505.10947v4`

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statement discrepancies observed in the compiled source `main.tex` (`arXiv:2505.10947v4`) relative to the paper's standing assumptions, together with compiling Lean 4 counterexamples in [`ErrataCounterexamples.lean`](Papers/arxiv_2505_10947/ErrataCounterexamples.lean) and amended theorem statements proved under standard Lean axioms.

### 1. Discounted Algebraic Riccati Equation and Optimal Feedback Gain

- **Source location**: `main.tex:280–285` (Eq. (5) and inline optimal gain formula), compared against the discounted Bellman equation in Appendix C (`main.tex:1317`) and Example 3.3 (`main.tex:335`).
- **Note**: The printed equation
  $$\mathbf{P}_\gamma = \mathbf{A}^\top\bigl(\mathbf{P}_\gamma - \mathbf{P}_\gamma \mathbf{B}(\gamma \mathbf{B}^\top \mathbf{P}_\gamma \mathbf{B} + \mathbf{R})^{-1}\mathbf{B}^\top \mathbf{P}_\gamma\bigr)\mathbf{A} + \mathbf{Q}$$
  and printed gain $\mathbf{K}_\gamma^\star = -(\gamma \mathbf{B}^\top \mathbf{P}_\gamma \mathbf{B} + \mathbf{R})^{-1}\mathbf{B}^\top \mathbf{P}_\gamma \mathbf{A}$ omit the discounting factors of $\gamma$ multiplying the future-cost terms ($\gamma \mathbf{A}^\top \mathbf{P}_\gamma \mathbf{A}$, $\gamma^2$ in the Schur-complement term, and $\gamma \mathbf{B}^\top \mathbf{P}_\gamma \mathbf{A}$ in $\mathbf{K}_\gamma^\star$). Using the printed expressions breaks both Bellman optimality and the scalar benchmark gain formula at $\gamma \in (0, 1)$.
- **Formalized counterexample & repair**:
  - Counterexample: [`errata_printedDiscountedARE_and_gain_counterexample`](Papers/arxiv_2505_10947/ErrataCounterexamples.lean) exhibits $\gamma = 1/2$ on the scalar system $x_{k+1} = 2 x_k + u_k$, $\ell(x, u) = x^2 + u^2$, where the true stabilizing discounted DARE solution `scalarDiscountedP (1/2)` fails the printed fixed-point equation and the printed gain strictly increases the one-step Bellman right-hand side.
  - Repair: [`DiscountedLQR.lean`](Papers/arxiv_2505_10947/DiscountedLQR.lean) formulates the discounted problem via the rescaled pair $(\sqrt{\gamma}\mathbf{A}, \sqrt{\gamma}\mathbf{B})$ (`discountedRiccatiStep_eq`, `discountedLqrGain_eq`), matching the discounted Bellman equation in Appendix C (`discountedBellman_eq`) and the scalar gain formula (`scalar_lqr_gain_eq`).

### 2. Global Attractivity Without Coercivity and Norm Monotonicity (Theorem 4.2 & Appendix A)

- **Source location**: Theorem 4.2 (`main.tex:371–374`) and Appendix A (`main.tex:885–965`).
- **Note**:
  1. On a general open forward-invariant domain $\mathcal{X} \subseteq \mathbb{R}^n$ (such as $\mathcal{X} = \mathbb{R}^n$), a continuous positive-definite generalized (or even classical one-step) Lyapunov function without radial unboundedness need not ensure global attractivity on $\mathcal{X}$ (`main.tex:914–923, 965`): sublevel sets $\{x \mid V(x) \le c\}$ can be unbounded, allowing trajectories with $V(x_k) \downarrow c_\infty > 0$ to escape to infinity.
  2. In the stability proof (`main.tex:941`), strict Lyapunov decrease $V(\mathbf{x}_{k_{j+1}}) < V(\mathbf{x}_{k_j})$ does not imply norm monotonicity $\|\mathbf{x}_{k_{j+1}}\| \le \|\mathbf{x}_{k_j}\|$ when $V$ is non-radial.
- **Formalized counterexamples & repair**:
  - Counterexamples: [`errata_globalAttractivity_without_coercivity_counterexample`](Papers/arxiv_2505_10947/ErrataCounterexamples.lean) constructs a smooth locally Lipschitz system on $\mathbb{R}^2$ admitting a classical (and hence 1-step generalized) Lyapunov function $V(x, y) = \frac{x^2}{1 + x^2} + y^2$ whose trajectory from $(10, 1)$ diverges to infinity; [`errata_normMonotonicity_counterexample`](Papers/arxiv_2505_10947/ErrataCounterexamples.lean) shows that on `nonMonotonicTwoStepMap` (a locally Lipschitz control-affine closed-loop system) with the non-radial Lyapunov function $V(x, y) = x^2 + 8 y^2$, $V(g(w)) = \frac{1}{2} V(w)$ holds everywhere on $\mathbb{R}^2$ so $V$ is a genuine classical (and 1-step generalized) Lyapunov function, yet at $(0, 1)$, $V(g(0,1)) = 4 < 8 = V(0,1)$ while $\|(0,1)\| = 1 < 2 = \|g(0,1)\|$.
  - Repair: [`GeneralizedLyapunov.lean`](Papers/arxiv_2505_10947/GeneralizedLyapunov.lean) proves *local* asymptotic stability on any open forward-invariant domain via compact-sphere/annulus separation and return-time compactness (`isDiscreteLocallyAsymptoticallyStable_of_isGeneralizedLyapunovFunction`, `isDiscreteLocallyAsymptoticallyStable_closedLoop_of_isGeneralizedLyapunovFunction`), and proves *global* asymptotic stability on $\mathbb{R}^n$ under explicit radial unboundedness of $V$ (`isDiscreteGloballyAsymptoticallyStable_of_isGeneralizedLyapunovFunction_radiallyUnbounded`).

### 3. Exponential Stability Hypotheses (Remark A.1)

- **Source location**: Remark A.1, Eqs. (28)–(29) (`main.tex:972–987`).
- **Note**: Requiring only a general class-$\mathcal{K}$ decrease rate $-\alpha(V(\mathbf{x}_k))$ does not yield exponential convergence; linear decay $-c\, V(\mathbf{x}_k)$ ($c > 0$) is required. Note also that under the paper's standing closed-loop assumptions (`main.tex:215, 237, 373`: open $\mathcal{X} \ni \mathbf{0}$, locally Lipschitz $\mathbf{f}$, Lipschitz $\boldsymbol{\pi}$, $\mathbf{f}(\mathbf{0}, \mathbf{0}) = \mathbf{0}$, $\boldsymbol{\pi}(\mathbf{0}) = \mathbf{0}$), local linear growth $\|g(\mathbf{x})\| \le L \|\mathbf{x}\|$ near $\mathbf{0}$ holds automatically for local exponential stability, whereas *global* exponential stability on $\mathbb{R}^n$ under merely local Lipschitzness additionally requires a global linear growth bound when $M \ge 2$ permits intermediate-step overshoots.
- **Formalized counterexample & repair**:
  - Counterexample: [`errata_remarkExponential_classK_counterexample`](Papers/arxiv_2505_10947/ErrataCounterexamples.lean) exhibits the globally Lipschitz closed-loop map $g(x) = x / (1 + |x|)$ on $\mathbb{R}$ and $V(x) = x^2$ satisfying all standing closed-loop hypotheses, `IsGeneralizedLyapunovFunction`, quadratic norm bounds, and class-$\mathcal{K}$ decrease with algebraic decay $O(1/k)$ rather than exponential convergence.
  - Repair: [`GeneralizedLyapunov.lean`](Papers/arxiv_2505_10947/GeneralizedLyapunov.lean) proves local exponential stability under linear generalized decay (`isDiscreteExponentiallyStableIn_of_generalizedLinearDecay`, `isDiscreteExponentiallyStable_univ_of_generalizedLinearDecay`), closed-loop Remark A.1 corollaries (`isDiscreteExponentiallyStableIn_closedLoop_of_generalizedLinearDecay`, `isDiscreteExponentiallyStable_closedLoop_of_generalizedLinearDecay`) deriving local linear growth automatically from `LocallyLipschitzOn` $\mathbf{f}$ and `LipschitzOnWith` $\boldsymbol{\pi}$, and global exponential stability under global linear growth (`isDiscreteGloballyExponentiallyStable_of_generalizedLinearDecay`).

### 4. Decoupled Multi-Step LQR LMIs (Theorem 4.4 & Appendix C)

- **Source location**: Theorem 4.4, Eqs. (10a)–(12) (`main.tex:394–425`), Example 4.7 (`main.tex:441–445`), and Appendix C (`main.tex:1300–1411`).
- **Note**: The printed LMIs decouple each step $i \in \{1, \dots, M\}$ with $-S_{i+1}$ in Eq. (10b) and impose the step-wise maximum bound Eq. (12). Because $-S_{i+1}$ reduces the $(1, 1)$ block and Eq. (10b) omits the transition coupling of $x_{k+i} = A x_{k+i-1} + B u_{k+i-1}$, taking $S_2$ large enough lets unstable discount factors satisfy every printed inequality; conversely, reversing $-S_{i+1}$ to $+S_{i+1}$ in a decoupled future LMI makes the LMI infeasible whenever $Q = 0$. Appendix C (`main.tex:1367–1408`) sums across steps and matches individual step terms with reversed signs on $S_{i+1}$, and the printed two-step numerical bound `0.6229` in Example 4.7 reflects the decoupled formulation.
- **Formalized counterexamples & repair**:
  - Counterexamples: [`errata_printedMultiStepLMI_unstable_counterexample`](Papers/arxiv_2505_10947/ErrataCounterexamples.lean) shows that on the scalar LQR benchmark at $\gamma = 1/5 < 1/3$, explicit matrices $S_0 = \frac{1}{10} I_1$, $S_1 = I_1$, $S_2 = 100 I_1$ and weights $\sigma = (1/10, 19/10)$ satisfy all printed LMIs, ARE comparisons, and Eq. (12), yet the closed-loop system is Schur-unstable and $V$ fails the generalized Lyapunov condition; [`errata_signFixedDecoupledLMI_infeasible`](Papers/arxiv_2505_10947/ErrataCounterexamples.lean) shows the sign-flipped decoupled future LMI is infeasible whenever $Q = 0$ and $S_2 \succ 0$.
  - Repair: [`LQRStabilityLMI.lean`](Papers/arxiv_2505_10947/LQRStabilityLMI.lean) replaces the decoupled conditions by the joint $M$-step rollout LMI `multiStepLMI` and the weighted average condition $\frac{1}{M}\sum_{i=1}^M \sigma_i \gamma^{-i} < 1 + \alpha / \varpi$ (`generalized_stability_LMI_repaired`). This preserves the classical one-step reduction (`multiStepLMI_of_oneStepLMI`, `firstStep_gamma_condition_iff`) and still strictly improves on the one-step threshold on the scalar LQR benchmark (`scalar_lqr_twoStepLMI_improves_oneStep` at $\gamma = 77/100 < 0.8090 < (\sqrt{5}+1)/4$).

### 5. Sublevel Boundedness and Closed vs. Strict Verifier Boundaries (Theorem 6.2 & Verification Criterion)

- **Source location**: Theorem 6.2 (`main.tex:689–692`), Eq. (20) (`main.tex:756–766`), and Appendix E (`main.tex:1446–1553`).
- **Note**:
  1. Without compactness/boundedness of the sublevel set $\mathcal{S} = \{x \mid V(x) \le \rho\}$ (or radial unboundedness of $V$), satisfying $F(x) \le 0$ everywhere on $\mathcal{S}$ with uniformly positive weights $\sigma_i(x) \ge \underline{\sigma} > 0$ does not imply $\mathcal{S} \subseteq \mathcal{R}$ or Lyapunov stability (`main.tex:689–692`). Moreover, the proof in Appendix E (`main.tex:1475`) implicitly takes the $\varepsilon$-sphere infimum $m_\varepsilon > 0$ and argues using strict sublevel re-entry while allowing temporary excursion outside $\mathcal{S}$, which requires either forward control of intermediate steps via radial unboundedness with uniform weight lower bounds or compactness of $\mathcal{S}$ combined with continuity of $g$ at $0$.
  2. The formal verifier disjunction Eq. (20) tests $V(x) \ge \rho$ on the right branch. Because points on the closed boundary $\{x \in \mathcal{X} \mid V(x) = \rho\}$ satisfy $V(x) \ge \rho$, Eq. (20) imposes no decrease constraint on boundary or plateau points at height $\rho$, so it certifies the *strict* sublevel intersection $\{x \in \mathcal{X} \mid V(x) < \rho\} \subseteq \mathcal{R}$ rather than the closed sublevel set $\mathcal{X} \cap \mathcal{S}$.
- **Formalized counterexamples & repair**:
  - Counterexamples: [`errata_unboundedSublevel_counterexample`](Papers/arxiv_2505_10947/ErrataCounterexamples.lean) gives $V(x) = x^2/(1 + x^4)$, $\rho = 1/10$, and smooth $g$ satisfying $F(x) \le 0$ everywhere on $\mathcal{S}$ while $4 \in \mathcal{S}$ diverges to $+\infty$; [`errata_verifierClosedSublevel_counterexample`](Papers/arxiv_2505_10947/ErrataCounterexamples.lean) shows a continuous piecewise-linear map on $X = [-3, 3]$ and $V$ satisfying `verifierCondition` at $\rho = 1$ with a fixed point $2 \in X \cap \mathcal{S} \setminus \mathcal{R}$.
  - Repair: [`RegionOfAttraction.lean`](Papers/arxiv_2505_10947/RegionOfAttraction.lean) proves $\mathcal{S} \subseteq \mathcal{R}$ and stability relative to $\mathcal{S}$ under either compactness/boundedness of $\mathcal{S}$ with continuity of $g$ at $0$ (`sublevelSet_subset_discreteBasin_of_isCompact`, `sublevelSet_subset_discreteBasin_of_isBounded`) or radial unboundedness of $V$ with uniform positive weights (`sublevelSet_subset_discreteBasin_of_radiallyUnbounded_uniformWeight`), and proves that `verifierCondition` certifies $\{x \in X \mid V(x) < \rho\} \subseteq \mathcal{R}$ and global asymptotic stability relative to that strict sublevel set (`strictSublevel_inter_subset_discreteBasin_of_verifierCondition`, `isDiscreteGloballyAsymptoticallyStableIn_of_verifierCondition`).

## Source & Attribution

- **Title**: *Certifying Stability of Reinforcement Learning Policies using Generalized Lyapunov Functions*
- **Author(s)**: Kehan Long, Jorge Cortés, Nikolay Atanasov
- **Copyright**: Copyright © 2026 Kehan Long, Jorge Cortés, Nikolay Atanasov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.10947 (`arXiv:2505.10947v4`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical scope**: Covers every compiled mathematical definition, assumption, lemma, theorem, example, and formalizable remark in Sections 2–4, Section 6, and Appendices A–C and E of `main.tex` (`arXiv:2505.10947v4`), restated on canonical `Mathlib` and `PaperLib` carriers inside `namespace Papers.arxiv_2505_10947`. Five statement discrepancies identified in `arXiv:2505.10947v4` are documented with compiling counterexamples and amended formulations in `## Formalization Notes` and [`ErrataCounterexamples.lean`](Papers/arxiv_2505_10947/ErrataCounterexamples.lean).
- **Non-theorem empirical scope**: Neural-network architectures, RL training/sampling configurations, Gymnasium and DeepMind Control Suite empirical rollout percentages (Section 5, Table 1, Table 2, Appendix D), CROWN verification runtime/Monte Carlo volume benchmarks (Section 6, Table 3), and continuous-time ODE discretization parameters for empirical benchmarks (Appendix F) are experimental evaluations without mathematical theorems and are not formalized beyond the mathematical candidate/weight/loss/verifier formulations (`practicalLyapunovCandidate`, `softmaxScaledWeights`, `stabilityLoss`, `verifierCondition`).

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2505_10947/Defs.lean) | Closed-loop map, classical & generalized Lyapunov predicates, exponential stability & Schur equivalence, sublevel sets, generalized residual, tail-sum weights & telescoping identity |
| [`GeneralizedLyapunov.lean`](Papers/arxiv_2505_10947/GeneralizedLyapunov.lean) | Local and radial-unbounded global asymptotic stability via generalized Lyapunov functions, linear-decay exponential stability, $k$-inductive reduction, classical Lyapunov construction `constructedLyapunov`, practical network candidate & scaled softmax weights |
| [`RegionOfAttraction.lean`](Papers/arxiv_2505_10947/RegionOfAttraction.lean) | Sublevel region-of-attraction certification under compactness, boundedness, or radial unboundedness with uniform positive weights; formal verifier criterion; training stability loss equivalence; 2D non-monotonic witness |
| [`DiscountedLQR.lean`](Papers/arxiv_2505_10947/DiscountedLQR.lean) | Discounted Riccati operator, optimal gain and closed-loop map, existence & uniqueness of stabilizing discounted DARE solutions, Bellman inequality/equality & optimality, Loewner monotonicity $P_\gamma \preceq P_1$ |
| [`LQRStabilityLMI.lean`](Papers/arxiv_2505_10947/LQRStabilityLMI.lean) | Classical one-step LMI stability theorem, repaired joint $M$-step rollout LMI stability theorem, one-step feasibility inclusion & threshold equivalence |
| [`ScalarLQR.lean`](Papers/arxiv_2505_10947/ScalarLQR.lean) | Scalar LQR benchmark, exact Schur threshold $\gamma^\star = 1/3$, exact one-step LMI threshold $(\sqrt{5}+1)/4$, one-step witness at $\gamma = 9/10$, strict two-step improvement at $\gamma = 77/100$ |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2505_10947/ErrataCounterexamples.lean) | Compiling counterexamples for all five formalization notes in `## Formalization Notes` and joint non-vacuity witness on `nonMonotonicTwoStepMap` |

## Source-to-Lean Correspondence

| Compiled Source Item (`main.tex`, `arXiv:2505.10947v4`) | Lean Declaration(s) | Status |
|:--- |:--- |:--- |
| Closed-loop system (Eq. (3), Sec. 2) | `closedLoopMap` | Formalized |
| Def. 2.1 (Classical Lyapunov Function) | `IsLyapunovFunction` | Formalized |
| Thm. 2.2 (Asymptotic Stability via a Lyapunov Function) | `isDiscreteLocallyAsymptoticallyStable_of_isLyapunovFunction`, `isDiscreteGloballyAsymptoticallyStable_of_isLyapunovFunction_radiallyUnbounded` | Formalized |
| Discounted LQR ARE, optimal gain, closed-loop & Bellman (Sec. 3, Eqs. (5)–(6), App. C) | `discountedRiccatiStep`, `discountedLqrGain`, `discountedClosedLoop`, `IsStabilizingDiscountedDARE`, `existsUnique_isStabilizingDiscountedDARE`, `discountedBellman_eq`, `posSemidef_undiscounted_sub_discounted` | Repaired (`## Formalization Notes` §1) |
| Assumption 3.1 (Stabilizability & Detectability) | `Matrix.IsStabilizable`, `Matrix.IsDetectable` (from `PaperLib`) | Reused upstream |
| Thm. 3.2 (One-Step LMI Stability for Discounted LQR) | `oneStepLMI`, `classical_stability_LMI`, `classical_stability_LMI_of_stabilizable_detectable` | Formalized |
| Example 3.3 (Scalar LQR Benchmark) | `scalarA`, `scalarB`, `scalarC`, `scalarR`, `scalarUndiscountedP`, `scalarDiscountedP`, `scalar_lqr_gain_eq`, `scalar_lqr_schurStable_iff`, `scalar_lqr_oneStepLMI_threshold_bounds`, `scalar_lqr_oneStepLMI_threshold_iff`, `scalar_lqr_classical_stability_LMI_witness` | Formalized |
| Def. 4.1 (Generalized Lyapunov Function) | `IsGeneralizedLyapunovFunction` | Formalized |
| Thm. 4.2 & Appendix A (Asymptotic Stability via a Generalized Lyapunov Function) | `isDiscreteLocallyAsymptoticallyStable_of_isGeneralizedLyapunovFunction`, `isDiscreteLocallyAsymptoticallyStable_closedLoop_of_isGeneralizedLyapunovFunction`, `isDiscreteGloballyAsymptoticallyStable_of_isGeneralizedLyapunovFunction_radiallyUnbounded` | Repaired (`## Formalization Notes` §2) |
| Remark 4.3 (Relation to $k$-Inductive Verification) | `generalizedResidual_kInductive`, `isGeneralizedLyapunovFunction_kInductive_iff` | Formalized |
| Remark A.1 (Exponential Stability) | `isDiscreteExponentiallyStableIn_of_generalizedLinearDecay`, `isDiscreteExponentiallyStableIn_closedLoop_of_generalizedLinearDecay`, `isDiscreteExponentiallyStable_closedLoop_of_generalizedLinearDecay`, `isDiscreteGloballyExponentiallyStable_of_generalizedLinearDecay` | Repaired (`## Formalization Notes` §3) |
| Thm. 4.4 & Appendix C (Generalized Lyapunov Stability for Discounted LQR via LMIs) | `multiStepRolloutQuad`, `multiStepLMI`, `generalized_stability_LMI_repaired` | Repaired (`## Formalization Notes` §4) |
| Remark 4.5 (Feasibility of Multi-Step LMIs) | `multiStepLMI_of_oneStepLMI`, `firstStep_gamma_condition_iff` | Formalized |
| Example 4.7 (Scalar LQR Revisited, multi-step improvement over 1-step LMI) | `scalar_lqr_twoStepLMI_improves_oneStep` | Formalized (joint LMI) |
| Residual, network candidate & scaled softmax weights (Sec. 5, Eqs. (14) & (16)) | `generalizedResidual`, `practicalLyapunovCandidate`, `softmaxScaledWeights` | Formalized |
| Def. 6.1 (Region of Attraction) | `Dynamics.discreteBasin` (from `PaperLib`) | Reused upstream |
| Thm. 6.2 & Appendix E (Asymptotic Stability Relative to $\mathcal{S}$) | `sublevelSet_subset_discreteBasin_of_isCompact`, `sublevelSet_subset_discreteBasin_of_isBounded`, `sublevelSet_subset_discreteBasin_of_radiallyUnbounded_uniformWeight`, `isDiscreteGloballyAsymptoticallyStableIn_sublevelSet_of_isCompact`, `isDiscreteGloballyAsymptoticallyStableIn_sublevelSet_of_radiallyUnbounded_uniformWeight` | Repaired (`## Formalization Notes` §5) |
| Stability loss & verifier condition (Eqs. (19) & (20)) | `boxViolationPenalty`, `stabilityLoss`, `forall_stabilityLoss_eq_zero_iff_verifierCondition`, `verifierCondition`, `strictSublevel_inter_subset_discreteBasin_of_verifierCondition`, `isDiscreteGloballyAsymptoticallyStableIn_of_verifierCondition` | Repaired (`## Formalization Notes` §5) |
| Assumption B.1 & Lemma B.2 (App. B) | `normalizedWeights`, `classicalLyapunovWeight`, `sum_classicalLyapunovWeight_sub`, `constructedLyapunov`, `isLyapunovFunction_constructedLyapunov`, `isLyapunovFunction_constructedLyapunov_normalized` | Formalized |
