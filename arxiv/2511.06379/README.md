# A Poisson Jump-driven SDE Approach to Distributed Gradient Descent with Sparse Communication

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All entries below document verifiable mathematical discrepancies in the compiled LaTeX source of
Marc Weber, John Paul Strachan, and Christian Ebenbauer, *"A Poisson Jump-driven SDE Approach to
Distributed Gradient Descent with Sparse Communication"*, `arXiv:2511.06379v1` (`2025`), together
with their compiling Lean 4 counterexamples (proved under the standard Lean axioms `propext`,
`Classical.choice`, `Quot.sound`) in
[`Papers/arxiv_2511_06379/WitnessesAndErrata.lean`](Papers/arxiv_2511_06379/WitnessesAndErrata.lean) and
[`Papers/arxiv_2511_06379/Erratum4Counterexample.lean`](Papers/arxiv_2511_06379/Erratum4Counterexample.lean), and their
repaired theorems in [`Papers/arxiv_2511_06379/StabilityAnalysis.lean`](Papers/arxiv_2511_06379/StabilityAnalysis.lean) and
[`PaperLib/Probability/StochasticDifferentialEquation/PoissonJumpStability.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/StochasticDifferentialEquation/PoissonJumpStability.lean).

### 1. Index Matching and Symmetry in the Off-Diagonal Block $R(t)$

- **Compiled location**: `src/statements/thm.pes-ms.proof.tex`,
  line 271.
- **Note**: In the quadratic-form assembly $\mathcal{L}V(s) \le -s^\top M(t) s + \gamma'$
  (line 218), the off-diagonal blocks of $R(t)$ in `eqn:R2_def` are specified as
  $(R(t))_{(j,i),(p,q)} = -2 Q_{jp}$ when $i = q$ and $j \ne p$ (and $0$ otherwise), matching
  neither the coupling indices of
  $W_3 = 2 \sum_{i=1}^n \sum_{j \ne i} \sum_{k \ne j} e_{(j,i)}^\top Q_{jk} e_{(k,j)}$ (line 154,
  where $e_{(j,i)}$ couples with $e_{(k,j)}$ when the target of the second edge equals the source
  of the first, i.e., $q = j$) nor symmetry of $R(t)$ in general when $Q$ has asymmetric blocks or
  when $i = q$ vs. $q = j$.
- **Lean counterexample**: `Papers.arxiv_2511_06379.erratum1_R2_def_counterexample` (with
  `paperROffMatrix` and `paperRMatrix` matching line 271 literally). On $\iota = \mathrm{Fin}\,2$,
  $d \equiv 1$, $Q = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix} \succ 0$, $q = 0$, $a \equiv 0$,
  $\lambda \equiv 0$, $\rho \equiv 1$, and $s = (0, (1, 1))$, the two directed edges $(0,1)$ and
  $(1,0)$ have distinct targets so `paperRMatrix Q 1 0 0 = 0`, giving $-s^\top M(0) s + \gamma' = 0$
  whereas the generator evaluates to $\mathcal{L}V(s) = W_3(s) = 4 > 0$.
- **Formalization**: [`ROffMatrix`](Papers/arxiv_2511_06379/ErrorFlowBridge.lean) and [`RMatrix`](Papers/arxiv_2511_06379/ErrorFlowBridge.lean) use the
  symmetrized $W_3$-matching off-diagonal entries
  $-(\mathbf{1}_{q = j} + \mathbf{1}_{i = p}) Q_{jp}$, which is proven symmetric
  (`isHermitian_ROffMatrix`, `isHermitian_RMatrix`) and satisfies
  `multiPoissonJumpGenerator_lyapunov_norm_sq_le` unconditionally.

### 2. Missing Multiplicity Factor $\sqrt{|\iota| - 1}$ in $\|M_{21,v}(t)\|_2$

- **Compiled location**: `src/statements/thm.pes-ms.proof.tex`,
  lines 345–346.
- **Note**: The proof claims that $\|M_{21,v}(t)\|_2 = \max_{(j,i)} |-a_{(j,i)}(t)| \le a_{\max}$.
  Because each sender $\tilde{x}_j$ appears in $n - 1$ distinct outgoing links $(j, i)$ ($i \ne j$),
  $M_{21,v}(t)$ has $n - 1$ blocks $a_{(j,i)}(t) I_{d_j}$ stacked in each sender column rather than
  being square block-diagonal, so its Euclidean operator norm scales by $\sqrt{n - 1}$ rather than
  $1$ for $n = |\iota| \ge 3$.
- **Lean counterexample**: `Papers.arxiv_2511_06379.erratum2_M21VarMatrix_opNorm_counterexample`.
  For $\iota = \mathrm{Fin}\,3$, $d \equiv 1$, and $a \equiv 1$ ($a_{\max} = 1$), the operator norm
  satisfies $1 < \|M_{21,v}(0)\|_2$ (attaining $\sqrt{2}$ on a unit vector supported on sender $0$).
- **Formalization**: `Papers.arxiv_2511_06379.norm_M21VarMatrix_le` in
  [`StabilityRates.lean`](Papers/arxiv_2511_06379/StabilityRates.lean) proves
  $\|M_{21,v}(t)\|_2 \le \sqrt{|\iota| - 1}\, a_{\max}$, and `rateThresholdOfWeights` replaces
  $a_{\max}$ by $\sqrt{|\iota| - 1}\, a_{\max}$.

### 3. Non-Unit Weights and Overshoot Constant $\alpha$ Under the Coordinate Shear

- **Compiled location**: `src/statements/thm.pes-ms.proof.tex`,
  lines 48 and 366–368.
- **Note**: Step 1 defines $V(s) = \|s\|^2$ in Lyapunov error coordinates
  $s = (\tilde{x}, e)$ with $e_{(j,i)} = \tilde{x}_j - \tilde{z}_{(j,i)}$ and asserts $c_1 = c_2 = 1$
  and $\alpha = c_2 / c_1 = 1$ when concluding GPUESMS (`thm:practical-exponential-stability-ms`)
  for the distributed system around $(x^*, z^*)$ (whose norm is measured in shifted coordinates
  $\tilde{s} = (\tilde{x}, \tilde{z})$). Because `errorToLyapunovEquiv` is an invertible shear rather
  than an isometry, unit weights do not hold between $\|s\|^2$ and $\|\tilde{s}\|^2$, and the
  mean-square overshoot constant $\alpha = 1$ can fail already for $n = 2$ agents.
- **Lean counterexamples**:
  - `Papers.arxiv_2511_06379.erratum3_lyapunov_unit_weights_counterexample`: exhibits explicit
    states $s_1, s_2$ on $\iota = \mathrm{Fin}\,2$, $d \equiv 1$ violating both
    $\|s_1\|^2 \ge \|\mathtt{errorToLyapunovEquiv}\,s_1\|^2$ ($2 < 4$) and
    $\|\mathtt{errorToLyapunovEquiv}\,s_2\|^2 \ge \|s_2\|^2$ ($2 < 4$).
  - `Papers.arxiv_2511_06379.erratum3_alpha_one_flow_counterexample`: for $\iota = \mathrm{Fin}\,2$,
    $d \equiv 1$, $Q = I$, $q = 0$, $a \equiv 0$, $\lambda \equiv 1000$, and initial state
    $s_0 = (\mathbf{1}, \mathbf{0})$ ($\|s_0 - s^*\|^2 = 2$), at $t_0 = 0$ and $t = 1/100$ the
    mean square $\mathbb{E}[\|X(t) - s^*\|^2]$ strictly exceeds $2 e^{-\beta t} + 1/10$ for every
    $\beta > 0$.
- **Formalization**: [`ErrorFlowConjugation.lean`](Papers/arxiv_2511_06379/ErrorFlowConjugation.lean) and
  [`StabilityAnalysis.lean`](Papers/arxiv_2511_06379/StabilityAnalysis.lean) propagate the sharp two-sided quadratic norm
  bounds `norm_sq_errorToLyapunovEquiv_le` and `norm_sq_symm_errorToLyapunovEquiv_le` (factor
  $2|\iota| + 2$ in each direction), yielding the valid overshoot factor $\alpha = (2|\iota| + 2)^2$.

### 4. Missing $c_2 / c_1$ Factor in the Lyapunov Practical Ultimate Bound $\gamma$

- **Compiled location**:
  `src/statements/lemma.gpues-ms-lyapunov-like-theorem.tex`,
  line 15.
- **Note**: Under $c_1 \|x - x^*\|^2 \le V(x) \le c_2 \|x - x^*\|^2$ and
  $\mathcal{L}V(x) \le -c_3 \|x - x^*\|^2 + \gamma'$, the lemma concludes GPUESMS with
  $\alpha = c_2 / c_1$, $\beta = c_3 / c_2$, and $\gamma = \gamma' / c_3$. However,
  $\mathcal{L}V(x) \le -(c_3 / c_2) V(x) + \gamma'$ integrates to a $V$-bound with offset
  $\gamma' / (c_3 / c_2) = c_2 \gamma' / c_3$, which upon dividing by $c_1$ yields
  $\gamma = \frac{c_2 \gamma'}{c_1 c_3}$ rather than $\frac{\gamma'}{c_3}$.
- **Lean counterexample**: `Papers.arxiv_2511_06379.erratum4_lyapunov_ultimate_bound_counterexample`.
  Constructs a smooth drift/jump SDE on $\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`) with
  $V(x) = x_0^2 + 10000 x_1^2$ ($c_1 = 1$, $c_2 = 10000$), $c_3 = 1$, $\gamma' = 2010100$, and unit
  Poisson rate $r = 1$, verifying all hypotheses of `lemma:gpues-ms-lyapunov-like-theorem` while
  proving $\mathbb{E}[\|X(0, 0, 71) - 0\|^2] > \gamma' / c_3 = 2010100$ for all $\alpha, \beta > 0$.
- **Formalization**: [`isGPUESMS_multi_of_lyapunov`](Papers/arxiv_2511_06379/GPUESMS.lean) and
  [`isGPUESMS_of_lyapunov`](Papers/arxiv_2511_06379/GPUESMS.lean) in
  [`Papers/arxiv_2511_06379/GPUESMS.lean`](Papers/arxiv_2511_06379/GPUESMS.lean) (building on
  [`PaperLib/Probability/StochasticDifferentialEquation/PoissonJumpStability.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/StochasticDifferentialEquation/PoissonJumpStability.lean))
  establish the theorem with $\alpha = c_2 / c_1$, $\beta = c_3 / c_2$, and
  $\gamma = \frac{c_2 \gamma'}{c_1 c_3}$ for `IsGPUESMSWith` (alongside `uniformRho` in
  [`StabilityRates.lean`](Papers/arxiv_2511_06379/StabilityRates.lean) absorbing the additional factor $2|\iota| + 2$).

### 5. First-Moment Jensen Inequality Prefactor ($\sqrt{c_3}$ vs. $\sqrt{\alpha}$)

- **Compiled location**: `src/03-main-results.tex`, line 199.
- **Note**: Deduces from mean-square stability that
  $\mathbb{E}[\|s(t)\|] \le \sqrt{c_3}\,\mathbb{E}[\|s^0\|] e^{-\frac{1}{2}\beta(t - t_0)} + \sqrt{\gamma}$,
  replacing the square root of the mean-square overshoot constant $\sqrt{\alpha}$ from
  `def:gpues-ms` by $\sqrt{c_3}$. When $c_3 < 1$, this bound fails already at $t = t_0$ for any
  nonzero deterministic initial state.
- **Lean counterexample**: `Papers.arxiv_2511_06379.erratum5_jensen_first_moment_counterexample`.
  With $\iota = \mathrm{Fin}\,2$, $d \equiv 1$, $Q = I$, $q = 0$, $a \equiv 0$, $\beta = c_3 = 1/4 < 2$,
  $\gamma = 0$, $\alpha = 36$, and unit initial error $s_0$, `IsGPUESMSWith` holds yet at $t = t_0 = 0$
  one has $\sqrt{1/4} \cdot 1 \cdot e^0 + \sqrt{0} = 1/2 < 1 = \mathbb{E}[\|X(0) - s^*\|]$.
- **Formalization**: `Papers.arxiv_2511_06379.IsGPUESMSWith.integral_norm_sub_le` in
  [`GPUESMS.lean`](Papers/arxiv_2511_06379/GPUESMS.lean) and `first_moment_practical_exponential_stability` in
  [`StabilityAnalysis.lean`](Papers/arxiv_2511_06379/StabilityAnalysis.lean) prove the bound with prefactor $\sqrt{\alpha}$
  ($2|\iota| + 2$ for `distGDFlow`).

### 6. Explicit Regularity, Nonemptiness, and Subscript Qualifiers

- **Compiled locations**: `src/02-preliminaries.tex`, line 39;
  `src/statements/lemma.gpues-ms-lyapunov-like-theorem.tex`, lines 3–16;
  `src/statements/thm.pes-ms.tex`, lines 8–9; and
  `src/statements/lemma.error-dynamics.tex`, line 36.
- **Note**:
  1. `isGPUESMS_multi_of_lyapunov` and `isGPUESMS_of_lyapunov` in
     [`GPUESMS.lean`](Papers/arxiv_2511_06379/GPUESMS.lean) formalize the "sufficiently smooth" and SDE
     well-posedness assumptions (`src/02-preliminaries.tex`, line 39) explicitly via joint
     continuity, global spatial Lipschitzness, and bounded zero-evaluation of drift/jump
     coefficients, together with $C^1$ smoothness (`ContDiff ℝ 1 V`) and linear gradient growth
     $\|D V(x)\| \le K_D (1 + \|x\|)$.
  2. `practical_exponential_stability_ms`, `practical_exponential_stability_ms_from_init`, and
     `mean_square_exponential_stability_zero_drift` in
     [`StabilityAnalysis.lean`](Papers/arxiv_2511_06379/StabilityAnalysis.lean) make explicit the implicit
     nonemptiness condition `[Nonempty (AgentCoord ι d)]` (matching $n \ge 1, d_i \ge 1$) and
     continuity of the channel drift coefficients `Continuous (a e)` on $\mathbb{R}$ (or
     `ContinuousOn (a e) (Set.Ici (t_init : ℝ))` on $[t_{\mathrm{init}}, \infty)$ via
     `clampCoeffs`).
  3. In `src/statements/lemma.error-dynamics.tex`, line 36, the copy-error jump differential is
     written $\mathrm{d}N_{(i,p)}$ instead of $\mathrm{d}N_{(j,i)}$ from
     `src/statements/def.distributed-gd-flow.tex`, line 27; `distGDErrorJump` in
     [`DistributedGradientFlow.lean`](Papers/arxiv_2511_06379/DistributedGradientFlow.lean) uses the intended
     channel $(j, i)$ (`distGDJump_add_equilibrium`).

## Source & Attribution

- **Title**: *A Poisson Jump-driven SDE Approach to Distributed Gradient Descent with Sparse Communication*
- **Author(s)**: Marc Weber, John Paul Strachan, Christian Ebenbauer
- **Copyright**: Copyright © 2025 Marc Weber, John Paul Strachan, Christian Ebenbauer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.06379 (`arXiv:2511.06379v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Scope

- Every mathematical definition, example, lemma, theorem, and corollary in the compiled source of
  `arXiv:2511.06379v1` is formalized inside `namespace Papers.arxiv_2511_06379` on canonical
  shared carriers (`Mathlib`, `TauCeti`, and reusable `PaperLib` modules), together with joint
  non-vacuity witnesses for the Section IV quadratic optimization problem (`simQ`, `simq`).
  `Papers.arxiv_2511_06379.IsGPUESMSWith` (`def:gpues-ms`) explicitly conjoins
  `AEStronglyMeasurable` and `Integrable` of the squared-norm error so non-measurable or
  infinite-variance processes cannot satisfy the bound via Bochner's default `0` integral value.
  Five mathematical discrepancies found in the compiled preprint (`## Formalization Notes`) are
  formally disproved via compiling counterexamples and proved in amended form. Empirical numerical
  ODE integrations (`ode1` solver trajectories and 95%-percentile Monte Carlo figures in
  Section IV) are excluded from theorem scope.

## Module Map

### Supporting `PaperLib` Modules

- [`PaperLib/Analysis/Matrix/SchurBlockBounds.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Matrix/SchurBlockBounds.lean):
  exact $2 \times 2$ Hermitian block Schur-complement positive-definiteness equivalences, spectral
  shift criteria, and block-diagonal Schur lower bounds.
- [`PaperLib/Probability/StochasticDifferentialEquation/PoissonJump.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/StochasticDifferentialEquation/PoissonJump.lean):
  filtered Poisson counting processes (`IsFilteredPoissonProcess`, `IsFilteredIndepPoisson`),
  canonical `piUnitExpSeqLaw` / `piPoissonCountingProcess` realizations, simple disjoint counting
  regularity, hitting-time decompositions (`jumpTimeSeq`), and Lipschitz ODE flows
  (`timeDepODEFlow`).
- [`PaperLib/Probability/StochasticDifferentialEquation/PoissonJumpFlow.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/StochasticDifferentialEquation/PoissonJumpFlow.lean):
  two-sided Gronwall ODE estimates and multi-/single-channel Poisson jump-driven SDE sample-path
  flows (`multiPoissonJumpSDEFlow`, `poissonJumpSDEFlow`).
- [`PaperLib/Probability/StochasticDifferentialEquation/PoissonJumpMoments.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/StochasticDifferentialEquation/PoissonJumpMoments.lean):
  $\{\mathcal{F}_t\}$-adaptedness, almost-sure right-continuity, pooled Poisson increment laws,
  and $L^2(P)$ / Bochner integrability of jump-SDE flows.
- [`PaperLib/Probability/StochasticDifferentialEquation/PoissonJumpIncrements.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/StochasticDifferentialEquation/PoissonJumpIncrements.lean):
  non-anticipativity, filtered measurable approximations, forward-increment $\sigma$-algebra
  independence, and truncated exponential Poisson tail moments.
- [`PaperLib/Probability/StochasticDifferentialEquation/PoissonJumpLyapunov.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/StochasticDifferentialEquation/PoissonJumpLyapunov.lean):
  infinitesimal generator (`multiPoissonJumpGenerator`, `poissonJumpGenerator`), pathwise
  Itô–Poisson integral chain rule, and uniform $L^1(P)$ generator domination.
- [`PaperLib/Probability/StochasticDifferentialEquation/PoissonJumpContinuity.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/StochasticDifferentialEquation/PoissonJumpContinuity.lean):
  time-oscillation modulus, single-jump $C^1$ bounds, and two-sided continuity of expectations.
- [`PaperLib/Probability/StochasticDifferentialEquation/PoissonJumpDynkin.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/StochasticDifferentialEquation/PoissonJumpDynkin.lean):
  Dynkin expectation differentiation and integral evolution formulas.
- [`PaperLib/Probability/StochasticDifferentialEquation/PoissonJumpStability.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/StochasticDifferentialEquation/PoissonJumpStability.lean):
  Lyapunov stability machinery (`isGPUESMS_multi_of_lyapunov`, `isGPUESMS_of_lyapunov`),
  first-moment Jensen bound, and canonical decay witnesses.

### Paper Modules (`Papers/arxiv_2511_06379/`)

- [`Papers/arxiv_2511_06379/ChannelModel.lean`](Papers/arxiv_2511_06379/ChannelModel.lean): directed communication digraph
  notation, general channel SDEs, Ideal Sample-and-Hold, and Leaky Integrator realizations.
- [`Papers/arxiv_2511_06379/MatrixBounds.lean`](Papers/arxiv_2511_06379/MatrixBounds.lean): symmetric $2 \times 2$ block
  matrix bounds (`lemma:matrix-bounds`) and operator-norm Schur criteria.
- [`Papers/arxiv_2511_06379/DistributedGradientFlow.lean`](Papers/arxiv_2511_06379/DistributedGradientFlow.lean):
  quadratic optimization problem, nominal gradient descent, distributed Poisson-jump gradient descent
  flow, shifted error dynamics, and Lyapunov coordinate equivalence.
- [`Papers/arxiv_2511_06379/ErrorFlowRegularity.lean`](Papers/arxiv_2511_06379/ErrorFlowRegularity.lean): sample-path SDE
  flows (`distGDFlow`, `distGDErrorFlow`, `lyapunovErrorFlow`), `errorToLyapunovCLE`, and global
  continuity, Lipschitz, and baseline bounds.
- [`Papers/arxiv_2511_06379/ErrorFlowConjugation.lean`](Papers/arxiv_2511_06379/ErrorFlowConjugation.lean): exact
  sample-path flow conjugation (`distGDErrorFlow_eq_sub_equilibrium`, `lyapunovErrorFlow_eq_equiv`)
  and two-sided norm comparison bounds.
- [`Papers/arxiv_2511_06379/ErrorFlowGenerator.lean`](Papers/arxiv_2511_06379/ErrorFlowGenerator.lean): $C^1$
  norm-squared regularity and exact generator expansion (`W1Term`–`W7Term`).
- [`Papers/arxiv_2511_06379/ErrorFlowBridge.lean`](Papers/arxiv_2511_06379/ErrorFlowBridge.lean): Young upper bound,
  block coupling matrices (`M21ConstMatrix`–`RBoundMatrix`), and repaired block-matrix
  quadratic-form bound.
- [`Papers/arxiv_2511_06379/GPUESMS.lean`](Papers/arxiv_2511_06379/GPUESMS.lean): square-integrable `IsGPUESMSWith` and
  `IsGPUESMS` (`def:gpues-ms`), first-moment Jensen bound, non-integrability/non-measurability
  refutations, and repaired Lyapunov criteria (`isGPUESMS_multi_of_lyapunov`,
  `isGPUESMS_of_lyapunov`).
- [`Papers/arxiv_2511_06379/StabilityRates.lean`](Papers/arxiv_2511_06379/StabilityRates.lean): repaired coupling norm
  bound (`norm_M21VarMatrix_le`), explicit stabilizing/desired rate thresholds (`uniformRho`,
  `rateThresholdOfWeights`, `stabilizingRateBound`, `desiredRateBound`), and clamped coefficients
  (`clampCoeffs`).
- [`Papers/arxiv_2511_06379/StabilityAnalysis.lean`](Papers/arxiv_2511_06379/StabilityAnalysis.lean): practical exponential
  stability (`thm:practical-exponential-stability-ms`), `[t_init, ∞)` coefficient extension,
  first-moment stability, and zero-drift exponential stability
  (`cor:mean-square-exponential-stability`).
- [`Papers/arxiv_2511_06379/SimulationWitnesses.lean`](Papers/arxiv_2511_06379/SimulationWitnesses.lean): Section IV
  simulation witnesses (`simQ`, `simq`, `posDef_simQ`, `simulation_zero_drift_witness`,
  `simulation_unstable_drift_witness`) on `piUnitExpSeqLaw (CommEdge (Fin 3))`.
- [`Papers/arxiv_2511_06379/Erratum4Counterexample.lean`](Papers/arxiv_2511_06379/Erratum4Counterexample.lean): standalone
  compiling counterexample for Formalization note 4 (`erratum4_lyapunov_ultimate_bound_counterexample`).
- [`Papers/arxiv_2511_06379/WitnessesAndErrata.lean`](Papers/arxiv_2511_06379/WitnessesAndErrata.lean): compiling
  counterexamples for Formalization notes 1–3 and 5 (`## Formalization Notes`).

## Correspondence Summary

| Source reference | Lean declarations | Status |
|:--- |:--- |:--- |
| Sec. II.A (Graph-Theoretic Notation) | `completeCommDigraph`, `commEdgeFinset`, `inNeighborFinset`, `arcCount_completeCommDigraph`, `inDegree_completeCommDigraph` | Faithful |
| Sec. II.B (`eqn:SDE-prototype`, Itô rule, generator) | `IsFilteredPoissonProcess`, `IsFilteredIndepPoisson`, `multiPoissonJumpSDEFlow`, `ito_poisson_pathwise_integral`, `multiPoissonJumpGenerator`, `hasDerivAt_expectation_lyapunov` | Faithful |
| `def:gpues-ms` | `Papers.arxiv_2511_06379.IsGPUESMSWith`, `Papers.arxiv_2511_06379.IsGPUESMS`, `IsGPUESMSWith.mono`, `IsGPUESMSWith.integral_norm_sub_le` | Faithful |
| `lemma:gpues-ms-lyapunov-like-theorem` | `Papers.arxiv_2511_06379.isGPUESMS_multi_of_lyapunov`, `Papers.arxiv_2511_06379.isGPUESMS_of_lyapunov`, `erratum4_lyapunov_ultimate_bound_counterexample` | Repaired (Note 4) |
| Sec. III.A (`eqn:channel_state`, `eqn:channel_output`, Ideal SaH, Leaky Integrator) | `generalChannelFlow`, `generalChannelOutput`, `euclideanChannelProcess`, `idealSampleAndHoldPath`, `leakyIntegratorPath` | Faithful |
| `def:quadratic-optimization-problem` | `quadraticObjective`, `quadraticMinimizer`, `isMinOn_quadraticObjective_quadraticMinimizer`, `eq_quadraticMinimizer_of_isMinOn` | Faithful |
| `def:nominal-gradient-descent-flow` | `nominalGDDrift`, `nominalGDFlow`, `hasDerivAt_nominalGDFlow`, `norm_sq_nominalGDFlow_sub_minimizer_le` | Faithful |
| `def:distributed-gd-flow` | `DistGDState`, `distGDDrift`, `distGDJump`, `distGDEquilibrium`, `distGDFlow` | Faithful |
| `lemma:distributed-error-dynamics` | `distGDErrorDrift`, `distGDErrorJump`, `distGDDrift_add_equilibrium`, `distGDJump_add_equilibrium`, `distGDErrorFlow_eq_sub_equilibrium` | Faithful |
| `thm:practical-exponential-stability-ms`, Steps 1–5 | `errorToLyapunovEquiv`, `W1Term`–`W7Term`, `ROffMatrix`, `norm_M21VarMatrix_le`, `stabilizingRateBound`, `desiredRateBound`, `practical_exponential_stability_ms`, `practical_exponential_stability_ms_from_init` | Repaired (Formalization notes 1–3) |
| Sec. III.B first-moment Jensen bound | `Papers.arxiv_2511_06379.IsGPUESMSWith.integral_norm_sub_le`, `first_moment_practical_exponential_stability`, `erratum5_jensen_first_moment_counterexample` | Repaired (Note 5) |
| `cor:mean-square-exponential-stability` | `multiPoissonJumpGenerator_lyapunov_norm_sq_zero_drift_le`, `mean_square_exponential_stability_zero_drift`, `first_moment_exponential_stability_zero_drift` | Faithful |
| `lemma:matrix-bounds` (parts 1 & 2) | `IsHermitian.posDef_fromBlocks_diagonal_add`, `blockMatrix`, `posDef_blockMatrix_of_gt_stabilizingRateThreshold`, `posSemidef_blockMatrix_sub_smul_one_of_ge_desiredRateThreshold` | Faithful |
| Sec. IV (Simulation model & witnesses) | `simDim`, `simQ`, `simq`, `posDef_simQ`, `simulation_zero_drift_witness`, `simulation_unstable_drift_witness` | Faithful (model & witnesses) |
