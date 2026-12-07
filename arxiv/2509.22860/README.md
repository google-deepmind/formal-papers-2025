# Ringleader ASGD (`arxiv-2509.22860`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Artavazd Maranjyan and Peter Richtárik, *"Ringleader ASGD: The First Asynchronous SGD with Optimal Time Complexity under Data Heterogeneity"* (ICLR 2026, `arXiv:2509.22860v3`).

## Formalization Notes

Verification notes on `paper.tex` (*Ringleader ASGD: The First Asynchronous SGD with Optimal Time Complexity under Data Heterogeneity*, ICLR 2026, `arXiv:2509.22860v3`). Both entries below document minor statement edge cases repaired cleanly with explicit counterexamples under standard Lean axioms while proving 100% of downstream convergence and time-complexity theorems in full.

### 1. Strict Positivity `L > 0` for Affine Objectives (§2.3, App. D.1)

- **Compiled source claims**: Assumption 2 (§2.3) assumes the existence of a strictly positive constant `L > 0` satisfying `‖∇f(x) - n⁻¹ ∑_i ∇f_i(y_i)‖² ≤ (L² / n) ∑_i ‖x - y_i‖²`. Definition 1 (§2.3) defines `L_φ` as the minimal smoothness constant (`≥ 0`), and Lemma 1 (§2.3, proof in App. D.1) states that when each `f_i` is `L_{f_i}`-smooth, Assumption 2 holds with `L_f ≤ L ≤ √(n⁻¹ ∑_i L_{f_i}²) ≤ max_i L_{f_i} =: L_max`.
- **Note**: When every local objective is affine (in particular `f_i ≡ 0` for all `i ∈ [n]`), every minimal smoothness constant satisfies `L_{f_i} = 0`, so `√(n⁻¹ ∑_i L_{f_i}²) = 0` and no strictly positive `L > 0` can simultaneously satisfy `L ≤ √(n⁻¹ ∑_i L_{f_i}²)`.
- **Formal witness**: `Papers.arxiv_2509_22860.not_exists_pos_le_rmsSmoothConst_zero` (`Papers/arxiv_2509_22860/SmoothnessHierarchy.lean`) constructs the zero-function family `f_i ≡ 0` on `ℝ^d` for any `n > 0` and proves `minSmoothConst (f i) = 0`, `rmsSmoothConst f = 0`, `maxSmoothConst hn f = 0`, and `¬ ∃ L : ℝ, HasJointSmoothness L f ∧ L ≤ rmsSmoothConst f`.
- **Resolution**: Separating the nonnegative predicate `IsJointSmooth L f` (`L ≥ 0`) from strict positivity `HasJointSmoothness L f` (`L > 0 ∧ IsJointSmooth L f`) makes the infimal constant `minJointSmoothConst f` well-defined for all locally smooth families:
  - `smoothness_relation_chain` proves `minSmoothConst (TauCeti.finiteSumObj f) ≤ minJointSmoothConst f ≤ rmsSmoothConst f ≤ maxSmoothConst hn f` unconditionally;
  - `minJointSmoothConst_eq_of_identical` proves `minJointSmoothConst f = minSmoothConst φ` unconditionally when all `f_i = φ`;
  - `hasJointSmoothness_rms_of_local_smooth` recovers strict positivity `HasJointSmoothness (rmsSmoothConst f) f` whenever `∃ i, 0 < minSmoothConst (f i)`;
  - `exists_hasJointSmoothness_of_local_smooth` proves `∃ L > 0, HasJointSmoothness L f` unconditionally using `L = max 1 (rmsSmoothConst f)`.

### 2. Sharp Constant `1 / 3` vs. `1 / 2` in Lemma 5 (§5.2)

- **Compiled source claim**: Lemma 5 (§5.2) states that each block of `n` consecutive iterations takes at most `2 * τ_n` seconds and claims the harmonic-mean batch lower bound `B ≥ τ_n / (2 * τ_avg)`. The proof argues that after finishing any ongoing Phase-2 computation (at most `τ_i` seconds inside a Phase-1 interval of length at least `τ_n`), worker `i` has at least `τ_n - τ_i` seconds left and therefore computes `b_i ≥ max {1, ⌈(τ_n - τ_i) / τ_i⌉} ≥ max {1, τ_n / τ_i - 1} ≥ τ_n / (2 * τ_i)` gradients when `τ_n ≥ 2 * τ_i`.
- **Note**: In general, a worker completing its Phase-2 gradient at timestamp `t_end` (up to `τ_i` seconds after Phase 2 begins, or up to `τ_i` into a `τ_n`-long window measured from the slowest worker's previous completion) has an open interval of remaining Phase-1 duration strictly bounded by `τ_n` from the slowest worker's arrival. Over an interval `(t_end, t_star]` whose right endpoint is the round-`r` Phase-1 trigger, the slowest worker's interval between consecutive completions is `τ_n` (when `t_star` occurs at its next completion `t_slow + τ_n`), while worker `i`'s completion prior to `t_end` may occur up to `τ_i` before `t_end` and its final Phase-1 arrival before `t_star` leaves up to `< τ_i` slack before `t_star`. Consequently, the guaranteed number of worker-`i` completions recorded in the round-`r` table is `⌈τ_n / τ_i⌉ - 2` rather than `⌈(τ_n - τ_i) / τ_i⌉ = ⌈τ_n / τ_i⌉ - 1`. Specifically, for `n = 20` workers with `τ_0 = ... = τ_18 = 7 / 5` and `τ_19 = 3`:
  - round `0` ends Phase 1 at `t = 3` (worker `19`) and ends Phase 2 at `t = 4.2` (`3 * 1.4`) when the fast workers finish their third gradient;
  - worker `19`'s next completion arrives at `t = 6`, triggering round `1` (`k = 20`), while the fast workers' fourth completion occurs at `t = 5.6` and fifth occurs at `t = 7.0 > 6`;
  - thus at iteration `k = 20`, every worker has `b_i^{20} = 1`, giving `B = infHarmonicBatch arrival 1 = 1 < 75 / 74 = τ_max / (2 * τ_avg)`.
- **Formal witness**: `Papers.arxiv_2509_22860.not_fixedTime_infHarmonicBatch_ge_half` (`Papers/arxiv_2509_22860/FixedTimeSchedule.lean`) defines `counterexampleTau : Fin 20 → ℝ` (`7 / 5` on `i < 19`, `3` on `i = 19`), proves positivity and monotonicity, verifies `infHarmonicBatch = 1` and `τ_max / (2 * τ_avg) = 75 / 74`, and proves `¬ (τ_max / (2 * τ_avg) ≤ infHarmonicBatch)`.
- **Resolution**: `Papers.arxiv_2509_22860.fixedTime_infHarmonicBatch_ge` proves the sharp universal lower bound `τ_max / (3 * τ_avg) ≤ infHarmonicBatch arrival 1` (using `max {1, ⌈τ_max / τ_i⌉ - 2} ≥ τ_max / (3 * τ_i)` for all `i`). Substituting `τ_max / (3 * τ_avg)` in Theorem 2 (`ringleader_fixedTime_complexity`) and Appendix F (`maleniaParamFreeTime_infHarmonicBatch_le`) preserves the optimal `O(L * Δ / ε * (τ_max + τ_avg * σ^2 / (n * ε)))` wall-clock time complexity verbatim up to constant factor (`240` for Ringleader ASGD, and `36` vs. synchronous `24` for parameter-free Malenia SGD).

## Source & Attribution

- **Title**: *Ringleader ASGD: The First Asynchronous SGD with Optimal Time Complexity under Data Heterogeneity*
- **Author(s)**: Artavazd Maranjyan, Peter Richtárik
- **Copyright**: Copyright © 2026 Artavazd Maranjyan, Peter Richtárik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.22860v3 (`arXiv:2509.22860v3`); The Fourteenth International Conference on Learning Representations (ICLR 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations reside strictly inside `namespace Papers.arxiv_2509_22860` and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no custom axioms.

The formalization covers every mathematical definition, algorithm specification, lemma, theorem, and appendix analysis in `paper.tex`:

- **Problem setup & smoothness hierarchy** (§2, Eq. (1), §2.3, Lemma 1, App. D.1): distributed objective `localObj` / `globalObj`, unbiased bounded-variance stochastic gradients (`BoundedStochasticVariance`), joint averaged smoothness (`IsJointSmooth`, `HasJointSmoothness`), minimal smoothness constants (`minSmoothConst`, `minJointSmoothConst`), and the chain `L_f ≤ L_joint ≤ L_rms ≤ L_max`.
- **Two-phase protocol, worker clocks & bounded delay** (§3–4, Algorithms 1–2, Lemma 2): full deterministic control/server state machine (`RingleaderCtrl`, `RingleaderServer`, `ctrlTrace`, `serverTrace`), chronological event bijection `ℕ ≃ ℕ × Fin n` (`clockEventEquiv`), infinite-product sample measure (`sampleMeasure`), liveness under fair arrivals (`IsFairArrival`), round-event disjointness, and uniform delay bound `δ_i^k ≤ 2n - 2` (`iterDelay_le`).
- **Convergence & iteration complexity** (§5.1, App. D.2–D.4): compact update `x^{k+1} = x^k - γ ḡ^k` (`ringleaderIter_succ`), harmonic-mean minibatch variance bound (Lemma 6, App. D.2, `ringleaderGradEst_variance_le`), zero cross-inner-product orthogonality against the round-start sigma-field, one-step expected descent lemma (Lemma 3, App. D.3, `ringleader_descent_step`), ergodic residual estimation (Lemma 4, App. D.4, `ringleader_residual_bound`), and Theorem 1 iteration complexity (`ringleader_iteration_complexity`, `exists_epsStationary_ringleaderIter`).
- **Fixed-time complexity & schedule bounds** (§5.2, Lemma 5, Theorem 2): per-round wall-clock bound `≤ 2 * τ_max` (`fixedTime_round_duration_le`), sharp universal harmonic-mean batch lower bound `B ≥ τ_max / (3 * τ_avg)` (`fixedTime_infHarmonicBatch_ge`) with an explicit 20-worker counterexample refuting `1 / 2` (`not_fixedTime_infHarmonicBatch_ge_half`), and Theorem 2 optimal wall-clock time complexity (`ringleader_fixedTime_complexity`, `ringleader_fixedTime_complexity_of_monotone`).
- **Universal computation model & appendices** (App. C–F): universal time-varying compute power `IsComputePower` and recursive threshold times `universalTimeSeq` (App. C), two-worker role-switching separation (`roleSwitch_infHarmonicBatch_one_bounds`, `roleSwitch_infHarmonicBatch_period_ge`, `roleSwitch_rounds_time_le`), Theorem 3 universal-time optimality (App. C.3, `ringleader_universalTime_complexity`), IASGD runtime lower estimate (App. E, `iasgd_runtime_lower_bound`), parameter-free Malenia SGD (App. F, `maleniaParamFreeTime_infHarmonicBatch_le`, `maleniaParamFreeTime_sync_le`), and a joint non-vacuity instantiation on a non-degenerate two-dimensional, two-worker heterogeneous quadratic problem (`joint_nonvacuity_heterogeneousModel`).

Two minor statement edge cases in `paper.tex` (`L > 0` on affine zero-smoothness objectives in Assumption 2 / Lemma 1, and the constant `1 / 2` vs. sharp `1 / 3` in Lemma 5) are documented with formal counterexamples and adjusted formulations in `## Formalization Notes`; all downstream theorems hold in full. Empirical MNIST/Fashion-MNIST plots (§6) and expository survey/discussion/conclusion prose (§7, App. A–B) contain no mathematical claims to formalize.

## Module Map

- `Papers/arxiv_2509_22860.lean` — Top-level umbrella exporting all 19 paper modules.
- `Papers/arxiv_2509_22860/Defs.lean` — Distributed objective, Assumptions 1–3, smoothness constants, `harmonicMean`, and `IsFairArrival`.
- `Papers/arxiv_2509_22860/Protocol.lean` — Server/worker state machines (`RingleaderCtrl`, `RingleaderServer`), `sampleMeasure`, `stepEvent`, `batchSize`, `iterDelay`, `harmonicBatch`, `infHarmonicBatch`, `ringleaderIter`, and `ringleaderGradEst`.
- `Papers/arxiv_2509_22860/WorkerClocks.lean` — Chronological completion bijection `ℕ ≃ ℕ × Fin n` (`IsWorkerClock`, `clockArrival`, `clockEventTime`).
- `Papers/arxiv_2509_22860/ScheduleInvariants.lean` — Inductive Phase-1/Phase-2 control-state invariants.
- `Papers/arxiv_2509_22860/StepEvents.lean` — Liveness under fair arrivals, strict monotonicity of `stepEvent`, and `harmonicBatch` / `infHarmonicBatch` lower bounds.
- `Papers/arxiv_2509_22860/BoundedDelay.lean` — Uniform `2n - 2` delay bound (Lemma 2), round-update bijection, and `stepTableEvents` disjointness.
- `Papers/arxiv_2509_22860/SmoothnessHierarchy.lean` — Smoothness constant hierarchy (Lemma 1, App. D.1), local `(√n * L)`-smoothness, and affine `L = 0` boundary witness.
- `Papers/arxiv_2509_22860/FixedTimeModel.lean` — Fixed computation time model (`fixedCompTime`, `avgComputeTime`, `maxComputeTime`) and IASGD runtime lower bounds (App. E).
- `Papers/arxiv_2509_22860/FixedTimeSchedule.lean` — Round wall-clock bounds, sharp `B ≥ τ_max / (3 * τ_avg)` bound (Lemma 5), and 20-worker counterexample refuting `1 / 2`.
- `Papers/arxiv_2509_22860/UniversalModel.lean` — Universal compute-power model (`IsComputePower`), `constPower`, `roleSwitchPower`, and recursive threshold sequence `universalTimeSeq` (App. C.1–C.3).
- `Papers/arxiv_2509_22860/UniversalSchedule.lean` — Two-worker role-switching separation (`B ≤ 2` vs. `s + 1`) and inductive universal wall-clock completion bounds (`T^{2R}`).
- `Papers/arxiv_2509_22860/IterateUpdates.lean` — Server-state invariant proving `ringleaderIter_succ` and finite-coordinate measurable factorization.
- `Papers/arxiv_2509_22860/VarianceBound.lean` — Minibatch variance bound (Lemma 6, App. D.2), round-start conditional orthogonality, and `L²` / integrability propagation.
- `Papers/arxiv_2509_22860/DescentLemma.lean` — One-step expected smoothness descent bound (Lemma 3, App. D.3).
- `Papers/arxiv_2509_22860/ResidualEstimation.lean` — Ergodic bounded-delay residual bound (Lemma 4, App. D.4).
- `Papers/arxiv_2509_22860/IterationComplexity.lean` — Telescoping ergodic gradient bound and Theorem 1 iteration complexity (`ringleaderStepsize`, `ringleader_iteration_complexity`).
- `Papers/arxiv_2509_22860/HeterogeneousModel.lean` — Explicit `d = 2, n = 2` heterogeneous stochastic quadratic instance with distinct curvatures, minimizers, and compute times `τ = ![1, 4]`.
- `Papers/arxiv_2509_22860/MaleniaParamFree.lean` — Parameter-free Malenia SGD fixed-time complexity bounds (App. F) for synchronous resets and `infHarmonicBatch`.
- `Papers/arxiv_2509_22860/TimeComplexity.lean` — Theorem 2 fixed-time optimality, Theorem 3 universal-time optimality (App. C.3), and `joint_nonvacuity_heterogeneousModel`.
