# Transient Stability-Constrained OPF: Neural Network Surrogate Models and Pricing Stability (`arXiv:2502.01844v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical optimization formulations, neural network surrogate
representations, market-clearing pricing structures, incentive alignment theorems, input feature
characterizations, and active sampling invariants from Manuel Garcia, Nicole LoGiudice, Robert
Parker, and Russell Bent, *"Transient Stability-Constrained OPF: Neural Network Surrogate Models
and Pricing Stability"* (`arXiv:2502.01844v1`).

## Source & Attribution

- **Title**: *Transient Stability-Constrained OPF: Neural Network Surrogate Models and Pricing Stability*
- **Author(s)**: Manuel Garcia, Nicole LoGiudice, Robert Parker, Russell Bent
- **Copyright**: Copyright © 2025 Manuel Garcia, Nicole LoGiudice, Robert Parker, Russell Bent (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.01844 (`arXiv:2502.01844v1`, formalized version `arXiv:2502.01844v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized Version**: `arXiv:2502.01844v1` (`Main.tex`).
- **Scope**:
  - **Covered**: All mathematical optimization models, constraint sets, explicit multi-layer
    neural network representations, smooth nonlinear programming bridges, KKT optimality conditions
    (including Clarke generalized gradients on the non-smooth reserve headroom equality
    `h_j = min h̄_j (ḡ_j - g_j)`), locational and discriminatory pricing formulas, Proposition 1
    (global profit-maximization incentive alignment under nonnegative reserve prices `α ≥ 0`),
    Input A–D feature sufficiency and pricing/profit comparisons, Active Search OPF and Active
    Sampling Algorithm structural invariants, and constructive intended-domain witnesses and
    sharpness counterexamples on polar AC networks and 2-hidden-layer `tanh`–`softplus`–`sigmoid`
    neural classifiers.
  - **Outside Deductive Scope**: Empirical numerical experiments and runtime/stability statistics
    on the 37-bus Hawaii test case (Sections V–VI solver and dynamic simulation runs).
  - **Verification**: All seven Lean 4 modules compile `sorry`-free under the standard Lean axioms
    (`propext`, `Classical.choice`, `Quot.sound`).

## Module & Section Mapping

| Paper Section / Reference | Mathematical Content | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section II-A (`TSCOPF`, `GenSet`, `TransmissionConstraint`, `ProfMax`), Section V-B, Section V-D1 | TSC-OPF & AC-OPF problems, non-convex generator set `h_j = min h̄_j (ḡ_j - g_j)`, convex relaxation, droop reserve formula, polar AC power flow with branch thermal & angle-difference limits, threshold monotonicity, generator profit maximization, proportional load scaling | [`ProblemFormulation.lean`](Papers/arxiv_2502_01844/ProblemFormulation.lean) | `GeneratorUnit`, `GeneratorUnit.genFeasibleSet`, `convex_genRelaxedSet`, `not_convex_genFeasibleSet`, `maxDroopReserve`, `PolarAcBranch`, `PolarAcGrid`, `polarAcTransmissionSet`, `TscOpfProblem`, `IsAcOpfFeasible`, `IsAcOpfOptimal`, `IsTscOpfFeasible`, `IsProfitMaxOptimal`, `scaleLoad` |
| Section II-B (`explicit2`, `explicit3`, `explicit1`) & Section V-D | Explicit multi-layer NN algebraic constraints, `MLPSpec` equivalence, `ContDiff ℝ ⊤` smoothness, 2-hidden-layer `tanh`–`softplus`–`sigmoid` classifier & parameter count | [`NeuralSurrogate.lean`](Papers/arxiv_2502_01844/NeuralSurrogate.lean) | `ExplicitMlpNetwork`, `IsExplicitNnFeasible`, `isExplicitTscOpfFeasible_iff_isTscOpfFeasible`, `contDiff_mlpSpec_realize`, `SectionVClassifier`, `le_eval_iff_logit`, `parameterCount_128` |
| Section III-A (`KKTdef`, `pprice`, `qprice`, `hprice`) & Section III-B (`Prop1` / `thm1`) | KKT conditions with Clarke subdifferential on reserve kink, market-clearing prices `(π, σ, α)`, Proposition 1 global profit-maximization incentive alignment, smooth polar AC branch specification | [`PricingAndIncentives.lean`](Papers/arxiv_2502_01844/PricingAndIncentives.lean) | `TscOpfKktMultipliers`, `IsTscOpfKktPoint`, `IsSmoothTscOpfKktPoint`, `polarAcTransmissionSpec`, `tscOpfGeneratorPrices`, `prop1_incentiveAlignment`, `prop1_incentiveAlignment_reserveFree` |
| Section II-A & III-A | Bridge from smooth-transmission TSC-OPF to `Optimization.NonlinearProgram` and KKT equivalence away from kinks | [`SmoothNlpBridge.lean`](Papers/arxiv_2502_01844/SmoothNlpBridge.lean) | `SmoothTscOpfState`, `toNonlinearProgram`, `isFeasible_toNonlinearProgram_iff`, `isSmoothTscOpfKktPoint_iff_nlpIsKKTPoint` |
| Section III-C, Section V-C (`Table I`), Section IV (`ActiveSamplingAlg`, `ActiveSearch`), Section V-D, Section VI-D | Input A state sufficiency, Input B–D pricing & outed/co-located generator profit comparison across distinct KKT dispatches, Active Search OPF & Active Sampling invariants | [`InputFeaturesAndActiveSampling.lean`](Papers/arxiv_2502_01844/InputFeaturesAndActiveSampling.lean) | `reconstructFromInputA`, `IsInputBFeatureMap`, `IsInputCFeatureMap`, `IsInputDFeatureMap`, `inputC_busRealPrice_lt_inputD`, `inputD_profit_ge_inputC`, `inputD_outed_and_colocated_profit_gt`, `activeSearchObj`, `IsActiveSearchOptimal`, `ActiveSamplingTrace` |
| Sections III-A–B, IV, V-C–D | Non-degenerate 2-bus polar AC + `SectionVClassifier` witnesses for Proposition 1, NLP KKT equivalence, Active Search OPF, and `ActiveSamplingTrace` | [`Witnesses.lean`](Papers/arxiv_2502_01844/Witnesses.lean) | `witnessTwoBusGrid`, `exists_intendedDomain_prop1_witness`, `exists_intendedDomain_activeSamplingTrace_witness` |
| Sections II-A, III-A–B, VI-D | Polar AC branch thermal/angle witness, discriminatory Input A/B pricing, Input C vs. D profits across distinct KKT dispatches, and `α < 0` counterexample | [`ComparisonWitnesses.lean`](Papers/arxiv_2502_01844/ComparisonWitnesses.lean) | `exists_polarAcBranch_witness`, `exists_discriminatory_pricing_witness`, `exists_outed_and_colocated_inputC_vs_inputD_witness`, `exists_prop1_counterexample_of_neg_reservePrice` |

## Formalization Notes

- **Reactive-power price multiplier notation (Section III-A, Eq. (6b), `Main.tex` line 165)**: In the manuscript,
  Eq. (6b) writes `\hat{\mu}_i^\star` in the reactive-power price formula
  `\sigma_j = \hat{\mu}_i^\star + \nabla_{\mathbf{r}_j} f^\star \gamma^\star`. Because
  `\hat{\mu}_i^\star` does not appear elsewhere in `Main.tex` and the reactive-power balance
  constraint Eq. (1b) and Definition 1 denote the corresponding dual multiplier by `\mu_i^\star`,
  `reactivePowerPrice` uses `mu (prob.busOf j)`.
- **Reserve symbol in Section VI-D prose**: When discussing Input D in Section VI-D (`Main.tex`,
  line 485), the prose writes "increase its reserve `\mathbf{r}_j`", whereas reserve is denoted
  `\mathbf{h}_j` throughout Section II-A and Eq. (2c). The formalization uses `h j` consistently.
- **Polar AC transmission branches (Section II-A)**: `PolarAcGrid` and `PolarAcBranch` model
  nodal polar AC power flow injections, bus voltage magnitude limits `[vMin, vMax]`, branch
  apparent-power thermal limits `sMax` (via smooth squared-magnitude bounds `p^2 + q^2 ≤ sMax^2` at
  both sending and receiving ends), and branch voltage angle-difference limits
  `[dThetaMin, dThetaMax]`. The lossless two-bus examples `twoBusLosslessGrid` and
  `witnessTwoBusGrid` instantiate `branches := []`, while `exists_polarAcBranch_witness` in
  `ComparisonWitnesses.lean` exhibits a two-bus, one-branch network with active thermal and
  angle-difference bounds; the abstract formulation `TscOpfProblem.transmissionSet` and
  `SmoothTransmissionSpec` remain fully general.
- **Active Sampling Algorithm abstraction (Section IV-B, Algorithm 1)**: `ActiveSamplingTrace`
  enforces AC-OPF global cost-optimality (`IsAcOpfOptimal`) on iteration 1 (`k = 0`) and AS-OPF
  optimality (`IsActiveSearchOptimal`) on subsequent iterations, and models iterative surrogate
  retraining via an explicit dataset-to-surrogate training operator `train` (`retrain_spec` /
  `retrain_eq`). Stochastic gradient descent with 80%/20% validation splits (Section V-D4) and
  PowerWorld dynamic simulation of contingencies (Section V-D3) are represented abstractly by
  `train` and `stableLabel : Bool`.
- **Input C vs. Input D profit comparison (Section VI-D)**: `inputD_profit_ge_inputC`,
  `inputD_profit_gt_inputC`, and `inputD_outed_and_colocated_profit_gt` compare generator profits
  across distinct Input C and Input D KKT dispatches `(gC, rC, hC)` and `(gD, rD, hD)` by
  combining Proposition 1 global profit optimality at `(gD, rD, hD)` with bus real-power and
  system reserve price comparisons (`0 ≤ α_sys`, `λ^C ≤ λ^D`), and
  `exists_outed_and_colocated_inputC_vs_inputD_witness` exhibits a two-generator KKT witness where
  the outed generator is dispatched strictly downward under Input D (`gD 0 < gC 0`, `hC 0 < hD 0`)
  while both co-located generators earn strictly higher profits.
