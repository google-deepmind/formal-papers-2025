# Convergence Analysis of Distributed Optimization: A Dissipativity Framework (`arXiv:2510.27645v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *Convergence Analysis of Distributed Optimization: A Dissipativity
Framework* (`arXiv:2510.27645v2`). All declarations in `Papers/arxiv-2510.27645/`
reside strictly inside `namespace Papers.arxiv_2510_27645` and are proved unconditionally
**under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

All notes below refer to the compiled source `main.tex`
(`arXiv:2510.27645v2`). Each discrepancy is accompanied by a compiling
counterexample on canonical carriers in [`Counterexamples.lean`](Papers/arxiv_2510_27645/Counterexamples.lean) and a
repaired formalization in [`Dissipativity.lean`](Papers/arxiv_2510_27645/Dissipativity.lean) and
[`Interconnection.lean`](Papers/arxiv_2510_27645/Interconnection.lean), proved under standard Lean axioms.

### 1. Local Dissipation LMI: Symmetry of `S_{\varphi_i}`

- **Compiled location**: Section III.B, Lemma 1 (`lem:network-diss-LMI`).
- **Source statement**: States incremental dissipativity with rate `\gamma \in (0, 1]` and
  requires `Q_i^\top = Q_i` and `R_i^\top = R_i` (with `\succeq 0` restricted to symmetric
  matrices in the Notation section), without explicitly stating `S_{\varphi_i}^\top = S_{\varphi_i}`
  in Lemma 1.
- **Note**: Sufficiency of the local LMI (`eq:local-dissipation-lmi`) holds unconditionally, but
  necessity in the `↔` characterization requires the LMI matrix to be symmetric. For a
  skew-symmetric sector matrix `S_\varphi = [[0, 1], [-1, 0]]`, every oracle trivially
  satisfies the sector bound `s_\varphi = 0` and the zero plant is quadratically incrementally
  dissipative (`P = 1`, `\gamma = 1`, `\alpha = 1`, `Q = S = R = 0`), yet the local LMI matrix
  is asymmetric and therefore not positive semidefinite.
- **Counterexample**: `lemma1_nonsymmetric_sector_counterexample` in
  [`Counterexamples.lean`](Papers/arxiv_2510_27645/Counterexamples.lean) (and `not_posSemidef_localDissipationLMI_skew_witness`
  in [`Dissipativity.lean`](Papers/arxiv_2510_27645/Dissipativity.lean)).
- **Formalization**: `LtiPlant.isQuadIncDissipativeLocal_of_posSemidef_localLMI` (unconditional
  sufficiency) and `LtiPlant.isQuadIncDissipativeLocal_iff_posSemidef_localLMI` (equivalence for
  `\gamma \in (0, 1]` under `Sφ.IsSymm`, `Q.IsSymm`, `R.IsSymm`) in
  [`Interconnection.lean`](Papers/arxiv_2510_27645/Interconnection.lean).

### 2. Static Interconnection Contraction: Quadratic Storage Assumption

- **Compiled location**: Section III.B, Theorem 1 (`thm:general-static-interconnection`).
- **Source statement**: Assumes each subsystem `\Sigma_i` is incrementally dissipative (Definition
  3, which allows any positive definite storage `V_i: \mathbb{R}^{n_i} \to \mathbb{R}`) with rate
  `\gamma \in (0, 1)` without explicitly stating that `V_i` is a positive definite quadratic form
  (relying on the prose restriction after Definition 3 and the proof phrase `"Assume, without loss
  of generality, that the storage function of each \Sigma_i is quadratic"`).
- **Note**: For a non-quadratic storage function, Definition 3 at rate `\gamma \in (0, 1)`
  together with the sector bound and global LMI does not imply exponential contraction in the sense
  of Definition 1 (which requires a positive definite quadratic contraction metric `V`).
  Specifically, for the well-posed `N = 1` linear plant `x^+ = (3 / 4) x`, `y = x`,
  `z = x` with oracle `\varphi(z) = z = \nabla (\frac{1}{2} \|z\|^2)` and `M = Q = S = R = 0`, the
  quartic positive definite storage `V(\Delta x) = (\Delta x)^4` satisfies `IsIncDissipative` at
  rate `\gamma = 1 / 2` (since `(3/4)^4 = 81/256 < 1/2`), whereas no positive definite quadratic
  metric `P` can satisfy `(3/4)^2 \Delta x^\top P \Delta x \le (1/2) \Delta x^\top P \Delta x`.
- **Counterexample**: `erratum2_nonquadratic_storage_counterexample` in
  [`Counterexamples.lean`](Papers/arxiv_2510_27645/Counterexamples.lean).
- **Formalization**: `general_static_interconnection_expContractiveWith` and
  `general_static_interconnection` in [`Interconnection.lean`](Papers/arxiv_2510_27645/Interconnection.lean) explicitly
  require quadratic incremental dissipativity (`IsQuadIncDissipativeLocal`), matching the LMI
  pipeline `general_static_interconnection_of_lmi`.

### 3. Weak Interconnection Convergence: Existence of a Fixed Point

- **Compiled location**: Section III.B, Theorem 2 (`prop:general-interconnection-weak`).
- **Source statement**: Assumes detectability of `(C_i^{\mathrm{opt}}, A_i)`, strict sector
  bounds, incremental dissipativity at rate `\gamma = 1`, and the strict global LMI, and concludes
  nonexpansiveness and `\lim_{k \to \infty} \Delta x(k) = 0`.
- **Note**: Nonexpansiveness (`IsNonexpansive`) does hold unconditionally, but
  `\lim_{k \to \infty} \Delta x(k) = 0` fails without an additional hypothesis guaranteeing a fixed
  point (or boundedness of trajectories, as noted informally in Section II.B and before the
  algorithm recipe in Section III.B, though omitted from Theorem 2). Because the
  closed-loop map `F` is nonlinear, the difference `\Delta x(k) = x^1(k) - x^2(k)` is not
  governed by an autonomous dynamical system; hence bounded sublevels of `V(\Delta x)` do not make
  `\Delta x(k)` precompact or justify autonomous LaSalle invariance. Concretely,
  on `N = 1` with `x^+ = x - w`, `y = w`, `z = x`, `M = 0`, and oracle
  `w = \varphi(z) = 1 + 1 / (2 + \exp(-z))` (the gradient of the smooth strictly convex cost
  `f(x) = x + \frac{1}{2}\log(2\exp(x) + 1)`), the pair `(C^{\mathrm{opt}}, A) = (1, 1)` is
  detectable (`Matrix.IsDetectable`), `\varphi` satisfies the strict Nesterov sector bound at
  `(\mu, K) = (0, 1)`, the plant is quadratically incrementally dissipative with `P = 1`,
  `\alpha = 1`, `Q = -1`, `S = R = 0` (`localDissipationLMI = 0`), and the strict global LMI
  `-Q = 1 \succ 0` holds; yet no fixed point exists and trajectories starting at `-3` and `-4`
  satisfy `x_1(k) - x_2(k) \ge 3 / 4` for all `k \in \mathbb{N}`.
- **Counterexample**: `erratum3_weak_interconnection_counterexample` in
  [`Counterexamples.lean`](Papers/arxiv_2510_27645/Counterexamples.lean).
- **Formalization**: `general_interconnection_weak_isNonexpansive` proves nonexpansiveness
  unconditionally, while `general_interconnection_weak` and
  `general_interconnection_weak_of_lmi` in [`Interconnection.lean`](Papers/arxiv_2510_27645/Interconnection.lean) include
  the explicit hypothesis `∃ xStar, net.IsFixedPoint xStar` and establish centered LaSalle
  convergence (`net.traj x₀ k → xStar` and `net.traj x₁₀ k - net.traj x₂₀ k → 0`).

## Source & Attribution

- **Title**: *Convergence Analysis of Distributed Optimization: A Dissipativity Framework*
- **Author(s)**: Aron Karakai, Jaap Eising, Andrea Martinelli, Florian Dörfler
- **Copyright**: Copyright © 2026 Aron Karakai, Jaap Eising, Andrea Martinelli, Florian Dörfler
  (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.27645v2 (`arXiv:2510.27645v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` /
  `## Formalization Notes` files are an AI-generated mathematical formalization adapted from the source
  preprint. Mathematical statements and proofs have been translated and formalized in Lean 4,
  with three statement discrepancies documented and repaired in
  `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright
  holders is implied.

## Scope & Formalization Notes

- **Verified scope**: Every compiled mathematical definition, lemma, theorem, example, graph
  model, and analytical LMI reduction in `main.tex`,
  `network-block-diagram-alt.tex`, and `graph.tex` is formalized under standard Lean axioms, with
  three compiled-source statement discrepancies repaired and accompanied by standing-assumption
  counterexamples in `## Formalization Notes`.
- **Simulation plots**: In Section IV, the CVX grid-search plots and
  random-initialization empirical error curves (Figures 2–4) are numerical experiments outside
  formal theorem scope; the formalization verifies the exact analytical `3 × 3` and `N × N` DGD
  LMIs (`dgdScalarLocalMatrix`, `dgdScalarGlobalMatrix`), proves non-membership in the classical
  step-size bound (`pawHomog_not_isClassicalDgdStepPair`), and provides exact rational SDP
  convergence certificates on the 4-agent paw graph (`graph.tex`) with the paper's four local
  costs `f_1..f_4` for both homogeneous (`ρ = 0.35`, `η = 0.025`) and heterogeneous
  (`ρ₁ = 1.05`, `η₁ = 0.075`) step sizes (`pawHomogNetwork_converges`,
  `pawHeterogNetwork_converges`).

## Module Map

### Paper Modules (`Papers/arxiv-2510.27645/`)

- [`Papers/arxiv-2510.27645.lean`](Papers/arxiv_2510_27645/): Umbrella export module.
- [`LureSystem.lean`](Papers/arxiv_2510_27645/LureSystem.lean): Global vs. consensus-constrained distributed optimization
  (`IsGlobalMinimizer`, `IsDistributedMinimizer`), local discrete-time LTI plants (`LtiPlant`),
  static nonlinear oracles (`LureAgent`), linear network coupling (`CoupledNetwork`,
  `IsWellPosed`), convex gradient fixed-point optimality, distributed gradient descent (`dgdPlant`,
  `dgdNetwork`, `dgdHomogNetwork`), and `N = 2` benchmarks.
- [`Dissipativity.lean`](Papers/arxiv_2510_27645/Dissipativity.lean): Quadratic contraction notions (`IsNonexpansive`,
  `IsContractive`, `IsExponentiallyContractive` on `Matrix.toQuadraticForm'`), fixed-point
  uniqueness, geometric decay, Lyapunov and global asymptotic stability
  (`Dynamics.IsDiscreteLyapunovStable`, `Dynamics.IsDiscreteGloballyAsymptoticallyStableIn`),
  incremental sector bounds (`HasSectorBound`, `HasStrictSectorBound`, monotone via
  `GameTheory.IsStronglyMonotoneOperatorOn`, Lipschitz via `LipschitzWith`, and Nesterov
  matrices), incremental dissipativity (`IsIncDissipative`, `IsQuadIncDissipative`), and the local
  dissipation LMI characterization.
- [`Interconnection.lean`](Papers/arxiv_2510_27645/Interconnection.lean): Local LTI/Lur'e bridge, canonical state
  encoding and global block-diagonal quadratic metric, global interconnection LMI
  (`globalInterconnectionLMI`), static exponential contraction (`general_static_interconnection`,
  `general_static_interconnection_of_lmi`), weak / sublinear interconnection convergence via
  detectability and centered discrete LaSalle invariance (`general_interconnection_weak`,
  `general_interconnection_weak_of_lmi`), and an `N = 2` interconnected contraction benchmark.
- [`Counterexamples.lean`](Papers/arxiv_2510_27645/Counterexamples.lean): Explicit standing-assumption-compliant
  counterexamples for each statement discrepancy listed in `## Formalization Notes`.
- [`DgdComparison.lean`](Papers/arxiv_2510_27645/DgdComparison.lean): Spectral bounds via `Matrix.IsSymm.maxEigenvalue`
  and classical Yuan–Ling–Yin step-size conditions (`IsClassicalDgdStepPair`), immediate DGD
  detectability (`dgdPlant_isDetectable`), explicit scalar DGD local/global LMIs
  (`dgdScalarLocalMatrix`, `dgdScalarGlobalMatrix`), fixed-point existence via contraction mapping
  (`dgdNetwork_exists_isFixedPoint`), heterogeneous DGD convergence
  (`dgdNetwork_scalar_converges_of_lmi`), and certified homogeneous/heterogeneous convergence on
  the 4-agent paw graph (`pawGraph`, `pawGraph_iso_coTree` to `SimpleGraph.pawGraph`,
  `pawHomogNetwork_converges`, `pawHeterogNetwork_converges`).

### Reusable Library Extensions (`PaperLib/`)

- `PaperLib.Dynamics.DiscreteStability.LaSalle`: Discrete-time compact `ω`-limit set
  invariance (`Dynamics.image_discreteOmegaLimit_eq_of_continuousOn`) and discrete LaSalle
  invariance and attraction principles (`Dynamics.discreteLaSalle_tendsto_of_invariantSet_subset_singleton`),
  proved under standard Lean axioms.
