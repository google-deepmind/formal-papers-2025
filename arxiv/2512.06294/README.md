# Interpretable Neural Approximation of Stochastic Reaction Dynamics with Guaranteed Reliability

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical definitions, neural architectures, pathwise training
identities, and Deep Learning/Monte Carlo (DLMC) reliability theorems from `arXiv:2512.06294v1`.

## Formalization Notes

No mathematical divergences from `arXiv:2512.06294v1` were introduced. All mathematical
definitions, benchmark stochastic reaction networks, spectral and Poisson neural architectures,
pathwise training identities, and Deep Learning/Monte Carlo (DLMC) estimator theorems are
formalized directly as stated in the paper, with explicit measurability, integrability, and
regularity hypotheses required for rigorous proof under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Interpretable Neural Approximation of Stochastic Reaction Dynamics with Guaranteed Reliability*
- **Author(s)**: Quentin Badolle, Arthur Theuer, Zhou Fang, Ankit Gupta, Mustafa Khammash
- **Copyright**: Copyright © 2025 Quentin Badolle, Arthur Theuer, Zhou Fang, Ankit Gupta, Mustafa Khammash (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.06294 (`arXiv:2512.06294v1`); arXiv q-bio.MN (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every mathematical definition, reaction-network model, spectral architecture, pathwise identity,
  variance representation, and estimator theorem in `arXiv:2512.06294v1` (Main Results, Methods,
  Supplementary Sections 2–5, and Appendix A.1–A.3) is formalized inside
  `namespace Papers.arxiv_2512_06294` and proved strictly under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`).
- Numerical simulation plots, empirical Monte Carlo variance/MSE curves, and HPC solving-time
  benchmarks in the paper are computational experiments rather than mathematical theorems and are
  outside the scope of proof formalization.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Defs.lean` | `StochasticReactionNetwork`, state displacement, shift difference/ratio, rate matrix, forward operator `ℚ`, generator `𝔸` (via `ProbabilityTheory.jumpOp`), carré du champ product rule `generator_sq`, and stationary adjointness `l2Pairing_generator_eq_forwardOperator`. |
| `ReactionProcess.lean` | Left-limit counts, counting and compensated integrals, RTC pre-jump states, `IsReactionTrajectoryOn`, `IsReactionTrajectory`, `IsInhomogeneousReactionProcess`, `IsReactionProcess`, `expectedOutput`, `backwardExpectedOutput`, `varianceOutput`, `stationaryMean`, and `ergodicAverage`. |
| `CountingPaths.lean` | Finite jump sets on bounded intervals, constancy on jump-free intervals, piecewise-constant path partitions, and interval integrability along reaction trajectories. |
| `JumpCalculus.lean` | Pathwise jump Itô formulas, pathwise Radon–Nikodym likelihood ratio `pathwiseLikelihoodRatio`, exponential likelihood-ratio jump formula, and product formula for compensated jump integrals. |
| `StochasticIntegrals.lean` | Kronecker delta, transition kernel `K(x, y, t)`, strict past-dependence (`IsStrictlyPastDependent`), and joint measurability for pre-jump states and left-limit counting integrals. |
| `DynkinAndCME.lean` | Zero-mean compensated counting integrals over arbitrary subintervals, Dynkin's formula, and the forward Chemical Master Equation. |
| `DynkinAndIsometry.lean` | Joint measurability of time-integrated state functionals, `L²` regularity, and Brémaud–Watanabe covariance, variance, and `L²` isometry for compensated jump integrals. |
| `PureDegradation.lean` | Pure degradation network `S → ∅`, infinite-product exponential probability space (`Measure.infinitePi` of `ProbabilityTheory.expMeasure`), sample-path properties, and exact first and second moments. |
| `PureDegradationProcess.lean` | Verification of `IsReactionProcess` for the infinite-product exponential pure degradation process (`isReactionProcess_pureDegradation`), backward differentiability, and exact variance formula. |
| `BenchmarkNetworks.lean` | Formal definitions and admissibility proofs for all nine benchmark SRNs (constitutive gene expression, self-regulatory gene expression, genetic toggle switch, SIR, rAIC, sAIC, repressilator, nonlinear conversion cascade, linear conversion cascade with feedback) and the explicit `[0.15, 0.4]` running-example pathwise check. |
| `InhomogeneousDegradation.lean` | Concrete time-inhomogeneous `IsInhomogeneousReactionProcess` realization for the exact Doob `h`-transform of pure degradation with observable `doobTestObs y = (1 / 2)^(y 0)` and uniform likelihood-ratio bounds. |
| `KoopmanSpectral.lean` | Real and complex stochastic Koopman operators, eigenfunction semigroup action, Koopman consistency identities, and complex/real spectral expansions of `U(x, f, t)`. |
| `SpectralNetwork.lean` | Feedforward MLP specification (via `TauCeti.Neuromanifold.MLPSpec`), `ComplexSDNet`, `MatchedSDNet`, large-time convergence, analytical time derivative, spectral identifiability, `PoissonSDNet`, the four-step Appendix A.1 Poisson spectral representation, and pure-degradation spectral/Poisson checks. |
| `PathwiseTraining.lean` | Stochastic PINN identity, pathwise expected-output identity, continuous and grid predictors, continuous-time RL agent state, Huber loss (via `Optimization.huber`), training penalty and objective, well-posedness identification, and absolute-continuity invariance. |
| `VarianceTraining.lean` | Logarithmic pathwise identity, optimal importance-sampling pathwise identity, inhomogeneous backward PDE representation, König–Huygens identity, pathwise variance identity, and variance integral representation. |
| `Estimators.lean` | `DeepIS` (`isPropensity`, `deepISLikelihood`, `deepIS`, unbiasedness, exact zero variance), `DeepCV` (`deepCVControl`, `deepCV`, unbiasedness, variance decomposition, optimal `ρ*`, `L²` variance/covariance formulas, exact zero variance, approximation-error variance formula), transition-kernel `DeepCV`, and joint non-vacuity realizations on `pureDegradationNetwork` and its Doob `h`-transform. |
| `EstimatorExtensions.lean` | `EM with DeepCV` (`ergodicMeanCV`, P-SDnet generator formula, asymptotic exactness, finite-time zero variance), `DeepIPA` and `DeepIPA with DeepCV`, `TAVC` and `DeepTAVC` (Appendix A.3 proof), and joint realizations on `pureDegradationNetwork`. |
