# Asymptotic Behavior of Random Time-Inhomogeneous Markovian Quantum Dynamics

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Lubashan Pathirana and Jeffrey Schenker, *"Asymptotic Behavior of Random Time-Inhomogeneous Markovian Quantum Dynamics"* (`arXiv:2509.08924v1`).

## Source & Attribution

- **Title**: *Asymptotic Behavior of Random Time-Inhomogeneous Markovian Quantum Dynamics*
- **Author(s)**: Lubashan Pathirana, Jeffrey Schenker
- **Copyright**: Copyright © 2025 Lubashan Pathirana, Jeffrey Schenker (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.08924 (`arXiv:2509.08924v1`); arXiv quant-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Target version**: `arXiv:2509.08924v1` (compiled text across `main.tex` and active `Sections/{1_intro,2_prelim,3_basic_results,4_mixing}.tex`; note that `main.tex` also references a non-existent `Sections/5_theorems`).
- **Coverage**: Formalizes the complete finite-dimensional trace-norm, quantum state, super-operator, projective Hilbert/Birkhoff metric, stationary dynamical propagator, extended subadditive contraction rate, Perron–Frobenius eigenmatrix, asymptotic stationary state, rank-one normalized propagator convergence, mixing-coefficient covariance/dominance hierarchy, superpolynomial mixing convergence, exponential independent-increment convergence, high-probability deviation bounds, and concrete non-unital `D = 2` qubit depolarizing flow instantiations.

## Module Map

Root entry point: [`Papers/arxiv-2509.08924.lean`](Papers/arxiv_2509_08924/), inside `namespace Papers.arxiv_2509_08924`.

| Module | Summary of Formalized Content |
|:--- |:--- |
| `MatrixTraceNorm.lean` | Hilbert–Schmidt inner product, entrywise and trace-norm estimates, Loewner trace-norm domination, and spectral positive/negative Jordan decomposition on `Matrix (Fin D) (Fin D) ℂ`. |
| `QuantumStates.lean` | Quantum state space `DensityMatrix D` (`𝕊_D`, wrapping `Matrix.IsDensityMatrix`), full-rank interior `IsInteriorState` (`𝕊_D^∘`), boundary `IsBoundaryState` (`∂𝕊_D`), minimum eigenvalue `smallestEigenvalue`, trace-norm compactness, openness of `𝕊_D^∘`, and four-state matrix decomposition. |
| `SuperOperators.lean` | Linear super-operators `SuperOp D`, `1 → 1` trace-induced operator norm (`NormedAddCommGroup`, `FiniteDimensional`, `BorelSpace`), Hilbert–Schmidt adjoint `superOpAdjoint`, rank-one operator `rankOneSuperOp`, trace-normalized map `normalizedSuperOp`, and positivity cone `IsPositiveSuperOp`. |
| `PositiveSuperOperators.lean` | Faithful positive cone `InPosFaithfulCone` (`𝒫(𝕄_D)`), strict positivity `IsStrictlyPositiveSuperOp` with adjoint duality and Borel measurability, and projective action `projectiveAction` with its composition law, perturbation bound, and measurability. |
| `ProjectiveMetric.lean` | Cone ratio `coneRatio`, projective metric `projectiveDist`, metric comparison and topology homeomorphism on `𝕊_D^∘`, contraction coefficient `contractionCoeff`, Birkhoff contraction inequality, strict contraction iff strict positivity, adjoint invariance, lower semi-continuity, and almost-everywhere Borel measurability. |
| `MixingCoefficients.lean` | Pearson correlation reuse (`ProbabilityTheory.pearsonCorr`), sub-σ-algebra mixing coefficients `rhoMixing`, `psiMixing`, conditional formulation of `ProbabilityTheory.phiMixing`, and independence characterizations. |
| `MixingCovariance.lean` | `L²–L²`, `L¹–L∞`, and `L¹–L¹` covariance inequalities under `ρ`-, `ψ`-, and `φ`-mixing, together with `ρ ≤ ψ` and Peligrad's `ρ ≤ 2 φ(𝒜, ℬ)^{1/2} φ(ℬ, 𝒜)^{1/2} ≤ 2 φ(𝒜, ℬ)^{1/2}` dominance bounds. |
| `ProcessMixing.lean` | Past/future σ-algebra and $\varphi$-mixing reuse (`natPastSigma`, `natFutureSigma`, `natProcessPhiMixing`), lag-`n` mixing sequences `processRhoMixing` / `processPsiMixing`, asymptotic predicates `IsRhoMixing` / `IsPsiMixing` / `IsPhiMixing`, and reductions to `ρ`-mixing. |
| `StationaryDynamics.lean` | Measure-preserving transformation groups, weak/strong ergodicity equivalence, `StationaryEnvironment`, `DynamicalPropagator`, `SatisfiesAssumption1`, `SatisfiesAssumption2`, strict-positivity thresholds `tauPlus` / `tauMinus`, and `ℙ{τ⁺ < ∞} = ℙ{τ⁻ > -∞}`. |
| `ContractionRate.lean` | Extended subadditive cocycle `contractionLogCocycle`, Kingman subadditive contraction rate `contractionRate` (`κ`), strictness `κ < 1` a.s., continuous-time forward/backward limits, shift invariance, and deterministic ergodic collapse. |
| `ContractionDecay.lean` | Interpolated rate `muRate`, measurable threshold `thresholdT`, uniform exponential bounds on `sup_{|s| ≤ r} c(φ_{s, s+t})` / `c(φ_{s-t, s})`, and dominated convergence of expectations to `0`. |
| `PerronEigenmatrices.lean` | Iterated powers `SuperOp.pow`, deterministic Perron–Frobenius eigenmatrices `perronRightState` / `perronLeftState` and `perronSpectralRadius`, Borel measurability, spectral-radius equality, and random propagator eigenmatrices `R_{s,t}, L_{s,t}, Λ_{s,t}`. |
| `AsymptoticStates.lean` | Stationary full-rank asymptotic states `limitStateZ` (`Z_t`) and `limitStateZDual` (`Z'_s`), eigenmatrix convergence, invariant exponential decay rate `asymptoticRateMu` (`μ`), projective exponential and expectation convergence, and cocycle invariance. |
| `RankOneConvergence.lean` | Rank-one limit super-operator `rankOneLimitOp` (`Ξ_{s,t}`), uniform `8 c(φ_{s,t})` `1 → 1` operator-norm error bound for `normalizedSuperOp`, exponential convergence on bounded intervals, and almost-sure limits. |
| `IncrementMixing.lean` | Discrete `ℕ`- and `ℤ`-indexed unit-step increments `unitIncrementProcess` / `intIncrementProcess`, superpolynomial contraction expectation decay under `ρ`-, `ψ`-, and `φ`-mixing, and exponential decay under independent increments. |
| `QubitDepolarizingFlow.lean` | Explicit non-degenerate `D = 2` qubit depolarizing propagators on `circleEnvironment` (`AddCircle 2`), proving nontriviality, ergodicity, non-unitality, disorder dependence, mixing, and independent increments jointly. |
| `MixingConvergence.lean` | Measurability and integrability of projective/operator errors, contraction expectation bounds, superpolynomial and exponential convergence in expectation, Markov high-probability deviation bounds, and end-to-end `D = 2` qubit instantiations. |

## Build & Verification

Run scoped verification from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2509_08924'
lake exe axioms --module 'Papers.arxiv_2509_08924'
```
