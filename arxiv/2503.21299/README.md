# Microscopic Limits of PDEs Modeling Macroscopic Heat Conduction (`arXiv:2503.21299`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ronald Mickens and Talitha Washington, *"Microscopic limits of PDEs
modeling macroscopic heat conduction"* (`arXiv:2503.21299`, 2025).

## Formalization Notes

The following typographical discrepancies appear in the compiled source
`maina.tex` (`arXiv:2503.21299`) and are amended in the Lean 4
formalization, with compiling counterexample/discrepancy theorems verifying each divergence:

1. **Missing diffusion coefficient `D` in Eq. `(4.1)` (`maina.tex`, line 202)**:
   - **Source statement**: Eq. `(4.1)` displays
     `(u_m^{k+1} - u_m^k) / Δt = (u_{m+1}^k - 2 u_m^k + u_{m-1}^k) / (Δx)^2` without the thermal
     diffusivity factor `D` on the right-hand side, whereas Eq. `(3.1)` (`u_t = D u_{xx}`) and
     Eqs. `(4.3)`–`(4.4)` (`u_m^{k+1} = (1 - 2p) u_m^k + p (u_{m+1}^k + u_{m-1}^k)` with
     `p = (Δt) D / (Δx)^2`) require `D` multiplying the centered spatial second difference.
   - **Formalization & witness**: `forwardCentralHeatScheme` in
     [`MicroscopicLimits.lean`](Papers/arxiv_2503_21299/MicroscopicLimits.lean) includes the diffusivity factor `D`, and
     `Papers.arxiv_2503_21299.erratum_eq4pt1_missing_diffusivity` proves that omitting `D` yields
     `Δt / (Δx)^2 ≠ (Δt * D) / (Δx)^2` whenever `D ≠ 1` and `Δt, Δx ≠ 0`.

2. **Asymmetric coefficient `-2 u_{m-1}^k` (and absorbed `τ D` prefactor) in Eq. `(4.22)` (`maina.tex`, line 326)**:
   - **Source statement**: Eq. `(4.22)` prints
     `u_{txx} → [τ D / (Δt (Δx)^2)] (u_{m+1}^{k+1} - 2 u_m^{k+1} + u_{m-1}^{k+1} - u_{m+1}^k + 2 u_m^k - 2 u_{m-1}^k)`,
     absorbing the PDE coefficient `τ D` into the arrow and printing `-2 u_{m-1}^k` instead of
     `-u_{m-1}^k` in the central second difference at time level `k`. With `-2 u_{m-1}^k`, the
     coefficient of `u_{m-1}^k` in Eq. `(4.23)` becomes `3 (Δt) D / (Δx)^2 - 6 τ D / (Δx)^2`
     rather than `3 (Δt) D / (Δx)^2 - 3 τ D / (Δx)^2`, and under Eq. `(4.24)`
     (`3 τ D / (Δx)^2 = 1`, `Δt = 2 τ`) Eq. `(4.25)` collapses to
     `u_m^{k+1} = (1/3) u_{m+1}^k + (1/3) u_m^k` (missing `(1/3) u_{m-1}^k`).
   - **Formalization & witness**: `forwardCentralMixedDiff` and `symmetryHeatNSFDMethod` in
     [`MicroscopicLimits.lean`](Papers/arxiv_2503_21299/MicroscopicLimits.lean) use the symmetric central difference
     `u_{m+1}^k - 2 u_m^k + u_{m-1}^k`, and
     `Papers.arxiv_2503_21299.erratum_eq4pt22_asymmetric_term` proves that the printed `-2 u_{m-1}^k`
     expression yields `u_m^{k+1} = (1/3) u_{m+1}^k + (1/3) u_m^k` under Eq. `(4.24)`.

3. **Missing outer grouping parentheses in Eq. `(5.4)` (`maina.tex`, line 378)**:
   - **Source statement**: Eq. `(5.4)` prints `M d^2 u_m / dt^2 = k (u_{m+1} - u_m) - (u_m - u_{m-1})`
     with `k = M c^2 / (Δx)^2` (Eq. `(5.5)`), omitting outer parentheses around
     `(u_{m+1} - u_m) - (u_m - u_{m-1})`. Without outer parentheses, `k` multiplies only
     `u_{m+1} - u_m`, so the right-hand side disagrees with Eq. `(5.3)`
     (`M d^2 u_m / dt^2 = k (u_{m+1} - 2 u_m + u_{m-1})`) whenever `k ≠ 1` and `u_m ≠ u_{m-1}`.
   - **Formalization & witness**: `IsHarmonicOscillatorChain` in
     [`OscillatorChain.lean`](Papers/arxiv_2503_21299/OscillatorChain.lean) uses the parenthesized Hookean restoring force
     `k * ((u_{m+1} - u_m) - (u_m - u_{m-1}))`, and
     `Papers.arxiv_2503_21299.erratum_eq5pt4_missing_parentheses` proves that the unparenthesized
     expression differs from `k * ((u_{m+1} - u_m) - (u_m - u_{m-1}))` whenever `k ≠ 1` and
     `u_m(t) ≠ u_{m-1}(t)`.

## Source & Attribution

- **Title**: *Microscopic limits of PDEs modeling macroscopic heat conduction*
- **Author(s)**: Ronald Mickens, Talitha Washington
- **Copyright**: Copyright © 2025 Ronald Mickens, Talitha Washington (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.21299 (`arXiv:2503.21299v1`); arXiv math.AP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

All declarations live in `namespace Papers.arxiv_2503_21299` and are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- [`Papers/arxiv_2503_21299.lean`](Papers/arxiv_2503_21299/): root export module.
- [`Papers/arxiv_2503_21299/Basic.lean`](Papers/arxiv_2503_21299/Basic.lean):
  1D space-time partial derivative operators (`partialT`, `partialTT`, `partialXX`, `partialTXX`),
  classical PDE solution predicates (`IsStandardHeatSolution`, `IsMaxwellCattaneoSolution`,
  `IsSymmetryHeatSolution`, `IsWaveSolution`) with smooth positive/traveling benchmark solutions,
  space-time lattice sampling (`gridSample`), discrete modified random walk operators and
  predicates (`modifiedRandomWalkStep`, `IsModifiedRandomWalk`, `IsStandardRandomWalk`,
  `IsUniformThreePointWalk`), and unique iterative evolution from initial spatial data
  (`modifiedRandomWalkEvolution`, `existsUnique_isModifiedRandomWalk`).
- [`Papers/arxiv_2503_21299/ContinuumLimit.lean`](Papers/arxiv_2503_21299/ContinuumLimit.lean):
  Markov kernel expectation representation via `ProbabilityTheory.lazyWalkStepMeasure (2 * p)`,
  one-step and all-time nonnegativity and strict positivity preservation with sharp interval
  characterization `0 ≤ p ≤ 1 / 2` (`forall_modifiedRandomWalkStep_nonneg_iff`), second-order
  Taylor/Peano central-difference and forward-Euler limits (`tendsto_centralSecondDiff_div_sq`,
  `tendsto_forwardDiff_div`), and the diffusive continuum limit `u_t = D u_{xx}`
  (`partialT_eq_mul_partialXX_of_continuumLimit`, `exists_continuumLimit_standardHeat_witness`).
- [`Papers/arxiv_2503_21299/MicroscopicLimits.lean`](Papers/arxiv_2503_21299/MicroscopicLimits.lean):
  Complete derivation of microscopic discrete equations for all four discretizations in Section 4:
  1. **Standard heat PDE (`u_t = D u_{xx}`, Section 4.1)**: forward-Euler/central scheme
     (`forwardCentralHeatScheme`), equivalence with `modifiedRandomWalkStep p` for
     `p = (Δt * D) / (Δx)^2`, CFL positivity window `0 < Δt ≤ (Δx)^2 / (2 D)`, specialization
     `(Δx)^2 / (2 Δt) = D` to `IsStandardRandomWalk`, and bidirectional MIL ↔ MAL consistency
     (`standardHeat_bidirectional_mil_mal`).
  2. **Maxwell-Cattaneo model (`τ u_{tt} + u_t = D u_{xx}`, Section 4.2)**: central-time,
     backward-Euler, and DuFort-Frankel discretization (`maxwellCattaneoDuFortFrankelScheme`),
     collected normal-form identity, unique elimination of `u_m^k` and `u_m^{k-1}` iff `Δt = 2 τ`
     and `(Δx)^2 = 4 D τ`, reduction to `IsStandardRandomWalk`, exact diffusive identity
     `(Δx)^2 / (2 Δt) = D` without limits, and characteristic length scale `L = √(τ D)`.
  3. **DuFort-Frankel standard heat discretization (Section 4.3)**: central-time /
     DuFort-Frankel scheme (`standardHeatDuFortFrankelScheme`) and reduction to
     `IsStandardRandomWalk` when `2 (Δt) D / (Δx)^2 = 1`.
  4. **Symmetry-derived heat PDE (`u_t = D u_{xx} + (τ D) u_{txx}`, Section 4.4)**: nonstandard
     spatial-average forward time difference (`nonstandardAvgForwardTimeDiff`), central spatial
     second difference, and forward-Euler / central-space mixed third difference
     (`symmetryHeatNSFDMethod`), unique coefficient elimination iff `(3 τ D) / (Δx)^2 = 1` and
     `Δt = 2 τ`, and reduction to `IsUniformThreePointWalk` (`IsModifiedRandomWalk (1 / 3)`) with
     `Δx = √(3 τ D)`.
- [`Papers/arxiv_2503_21299/OscillatorChain.lean`](Papers/arxiv_2503_21299/OscillatorChain.lean):
  Semi-discrete spatial sampling (`semiDiscreteSample`), spatial consistency of the semi-discrete
  wave ODE (`IsSemiDiscreteWave`), equivalence with the infinite coupled harmonic oscillator chain
  `M d^2 u_m / dt^2 = k ((u_{m+1} - u_m) - (u_m - u_{m-1}))` at spring constant `k = M c^2 / (Δx)^2`
  (`IsHarmonicOscillatorChain`), forward continuum limit back to `IsWaveSolution c`, exact
  normal-mode wave solutions with dispersion relation `ω^2 = (4 k / M) sin^2(κ / 2)`, and the
  unified bidirectional MIL ↔ MAL synthesis (`bidirectional_mil_mal_heat_and_wave`).

## Source Notes

Three minor typographical discrepancies in displayed equations of `maina.tex`
(Eqs. `(4.1)`, `(4.22)`, and `(5.4)`) are documented with compiling Lean witnesses in
`## Formalization Notes`.
