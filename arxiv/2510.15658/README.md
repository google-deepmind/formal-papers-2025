# Synchronization of nonlinearly coupled Stuart-Landau oscillators on networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following discrepancies in `CarlettiEtAl.tex` (`arXiv:2510.15658v1`)
were identified and repaired during formalization:

1. **Row-sum vs. column-sum Laplacian balance on directed networks (Section 2, lines 82, 89, 91)**:
   Defining `Δ = A - D` with out-degree diagonal `D_{kk} = ∑_j A_{jk}` yields vanishing column sums
   `∑_j Δ_{jk} = 0`, whereas invariance of the synchronous limit-cycle trajectory `W_j(t) = W_LC(t)`
   in Eq. (2) (and the zero uniform eigenvalue `Λ^{(1)} = 0`) requires vanishing
   row sums `∑_k Δ_{jk} = 0` (balanced in- and out-degrees, automatic for symmetric networks).
   - *Formalization*: `Papers.arxiv_2510_15658.synchronous_isCoupledSLSolution_iff` establishes
     necessity and sufficiency of `∀ j, ∑ k, Δ j k = 0` when `μ ≠ 0`, and `directedTwoNodeAdj`
     exhibits a 2-node directed network whose column sums vanish while row `0` sums to `1`.

2. **Trace-sign hypothesis in the polynomial instability criterion and Remark 1 (Section 3.1, Eq. (13), lines 258–262, and Remark 1, line 277)**:
   - For the complex `2 × 2` Jacobian `J_α`, `S_2(Λ_Re) < Λ_Im^2 S_1(Λ_Re)` is equivalent to
     `λ(Λ^{(α)}) > 0` in the left-half-plane trace regime `(tr J_α)_Re ≤ 0` (with
     `(tr J_α)_Im^2 + 4 (det J_α)_Re ≥ 0`); if `(tr J_α)_Re > 0`, at least one eigenvalue has
     strictly positive real part regardless of `S_1, S_2`.
   - Along the real Laplacian axis (`Λ_Im = 0`, `x = -Λ_Re > 0`), `γ < 0` guarantees `λ(x) < 0` for
     all `x > 0` under a trace-dissipativity assumption such as `μ_Re ≥ 0`; without it, `γ < 0` can
     coexist with `μ_Re < 0` and yield `λ(x) > 0`.
   - *Formalization*: `dispersionRelation_pos_iff` and
     `dispersionRelation_pos_iff_of_trace_re_nonpos` state both the unconditional and
     trace-constrained equivalences; `realDispersionRelation_neg_of_gamma_neg_of_muRe_nonneg` proves
     stability for `μ_Re ≥ 0`, while `errata_remark1_gamma_neg_positive_growth` gives the explicit
     counterexample `σ = 1`, `β = 1 + 10i`, `μ = -1 + i`, `a = 1`, `x = 2` (`γ = -18 < 0`,
     `x_2 = -9 < 0`, yet `λ(2) = 1 > 0`).

3. **Exponent index and mode dependence in stroboscopic iterates for `a = b` (Section 3.2, lines 492, 503–518)**:
   - In the `(2, 1)` entry of the `k`-th stroboscopic monodromy power `C_α^k`, the partial geometric
     sum `∑_{m=0}^{k-1} e^{-2 σ_Re m T}` equals `(1 - e^{-2 σ_Re k T}) / (1 - e^{-2 σ_Re T})`
     rather than `(1 - e^{-2 σ_Re (k + 1) T}) / (1 - e^{-2 σ_Re T})` (which disagrees at `k = 1`).
     The `k → ∞` limit in Eq. (22) for `σ_Re T > 0` is unaffected.
   - In lines 503–518, the phase-integral coefficient `Θ(T) = Θ_α(T)` depends on the mode
     eigenvalue `Λ^{(α)}` and factors out of the eigenvector sum only when `Θ_α(T)` is independent
     of `α`.
   - *Formalization*: `monodromyMatrix_pow_eq_exponent` and `tendsto_stroboscopic_phase_locking`.

4. **Jacobi–Anger `sin(z sin θ)` identity and `k = 1` harmonic-balance variable index (Section 4, Eq. (23) line 542, and Eq. (38) line 739)**:
   - Line 542 prints `sin(z sin θ) = 2 ∑_{n ≥ 1} (-1)^n J_{2n-1}(z) cos[(2n - 1) θ]` instead of
     `sin(z sin θ) = 2 ∑_{n ≥ 1} J_{2n-1}(z) sin[(2n - 1) θ]`.
   - In the first equation of Eq. (38) (line 739), `cos(2 A_0 + arg B_1)` appears as a
     typographical index slip for `cos(2 A_1 + arg B_1)`.
   - *Formalization*: `hasSum_sin_mul_sin`, `errata_jacobiAnger_sin_sin_counterexample` (evaluating at
     `z = θ = π/2`), and `HarmonicBalanceOne`.

## Source & Attribution

- **Title**: *Synchronization of nonlinearly coupled Stuart-Landau oscillators on networks*
- **Author(s)**: Wilfried Segnou, Riccardo Muolo, Marie Dorchain, Hiroya Nakao, Timoteo Carletti
- **Copyright**: Copyright © 2025 Wilfried Segnou, Riccardo Muolo, Marie Dorchain, Hiroya Nakao, Timoteo Carletti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.15658 (`arXiv:2510.15658v1`); DOI: https://doi.org/10.1098/rspa.2025.0907; arXiv nlin.PS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This Lean 4 formalization covers the mathematical definitions, linear stability analysis, Floquet
reductions, and Jacobi–Anger harmonic-balance derivations in Sections 2–4 of Segnou et al.
(`arXiv:2510.15658v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). Numerical ODE integration plots and finite random-graph simulations in Figures 1–7
are illustrative numerical experiments and are not formalized as theorem statements.

## Module Map

- `Papers/arxiv-2510.15658.lean`: root umbrella importing all formalization modules.
- `Papers/arxiv-2510.15658/Model.lean`: network Laplacian `Δ = A - D`, isolated supercritical
  Stuart–Landau limit cycle `W_LC(t)`, synchronous manifold invariance criterion, first-order
  polar perturbation linearization, and eigenmode decoupling onto `2 × 2` mode Jacobians `J_α(t)`.
- `Papers/arxiv-2510.15658/Resonant.lean`: autonomous resonant analysis (`a = b + 1`), auxiliary
  invariants `(φ, γ, ε)`, complex quadratic eigenvalue formula, quartic/quadratic polynomial
  instability criterion `S_2(Λ_Re) < Λ_Im^2 S_1(Λ_Re)`, real-eigenvalue dispersion curve `λ(x)`,
  and non-monotone threshold minimum `â = (1 - 1 / log |W_LC|) / 2` for `|W_LC| < 1`.
- `Papers/arxiv-2510.15658/NonResonantExact.lean`: non-autonomous Floquet propagator `M_α(t)` and
  monodromy matrix `C_α = M_α(T)`, Bloch–Floquet multiplier characterization, and closed-form
  triangular monodromy matrix, Floquet exponents `{-2 σ_Re, 0}`, `k`-period iterates `C_α^k`, and
  stroboscopic phase-locking limit for `a = b`.
- `Papers/arxiv-2510.15658/FloquetApprox.lean`: real trigonometric Jacobi–Anger Bessel-function
  expansions, polar-coordinate ODE transformation for `b = 0`, Fourier–Bessel series of `cos(2φ)`
  and `sin(2φ)` along the `k`-th harmonic ansatz, and `k = 0, 1` harmonic-balance systems and
  period-averaged radial growth exponents `Σ_0(Λ)` and `Σ_1(Λ)`.
