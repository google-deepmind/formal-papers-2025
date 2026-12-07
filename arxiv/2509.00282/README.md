# Novel Distributional Laplacians and a Coulomb-Gauge Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of V. Hnizdo and G. Vaman, *Novel distributional Laplacians and a Coulomb-gauge problem* (`arXiv:2509.00282v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Novel distributional Laplacians and a Coulomb-gauge problem*
- **Author(s)**: V. Hnizdo, G. Vaman
- **Copyright**: Copyright © 2025 V. Hnizdo, G. Vaman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.00282 (`arXiv:2509.00282v1`); arXiv physics.class-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization establishes all compiled identities, regularization limits, Bessel-function integral evaluations, and electromagnetic gauge-transformation theorems of `arXiv:2509.00282v1` on `Euclid3` (`EuclideanSpace ℝ (Fin 3)`) and Mathlib's distribution space `𝓓'(⊤, ℝ)` under standard Lean axioms:

1. **Classical cylindrical Laplacians and local integrability** (`ClassicalLaplacian.lean`):
   - Away from the `z`-axis (`s = √(x² + y²) > 0`), `Δ arsinh(a(z - b)/s) = a(1 - a²)(z - b) / [s² + a²(z - b)²]^{3/2}` and `Δ ln(s) = 0`.
   - For `ε ≠ 0`, exact evaluation of `Δ ln[a(z - b) + √(s² + a²(z - b)² + ε²)]` into its smooth source term plus `ε² (B + C)`.
   - Local Lebesgue integrability on `ℝ³` of `ln(s)`, `ln[a(z - b) + √(s² + a²(z - b)²)]`, `arsinh(a(z - b)/s)`, and `arsinhCylSource a b`.

2. **Epsilon-regularization limits** (`EpsilonRegularization.lean`):
   - Exact radial antiderivatives and `ε → 0⁺` limits `lim_{ε→0⁺} ε² ∫₀^S s^{n+1} B ds = 2[1 - sgn(A)] δ_{n0}` and `lim_{ε→0⁺} ε² ∫₀^S s^{n+1} C ds = -[1 - sgn(A)] δ_{n0}` for `A ≠ 0` and `S > 0`.
   - Radial weak limit of the `ε`-regularized Laplacian against `C¹` compactly supported test functions.

3. **Distributional Laplacians in `𝓓'(⊤, ℝ)`** (`DistributionalLaplacian.lean`):
   - `Δ̄ ln(s) = δ(s)/s` (normalized by `∫₀^∞ ds δ(s) = 1` in cylindrical volume `d³r = s ds dφ dz`).
   - Weak convergence as `ε → 0⁺` and exact distributional identity `Δ̄ ln[a(z - b) + √(s² + a²(z - b)²)] = a(1 - a²)(z - b) / [s² + a²(z - b)²]^{3/2} + [1 - sgn(a(z - b))] δ(s)/s` for `a ≠ 0`.
   - Main distributional identity `Δ̄ arsinh(a(z - b)/s) = a(1 - a²)(z - b) / [s² + a²(z - b)²]^{3/2} - sgn(a(z - b)) δ(s)/s` for all `a, b ∈ ℝ`, together with the specialization `Δ̄ arsinh(z/s) = -sgn(z) δ(s)/s`.

4. **Cylindrical Bessel-function integrals and inverse Laplacians** (`BesselIntegrals.lean`):
   - Radial Bessel integral `∫₀^∞ s J₀(k s) / (s² + α²)^{3/2} ds = α⁻¹ e^{-α k}` (`k ≥ 0`, `α > 0`).
   - Piecewise exponential axial integrals `∫_{-∞}^∞ sgn(z' - b) e^{-k|z - z'| - |a(z' - b)|k} dz'` for `a² ≠ 1` and `a = 0`.
   - Hankel–Laplace integral `∫₀^∞ k⁻¹ (1 - e^{-ρ k}) J₀(k s) dk = arsinh(ρ / s)` (`s > 0`, `ρ ≥ 0`).
   - Cancellation of the axis line-delta terms in the cylindrical Bessel inverse-Laplacian representation of `arsinh(a(z - b)/s)`.

5. **Lorenz-to-Coulomb gauge transformation** (`CoulombGauge.lean`):
   - Equivalence of the Coulomb gauge condition `∇ · A_C = 0` with the Poisson equation `Δ χ = (1/c) ∂_t Φ_L` under the Lorenz gauge condition `(1/c) ∂_t Φ_L + ∇ · A_L = 0`.
   - Time derivative `(1/c) ∂_t Φ_L` and Lorenz-gauge verification for the potentials of a point charge moving with constant velocity `v ẑ` (`|v| < c`).
   - Classical and distributional Poisson equations for `χ_C(r, t) = (q / β)[arsinh((z - vt)/s) - arsinh(γ(z - vt)/s)]`, showing exact cancellation of the two `δ(s)/s` terms since `γ > 0`, as well as `∇ · A_C = 0` away from the `z`-axis.
   - Algebraic identity relating `χ_C` to the retarded-position formula of Hnizdo (2004), and vanishing of the apparent extra distributional term `(q / β)[sgn(x) - sgn(x - vt)] (δ(s)/s) Θ(r - ct)` for a charge set suddenly into uniform motion along the `x`-axis (`0 < v < c`, `t > 0`).

## Module Map

- `Papers/arxiv_2509_00282.lean` — Root import module re-exporting all formalization components.
- `Papers/arxiv_2509_00282/Defs.lean` — Cylindrical coordinates, kernels, distributional Laplacian `distLaplacian`, line-delta distribution `cylAxisDelta`, and electromagnetic potentials.
- `Papers/arxiv_2509_00282/ClassicalLaplacian.lean` — `C²` regularity, pointwise classical Laplacians away from `s = 0` and for `ε ≠ 0`, and local Lebesgue integrability on `ℝ³`.
- `Papers/arxiv_2509_00282/EpsilonRegularization.lean` — Appendix antiderivatives, `ε → 0⁺` asymptotic limits, and radial weak-limit theorem.
- `Papers/arxiv_2509_00282/DistributionalLaplacian.lean` — Distributional Laplacians of `ln(s)`, `ln[a(z - b) + √(s² + a²(z - b)²)]`, and `arsinh(a(z - b)/s)`.
- `Papers/arxiv_2509_00282/BesselIntegrals.lean` — Bessel-function radial/Laplace integrals, axial exponential integrals, and cylindrical inverse-Laplacian identities.
- `Papers/arxiv_2509_00282/CoulombGauge.lean` — Lorenz-to-Coulomb gauge transformation, distributional Poisson equation for `χ_C`, Hnizdo (2004) identity, and sudden-motion extra term.
