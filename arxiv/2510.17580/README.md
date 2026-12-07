# Numerical Error Analysis of the Poisson Equation under RHS Inaccuracies in Particle-in-Cell Simulations (`arXiv:2510.17580v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the embedded finite-difference error analysis, particle-in-cell (PIC) cloud-in-cell right-hand-side (RHS) sampling properties, truncation-error asymptotics, scheme comparisons, and RHS calibration theorems from `arXiv:2510.17580v2`.

## Formalization Notes

All mathematical formulas and analytical derivations in `KaiZhang_MainTEXT.tex` (`arXiv:2510.17580v2`) are consistent as stated; the formalization accounts for two minor sign/orientation conventions in the prose:

1. **1D boundary coordinate sign convention (`KaiZhang_MainTEXT.tex`, Section 3.1, line 297)**:
   The text orders the grid points as $a = x_0 < x_L < x_1 < \dots < x_{N-1} < x_R < b = x_N$ with $\theta_L, \theta_R \in (0, 1)$ and $\Delta_x > 0$, while writing $x_L - x_1 = \theta_L \Delta_x$ and $x_{N-1} - x_R = \theta_R \Delta_x$ in prose. Throughout the subsequent flux definitions and Taylor expansions (Eqs. (16)–(17), (24)–(25), and Sections 3.1.1–3.1.2), the positive distances $x_1 - x_L = \theta_L \Delta_x$ and $x_R - x_{N-1} = \theta_R \Delta_x$ are used; the formalization adopts this consistent positive-distance convention.
2. **Level-set sign orientation in 3D benchmark (`KaiZhang_MainTEXT.tex`, Section 4, item 3, line 571)**:
   In Section 2.2 (line 254), $\Omega(\vec{x}) \ge 0$ denotes the interior computational domain, whereas in Section 4 item 3 (line 571), the signed distance $\Omega(x, y, z) = \sqrt{(x - 0.5)^2 + (y - 0.5)^2 + (z - 0.5)^2} - 0.3$ uses $\Omega < 0$ for the interior sphere. This is purely a sign choice for the level-set function in Test Case 3.

## Source & Attribution

- **Title**: *Numerical Error Analysis of the Poisson Equation under RHS Inaccuracies in Particle-in-Cell Simulations*
- **Author(s)**: Kai Zhang, Xiao Tao, Weizong Wang, Bijiao He
- **Copyright**: Copyright © 2025 Kai Zhang, Xiao Tao, Weizong Wang, Bijiao He (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.17580 (`arXiv:2510.17580v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions and theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms, inside `namespace Papers.arxiv_2510_17580`.

- **Formalized analytical content**:
  - Standard five-point Cartesian Laplacian, Collatz linear ghost-node extrapolation, and Shortley–Weller quadratic ghost-node extrapolation (`Defs.lean`).
  - Arbitrary-dimensional subcell-center PIC cloud-in-cell RHS sampling, partition-of-unity weight normalization, strict bounds `0 < δ̄ < 1` at cut boundary nodes, closed-form 1D continuum deposition integral `δ̄(θ) = -θ²/2 + θ + 1/2`, `O(Δ)` convergence `|δ_i - δ̄(θ)| ≤ C Δ` for Lipschitz and `C¹` sources, and exact/Lipschitz accuracy of the calibrated RHS `b̃ = b̄ / δ̄` (`RhsSampling.lean`).
  - Quantitative Lagrange remainder bounds and `=O[𝓝[≠] 0]` asymptotic Taylor truncation expansions for 1D interior (`O(Δx²)`) and linear/quadratic boundary stencils with and without PIC RHS inaccuracies (`Truncation1D.lean`).
  - Conservative half-grid flux formulation `(L ξ)_i = τ_i = (H_{i+1/2} - H_{i-1/2}) / Δx`, symmetry and negative definiteness of the linear embedded operator (`-L` SPD), telescoping identity, and exact closed-form Green's-function solution formulas (and uniqueness) for both 1D linear and quadratic schemes (`ErrorAnalysis1D.lean`).
  - Isolated left/right boundary error components, sign opposition between boundary truncation errors and boundary numerical errors, Green's-kernel representation of the interior error integral and additive decomposition `ξ_i = ξ_i^L + ξ_i^R + ξ_i^{in}`, critical-angle extremizers (`θ = 1/2`, `θ = 2/3`, `θ = (√17 - 1)/8`), truncation and boundary-error crossover thresholds (`θ = 1/2` and `θ = √2 - 1`), first-order truncation upgrade under the special RHS weight `((1 + θ)/2) b_i`, and trapped two-sided boundary node stability (`Comparison1D.lean`).
  - Two-dimensional near-boundary Taylor truncation expansions (`O(Δ²)`, `O(1)`, `O(Δ)`, and `O(1)` quadratic degradation), exact piecewise-polynomial evaluation of the 2D straight-line interface level-set integral `δ̄(θ_x, θ_y)`, uniform dominance of the RHS-affected linear scheme over the RHS-affected quadratic scheme across `(0, 1)²`, bulk improvement on `(0, 9/10]²` versus the narrow degradation band near `(1, 1)`, and exact PDE/Laplacian verification for the 1D, 2D, and 3D analytical benchmark problems (`ErrorAnalysis2D.lean`).
- **Numerical floating-point experiments**: Empirical finite-grid solver runs, contour figures, and floating-point tables in Section 4 (`Tables 1–5`, `Figures 4–18`) are computational experiments rather than mathematical theorems; their underlying analytical test functions, truncation coefficients, calibration formulas, and trapped-node instability mechanism are formalized above.

## Module Map

- `Papers/arxiv_2510_17580.lean`: Root barrel importing all submodules.
- `Papers/arxiv_2510_17580/Defs.lean`: Stencil operators, ghost-node extrapolations, PIC subcell sampling, 1D/2D RHS ratios, Green's-function formulas, and analytical test functions (Section 2, Section 3, Section 4).
- `Papers/arxiv_2510_17580/RhsSampling.lean`: Subcell weight normalization, bounds on `δ̄`, 1D integral ratio `δ̄(θ)`, `O(Δ)` convergence, and `b̃ = b̄ / δ̄` calibration accuracy (Section 2.2, Section 4.1, Section 4.2.2).
- `Papers/arxiv_2510_17580/Truncation1D.lean`: Quantitative Lagrange remainder bounds and `=O[𝓝[≠] 0]` Taylor truncation expansions in 1D (Section 3.1).
- `Papers/arxiv_2510_17580/ErrorAnalysis1D.lean`: Discrete flux conservation, symmetry/SPD of `-L`, telescoping identity, and exact Green's-function solution formulas (Section 2.1, Section 3.1).
- `Papers/arxiv_2510_17580/Comparison1D.lean`: Boundary error isolations, sign opposition, interior Green's integral, additive decomposition, critical angles, crossover thresholds, special weight, and trapped-node analysis (Section 3.1, Section 4.2.2, Section 5).
- `Papers/arxiv_2510_17580/ErrorAnalysis2D.lean`: 2D truncation expansions, 2D planar-interface integral comparisons, and 1D/2D/3D analytical benchmark identities (Section 3.2, Section 4).
- `## Formalization Notes`: Formalization notes on source sign conventions.
