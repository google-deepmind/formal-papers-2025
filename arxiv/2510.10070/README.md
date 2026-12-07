# An Efficient Spectral Poisson Solver for the NIRVANA-III Code (`arXiv:2510.10070v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical derivations, Green's functions, regularized Fourier kernels, and exact test solutions in S. Rendon Restrepo and O. Gressel, *"An efficient spectral Poisson solver for the nirvana-III code: the shearing-box case with vertical vacuum boundary conditions"*, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *An efficient spectral Poisson solver for the nirvana-III code: the shearing-box case with vertical vacuum boundary conditions*
- **Author(s)**: S. Rendon Restrepo, O. Gressel
- **Copyright**: Copyright © 2025 S. Rendon Restrepo, O. Gressel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.10070 (`arXiv:2510.10070v2`); DOI: https://doi.org/10.1051/0004-6361/202557659; A&A 706, A65 (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all analytical derivations, differential-equation identities, boundary-condition verifications, Fourier integrals, and exact benchmark solutions in Sections 1–3 and Appendix A of `aa57659-25.tex` (`arXiv:2510.10070v2`), under standard Lean axioms. Empirical grid-convergence plots (Section 3.3) and distributed-memory MPI weak-scaling measurements on the Romeo HPC cluster (Section 4) are computational benchmarks rather than mathematical theorems and are outside the mathematical scope.

## Modules

- `Papers/arxiv_2510_10070.lean`: Public umbrella re-exporting all formalization modules.
- `Papers/arxiv_2510_10070/Defs.lean`: Differential operators (`deriv2`, `laplacian3D`, `shearedLaplacian3D`), shearing-box coordinate and wave-vector transformations, periodicity predicates and 3D box Fourier coefficients, SASHA volume averages and potentials, 1D and screened Helmholtz Green's functions, rectangular truncation, Fourier kernel formulas, analytic Gaussian test profiles, error norms, and Jeans instability definitions.
- `Papers/arxiv_2510_10070/ShearingBoxAndSasha.lean`: Spectral Poisson equation in Fourier space, shearing-box azimuthal offset bounds and periodicity, mutual inverse transformations, phase invariance, range bounds on `k_x(t)`, equivalence between shear-periodicity and horizontal `(L_x, L_y)`-periodicity, sheared-coordinate Laplacian chain rule and plane-wave symbol, periodic divergence consistency, and the SASHA background Laplacian, center-of-mass symmetry, zero-mean consistency, superposition theorem, and non-degeneracy witnesses (Sections 1, 2.1–2.2, Eqs. (1)–(6)).
- `Papers/arxiv_2510_10070/GreensFunction.lean`: 1D free-space Poisson Green's function ODE, constant exterior acceleration and far-field force antisymmetry, parabolic constant-slab equivalence, screened 1D Helmholtz Green's function ODE and exponential decay at infinity, and VGF rectangular truncation invariance on `[-L_z/2, L_z/2]` (Section 2.3, Eqs. (7)–(12)).
- `Papers/arxiv_2510_10070/FourierGreensFunction.lean`: Evenness, compact support, and cosine reduction of the truncated Green's function, closed-form evaluation of `𝒢̂^L(k, k_z)` across `(k, k_z) = (0, 0)`, `k = 0, k_z ≠ 0`, and `k ≠ 0`, continuity across the removable `(0, 0)` singularity, divergence as `k → 0⁺` for nonzero `sin(k_z L)`, vertical Fourier convolution identity, and inverse Fourier transform recovery (Section 2.3, Eqs. (12)–(15), Appendix A Eqs. (A.1)–(A.4)).
- `Papers/arxiv_2510_10070/GaussianTest1D.lean`: Exact 1D shifted Gaussian analytic potential solution, interior 1D Poisson equation, global vacuum extension with `C¹` boundary matching at `z = ±L_z/2`, far-field force antisymmetry, and exact 1D Green's function convolution equivalence (Section 3.1, Eqs. (16)–(18)).
- `Papers/arxiv_2510_10070/GaussianTest3D.lean`: Exact 3D mixed-boundary Gaussian analytic potential solution, mode ODEs, interior 3D Poisson equation, Robin/DtN vacuum boundary conditions at `z = ±L_z/2`, global vacuum extension with `C¹` boundary matching and vertical decay at infinity, and exact screened Helmholtz convolution equivalence (Section 3.2, Eqs. (20)–(22)).
- `Papers/arxiv_2510_10070/JeansInstability.lean`: Pointwise and normalized discrete `L₂` relative error norm properties, Jeans instability linearized PDE, dispersion relations, oscillatory period `T_osc`, gravitational collapse timescale `T_coll`, `cosh 1` growth criterion, and non-degenerate regime witnesses (Sections 3.1, 3.3–3.4, Eqs. (19), (23)–(25)).

## Formalization Notes

None.
