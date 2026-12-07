# Efficient Krylov Methods for Linear Response in Plane-Wave Electronic Structure Calculations

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, propositions, theorems, and
analytical scaling results of Michael F. Herbst and Bonan Sun, *Efficient Krylov Methods for Linear
Response in Plane-Wave Electronic Structure Calculations* (`arXiv:2505.02319`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Paper: Michael F. Herbst and Bonan Sun, *Efficient Krylov Methods for Linear Response in Plane-Wave Electronic Structure Calculations*, `arXiv:2505.02319` (DOI: `10.1137/25m1759033`).

None.

## Source & Attribution

- **Title**: *Efficient Krylov Methods for Linear Response in Plane-Wave Electronic Structure Calculations*
- **Author(s)**: Michael F. Herbst, Bonan Sun
- **Copyright**: Copyright © 2026 Michael F. Herbst, Bonan Sun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.02319 (`arXiv:2505.02319v2`); DOI: https://doi.org/10.1137/25m1759033; SIAM Journal on Scientific Computing
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers the mathematical analysis in Sections 2–4 and Supplementary Appendices
A–F of `arXiv:2505.02319` inside `namespace Papers.arxiv_2505_02319`, together with the reusable
general-matrix adaptive inexact GMRES theory in
`PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.InexactGMRES`:

- **Empirical benchmark figures and tables**: Section 4 and Appendix E report numerical DFTK
  experiments on aluminium supercells (`ℓ = 1, 3, 5, 10`), the half-metal Heusler alloy `Fe₂MnAl`,
  and bulk silicon; the mathematical Brillouin-zone `k`-point Dyson formulation (`eq:bzdensity`,
  `eq:bzchi0`, Appendix F) and logarithmic solver efficiency metrics (`η`, `η_rel`) from Section 4
  are formalized, whereas empirical residual, CG iteration-count, and efficiency tables/plots are
  numerical measurements rather than theorem statements.

## Module Structure

| Module | Mathematical Contents |
|:--- |:--- |
| `PaperLib/NumericalAnalysis/LinearAlgebra/Krylov/InexactGMRES.lean` | General inexact Arnoldi relation `A V_m + F_m = V_{m+1} H_m`, true-vs-estimated GMRES residual decomposition, Moore–Penrose pseudoinverse spectral norm `‖M⁺‖₂ = σ_min⁺(M)⁻¹`, prefix Hessenberg coefficient bound `|y_i| ≤ ‖r̃_{i-1}‖ / σ_m(H_m)`, adaptive inexact GMRES accuracy theorem, and singular-value safeguard / restart bounds. |
| `Papers/arxiv_2505_02319/PlaneWaveDiscretization.lean` | Bravais/reciprocal lattice duality `Bᵀ A = 2π I`, nonzero reciprocal-vector norm lower bound `2π / L`, spherical and cubic Fourier cutoff sets `G^○ ⊆ G^□`, Fermi–Dirac smearing and charge-conserving occupation shifts, zero-padded plane-wave transforms `F` and `F⁻¹`, projectors `P` and `Q`, sharp orbital `(2, ∞)` row-norm bounds `√(N_occ / |Ω|) ≤ ‖F⁻¹ Φ‖_{2,∞} ≤ √(N_G / |Ω|)`, and real-part `√2` comparison. |
| `Papers/arxiv_2505_02319/SternheimerOperator.lean` | Discretized Kohn–Sham density, minimal-gauge occupied response `δφ_{P,n}`, projected Sternheimer operator `S_n = Q (H_ρ - ε_n) Q`, spectral Moore–Penrose pseudoinverse `‖S_n⁺‖₂ = (ε_{N_occ+1} - ε_n)⁻¹`, unique solvability on `range(Q)`, Krylov subspace invariance in `range(Q)`, and Sternheimer residual-to-error bound. |
| `Papers/arxiv_2505_02319/SternheimerError.lean` | Independent-particle susceptibility `χ_0`, dielectric adjoint `E = I - χ_0 K`, rescaled matrix-free inexact evaluation `E_tilde v`, Hadamard-product matvec perturbation bound (`lem:cgtol_E`), and periodic-crystal Brillouin-zone `k`-point susceptibility and matvec error bound (`eq:kchi0`, Appendix F). |
| `Papers/arxiv_2505_02319/KerkerPreconditioning.lean` | Charge-conserving discrete Kerker preconditioner `T` (`eq:kerker`), Hermitian positive definiteness, constant-mode preservation, spectrum maximum and unit norm `‖T‖₂ = 1` (`lem:kerker_properties`), real-space Hartree Coulomb kernel `O(ℓ²)` supercell growth, and uniform `4π / α²` Kerker screening. |
| `Papers/arxiv_2505_02319/AdaptiveDysonSolver.lean` | Orbital-wise Sternheimer conjugate-gradient tolerance prefactor `C_{i,n}` (`eqn:bound_prefactor`), Dyson true-residual bound (`lem:inexact_residual_norm`), adaptive inexact GMRES convergence for the Dyson equation (`thm:inexact_gmres_dyson`), and singular-value safeguards / overestimate restarts (`alg:inexact_gmres`). |
| `Papers/arxiv_2505_02319/PreconditionedCrystalDyson.lean` | Preservation of the unpreconditioned inner CG tolerance recipe on the Kerker-preconditioned Dyson equation `T E δρ = T δρ_0` (`eq:precond_dyson`), Brillouin-zone `k`-point adaptive Dyson solver (`supp:perfect_crystals`), and joint 3D plane-wave DFT, Hartree, Kerker, Fermi–Dirac, and Dyson verification (`dyson_kerker_plane_wave_joint_nonvacuous`). |
| `Papers/arxiv_2505_02319/PracticalStrategies.lean` | Practical adaptive (`grt`, `bal`, `agr`) and static (`D10`, `D100`, `D10n`) tolerance strategies (`tab:strategies`, `tab:strategies_k`), static-tolerance residual stagnation, gap-free Schur-complement error analysis (`supp:approx_gap`), `O(1 / √ℓ)` supercell prefactor scaling vs `O(√ℓ)` divergence of `agr` (`rmk:scaling`), superlinear inner-CG iteration decay (`rmk:superlinear_convergence`), and solver efficiency metrics `η` and `η_rel`. |
