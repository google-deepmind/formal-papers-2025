# Effective Approximations for Hartree–Fock Exchange Potential

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Fei Xu, *Effective approximations for Hartree–Fock exchange potential* (`arXiv:2509.00733v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Effective approximations for Hartree-Fock exchange potential*
- **Author(s)**: Fei Xu
- **Copyright**: Copyright © 2025 Fei Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.00733 (`arXiv:2509.00733v1`); arXiv physics.chem-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2509_00733.lean`: Root export module re-exporting all formalization modules.
- `Papers/arxiv_2509_00733/Defs.lean`: Finite-rank density operators `P[φ]`, occupied exchange actions `w_l = V_x φ_l`, exchange Gram matrix `M_{ij} = ⟪V_x φ_i, φ_j⟫`, `2N_e × 2N_e` Hermitian block matrix parameterization `canonicalBlockMatrix M A₁₁`, rank-`≤ 2N_e` approximate exchange operators `approxExchangeOp`, and spatial potential/kernel integrals (`spatialDensity`, `spatialDensityMatrix`, `hartreePotential`, `fockExchangeIntegral`, `approxExchangeKernel`).
- `Papers/arxiv_2509_00733/ApproxExchange.lean`: Self-adjointness of `approxExchangeOp` and conjugate symmetry of `approxExchangeKernel` for Hermitian `A`; occupied-orbital consistency reduction and necessity converse under linear independence; the generalized approximate Fock exchange theorem (`generalized_approxExchange_hermitian_and_consistent`) for any Hermitian parameter matrix `A₁₁`; PBE0 hybrid-functional `1/4` exchange scaling and energy preservation (Remark 2.1); and the four special parameter choices (`A₁₁ = 0`, `A₁₁ = I`, invertible `A₁₁ = M⁻¹`, and spectral pseudoinverse `A₁₁ = Uᴴ Λ⁺ U`, Remark 2.2).
- `Papers/arxiv_2509_00733/NestedSCF.lean`: Linearized Hartree–Fock eigenvalue equations, nonlinear self-consistent Hartree–Fock stationarity, and proof that any converged fixed point of the two-level nested SCF scheme (Algorithm 1) reproduces an exact Hartree–Fock eigen-family and exchange energy (`nestedSCFFixedPoint_isExactHFSolution`), together with spatial kernel integration (`approxExchangeIntegral_eq_sum_inner`) and a non-degenerate `ℂ³` singular-Gram instantiation (`nondegenerate_singular_exchange_witness`).

## Scope

All mathematical definitions, operator identities, symmetry and consistency proofs, special cases, and self-consistent field fixed-point equivalences in Sections 2.1–2.3 of `arXiv:2509.00733v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 3 of the preprint consists solely of numerical benchmark calculations on the molecules `HLi`, `C2H6`, `C6H6`, and `C6H12O6`.
