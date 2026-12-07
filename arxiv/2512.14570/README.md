# Formalization of `arXiv:2512.14570v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Zhaonan Dong and Tanvi Wadhawan, *A note on the constants in inverse trace inequalities for polynomials orthogonal to lower-order subspaces* (`arXiv:2512.14570v2`, `Inverse_estimate.tex`).

## Scope

All compiled definitions, theorems, and remarks in `Inverse_estimate.tex` (Section 1 Theorem 1.1, Section 2 Notation, Section 3 2D triangle derivation, Section 4 $d$-simplex derivation and Remark 4.1, as well as the commented-out 1D interval and 3D tetrahedron sections in the TeX source) are proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external `megatheorem` axioms. All results are formalized on canonical Mathlib and PaperLib carriers (`Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d`, `Module.polyFunSubmodule`, `FiniteElement.simplexFace`, `Polynomial.jacobiPoly`, `MeasureTheory.Lp ℝ 2`, and Hausdorff measure `μHE[d - 1]`).

## Statement Correspondence

| Paper Item (`Inverse_estimate.tex`) | Lean 4 Declaration (`namespace Papers.arxiv_2512_14570`) |
|---|---|
| Section 2 (Preliminaries and notation): $\mathbb{P}_n(T)$, $\Pi_T^n$ ($\Pi_T^{-1} := 0$) | `polySubspace`, `polySubspace1D`, `l2ProjSimplex`, `l2ProjIcc` (`Defs.lean`) |
| Section 1, Theorem 1.1 (Inverse trace inequality for polynomials orthogonal to lower-order subspaces) | `main_inverse_trace_inequality`, `main_inverse_trace_inequality_faceOpposite` (`MainTheorems.lean`) |
| Section 1 & Section 4, Remark 4.1 (Warburton–Hesthaven constant comparison & $n = -1$ case) | `inverseTraceConst_lt_warburtonHesthaven`, `inverseTraceConst_neg_one`, `main_inverse_trace_inequality_neg_one` (`MainTheorems.lean`) |
| Section 3 (2D triangle derivation, $d = 2$ case of Theorem 1.1) | `triangle_inverse_trace_inequality` (`Triangle.lean`) |
| Section 4 (General $d$-simplex derivation of Theorem 1.1) | `d_simplex_inverse_trace_inequality`, `simplex_inverse_trace_inequality` (`MainTheorems.lean`, `SimplexBasis.lean`) |
| Commented-out 1D & 3D TeX sections (1D interval and 3D tetrahedron specializations of Theorem 1.1) | `interval_inverse_trace_inequality`, `interval_inverse_trace_inequality_right`, `interval_inverse_trace_sharp` (`Interval.lean`); `tetrahedron_inverse_trace_inequality` (`Tetrahedron.lean`) |
| Exact sharpness & non-vacuity witnesses | `main_inverse_trace_sharp`, `simplex_inverse_trace_sharp`, `nonvacuous_witness_1d_2d_3d` (`SimplexBasis.lean`, `MainTheorems.lean`) |

## Module Structure

- `Papers/arxiv_2512_14570.lean`: umbrella export module.
- `Papers/arxiv_2512_14570/Defs.lean`: polynomial subspaces indexed by `ℤ`, $L^2$-orthogonal projections on simplices and intervals, geometric bridges (`simplexFace`, `faceOpposite`, `simplexAltitude`, `height`, `volume`), normalized Jacobi polynomials `weightedJacobiPoly` and `unitJacobiPoly`, and algebraic summation/rank-one quadratic form bounds.
- `Papers/arxiv_2512_14570/Interval.lean`: 1D specialization (commented-out 1D section in `Inverse_estimate.tex`; 1D Legendre orthonormal basis on $[-1, 1]$, rank-one face mass matrix, spectral radius, scaling to $[a, b]$, right endpoint, and sharpness).
- `Papers/arxiv_2512_14570/Triangle.lean`: Section 3 (2D reference triangle, 2D Duffy mapping, 2D Proriol–Koornwinder–Dubiner orthonormal basis, block-diagonal face mass matrix, rank-one blocks, and scaling to arbitrary triangles).
- `Papers/arxiv_2512_14570/Tetrahedron.lean`: 3D specialization (commented-out 3D section in `Inverse_estimate.tex`; 3D reference tetrahedron, 3D Duffy mapping, 3D Dubiner orthonormal basis, block-diagonal face mass matrix, rank-one blocks, and scaling to arbitrary tetrahedra).
- `Papers/arxiv_2512_14570/SimplexBasis.lean`: Section 4 (general $d$-simplex recursive PKD/Dubiner orthonormal basis on `FiniteElement.refSimplex d`, cone and face integral formulas, reference inverse trace inequality, affine transfer to arbitrary $d$-simplices, and exact sharpness).
- `Papers/arxiv_2512_14570/MainTheorems.lean`: Theorem 1.1, Section 4 $d$-simplex assembly, Remark 4.1 Warburton–Hesthaven comparison, and sharpness/non-vacuity witnesses.

## Formalization Notes

None.

## Source & Attribution

- **Title**: *A Note on the Constants in Inverse Trace Inequalities for Polynomials Orthogonal to Lower-Order Subspaces*
- **Author(s)**: Zhaonan Dong, Tanvi Wadhawan
- **Copyright**: Copyright © 2026 Zhaonan Dong, Tanvi Wadhawan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.14570 (`arXiv:2512.14570v2`); DOI: https://doi.org/10.1007/s10915-026-03422-5; Journal of Scientific Computing
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
