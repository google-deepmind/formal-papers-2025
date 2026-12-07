# Formalization of *Numerical Schemes for Signature Kernels* (`arXiv:2502.08470v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Numerical Schemes for Signature Kernels*
- **Author(s)**: Thomas Cass, Francesco Piatti, Jeffrey Pei
- **Copyright**: Copyright © 2025 Thomas Cass, Francesco Piatti, Jeffrey Pei (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.08470 (`arXiv:2502.08470v1`); DOI: https://doi.org/10.1137/25m1740681; SIAM Journal on Numerical Analysis (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Overview & Scope

This directory formalizes the mathematical definitions, constructions, lemmas, propositions,
theorems, and corollaries of Cass, Piatti, and Pei (*Numerical Schemes for Signature Kernels*,
`arXiv:2502.08470v1`) in Lean 4 inside `namespace Papers.arxiv_2502_08470`, built on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers.

- **Non-theorem content**: Empirical benchmark figures, runtime tables, and Python/JAX library comparisons in Section 4 and Appendix B are non-theorem experimental results and lie outside the formal theorem scope.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2502_08470.lean` | Umbrella module re-exporting all submodules below. |
| `Papers/arxiv_2502_08470/RiemannKernel.lean` | Entire Riemann kernel $R_C(w, z) = \sum_{n=0}^\infty \frac{(Cwz)^n}{(n!)^2} = I_0(2\sqrt{Cwz})$, smoothness, partial derivatives, mixed PDE, and Remark 3.1 modified Bessel identities. |
| `Papers/arxiv_2502_08470/GoursatBessel.lean` | Riemann–Bessel integral representation `goursatRiemannSol`, Volterra equivalence, uniqueness, and **Theorem 3.1** (`goursat_bessel_solution`). |
| `Papers/arxiv_2502_08470/GoursatDoubleSeries.lean` | Trigonometric integral identity and double-series expansion of the constant-coefficient Goursat solution (**Proposition A.1**). |
| `Papers/arxiv_2502_08470/SignatureKernelPDE.lean` | Path signatures and signature kernels (**Definition 1.1**), **Theorem 1.1** (`signatureKernel_pde`), piecewise-linear integral equation, and the dyadic finite-difference scheme (**Remark 2.1**, **Definition 2.1**). |
| `Papers/arxiv_2502_08470/PowerSeriesPropagator.lean` | One-step power-series boundary propagator (**Propositions 3.1 / A.2**), weighted sequence norm and `WeightedPair` Banach space, **Remark 3.2**, and operator norm bound (**Proposition 3.2**). |
| `Papers/arxiv_2502_08470/GridPropagator.lean` | Multi-step grid coefficient recursion (**Definition 3.1**), endpoint symmetry and exactness (**Remark 3.3**), and multi-step Bessel estimate (**Proposition 3.3**). |
| `Papers/arxiv_2502_08470/PolyApproxScheme.lean` | Sequence truncation operators (**Definitions 3.2–3.3**), polynomial approximation numerical scheme (**Definition 3.4**, **Remark 3.4**), and local truncation error (**Proposition 3.4**). |
| `Papers/arxiv_2502_08470/PolyApproxError.lean` | Global truncation error bound for the polynomial approximation scheme (**Theorem 3.2**) and $N \to \infty$ convergence corollary. |
| `Papers/arxiv_2502_08470/PolyInterpScheme.lean` | Closed-form polynomial Goursat representation via ${}_0F_1$ (**Propositions 3.5 / A.3**, **Remark 3.7**), boundary operators (**Definition 3.5**, **Remark 3.6**), Chebyshev–Lobatto interpolation (**Definition 3.6**), and the polynomial interpolation scheme (**Definition 3.7**) with corner consistency and endpoint symmetry. |
| `Papers/arxiv_2502_08470/Witnesses.lean` | Concrete non-degenerate 2D and $2 \times 2$ mixed-sign instantiations verifying joint satisfiability of all headline theorem hypotheses and asymmetry (**Remark 3.5**). |

## Paper-to-Lean Correspondence

| Paper Item | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Definition 1.1 (Signature & Signature Kernel) | `signatureCoord`, `signatureLevelEuclid`, `signatureKernelLevel`, `signatureKernel`, `signatureKernel_symm` | `SignatureKernelPDE` |
| Theorem 1.1 (Signature Kernel PDE) | `signatureKernel_pde`, `partialFst_partialSnd_signatureKernel`, `signatureKernel_rect_integral_eq_piecewiseLinear` | `SignatureKernelPDE` |
| Remark 2.1 (Higher-order finite differences) | `fdExplicitStep`, `fdSecondOrderStep`, `fdImplicitRelation`, `fdImplicitRelation_iff` | `SignatureKernelPDE` |
| Definition 2.1 (Dyadic finite-difference scheme) | `dyadicRefinementPts`, `dyadicFiniteDiffScheme` | `SignatureKernelPDE` |
| Theorem 3.1 (Bessel solution of Goursat PDE) | `goursatRiemannSol`, `goursatRiemannSol_eq_besselI`, `goursat_bessel_solution` | `GoursatBessel` |
| Remark 3.1 (Modified Bessel series & $I_n(z) = i^{-n} J_n(iz)$) | `besselI_nat_eq_besselJ_and_hasSum` | `RiemannKernel` |
| Proposition 3.1 / A.2 (One-step power-series expansion) | `goursatTopCoeff`, `goursatPropagator`, `hasSum_goursatTopCoeff`, `hasSum_goursatRightCoeff` | `PowerSeriesPropagator` |
| Proposition 3.2 (One-step operator norm bound) | `WeightedPair`, `goursatPropagatorCLM`, `opNorm_goursatPropagatorCLM_le` | `PowerSeriesPropagator` |
| Remark 3.2 (Analyticity from weighted norm) | `summable_pow_of_isWeightedBounded`, `contDiff_tsum_pow_of_isWeightedBounded` | `PowerSeriesPropagator` |
| Definition 3.1 (Grid coefficient recursion $\Lambda_{ij}$) | `gridCoeffP`, `gridCoeffQ`, `gridLambda` | `GridPropagator` |
| Remark 3.3 (Endpoint symmetry & exact recovery) | `gridLambda_endpoint_symm`, `gridLambda_endpoint_eq_sol` | `GridPropagator` |
| Proposition 3.3 (Multi-step estimate) | `multiStepBound`, `weightedPairNorm_gridLambda_le` | `GridPropagator` |
| Definitions 3.2–3.3 (Truncation subspace $E_m$ & $\pi_m$) | `seqTruncLE`, `seqTruncGT`, `truncSubspace`, `pairTrunc`, `pairTruncLinearMap` | `PolyApproxScheme` |
| Definition 3.4 & Remarks 3.4–3.5 (Polynomial approximation scheme) | `polyApproxOp`, `polyApproxOp_fst_eq_finSum`, `polyApproxOp_snd_eq_finSum`, `polyApproxP`, `polyApproxQ`, `polyApproxLambda`, `polyApproxEndpoint`, `witness_polyApprox_not_symm` | `PolyApproxScheme`, `Witnesses` |
| Proposition 3.4 (Local Truncation Error) | `localTruncApprox`, `local_truncation_error_bound` | `PolyApproxScheme` |
| Theorem 3.2 (Global Truncation Error) | `global_truncation_error_grid`, `global_truncation_error_signatureKernel`, `tendsto_polyApproxEndpoint_signatureKernel` | `PolyApproxError` |
| Proposition 3.5 / A.3 (Polynomial Goursat formula) | `polyGoursatSol`, `goursat_poly_interp_formula`, `goursat_poly_interp_formula_besselI` | `PolyInterpScheme` |
| Remark 3.7 (${}_0F_1(1; z) = I_0(2\sqrt{z})$) | `hypergeometric0F1_one_eq_besselI` | `PolyInterpScheme` |
| Definition 3.5 & Remark 3.6 (Boundary operators $\Phi$, $\hat{\Phi}$) | `goursatBoundaryOp`, `goursatPolyBoundaryOp`, `goursatBoundaryOp_eq_tsum_goursatPropagator` | `PolyInterpScheme` |
| Definition 3.6 (Chebyshev–Lobatto interpolation $\Omega^N_{[a,b]}$) | `chebyshevExtrema`, `chebyshevInterp` | `PolyInterpScheme` |
| Definition 3.7 (Polynomial interpolation scheme) | `polyInterpSigma`, `polyInterpTau`, `polyInterpEndpoint`, `polyInterp_corner_match`, `polyInterp_endpoint_symm` | `PolyInterpScheme` |
| Proposition A.1 (Double-series representation) | `goursat_double_series_tendsto_one`, `goursat_double_series_tendsto_two`, `goursat_double_series_eq_one`, `goursat_double_series_eq_two` | `GoursatDoubleSeries` |
