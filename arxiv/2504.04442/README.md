# Sampling patterns for Zernike-like bases in non-standard geometries (`arXiv:2504.04442v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of the mathematical definitions, constructions, and
propositions in *Sampling patterns for Zernike-like bases in non-standard geometries*
(`template.tex`, `arXiv:2504.04442v1`).

## Formalization Notes

Source file: `template.tex` (`arXiv:2504.04442v1`).

### 1. Scalar Normalization Factor in the Elliptical Collocation Matrix (Section 4)

- **Compiled location**: `template.tex`, Section 4, line 424
  (following eq. \eqref{eq:E} on line 295).
- **Statement in source**:
  > For the orthogonal basis $\{E_j\}_{j \geq 0}$ on the ellipse, as a consequence of
  > Proposition 4.1 (`\ref{prop:generalconditioning}`), we have
  > $$\bm{E}_N := \left(E_{i-1}(\varphi(\bm{s}_j))\right)_{i,j=1}^N = \bm{Z}_N,$$
  > and thus the numerical conditioning of the nodes in the disk is preserved.
- **Note**: In Section 3, eq. \eqref{eq:E} (line 295) defines the elliptical basis functions
  with the area-normalizing constant $q(x, y) = 1/\sqrt{AB}$:
  $$E_j(x, y) := \frac{1}{\sqrt{AB}} Z_j\left(\frac{x}{A}, \frac{y}{B}\right).$$
  Consequently, under the affine map $\varphi(u, v) = (Au, Bv)$, the collocation matrix satisfies
  $$\bm{E}_N = \frac{1}{\sqrt{AB}} \bm{Z}_N,$$
  which equals $\bm{Z}_N$ only when $AB = 1$ (ellipses of area $\pi$). Because $1/\sqrt{AB} > 0$ is
  a nonzero constant for all $A, B > 0$, the second clause of Proposition 4.1 still yields exact
  condition-number invariance $\kappa_p(\bm{E}_N) = \kappa_p(\bm{Z}_N)$ for every $A, B > 0$.
- **Lean 4 formalization & counterexample**:
  In [`ConditioningBounds.lean`](Papers/arxiv_2504_04442/ConditioningBounds.lean), `ellipseCollocationMatrixE_eq` proves
  the exact scaled identity
  `generalCollocationMatrix n (ellipseZernikeE A B) (transferredNodes (ellipseMap A B) s) = (1 / Real.sqrt (A * B)) • zernikeCollocationMatrix n s`,
  and `matrixLpCond_ellipseCollocationMatrixE` proves condition-number invariance for all
  `0 < A` and `0 < B`. For `A = 2`, `B = 2`, and `n = 0`, the `(0, 0)` entry of `E_1` is `1/2`
  whereas that of `Z_1` is `1`:

```lean
import Papers.arxiv_2504_04442.ConditioningBounds

open Papers.arxiv_2504_04442

example :
    let j0 : Fin (zernikeCount 0) := ⟨0, by decide⟩
    generalCollocationMatrix 0 (ellipseZernikeE 2 2)
      (transferredNodes (ellipseMap 2 2) (ocsNodes 0)) j0 j0 ≠
    zernikeCollocationMatrix 0 (ocsNodes 0) j0 j0 := by
  dsimp only
  rw [ellipseCollocationMatrixE_eq (by norm_num) (by norm_num)]
  simp [zernikeDiskSingle_zero]
```

## Source & Attribution

- **Title**: *Sampling patterns for Zernike-like bases in non-standard geometries*
- **Author(s)**: Sergio Díaz-Elbal, Andrei Martínez-Finkelshtein, Darío Ramos-López
- **Copyright**: Copyright © 2025 Sergio Díaz-Elbal, Andrei Martínez-Finkelshtein, Darío Ramos-López (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.04442 (`arXiv:2504.04442v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized theorems and proofs depend exclusively on **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

- **Formalized**: Sections 2, 3, 4, and 6 of `arXiv:2504.04442v1`, including the double-to-single
  Zernike index bijection, unit-disk `L²` orthonormality, bivariate polynomial basis, diffeomorphic
  coordinate transformations and Jacobian determinants for regular polygons, the unit-side
  regular hexagon, axis-aligned ellipses, and circular annuli, Bos concentric-circle unisolvency
  (Bojanov–Xu), Optimal Concentric Sampling (OCS), Carnicer–Godés points, `L²` orthonormality
  and non-polynomial character of the transformed bases, induced matrix `p`-norm condition number
  invariance (Proposition 4.1) and hexagonal conditioning bound `κ_p(H_N) ≤ (2√3 / 3) κ_p(Z_N)`
  (Proposition 4.2), annular inner-boundary singularity and `ε`-perturbation regularization,
  multi-hexagon zonal wavefront interpolation, and Relative Root Mean Square Error (RRMSE) bounds.
- **Not formalized**: Empirical floating-point condition number tables (Tables 1–4) and Monte
  Carlo random atmospheric turbulence simulations (Section 5 and Figures 2–6).
- **Statement discrepancies**: See `## Formalization Notes` for a scalar normalization factor in
  the elliptical collocation matrix identity in Section 4.

## Module Map

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv_2504_04442.lean`](Papers/arxiv_2504_04442/) | All | Root module re-exporting all six formalization modules |
| [`ZernikeSingleIndex.lean`](Papers/arxiv_2504_04442/ZernikeSingleIndex.lean) | Section 2 | Radial factorial expansion, normalization constants, `(n, m) ↔ j` bijection, disk `L²` orthonormality, bivariate polynomial basis |
| [`DomainMaps.lean`](Papers/arxiv_2504_04442/DomainMaps.lean) | Sections 3–4 | Polygonal, hexagonal, elliptical, and annular domains, diffeomorphisms, inverses, and Jacobian determinants |
| [`DiskSampling.lean`](Papers/arxiv_2504_04442/DiskSampling.lean) | Section 2 | Zernike collocation matrix, bivariate polynomial unisolvency, Bos arrays, Bojanov–Xu unisolvency, OCS and Carnicer–Godés nodes |
| [`TransformedBases.lean`](Papers/arxiv_2504_04442/TransformedBases.lean) | Section 3 | Diffeomorphic Zernike transplants `K_j`, `H_j`, `E_j`, `O_j`, `C_j`, `L²` orthonormality, and non-polynomial proofs |
| [`ConditioningBounds.lean`](Papers/arxiv_2504_04442/ConditioningBounds.lean) | Section 4 | Induced `p`-norm condition numbers `κ_p`, Proposition 4.1, Proposition 4.2, elliptical invariance, and annular singularity/regularization |
| [`WavefrontReconstruction.lean`](Papers/arxiv_2504_04442/WavefrontReconstruction.lean) | Section 6 | Kolmogorov wavefront model, multi-facet hexagonal aperture and localized bases, zonal critical-sampling interpolation, and RRMSE |
