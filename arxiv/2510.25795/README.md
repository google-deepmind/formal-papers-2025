# Trivial Isochronous Centers in Odd Degrees: a Two--Branch Picture (`arXiv:2510.25795v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Trivial Isochronous Centers in Odd Degrees: a Two--Branch Picture*
- **Author(s)**: J. A. Vera
- **Copyright**: Copyright © 2025 J. A. Vera (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.25795 (`arXiv:2510.25795v1`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This Lean 4 formalization covers 100% of the compiled mathematical statements and proofs in `trivial_isochronous_centers_note.tex` (`arXiv:2510.25795v1`), formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`PaperLib.Dynamics.PlanarCenter.TrivialIsochronous`, `PaperLib.Dynamics.PlanarCenter.Basic`, and `PaperLib.RingTheory.Jacobian.PolyMap`).

## Module Index

- [`Papers/arxiv_2510_25795.lean`](Papers/arxiv_2510_25795/) — root module re-exporting all submodules.
- [`Papers/arxiv_2510_25795/Defs.lean`](Papers/arxiv_2510_25795/Defs.lean) — canonical carrier recalls (`MvPolynomial.evalPlanar`, `MvPolynomial.jacobianMatrix`, `Dynamics.planarHamiltonianFieldEval`, `Dynamics.planarHamiltonianSystemDegree`, `Dynamics.IsPlanarIsochronousCenter`, `Dynamics.IsGlobalPlanarIsochronousCenter`, `Dynamics.IsTrivialIsochronousCenterPoly`, `Dynamics.IsTrivialIsochronousCenter`, `Dynamics.IsGlobalTrivialIsochronousCenter`, `MvPolynomial.IsPolyInverse`, `MvPolynomial.HasPolyInverse`, `MvPolynomial.IsPlanarLinearlyEquivalent`) and definitions for the triangular branch and quadratic-shear `Q`-branch.
- [`Papers/arxiv_2510_25795/IsochronyCriterion.lean`](Papers/arxiv_2510_25795/IsochronyCriterion.lean) — symplectic Jacobian pushforward `Df(p) · X_H(p) = (det Df)(p) · (-f₂(p), f₁(p))`, local and global planar isochronous center guarantees (`Dynamics.IsPlanarIsochronousCenter` and `Dynamics.IsGlobalPlanarIsochronousCenter` of period `2π`), odd-degree parity and even-degree obstruction (Sections 1 and 5), linear-shear transport conjugation and integral reduction, and homogeneous Jacobian degeneracy.
- [`Papers/arxiv_2510_25795/TriangularBranch.lean`](Papers/arxiv_2510_25795/TriangularBranch.lean) — Jacobian identity `det Df = 1`, explicit polynomial inverse (`MvPolynomial.IsPolyInverse`), global bijectivity, global planar isochronous center guarantee, and degree identities `deg H = 2k`, `planarHamiltonianSystemDegree H = 2k - 1` (under `c k ≠ 0`) for the triangular branch in every odd degree `n = 2k - 1 ≥ 3`.
- [`Papers/arxiv_2510_25795/QuadraticShearBranch.lean`](Papers/arxiv_2510_25795/QuadraticShearBranch.lean) — Jacobian cancellation `det Df = 1`, explicit polynomial inverse, global bijectivity, global planar isochronous center guarantee, and degree identities `deg f = 2m`, `deg H = 4m`, `planarHamiltonianSystemDegree H = 4m - 1 ≡ 3 (mod 4)` (under `Γ ≠ 0`, `β m ≠ 0`) for the `Q`-branch, branch alternation across odd degrees including `n = 9` vs. `n = 11`, and linear inequivalence (`¬ MvPolynomial.IsPlanarLinearlyEquivalent`) between the `Q`-branch and triangular branch in degree `7` (`m = 2`) and for all `m ≥ 2`.

## Formalization Notes

None.
