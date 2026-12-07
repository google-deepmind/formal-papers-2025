# Fuglede's conjecture on orthogonal bases of exponentials (`arXiv:2509.05782v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Mihail N. Kolountzakis, *"Fuglede's conjecture on orthogonal bases of exponentials"* (`arXiv:2509.05782v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with two minor source statement discrepancies documented and disproved under [Formalization Notes](#formalization-notes).

## Module Map

All declarations live in `namespace Papers.arxiv_2509_05782`, built on canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib`:

- [`Papers/arxiv_2509_05782.lean`](Papers/arxiv_2509_05782/): Root module re-exporting all formalization submodules.
- [`Papers/arxiv_2509_05782/Introduction.lean`](Papers/arxiv_2509_05782/Introduction.lean) (§1–§2): Translational tiling, functional tiling (`f-tiling`), spectral sets, Fuglede's conjecture (`Conjecture 1`, `conj:fuglede`), and Fuglede's lattice theorem (`Theorem 1`, `th:lattice`).
- [`Papers/arxiv_2509_05782/SpectralityAsTiling.lean`](Papers/arxiv_2509_05782/SpectralityAsTiling.lean) (§3): Bessel and Parseval identities, spectrality as distributional Fourier tiling (`spectrum-as-tiling`), the symmetric tiling reformulation of Conjecture 1, Fourier zero-set characterization of exponential orthogonality, and reflection-plus-translation tiling of the right triangle $T_0$.
- [`Papers/arxiv_2509_05782/Triangle.lean`](Papers/arxiv_2509_05782/Triangle.lean) (§4.1–§4.2): Exact Fourier transform of $\mathbf{1}_{T_0}$, determination of its exact zero set $Z = \{(m, n) \in \mathbb{Z}^2 : m \neq 0, n \neq 0, m \neq n\}$ (`fig:zeros`), the infinite anti-diagonal orthogonal set $\Lambda_{\mathrm{anti}} = \{(-n, n) : n \in \mathbb{Z}\}$, linear disk counting bound, zero upper ball counting density, and non-spectrality of $T_0$.
- [`Papers/arxiv_2509_05782/TriangleBoundary.lean`](Papers/arxiv_2509_05782/TriangleBoundary.lean) (§4.3a): Projection $g(x)$ onto the $\xi$-axis, derivative measure $\mu = \delta_0 - \mathbf{1}_{[0, 1]}\,dx$, axis lower bound (`ft-bound`), exact divergence-theorem boundary integral on $\partial T_0$, and disproof of the omitted $2\pi$ prefactor.
- [`Papers/arxiv_2509_05782/TriangleStrips.lean`](Papers/arxiv_2509_05782/TriangleStrips.lean) (§4.3b): Gradient decay (`grad-ft-bound`), zero-free horizontal strips (`fig:no-zeros`), and second independent proof of non-spectrality of $T_0$.
- [`Papers/arxiv_2509_05782/TriangleAffine.lean`](Papers/arxiv_2509_05782/TriangleAffine.lean) (§4.4): Non-tiling of $T_0$ and affine/barycentric invariance extending non-spectrality and non-tiling to all non-degenerate planar triangles $b + A(T_0)$ ($\det A \neq 0$) and $\mathrm{conv}\{v_0, v_1, v_2\}$ (affinely independent $v_0, v_1, v_2$).
- [`Papers/arxiv_2509_05782/Disk.lean`](Papers/arxiv_2509_05782/Disk.lean) (§5.1–§5.4): Three-point equilateral-triangle orthogonal sets on Euclidean balls and the planar unit disk, concentric zero spheres and McMahon arithmetic-progression asymptotics (`asymptotics`, Ingredient 1), realization of all large distances at positive upper ball density for $d \ge 2$ (Ingredient 2, plus $d = 1$ sharpness), $\varepsilon$-fattening distance-gap contradiction, zero counting density, and non-spectrality of Euclidean balls ($d \ge 2$) and the planar disk ($d = 2$).
- [`Papers/arxiv_2509_05782/DiskNonTiling.lean`](Papers/arxiv_2509_05782/DiskNonTiling.lean) (§5.5–§5.6): Non-tiling of Euclidean balls ($d \ge 2$) and the planar disk ($d = 2$), plus dimension $d = 1$ tiling and spectrality sharpness witnesses.

Supporting reusable prerequisites in `PaperLib/`:

- `PaperLib.Analysis.SpecialFunctions.BesselMcMahon`
- `PaperLib.Analysis.Fourier.DistanceSet.Basic`
- `PaperLib.Analysis.Fourier.DistanceSet.LargeDistances`
- `PaperLib.Analysis.Fourier.LatticeFuglede.Basic`
- `PaperLib.Analysis.Fourier.LatticeFuglede.LatticeTheorem`
- `PaperLib.Analysis.Fourier.LatticeFuglede.UnitBallFourier`

## Scope & Completeness

Every numbered definition, conjecture formulation, theorem, lemma, and proof argument in Sections 1–5 of `arXiv:2509.05782v1` (including both independent proofs of non-spectrality of the triangle in Section 4, non-tiling and affine/convex-hull invariance for arbitrary non-degenerate planar triangles, and the full high-dimensional and planar disk proofs in Section 5) is formalized and proved with the two minor source discrepancies detailed under [Formalization Notes](#formalization-notes).

## Formalization Notes

All notes below concern the compiled LaTeX source `mk.tex` (`arXiv:2509.05782v1`).

1. **Boundary Integral Prefactor in Section 4 (`mk.tex`, lines 260–266)**:
   - **Statement in source**: Using the Fourier transform normalization $\widehat{f}(\xi) = \int_{\mathbb{R}^d} f(x) e^{-2\pi i \xi \cdot x}\,dx$ fixed at line 227, lines 260–266 state for $\zeta = (\xi, \eta) \in \mathbb{R}^2 \setminus \{0\}$:
     $$\widehat{\mathbf{1}_\Omega}(\zeta) = -\frac{1}{i\lvert \zeta \rvert} \int_{\partial \Omega} e^{-2\pi i \zeta \cdot t} \frac{\zeta}{\lvert \zeta \rvert} \cdot \nu(t)\,d\sigma(t), \qquad x \neq 0.$$
   - **Discrepancy**: Differentiating $e^{-2\pi i \zeta \cdot t}$ under the divergence theorem introduces a factor of $2\pi$ in the denominator, so the exact identity is
     $$\widehat{\mathbf{1}_\Omega}(\zeta) = -\frac{1}{2\pi i \lvert \zeta \rvert} \int_{\partial \Omega} e^{-2\pi i \zeta \cdot t} \frac{\zeta}{\lvert \zeta \rvert} \cdot \nu(t)\,d\sigma(t) \qquad (\zeta \neq 0),$$
     and the side condition $x \neq 0$ at line 265 is a typographical slip for $\zeta \neq 0$.
   - **Compiling counterexample and repair**: In [`Papers/arxiv_2509_05782/TriangleBoundary.lean`](Papers/arxiv_2509_05782/TriangleBoundary.lean), `Papers.arxiv_2509_05782.not_literal_boundary_integral_at_e₀` proves on $\Omega = T_0$ at $\zeta = (1, 0)$ ($\zeta \neq 0$) that $\widehat{\mathbf{1}_{T_0}}(1, 0) = -i / (2\pi)$ while $-\frac{1}{i\lVert \zeta \rVert} \int_{\partial T_0} \cdots = -i \neq -i / (2\pi)$, and `Papers.arxiv_2509_05782.fourier_indicator_stdRightTriangle_eq_boundary_integral` proves the exact identity with $-\frac{1}{2\pi i \lVert \zeta \rVert}$ for every $\zeta \neq 0$.

2. **Dimension Hypothesis in Ingredient 2 (`mk.tex`, lines 303–305)**:
   - **Statement in source**: Item 2 of Section 5 states that if a set $E \subseteq \mathbb{R}^d$ has positive upper density with respect to Lebesgue measure (occupying at least proportion $c > 0$ of arbitrarily large balls), then all sufficiently large distances are realized within $E$.
   - **Discrepancy**: The dimension restriction $d \ge 2$ is omitted from the display of item 2 (though intended throughout the disk/ball discussion of Section 5). In dimension $d = 1$, a periodic union of intervals omits arbitrarily large distance intervals.
   - **Compiling counterexample and repair**: In [`Papers/arxiv_2509_05782/Disk.lean`](Papers/arxiv_2509_05782/Disk.lean), `Papers.arxiv_2509_05782.exists_positive_ball_proportion_not_realizesAllLargeDistances_dim_one` (using `MeasureTheory.exists_hasPositiveUpperBallDensity_not_realizesAllLargeDistances_dim_one`) exhibits the Borel measurable set $E = \mathbb{Z} + (-1/4, 1/4) \subseteq \mathbb{R}^1$ occupying a positive constant volume proportion of arbitrarily large intervals while omitting distances in $(k + 1/2, k + 1)$. Both `MeasureTheory.realizesAllLargeDistances_of_hasPositiveUpperBallDensity` and `Papers.arxiv_2509_05782.realizesAllLargeDistances_of_positive_ball_proportion` explicitly carry `2 ≤ d`.

## Source & Attribution

- **Title**: Fuglede's conjecture on orthogonal bases of exponentials
- **Author**: Mihail N. Kolountzakis
- **Source**: `arXiv:2509.05782v1` (<https://arxiv.org/abs/2509.05782>), `mk.tex`
- **Copyright**: Copyright © 2025 Mihail N. Kolountzakis (retained under CC BY 4.0)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties (see CC BY 4.0 §5).
- **Adaptation notice**: This repository contains an AI-generated Lean 4 formalization and accompanying documentation adapted from the original preprint (`arXiv:2509.05782v1`), translating its mathematical definitions, theorems, and proofs into Lean 4. No endorsement by the original author is implied.
