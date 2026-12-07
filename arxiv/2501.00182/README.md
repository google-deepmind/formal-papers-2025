# Deterministic Diffusion in Dynamical Systems with a Tiled Phase Space (`arXiv:2501.00182v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Section 3 (`main.tex`, lines 238–239): Remainder order in the `Λ = 4` triangular-tiling Fourier kernel Taylor expansion (`O(λ⁴)` vs. `O(‖λ‖³)`).**
   - **Preprint statement**: For `Λ = 4`, the source text writes
     $$\tilde{E}_{11}(\lambda), \tilde{E}_{22}(\lambda) = \frac{5}{8} - \frac{15}{16}\lambda^2 + O(\lambda^4), \qquad \tilde{E}_{12}(\lambda), \tilde{E}_{21}(\lambda) = \frac{3}{8} - \frac{5}{16}\lambda^2 + O(\lambda^4).$$
   - **Note**: Because individual upward and downward triangles lack point-inversion symmetry `(x₁, x₂) ↦ -(x₁, x₂)` (only horizontal reflection symmetry `x₁ ↦ -x₁` and vertical reflection interchanging the two triangle types), the odd-order Taylor terms in `λ₂` do not vanish at cubic order. Explicitly,
     $$\tilde{E}_{11}(\lambda) = \frac{5}{8} - \frac{15}{16}(\lambda_1^2 + \lambda_2^2) + i\,\frac{9h}{16}\,\lambda_2(3\lambda_1^2 - \lambda_2^2) + O(\|\lambda\|^4),$$
     $$\tilde{E}_{21}(\lambda) = \frac{3}{8} - \frac{5}{16}(\lambda_1^2 + \lambda_2^2) + i\,\frac{7h}{48}\,\lambda_2(3\lambda_1^2 - \lambda_2^2) + O(\|\lambda\|^4),$$
     where $h = 1/\sqrt{3}$, and symmetrically for $\tilde{E}_{22}(\lambda) = \tilde{E}_{11}(\lambda_1, -\lambda_2)$ and $\tilde{E}_{12}(\lambda) = \tilde{E}_{21}(\lambda_1, -\lambda_2)$. Consequently, along $\lambda = (0, t)$ as $t \to 0$, $|\tilde{E}_{11}(0, t) - (\frac{5}{8} - \frac{15}{16} t^2)|$ grows as $\frac{9h}{16} t^3$, so the remainder after the quadratic term is $\Theta(\|\lambda\|^3)$ rather than $O(\|\lambda\|^4)$. (In fact, these imaginary cubic terms do not affect the leading quadratic coefficient $-\frac{5}{4}\lambda^2$ or the resulting $O(1/\sqrt{n})$ rescaled Fourier convergence to $e^{-\frac{5}{4}\|\lambda\|^2}$, because $E_{11}$ and $E_{21}$ enter the upper-left eigenvalue perturbation symmetrically only at quadratic order and cancel in the real part, though they affect the subleading convergence rate.)
   - **Formalization**:
     - Counterexample: `Papers.arxiv_2501_00182.not_fourierKernelTri4_zero_zero_taylor_quartic` in `Papers/arxiv_2501_00182/TriangleSpectral.lean` proves under standard Lean axioms that no `C > 0` satisfies `‖fourierKernelTri4 0 0 lam - (5/8 - 15/16 * (lam.1² + lam.2²))‖ ≤ C * ‖lam‖ ^ 4` for all `‖lam‖ ≤ 1`.
     - Sharp third-order and corrected `O(‖λ‖³)` expansions: `fourierKernelTri4_zero_zero_taylor_third`, `fourierKernelTri4_one_zero_taylor_third`, `fourierKernelTri4_zero_zero_taylor`, `fourierKernelTri4_one_one_taylor`, `fourierKernelTri4_one_zero_taylor`, and `fourierKernelTri4_zero_one_taylor` in `Papers/arxiv_2501_00182/TriangleSpectral.lean`, used in `Papers/arxiv_2501_00182/TriangleDiffusion.lean` to prove the rescaled `n`-step Fourier limit `tendsto_fourierMatrixTri4_sum_rescaled`.

2. **Section 3 (`main.tex`, lines 179–186 (`Nizheq:5`) and lines 214–231 (`Nizheq:6`)): Spatial Dirac convolution vs. piecewise-constant pushforward density and continuous Fourier shape factors.**
   - **Preprint statement**: For `Λ = 4`, the source decomposes a piecewise-constant density into components supported on type-1 (upward) and type-2 (downward) triangles, $\rho = \rho^{(1)} + \rho^{(2)}$, writes the Perron–Frobenius pushforward in `(Nizheq:5)` as the spatial matrix convolution
     $$\begin{pmatrix} \rho_1^{(1)} \\ \rho_1^{(2)} \end{pmatrix} = E * \begin{pmatrix} \rho_0^{(1)} \\ \rho_0^{(2)} \end{pmatrix},$$
     and takes the Fourier transform in `(Nizheq:6)` to write $(\tilde{\rho}_n^{(1)}, \tilde{\rho}_n^{(2)})^T = (\tilde{E})^n (\tilde{\rho}_0^{(1)}, \tilde{\rho}_0^{(2)})^T$.
   - **Note**: Because upward and downward equilateral triangles are vertical reflections ($T_{\mathrm{down}} = -T_{\mathrm{up}}$) rather than translates of each other, the spatial Dirac convolution $(E * \rho)_k(x)$ only agrees with the true cell-level pushforward at tile centers $x = c_\alpha$; away from tile centers inside an open tile, translating by a fixed preimage-center shift can cross tile boundaries into neighbors of a different type. Taking the initial tile weights $\alpha$ equal to $0$ on upward triangles and $1$ on downward triangles, both $y_0 = (0, h)$ (`triCenter (.up, 0, 0)`) and $y_1 = (0, \frac{5}{2}h)$ belong to the open upward triangle `triInterior (.up, 0, 0)`, yet $(E * \rho)_1(y_0) = \frac{3}{8}$ whereas $(E * \rho)_1(y_1) = 0$. Consequently, $E * \rho_0$ is not constant on open triangles and does not equal the Radon–Nikodym density of `Measure.map (triMap 4)` on $\mathbb{R}^2$ (which instead uses the affine-pullback operator $y \mapsto \frac{1}{16} \sum_{c' + (y - c')/4 \in T_{\alpha'}} \rho_0(c' + (y - c')/4)$). In Fourier space, integrating $e^{i\lambda \cdot x}$ over each tile factors through distinct upward and downward reference-triangle shape factors $\Phi_{\mathrm{up}}(\lambda)$ and $\Phi_{\mathrm{down}}(\lambda) = \Phi_{\mathrm{up}}(\lambda_1, -\lambda_2)$, which differ at nonzero frequencies (for example $\mathrm{Im}\,\Phi_{\mathrm{up}}(0, 2\pi/\sqrt{3}) = -\sqrt{3}/(2\pi) \ne \sqrt{3}/(2\pi) = \mathrm{Im}\,\Phi_{\mathrm{down}}(0, 2\pi/\sqrt{3})$), so the raw component-wise continuous 2D Fourier transforms $(\tilde{\rho}_n^{(1)}, \tilde{\rho}_n^{(2)})^T$ do not satisfy $(\tilde{\rho}_1^{(1)}, \tilde{\rho}_1^{(2)})^T = \tilde{E}(\tilde{\rho}_0^{(1)}, \tilde{\rho}_0^{(2)})^T$ verbatim without factoring out $\Phi_{\mathrm{up}}, \Phi_{\mathrm{down}}$. (Because the exact recurrence holds on tile-center Fourier vectors and $\Phi_{\mathrm{up}}(0) = \Phi_{\mathrm{down}}(0) = \sqrt{3}$, both shape factors converge to $\sqrt{3}$ under diffusive rescaling $\lambda / \sqrt{n}$, leaving the continuous rescaled Gaussian limit `(Nizheq:8)` intact.)
   - **Formalization**:
     - Spatial counterexample: `Papers.arxiv_2501_00182.perronFrobeniusTri4_not_const_on_triInterior` in `Papers/arxiv_2501_00182/TriangleTransfer.lean` proves under standard Lean axioms that `perronFrobeniusTri4 (triCellDensity α) 0` takes values `3 / 8` at `triCenter (.up, 0, 0)` and `0` at `(0, (5 / 2) * triThirdHeight)` inside `triInterior (.up, 0, 0)`.
     - Continuous Fourier counterexamples: `Papers.arxiv_2501_00182.triShapeFactor_up_ne_down` in `Papers/arxiv_2501_00182/TriangleShape.lean` and `Papers.arxiv_2501_00182.not_fourier_triCellDensity_eq_matrix_mul` in `Papers/arxiv_2501_00182/TriangleFourier.lean` prove `Φ_up(0, 2π/√3) ≠ Φ_down(0, 2π/√3)` and refute raw component-wise continuous Fourier conjugacy without shape factors.
     - Sharp spatial and Fourier formalization: `perronFrobeniusTri4_triCellDensity_eq_triCellStep`, `perronFrobeniusTri4Spatial_triScalarDensity_on_triInterior`, and `map_withDensity_triMap4_iterate` in `Papers/arxiv_2501_00182/TriangleEvolution.lean` prove center evaluation of `perronFrobeniusTri4`, piecewise-constant invariance of the true affine-pullback operator `perronFrobeniusTri4Spatial`, and the `n`-step `Measure.map ((triMap 4)^[n])` pushforward; `fourier_triCellStep_iterate_components`, `fourier_triScalarDensity_iterate`, and `tendsto_fourier_tri4_evolution_rescaled` in `Papers/arxiv_2501_00182/TriangleFourier.lean` prove the exact discrete center-Fourier recurrence, shape-factor identity, and continuous rescaled 2D CLT.

## Source & Attribution

- **Title**: *Deterministic diffusion in dynamical systems with a tiled phase space*
- **Author(s)**: Irina Nizhnik
- **Copyright**: Copyright © 2024 Irina Nizhnik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.00182 (`arXiv:2501.00182v1`, `arXiv:2501.00182v1`); arXiv math.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, constructions, calculations, and diffusion
theorems of Irina L. Nizhnik, *Deterministic diffusion in dynamical systems with a tiled phase
space* (`arXiv:2501.00182v1`), proved entirely in Lean 4 under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

Measure pushforward and cell-wise constancy invariance results (`map_withDensity_tiledMap1D_iterate`,
`perronFrobenius1D_piecewiseConst`, `map_withDensity_triMap_mod_three`,
`map_withDensity_triMap4_iterate`, `perronFrobeniusHexOdd_preserves_piecewiseConst`,
`map_withDensity_hexMap_iterate`) are proved for general nonnegative measurable or piecewise-constant
densities. The end-to-end rescaled `n`-step Fourier Central Limit Theorems
(`tendsto_fourier_iter_perronFrobenius1D_rescaled_finset`, `tendsto_fourier_tri4_evolution_rescaled`,
`tendsto_fourier_hex_evolution_rescaled`) are proved for arbitrary finitely supported (`Finset`)
piecewise-constant initial densities, directly covering the source preprint's unit-tile `1_{I₀}` and
finite-support calculations.

Two source statement discrepancies are documented in `## Formalization Notes` together with Lean counterexamples
and sharp amended theorems:
1. In Section 3 (`main.tex`, lines 238–239), the quadratic Taylor
   approximations of the `Λ = 4` triangular-tiling Fourier transfer entries are written with `O(λ⁴)`
   error terms, whereas the true remainders are `Θ(‖λ‖³)` due to the nonzero purely imaginary cubic
   harmonic proportional to `λ₂(3λ₁² - λ₂²)`.
2. In Section 3 (`main.tex`, lines 179–186 `Nizheq:5` and lines 214–231 `Nizheq:6`), because upward
   and downward equilateral triangles are vertically inverted rather than translates of each other,
   the literal spatial Dirac convolution `perronFrobeniusTri4` (`E * ρ`) agrees with `triCellStep`
   at tile centers (`perronFrobeniusTri4_triCellDensity_eq_triCellStep`) but is not constant on
   open tiles `triInterior` (`perronFrobeniusTri4_not_const_on_triInterior`); the exact spatial
   pushforward density is instead the affine-pullback operator `perronFrobeniusTri4Spatial`
   (`perronFrobeniusTri4Spatial_triScalarDensity_on_triInterior`). Correspondingly, continuous 2D
   Fourier transforms factor through distinct reference shape factors `triShapeFactor .up` and
   `triShapeFactor .down` (`triShapeFactor_up_ne_down`, `not_fourier_triCellDensity_eq_matrix_mul`),
   so `Nizheq:6` holds verbatim on the discrete center-Fourier vectors and lifts to continuous
   Fourier transforms via `fourier_triScalarDensity_iterate`, still yielding the rescaled Gaussian
   diffusion limit `Nizheq:8`.

## Module Map

- `Papers/arxiv_2501_00182.lean` — Top-level umbrella re-exporting all 19 submodules.
- `Papers/arxiv_2501_00182/OneDimDiffusion.lean` — Sections 1–2: 1D unit-interval tiling, expanding
  map `f(k + x) = k + (2m + 1)x`, single-step and `n`-step `Measure.map` pushforward and
  Perron–Frobenius operator, Dirac convolution kernel `E`, Fourier conjugacy for arbitrary finitely
  supported piecewise-constant initial densities (`fourier_perronFrobenius1D_iterate_finset`)
  and `initDensity1D`, quadratic Taylor remainder `O(λ⁴)`, rescaled `n`-step Fourier limits
  (`tendsto_fourier_iter_perronFrobenius1D_rescaled_finset`,
  `tendsto_fourier_iter_perronFrobenius1D_rescaled`), and 1D Gaussian diffusion density
  `inverseFourier_gaussian1D`.
- `Papers/arxiv_2501_00182/TriangleTiling.lean` — Section 3 (Part 1): equilateral triangle tiling
  of `ℝ²`, boundary partitioning, open-tile partition alignment criterion `Λ = 4 + 3m`
  (`triMap_preserves_tiling_iff`, `triMap_expanding_preserves_tiling_iff`), and vertex-grid
  preservation (`triMap_dilates_vertices_of_mod_three`).
- `Papers/arxiv_2501_00182/TriangleTransfer.lean` — Section 3 (Part 2): explicit `Λ = 4` shift
  geometry (`shifts11`, `shifts21`, `shifts12`, `shifts22`), `2 × 2` Dirac kernel `diracKernelTri`
  and reflection symmetries, `perronFrobeniusTri4` center evaluation
  (`perronFrobeniusTri4_triCellDensity`), and the `Nizheq:5` spatial non-constancy counterexample
  `perronFrobeniusTri4_not_const_on_triInterior`.
- `Papers/arxiv_2501_00182/TriangleSpectral.lean` — Section 3 (Part 3): 2D Fourier kernel matrix
  `fourierMatrixTri4`, sharp cubic and `O(‖λ‖³)` Taylor remainders, counterexample
  `not_fourierKernelTri4_zero_zero_taylor_quartic` refuting the `O(λ⁴)` remainder claim, and
  unitary diagonalization `triUnitaryU_conj_triPrincipalMatrix`.
- `Papers/arxiv_2501_00182/TriangleDiffusion.lean` — Section 3 (Part 4): rescaled `n`-step
  Fourier convergence (`tendsto_fourierMatrixTri4_sum_rescaled`) and 2D Gaussian diffusion density
  `inverseFourier_gaussian2D_tri` (`(1 / (5 π n)) exp(-‖x‖² / (5n))`).
- `Papers/arxiv_2501_00182/TriangleMeasure.lean` — Section 3 (Part 5): measurability of tiles and
  `triMap`, null boundaries, area `√3`, general `Λ ≠ 0` single-tile uniform-density dilation
  pushforward (`map_restrict_triMap_tile`), and `triScalarDensity`.
- `Papers/arxiv_2501_00182/TriangleStrip.lean` — Section 3 (Part 6): integer strip coordinates
  `triToA : TriIndex ≃ TriKind × ℤ × ℤ` and exact `Int.natAbs (4 + 3m) ^ 2`-element preimage
  finsets (`triPreimagesMod3`, `card_triPreimagesMod3`, `mem_triPreimagesMod3`).
- `Papers/arxiv_2501_00182/TriangleModThree.lean` — Section 3 (Part 7): `(4 + 3m)^2`-branch cell
  step `triCellStepMod3`, whole-plane `Measure.map (triMap (4 + 3m))` pushforward
  (`map_withDensity_triMap_mod_three`), whole-plane Lebesgue invariance
  (`triMap_measure_invariant_of_mod_three`), and necessity/sufficiency of `Λ = 4 + 3m` for
  uniform-measure preservation (`triMap_preserves_uniform_measure_iff`,
  `triMap_expanding_preserves_uniform_measure_iff`,
  `triMap_preserves_tiling_and_measure_of_mod_three`).
- `Papers/arxiv_2501_00182/TriangleEvolution.lean` — Section 3 (Part 8): affine-pullback spatial
  Perron–Frobenius operator `perronFrobeniusTri4Spatial` and exact invariance on `triInterior`
  (`perronFrobeniusTri4Spatial_triScalarDensity_on_triInterior`,
  `perronFrobeniusTri4Spatial_add_triCellDensity_on_triInterior`), center agreement
  (`perronFrobeniusTri4_triCellDensity_eq_triCellStep`), `n`-step `Measure.map ((triMap 4)^[n])`
  pushforward (`map_withDensity_triMap4`, `map_withDensity_triMap4_iterate`), Lebesgue invariance
  (`triMap4_measure_invariant`), and 5-part expanding `Λ = 4 + 3m` (`m : ℕ`) tile-and-measure
  preservation (`triMap_dilates_tile_preserves_tiling`).
- `Papers/arxiv_2501_00182/TriangleShape.lean` — Section 3 (Part 9): upward/downward reference
  triangle shape factors `triShapeFactor`, `triShapeFactor_zero`, reflection symmetry
  `triShapeFactor_down_eq`, distinctness `triShapeFactor_up_ne_down`, and tile translation
  factorization `setIntegral_triTile_exp`.
- `Papers/arxiv_2501_00182/TriangleFourier.lean` — Section 3 (Part 10): `n`-step discrete and
  continuous 2D Fourier conjugacy (`fourier_triCellStep_iterate_components`,
  `fourier_triScalarDensity_iterate`), disproof of unfactored component-wise Fourier conjugacy
  (`not_fourier_triCellDensity_eq_matrix_mul`), and end-to-end rescaled CLT directly on
  `triScalarDensity (triCellStep^[n] α)` (`tendsto_fourier_tri4_evolution_rescaled`).
- `Papers/arxiv_2501_00182/HexagonTiling.lean` — Section 3 (Part 11): regular hexagon tiling into
  6 equilateral sectors, expanding map `hexMap` and invariance of piecewise-constant
  sector densities (`perronFrobeniusHexOdd_preserves_piecewiseConst`, proved for every odd
  `Λ = 2m + 1 ≥ 1`), and `Λ = 3` shift/basis generators.
- `Papers/arxiv_2501_00182/HexagonLattice.lean` — Section 3 (Part 12): `(p, q) ↔ (u, v)` axial
  lattice equivalence, `60°` rotation identities, and complete enumeration of the `(2m + 1)²`
  child-triangle shifts (`hexShifts0`, `hexShifts`).
- `Papers/arxiv_2501_00182/HexagonTransfer.lean` — Section 3 (Part 13): general odd-`Λ` convolution
  kernel `diracKernelHex`, `6 × 6` Fourier matrix `fourierMatrixHex`, overlap relations, and
  circulant eigenvalue spectrum `hexCirculantEigenvalues`.
- `Papers/arxiv_2501_00182/HexagonMoments.lean` — Section 3 (Part 14): exact isotropic
  second-moment and rotation-weighted linear-moment sums over `hexShifts0`, and the general odd-`Λ`
  effective diffusion coefficient `hexEffDiffCoeff`.
- `Papers/arxiv_2501_00182/HexagonJet.lean` — Section 3 (Part 15): linear jet `hexLinearJet` of
  `fourierMatrixHex`, Schur complement coupling `hex_schur_coupling`, and uniform `O(‖λ‖⁴)` bound on
  the `(0, 0)` Fourier-transformed entry.
- `Papers/arxiv_2501_00182/HexagonDiffusion.lean` — Section 3 (Part 16): rescaled `n`-step Fourier
  limit `tendsto_fourier_hex_rescaled` for every odd `Λ = 2m + 1 ≥ 3` and arbitrary initial sector
  weights, and 2D Gaussian diffusion density `inverseFourier_gaussian2D_hex`.
- `Papers/arxiv_2501_00182/HexagonEvolution.lean` — Section 3 (Part 17): `Λ = 3` (`m = 1`)
  specialization corollaries (`fourierMatrixHex3_eq_fourierMatrixHex`,
  `tendsto_fourier_hex3_rescaled`, `inverseFourier_gaussian2D_hex3`), `n`-step `Measure.map`
  pushforward (`map_withDensity_hexMap`, `map_withDensity_hexMap_iterate`), Lebesgue measure
  invariance (`hexMap_odd_measure_invariant`), and expanding sector-tiling invariance
  (`hexMap_dilates_tile_preserves_tiling`).
- `Papers/arxiv_2501_00182/HexagonFourier.lean` — Section 3 (Part 18): six reference-sector shape
  factors `hexShapeFactor`, `n`-step discrete and continuous 2D Fourier conjugacy
  (`fourier_hexCellStep_iterate_components`, `fourier_hexScalarDensity_iterate`), and end-to-end
  rescaled CLT directly on `hexScalarDensity ((hexCellStep m)^[n] α)`
  (`tendsto_fourier_hex_evolution_rescaled`, `tendsto_fourier_hex3_evolution_rescaled`).
