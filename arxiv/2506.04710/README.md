# Formalization of *An Array Decomposition Method for Finite Arrays with Electrically Connected Elements for fast Toeplitz Solvers* (`arXiv:2506.04710v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

During the formalization of Lucas Åkerstedt, Harald Hultin, and B. L. G. Jonsson, *"An Array
Decomposition Method for Finite Arrays with Electrically Connected Elements for fast Toeplitz
Solvers"* (`arXiv:2506.04710v1`, `main.tex`), three minor typographical and sign discrepancies were
identified between the compiled equations in the preprint and the surrounding derivations, together
with a pseudocode edge-complement discrepancy in Algorithm 2 and a convention note on Section III.B
admittance normalization. Each discrepancy is accompanied below by its exact source location, a
compiling Lean counterexample on genuine 3D Rao–Wilton–Glisson (RWG) array carriers, and a proved
amended statement, while EFIE reciprocity, shared-triangle quadrature splitting, and lossless sparse
reconstruction are proved unconditionally across all RWG triangle pairs (including overlapping and
self triangles).

---

### 1. Column Range of Margin-to-Element Generator $B_j^{[0]}(i)$ (`eq:submatrixB12`)

- **Source location**: `arXiv:2506.04710v1`, `main.tex`,
  Section II.C, Eq. (14) (`eq:submatrixB12`, line 914).
- **Note**: Eq. (14) writes the $1 \times N_x$ block-row generator for
  $B_i$ ($i \in \{1, 2\}$) as
  $$B_j^{[0]}(i) = \begin{bmatrix} Z_{p, q} & \cdots & Z_{p, q + N_x} \end{bmatrix}, \qquad
    p = N_x N_y + (i - 1) N_y + \frac{|j| + j}{2} + 1, \quad
    q = \left\lfloor \frac{|j| - j}{2} \right\rfloor N_x + 1.$$
  Because the index runs from $q$ through $q + N_x$ inclusive, the literal expression contains
  $N_x + 1$ submatrices rather than $N_x$. Moreover, for negative block-row offsets $j < 0$
  (for instance $j = 1 - N_y$, where $q = (N_y - 1) N_x + 1$), the upper column index
  $q + N_x = N_x N_y + 1$ exceeds $N_x N_y$, leaving the interior element block (component `5`) and
  entering the left-margin block (component `2`). When component `2` and component `5` carry
  different numbers of RWG basis functions ($e_2 \neq e_5$), $Z_{p, q + N_x}$ has a different column
  dimension from the interior element blocks.
- **Lean counterexample**: [`errata_submatrixB12_counterexample`](Papers/arxiv_2506_04710/ErrataToeplitzB.lean) constructs
  a $2 \times 2$ array (`Nx = 2`, `Ny = 2`) on [`nonUniformEdgeArray`](Papers/arxiv_2506_04710/ErrataToeplitzB.lean)
  (where component `2` has `2` RWG edges and component `5` has `1` RWG edge). For $i = 1$
  (0-based `0`) and $j = -1$, `literalB12BlockCount 2 = 3 ≠ 2` and
  `literalB12UpperCol 2 (-1) = 5 > 4`, landing in component `2` so that $Z_{5, 5}$ has `2` columns
  whereas the true last submatrix $Z_{5, 4}$ has `1` column.
- **Formalized statement**: The upper column index in Eq. (14) is $q + N_x - 1$:
  $$B_j^{[0]}(i) = \begin{bmatrix} Z_{p, q} & \cdots & Z_{p, q + N_x - 1} \end{bmatrix}.$$
  This is proved in [`blockB1_eq_submatrixB12_0`](Papers/arxiv_2506_04710/BlockToeplitzStructure.lean),
  [`blockB2_eq_submatrixB12_0`](Papers/arxiv_2506_04710/BlockToeplitzStructure.lean), and
  [`repaired_submatrixB12_statement`](Papers/arxiv_2506_04710/ErrataToeplitzB.lean), showing that for every $v \in
  \{0, \dots, N_x - 1\}$, $1 \le q + v \le N_x N_y$ lies in component `5` and the $v$-th block of
  $B_j^{[0]}(i)$ equals $Z_{p, q + v}$.

---

### 2. Main Diagonal Subscript of Panel $B_j^{[1]}(i)$ (`eq:submatrixB34`)

- **Source location**: `arXiv:2506.04710v1`, `main.tex`,
  Section II.C, Eq. (15) (`eq:submatrixB34`, lines 937 and 939).
- **Note**: Eq. (15) displays the $N_x \times N_x$ block-Toeplitz panel
  $B_j^{[1]}(i)$ ($i \in \{3, 4\}$, $j \in \{0, \dots, N_y - 1\}$) with $B_1^{[0]}(i, j)$ on its
  main diagonal:
  $$B_j^{[1]}(i) =
    \begin{bmatrix}
      B_1^{[0]}(i, j) & \cdots & B_{1 - N_x}^{[0]}(i, j) \\
      \vdots & \ddots & \vdots \\
      B_{N_x - 1}^{[0]}(i, j) & \cdots & B_1^{[0]}(i, j)
    \end{bmatrix}, \qquad
    B_k^{[0]}(i, j) = Z_{p, q},$$
  with $p = N_x N_y + 2 N_y + (i - 3) N_x + \frac{|k| + k}{2} + 1$ and
  $q = j N_x + 1 + \frac{|k| - k}{2}$. For $k = 1$, $p = N_x N_y + 2 N_y + (i - 3) N_x + 2$ and
  $q = j N_x + 1$, which couples column `1` (0-based) of the top/bottom margin strip to column `0`
  of row $j$ of the interior elements rather than the true main diagonal $k = 0$
  ($p = N_x N_y + 2 N_y + (i - 3) N_x + 1$, $q = j N_x + 1$).
- **Lean counterexample**: [`errata_submatrixB34_counterexample`](Papers/arxiv_2506_04710/ErrataToeplitzB.lean) evaluates
  the `(0, 0)` submatrix of panel $B_0^{[1]}(3)$ on [`asymArrayMesh`](Papers/arxiv_2506_04710/AsymBowtieGeometry.lean)
  (`Nx = 2`, `Ny = 2`, `dx = 10000`, `dy = 1 / 2`, `k = 1 / 10000`, `η = 1`). Here $k = 1$ gives
  $Z_{10, 1}$ with spatial separation $> 10000$ and $\lVert Z_{10, 1} \rVert < 10^{-5}$
  ([`asymBowtie_z10_1_norm_lt`](Papers/arxiv_2506_04710/AsymBowtieEFIEBounds.lean)), whereas the true `(0, 0)` diagonal
  submatrix is $k = 0$, i.e. $B_0^{[0]}(3, 0) = Z_{9, 1}$, at distance $1$ with
  $\operatorname{Im}(Z_{9, 1}) < -10^{-4}$
  ([`asymBowtie_z9_1_im_lt`](Papers/arxiv_2506_04710/AsymBowtieEFIEBounds.lean)), establishing $Z_{10, 1} \neq Z_{9, 1}$.
- **Formalized statement**: The main diagonal entries of $B_j^{[1]}(i)$ in Eq. (15) are
  $B_0^{[0]}(i, j)$ ($k = 0$). This is proved in
  [`blockB3Panel_eq_submatrixB34_0`](Papers/arxiv_2506_04710/BlockToeplitzStructure.lean),
  [`blockB4Panel_eq_submatrixB34_0`](Papers/arxiv_2506_04710/BlockToeplitzStructure.lean), and
  [`repaired_submatrixB34_statement`](Papers/arxiv_2506_04710/ErrataToeplitzB.lean).

---

### 3. Outgoing Spherical-Wave Propagation Phase Sign in `eq:efieldFF`

- **Source location**: `arXiv:2506.04710v1`, `main.tex`,
  Section II.E, Eq. (22) (`eq:efieldFF`, line 1149), compared with Eq. (23)
  (`eq:farfield`, line 1163) and Eq. (24) (`eq:farfieldThetaPhi`, line 1174).
- **Note**: With the $\mathrm{e}^{\mathrm{j}\omega t}$ time-harmonic convention
  used throughout the paper (matching the free-space Green's function
  $G(\bm{r}, \bm{r}') = \mathrm{e}^{-\mathrm{j}k\lVert\bm{r}-\bm{r}'\rVert}/(4\pi\lVert\bm{r}-\bm{r}'\rVert)$
  in Eq. (3) and the far-field amplitude definition $\bm{E}^s(\bm{r}) =
  \frac{\mathrm{e}^{-\mathrm{j}kr}}{4\pi r}\bm{F}(\hat{\bm{r}})$ in Eq. (23)), Eq. (22) prints
  the outgoing spherical propagation factor as $\mathrm{e}^{\mathrm{j}kr}$ rather than
  $\mathrm{e}^{-\mathrm{j}kr}$:
  $$\bm{E}^{s}(\bm{r}) = \mathrm{j}k \eta \frac{\mathrm{e}^{\mathrm{j}kr}}{4\pi r}
    \hat{\bm{r}} \times \left( \hat{\bm{r}} \times \int_{S}
    \bm{J}(\bm{r}') \mathrm{e}^{\mathrm{j}k\hat{\bm{r}}\cdot\bm{r}'}\mathrm{d}S'\right).$$
  Because $\hat{\bm{r}} \times (\hat{\bm{r}} \times \bm{I}) = -\bm{I}$ for transverse currents,
  combining Eq. (22) with Eq. (23) would yield $F_\tau(\hat{\bm{r}}) = -\mathrm{j}k\eta
  \mathrm{e}^{2\mathrm{j}kr} \hat{\bm{e}}_\tau^* \cdot \int_S \bm{J}(\bm{r}')
  \mathrm{e}^{\mathrm{j}k\hat{\bm{r}}\cdot\bm{r}'}\mathrm{d}S'$, contradicting the $r$-independent
  far-field polarization formula in Eq. (24).
- **Lean counterexample**: [`errata_efieldFF_sign_counterexample`](Papers/arxiv_2506_04710/ErrataFarFieldAndWitness.lean)
  evaluates the broadside ($\hat{\bm{r}} = (0, 0, 1)$) scattered electric field at $k = 1$,
  $\eta = 1$, $r = \pi / 4$ for an RWG surface current supported on
  [`asymBowtieRWG`](Papers/arxiv_2506_04710/AsymBowtieGeometry.lean). Integration over the positive triangle proves
  $\operatorname{Re}\!\left(\int_S \bm{J}(\bm{r}')
  \mathrm{e}^{\mathrm{j}k\hat{\bm{r}}\cdot\bm{r}'}\mathrm{d}S'\right)_x > 0$, so the $x$-component
  is nonzero while $\mathrm{e}^{\mathrm{j}\pi/4} \neq \mathrm{e}^{-\mathrm{j}\pi/4}$, yielding
  `literalScatteredFarField 1 1 (Real.pi / 4) rHat S J ≠ scatteredFarField 1 1 (Real.pi / 4) rHat S J`.
- **Formalized statement**: Replacing $\mathrm{e}^{\mathrm{j}kr}$ with $\mathrm{e}^{-\mathrm{j}kr}$
  in Eq. (22) gives
  $$\bm{E}^{s}(\bm{r}) = \mathrm{j}k \eta \frac{\mathrm{e}^{-\mathrm{j}kr}}{4\pi r}
    \hat{\bm{r}} \times \left( \hat{\bm{r}} \times \int_{S}
    \bm{J}(\bm{r}') \mathrm{e}^{\mathrm{j}k\hat{\bm{r}}\cdot\bm{r}'}\mathrm{d}S'\right),$$
  formalized in [`scatteredFarField`](Papers/arxiv_2506_04710/LinearSolverAndPhysics.lean) and proved consistent with
  [`farFieldVector`](Papers/arxiv_2506_04710/LinearSolverAndPhysics.lean) (Eq. (23)) and
  [`farFieldPolarization`](Papers/arxiv_2506_04710/LinearSolverAndPhysics.lean) (Eq. (24)) in
  [`repaired_efieldFF_consistent`](Papers/arxiv_2506_04710/ErrataFarFieldAndWitness.lean).

---

### 4. Algorithm 2 Shared-Triangle Splitting, EFIE Kernel Integrability, and Conventions

- **Algorithm 2 (`algo:partitioningAlgo`, Section II.A, lines 451–506)**: Lines 10–12 of the
  Algorithm 2 pseudocode (lines 481–488) literally partition at the edge-subset level
  $(m \in \mathcal{I}, n \in \mathcal{J})$ vs. $(m \in [1, N_i] \setminus \mathcal{I},
  n \in [1, N_j] \setminus \mathcal{J})$ for $Z'_{ij}$ and $Z''_{ij}$, which drops nonzero cross
  pairs $(m \notin \mathcal{I}, n \in \mathcal{J})$ and $(m \in \mathcal{I}, n \notin \mathcal{J})$
  when $\emptyset \subsetneq \mathcal{I} \subsetneq [1, N_i]$ or
  $\emptyset \subsetneq \mathcal{J} \subsetneq [1, N_j]$
  ([`literalAlgo2_missing_cross_entry`](Papers/arxiv_2506_04710/SubdomainPartition.lean)). The
  3D RWG counterexample
  [`errata_algo2_literal_complement_counterexample`](Papers/arxiv_2506_04710/ErrataFarFieldAndWitness.lean)
  on [`algo2CounterMesh`](Papers/arxiv_2506_04710/ErrataFarFieldAndWitness.lean) /
  [`algo2CounterPart`](Papers/arxiv_2506_04710/ErrataFarFieldAndWitness.lean) shows that the literal
  complement sum yields `0` at `(1, 0)` while $\operatorname{Im}(Z_{1, 0}) < -10^{-4}$.
  Following the surrounding Section II.A prose (lines 370–379),
  [`SubdomainPartition.lean`](Papers/arxiv_2506_04710/SubdomainPartition.lean) splits over the
  supporting triangle pairs (`sharedTriPairBlock` + `regularTriPairBlock`) so that
  $Z'_{ij} + Z''_{ij} = Z_{ij}$ holds identically and unconditionally
  (`sharedTriPairBlock_add_regularTriPairBlock`, `assembleZPartUpper_eq_scrambledMatrix`,
  `twoSubdomainPart_assembleZPartUpper_eq_scrambledMatrix`).
- **Unconditional EFIE kernel integrability and polarization conjugation**:
  [`integrableOn_efieKernel`](Papers/arxiv_2506_04710/EFIE.lean) proves $1/\lVert \bm{r} - \bm{r}'
  \rVert$ surface-product integrability for all pairs of 3D RWG triangles (including overlapping and
  self triangles), discharging Fubini reciprocity (`efieImpedance_symm`), triangle-pair splitting
  (`efieImpedance_eq_sum_triPairs`), upper-triangular assembly, and lossless reconstruction
  (`reconstructZPart_eq`) unconditionally. Moreover,
  [`farFieldPolarization`](Papers/arxiv_2506_04710/LinearSolverAndPhysics.lean) and
  [`basisFarFieldTensor`](Papers/arxiv_2506_04710/LinearSolverAndPhysics.lean) project against the
  complex-conjugated polarization vector $\hat{\bm{e}}_\tau^*$ (`dotProduct (star eTau) ...`) in
  accordance with Eqs. (24) and (26).
- **Admittance normalization (Section III.B, lines 1306–1311)**: [`admittanceMatrix`](Papers/arxiv_2506_04710/LinearSolverAndPhysics.lean)
  faithfully transcribes the paper's literal formula $Y = L \hat{I} L$ with
  $L = \mathrm{diag}(1 / \ell_{i_k})$ (which assumes unscaled-by-$\ell_n$ basis normalization
  relative to standard $\ell_n$-scaled RWG basis functions).

## Source & Attribution

- **Title**: *An Array Decomposition Method for Finite Arrays with Electrically Connected Elements for fast Toeplitz Solvers*
- **Author(s)**: Lucas Åkerstedt, Harald Hultin, B. L. G. Jonsson
- **Copyright**: Copyright © 2025 Lucas Åkerstedt, Harald Hultin, B. L. G. Jonsson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.04710 (`arXiv:2506.04710v1`); DOI: https://doi.org/10.1109/TAP.2025.3634975; IEEE TAP, vol. 74, no. 2, pp. 1759-1770, Feb. 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Mathematical Scope

This directory provides a formalization in Lean 4 (`v4.36.0`) of the Array Decomposition Method (ADM) for finite $N_x \times N_y$ electrically connected antenna arrays using Rao–Wilton–Glisson (RWG) surface basis functions, based on `arXiv:2506.04710v1` (`main.tex`). All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without external axioms or `sorry` placeholders.

### Scope of Formalization

- **Formalized in full mathematical generality**:
  - Three-dimensional Euclidean triangle geometry (`Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 3))`), 2D Euclidean Hausdorff surface measure (`μHE[2]`), RWG edge basis functions $\bm{f}_n(\bm{r})$, surface divergence $\nabla_S \cdot \bm{f}_n(\bm{r})$, zero net surface charge ($\int_{T_n} \nabla_S \cdot \bm{f}_n\,\mathrm{d}S = 0$), free-space Helmholtz Green's function $G(\bm{r}, \bm{r}')$, unconditional 2D $1/\lVert \bm{r} - \bm{r}' \rVert$ kernel integrability (`integrableOn_efieKernel`), Electric Field Integral Equation (EFIE) Method of Moments (MoM) impedance matrix $Z$, exact spatial translation invariance, complex transpose reciprocity ($Z^T = Z$), and four-term supporting-triangle quadrature decomposition (Section II, eqs. (1)–(3)).
  - Edge-based subdomain partitioning ($\mathcal{E}_1, \dots, \mathcal{E}_P$), translation permutation $\mathcal{P}$, intrinsic plus/minus triangle indexing ($\widehat{\mathcal{T}}_i^\pm$, Algorithm 1), scrambled impedance matrix $Z^{\mathrm{part}} = P^T Z P$, and upper-triangular shared-triangle quadrature splitting ($Z_{ij} = Z'_{ij} + Z''_{ij}$, Algorithm 2) (Section II.A, eqs. (4)–(7)).
  - Nine-component array template, total part count $P_N = N_x N_y + 2 N_x + 2 N_y + 4 = (N_x + 2)(N_y + 2)$, part ordering (`5, 2, 8, 6, 4, 3, 9, 1, 7`), grid bijection, integer row/column/component matrix $M$, 3D spatial offset matrix $R_{\mathrm{offset}}$, the $9 \times 6$ shared-triangle side activity table $\mathcal{T}^{\mathrm{Shared}}$ across horizontal, vertical, and north-west diagonal adjacencies, and periodic internal-border matching (Section II.B, eqs. (8)–(10)).
  - Block decomposition $Z^{\mathrm{part}} = \begin{bmatrix} A & B^T \\ B & C \end{bmatrix}$, two-level block Toeplitz structure of $A = A^{[2]}$, single-level block Toeplitz structure of $B_1, B_2$ and $B_3, B_4$ panels and of $C_{11}, C_{21}, C_{22}, C_{33}, C_{43}, C_{44}$, compressed sparse storage dictionary (`SparseADMStorage`), and lossless entrywise reconstruction of $Z^{\mathrm{part}}$ (Section II.C, eqs. (11)–(18)).
  - Exact memory formulas $\mathrm{MEM}_A$, $\mathrm{MEM}_B$, $\mathrm{MEM}_C$, symmetric margin/corner specialization $\mathrm{MEM}(N_x, N_y)$, ordering $\mathrm{MEM}_{\mathrm{sparse}} \le \mathrm{MEM}_{\mathrm{semi\text{-}sparse}} \le \mathrm{MEM}_{\mathrm{full}}$, and asymptotic $\mathcal{O}(N_x N_y e_E^2)$ scaling (Section II.C, Section III.D, Appendix A, eqs. (19), (29)–(31)).
  - Block Schur complement linear system reduction ($I_1 = U - F I_2$, $I_2 = -(C - BF)^{-1} B U$), far-field radiation integral and nine-component spatial Fourier tensor contraction (including Ludwig's third co/cross-polarization unit vectors and complex-conjugated projection $\hat{\bm{e}}_\tau^*$), continuous surface-current summation across shared triangles, multiport admittance ($Y = L \hat{I} L$), port impedance ($Z_{\mathrm{port}} = Y^{-1}$), Kurokawa power-wave scattering matrix $S$, total active reflection coefficient ($\Gamma_a^t$), and two-level block Toeplitz mutual coupling between displaced arrays with matched cell pitches (Sections II.D–II.F, III.A–III.C, eqs. (20)–(28)).
  - Compiling counterexamples on genuine 3D RWG carriers and amended statements for four statement/pseudocode discrepancies in `arXiv:2506.04710v1` (see `## Formalization Notes`), together with a joint intended-domain non-vacuity witness (`intendedDomain_joint_witness`).
- **Outside scope**:
  - Empirical electromagnetic CAD meshes and plotted numerical curves from Section III (the specific CAD triangulations of the $2 \times 3$ bowtie array, the $9 \times 9$ T-slot loaded dipole and Vivaldi arrays with 36-sample Loewner frequency interpolation, and the $32 \times 32$ body-of-revolution array) are modeled via general 3D RWG surface meshes and instantiated on explicit analytical 3D RWG benchmarks (`unitBowtieRWG`, `twoSubdomainPart`, `bowtieArrayMesh`, `asymArrayMesh`, `algo2CounterMesh`) rather than importing raw external CAD mesh files.

---

## Module Structure & Source Correspondence

| Module | Paper Sections & Equations | Key Formalized Contents |
|:--- |:--- |:--- |
| [`EFIE.lean`](Papers/arxiv_2506_04710/EFIE.lean) | Section II, eqs. (1)–(3) | `Point3`, `Tri3`, `RWGElement`, zero net charge (`integral_div_eq_zero`), `helmholtzGreen`, unconditional kernel integrability (`integrableOn_efieKernel`), `efieImpedance`, translation invariance (`efieImpedance_translate`), transpose reciprocity (`efieImpedance_symm`), triangle-pair split, `unitBowtieRWG`. |
| [`SubdomainPartition.lean`](Papers/arxiv_2506_04710/SubdomainPartition.lean) | Section II.A, eqs. (4)–(7), Algs. 1–2 | `RWGMesh`, `SubdomainPartition`, `translationEquiv`, `computeIntrinsicPlus`/`Minus`, `algoPlusMinusLoop`, `scrambledMatrix`, `sharedTriPairBlock`, `assembleZPartUpper_eq_scrambledMatrix`, `literalAlgo2_missing_cross_entry`. |
| [`ArrayGeometry.lean`](Papers/arxiv_2506_04710/ArrayGeometry.lean) | Section II.B–C, eqs. (8)–(10), Figs. 2–7 | `templateGridEquiv`, `componentOrder`, `totalParts_eq_mul`, `ArrayPartBlock`, `partIndexEquiv`, `partGridEquiv`, `rowColCompMatrix`, `partOffset`, `SharedSide`, `sharedSideActive`, `periodicBorder_match_horizontal`/`vertical`, `benchmark_4x6_parts`. |
| [`MemoryScaling.lean`](Papers/arxiv_2506_04710/MemoryScaling.lean) | Section II.C, III.D, App. A, eqs. (19), (29)–(31) | `memA`, `memB`, `memC`, `memTotal`, `memTotal_symmEdgeCounts`, `memTotal_le_memSemiSparse`, `memSemiSparse_le_memFull`, `memTotal_symmEdgeCounts_le`, `memTotal_isBigO`. |
| [`BlockToeplitzStructure.lean`](Papers/arxiv_2506_04710/BlockToeplitzStructure.lean) | Section II.C, eqs. (12)–(18), Figs. 8–10 | `NineComponentArrayMesh`, `partSubmatrix_eq_of_gridDiff_eq`, two-level `IsBlockToeplitz` of `blockA`, `IsBlockToeplitz` of `blockB1..4` and `C11..C44`, exact generator formulas. |
| [`SparseReconstruction.lean`](Papers/arxiv_2506_04710/SparseReconstruction.lean) | Section II.C, App. A, eqs. (11), (29)–(31) | `ZPart_eq_fromBlocks`, `SparseADMStorage`, `sparseADMStorage_entryCount_eq_memTotal`, `reconstructZPart_eq`, `bowtieArrayMesh_reconstructZPart_eq`. |
| [`LinearSolverAndPhysics.lean`](Papers/arxiv_2506_04710/LinearSolverAndPhysics.lean) | Sections II.D–F, III.A–C, eqs. (20)–(28) | `schur_block_solve`, `scatteredFarField_eq_farFieldVector`, `farFieldPolarization_tensorContraction`, `ludwig3_orthonormal`, `farFieldPolarization_ludwig3`, `sum_partSurfaceCurrent_eq_global`, `scatteringMatrix`, `tarc`, `isBlockToeplitz_dualArrayCoupling`. |
| [`AsymBowtieGeometry.lean`](Papers/arxiv_2506_04710/AsymBowtieGeometry.lean) | Section II.C & II.E witness carrier | `asymBowtieRWG`, norm/divergence estimates, `asymArrayMesh`, `asymArrayMesh_disjoint`, `asymArrayMesh_reconstructZPart_eq`. |
| [`AsymBowtieEFIEBounds.lean`](Papers/arxiv_2506_04710/AsymBowtieEFIEBounds.lean) | Section II.C EFIE estimates | `asymBowtie_z10_1_norm_lt` and `asymBowtie_z9_1_im_lt` surface-integral bounds. |
| [`ErrataToeplitzB.lean`](Papers/arxiv_2506_04710/ErrataToeplitzB.lean) | Section II.C, eqs. (14)–(15) | Counterexamples (`errata_submatrixB12_counterexample`, `errata_submatrixB34_counterexample`) and amended theorems (`repaired_submatrixB12_statement`, `repaired_submatrixB34_statement`). |
| [`ErrataFarFieldAndWitness.lean`](Papers/arxiv_2506_04710/ErrataFarFieldAndWitness.lean) | Section II.A, II.E, eqs. (22)–(24) & witness | Counterexamples (`errata_efieldFF_sign_counterexample`, `errata_algo2_literal_complement_counterexample`), amended theorem (`repaired_efieldFF_consistent`), and `intendedDomain_joint_witness`. |
