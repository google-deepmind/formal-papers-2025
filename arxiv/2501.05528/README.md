# Formalization of `arXiv:2501.05528v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the compiled mathematical content of `arXiv:2501.05528v2` (*"Randomized Rank-Structured Matrix Compression by Tagging"* in the arXiv LaTeX source; published as *"Randomized Block Low-Rank Matrix Compression by Tagging"*).

## Formalization Notes

The notes below record two mathematical statement discrepancies identified in the compiled LaTeX source of `arXiv:2501.05528v2` (*"Randomized Rank-Structured Matrix Compression by Tagging"* / *"Randomized Block Low-Rank Matrix Compression by Tagging"* by Katherine J. Pearce, Anna Yesypenko, James Levitt, and Per-Gunnar Martinsson) during formalization, together with their compiling Lean 4 counterexamples and repaired formalizations.

---

### 1. Alternating Cofactor Signs and Row-Permutation Sign in the Cramer's Rule / Plücker Determinant Representation

- **Source location**: `sec_tagmat_selection.tex`, Section 5.2 (*An illustrative example*), Equations (19) and (20) (lines 53–103) of `arXiv:2501.05528v2`.
- **Note**:
  1. **Omitted alternating cofactor signs in Equation (19)**: For the $3 \times 4$ neighbor submatrix $\mathbf{T}^{(3)} = \mathbf{T}([2,3,4], :)$, Equation (19) writes each coordinate $z_c^{(3)}$ ($c = 1, 2, 3, 4$) of the null-space vector $\mathbf{z}^{(3)}$ as the unsigned determinant of $\mathbf{T}^{(3)}$ with column $c$ removed:
     $$z_1^{(3)} = \det\begin{bmatrix} t_{2,2} & t_{2,3} & t_{2,4} \\ t_{3,2} & t_{3,3} & t_{3,4} \\ t_{4,2} & t_{4,3} & t_{4,4} \end{bmatrix}, \quad z_2^{(3)} = \det\begin{bmatrix} t_{2,1} & t_{2,3} & t_{2,4} \\ t_{3,1} & t_{3,3} & t_{3,4} \\ t_{4,1} & t_{4,3} & t_{4,4} \end{bmatrix}, \quad \text{etc.}$$
     Because the alternating cofactor signs $(-1)^{c-1}$ ($+1, -1, +1, -1$ for $c = 1, 2, 3, 4$) are omitted, $\mathbf{z}^{(3)}$ does not in general satisfy $\mathbf{T}^{(3)}\mathbf{z}^{(3)} = \mathbf{0}$, nor does $(\mathbf{T}\mathbf{z}^{(3)})_1 = \sum_{c=1}^4 t_{1,c} z_c^{(3)}$ equal the $4 \times 4$ determinant in the first entry of Equation (20).
  2. **Row-permutation sign in the bottom entry of Equation (20)**: Even after restoring the alternating cofactor signs $z_c^{(3)} = (-1)^{c-1} \det(\mathbf{T}^{(3)}(:, [4] \setminus \{c\}))$, Laplace expansion along row $t_j^*$ places $t_j^*$ as the *first* row of the $4 \times 4$ matrix:
     $$\sum_{c=1}^4 t_{j,c} z_c^{(3)} = \det\begin{bmatrix} t_{j,1} & t_{j,2} & t_{j,3} & t_{j,4} \\ t_{2,1} & t_{2,2} & t_{2,3} & t_{2,4} \\ t_{3,1} & t_{3,2} & t_{3,3} & t_{3,4} \\ t_{4,1} & t_{4,2} & t_{4,3} & t_{4,4} \end{bmatrix}.$$
     In the final entry of Equation (20), row $t_8^*$ is placed at the *bottom* of the $4 \times 4$ matrix (after the three rows of $\mathbf{T}^{(3)}$). Moving the top row across $3$ rows multiplies the determinant by $(-1)^3 = -1$, so $(\mathbf{T}\mathbf{z}^{(3)})_8 = -\det([\mathbf{T}^{(3)}; t_8^*])$ rather than $+\det([\mathbf{T}^{(3)}; t_8^*])$. (More generally, for an $s \times (s+1)$ neighbor submatrix $\mathbf{M}$, placing row $\mathbf{w}^*$ last gives $\det([\mathbf{M}; \mathbf{w}^*]) = (-1)^s (\mathbf{w} \cdot \mathbf{z})$. Note that the magnitudes $|(\mathbf{T}\mathbf{z}^{(3)})_j|$—and hence the aspect ratio $\rho^{(3)}$—are unaffected once the alternating signs are included in $\mathbf{z}^{(3)}$.)
- **Lean counterexample**:
  In `Papers/arxiv_2501_05528/WitnessesAndErrata.lean`, `erratumTagMatrix` constructs an explicit full-column-rank $8 \times 4$ real tagging matrix (`linearIndependent_erratumTagMatrix_col`) whose $3 \times 4$ neighbor submatrix $\mathbf{M} = \mathbf{T}([2,3,4], :)$ satisfies (theorem `erratum1_cramers_rule_and_4by4_counterexample`):
  - `unsignedCofactorNullVec M = ![1, 1, 0, 0]`,
  - `(M *ᵥ unsignedCofactorNullVec M) 0 = 2 ≠ 0` (failing $\mathbf{M}\mathbf{z} = \mathbf{0}$),
  - `(erratumTagMatrix *ᵥ unsignedCofactorNullVec M) 0 = 1 ≠ -1 = (Matrix.of (Fin.cases (erratumTagMatrix 0) M)).det` (failing Equation (20)),
  - whereas for the repaired vector `cofactorNullVec M = ![1, -1, 0, 0]`, `M *ᵥ cofactorNullVec M = 0` and `(erratumTagMatrix *ᵥ cofactorNullVec M) 0 = -1 = (Matrix.of (Fin.cases (erratumTagMatrix 0) M)).det`, while at the bottom row `(Matrix.of (Fin.snoc M (erratumTagMatrix 7))).det = 1` and `(erratumTagMatrix *ᵥ cofactorNullVec M) 7 = -1`.
- **Amended formalization**:
  In `Papers/arxiv_2501_05528/PluckerAndAspectRatio.lean`, `cofactorNullVec M c = (-1) ^ (c : ℕ) * (M.submatrix id (Fin.succAbove c)).det` satisfies `dotProduct_cofactorNullVec_eq_det`, `mulVec_cofactorNullVec`, `det_snoc_eq_neg_one_pow_mul_dotProduct`, and `projectedTags_cofactorNullVec_eq_pluckerMinor`.

---

### 2. Basis-Construction Matrix-Vector Product Count in the Tagging Complexity Comparison Prose

- **Source location**: `sec_tagging.tex`, Section 4.2 (*Asymptotic Complexity of Tagging*), comparison prose following the overall complexity display (line 196) of `arXiv:2501.05528v2`.
- **Note**:
  In the itemized step-by-step analysis (line 166), forming the sketch matrices $\mathbf{Y} = \mathbf{A}\boldsymbol{\Omega}$ and $\mathbf{Z} = \mathbf{A}^*\boldsymbol{\Psi}$ with $\boldsymbol{\Omega}, \boldsymbol{\Psi} \in \mathbb{R}^{N \times (3^d+1)r}$ is counted as $2(3^d + 1)r \times T_{\textup{mult}}$, and the reconstruction step (line 186) contributes $(3^d m + kb) \times T_{\textup{mult}}$. The combined overall complexity display formula (line 193) likewise writes $(2(3^d + 1)r + 3^d m + kb) \times T_{\textup{mult}}$. However, in the comparison prose immediately below that display (line 196), the basis-construction sample count $2(3^d + 1)r$ is miswritten as $2 \times 3^{d+1} r$ (replacing $3^d + 1$ by $3^{d+1}$). With $N = mb$, the basis-construction count is $2(3^d + 1)r$ and the combined matrix-vector product count is $2(3^d + 1)r + 3^d m + kb$.
- **Lean counterexample**:
  In `Papers/arxiv_2501_05528/WitnessesAndErrata.lean`, `tagging_complexity_exponent_counterexample` and `tagging_total_complexity_exponent_counterexample` (backed by `taggingBasisMatvecs_lt_paper_claimed` and `taggingTotalMatvecs_lt_paper_claimed` in `Papers/arxiv_2501_05528/Tagging.lean`) verify:
  - At $d = 1$ and $r = 1$, `taggingBasisMatvecs 1 1 = 8` whereas `2 * 3 ^ (1 + 1) * 1 = 18` ($8 \neq 18$).
  - At $d = 1, m = 2, r = 1, k = 1, b = 8$, `taggingTotalMatvecs 1 2 1 1 8 = 22` whereas `2 * 3 ^ (1 + 1) * 1 + 3 ^ 1 * 2 + 1 * 8 = 32` ($22 \neq 32$).
  - For every dimension $d \ge 0$ and oversampled rank $r > 0$, `taggingBasisMatvecs d r < 2 * 3 ^ (d + 1) * r`.
- **Amended formalization**:
  In `Papers/arxiv_2501_05528/Tagging.lean`, `taggingBasisMatvecs d r = 2 * (3 ^ d + 1) * r` and `taggingTotalMatvecs_eq` establishes `taggingTotalMatvecs d m r k b = 2 * (3 ^ d + 1) * r + 3 ^ d * m + k * b`.

## Source & Attribution

- **Title**: *Randomized Block Low-Rank Matrix Compression by Tagging* (compiled arXiv LaTeX source title: *Randomized Rank-Structured Matrix Compression by Tagging*)
- **Author(s)**: Katherine J. Pearce, Anna Yesypenko, James Levitt, Per-Gunnar Martinsson
- **Copyright**: Copyright © 2026 Katherine J. Pearce, Anna Yesypenko, James Levitt, Per-Gunnar Martinsson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.05528v2 (`arXiv:2501.05528v2`); DOI: https://doi.org/10.1137/25m175857x; SIAM Journal on Matrix Analysis and Applications (2026-06-15)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, theorems, witnesses, and counterexamples in `Papers.arxiv_2501_05528` are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no external axioms.

- **Formalized in full**:
  - Orthonormal column-space (`col`) and null-space (`null`) extraction via pivoted/QR bases, block matrix slicing, symmetric neighbor graphs `G : SimpleGraph (Fin b)`, closed neighborhoods $\mathcal{N}_i$, far-field complements $\mathcal{F}_i = [b] \setminus \mathcal{N}_i$, and uniform Block Low-Rank (BLR) factorizations $\mathbf{A} = \mathbf{U}\widetilde{\mathbf{A}}\mathbf{V}^* + \mathbf{B}$.
  - Randomized range-finding orthogonal projection and exact recovery under subspace capture (`range(B) ≤ range(B G)`), shared left/right cluster basis factorizations across far-field blocks, and existence of orthonormal uniform BLR factorizations whenever far-field block-row and block-column stacks have rank at most $k$.
  - Strongly admissible **block nullification** (Algorithm 1), including neighbor-submatrix rank bounds, null-space projector annihilation on $\mathcal{N}_i$, far-field sketch filtering, cluster basis recovery, and sample/matvec complexity counts.
  - **Tagging** for uniform BLR basis construction (Algorithm 2), including extended test matrices, $b \times (3^d + 1)$ tagging matrices, existence of unit null-space vectors $\mathbf{z}^{(i)} \in \ker(\mathbf{T}^{(i)})$ whenever $|\mathcal{N}_i| \le 3^d < \ell$, exact annihilation of near-field blocks in tagged sketch linear combinations, projected-tag far-field reduction, and exact sample/flop/matvec complexity formulas.
  - **Tagging matrix selection, Plücker geometry, and aspect ratios** (Section 5), including far-field aspect ratios $\rho^{(i)} \ge 1$, unit-aspect-ratio characterization, nonzero scalar and $\mathrm{GL}_{s+1}$ invariance, the repaired alternating-cofactor null-space formula and Laplace expansions, the Grassmannian Plücker embedding $\mathrm{Gr}(3^d+1, b) \to \mathbb{P}^{\binom{b}{3^d+1}-1}$ and universal quadratic Plücker relations, the empirical Plücker spread objective, and multi-tag unit-hypersphere/circle parameterizations.
  - **Naive RandSVD, Type A full reconstruction, distance-2 coloring, and tradeoffs** (Sections 6 and 7), including near-field masked test matrices, distance-2 conflict graphs, sparse structured identity probing, explicit $3^d$-coloring of $d$-dimensional Cartesian box grids (`(Fin d → Fin 3)`), 1D $b = 8$ probe verification, cross-algorithm matvec comparisons, and the AM-GM sample-storage balance at $b = \sqrt{3^d / k}\sqrt{N}$.
  - **Benchmark operators** (Section 7.1–7.2): the 2D Laplace Green's function matrix $\mathbf{A}_{ij} = \log \|x_i - x_j\|$ ($i \neq j$), $\mathbf{A}_{ii} = 0$ (symmetry, strict distance monotonicity, Euclidean isometry invariance) and the thin-slab Helmholtz frontal Schur complement $\mathbf{T}_{ff} = \mathbf{A}_{ff} - \mathbf{A}_{fi}\mathbf{A}_{ii}^{-1}\mathbf{A}_{if}$ (fast black-box matvec, internal elimination, invertibility and determinant identities).
  - **Non-degenerate intended-domain witnesses and formalization notes**: a full $16 \times 16$ ($b = 8, m = 2, k = 1, d = 1$) strongly admissible uniform BLR witness with full-rank $2 \times 2$ near-field blocks and nontrivial rank-1 far-field blocks, together with compiling counterexamples for the two compiled-source discrepancies recorded in `## Formalization Notes`.
- **Outside deterministic scope**:
  - The source paper's probabilistic concentration bounds for Gaussian, Haar, and equidistributed random matrices and its empirical MATLAB/Fortran runtime and error plots are stochastic/empirical statements; the deterministic range-finding subspace hypotheses and underlying analytical/algebraic operators are formalized.

## Module & Section Correspondence

| Compiled Source Section | Lean 4 Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2.1–2.3 (Notation, QR, `col`/`null`) | `Papers/arxiv_2501_05528/Defs.lean` | `colBasis`, `colBasis_proj_mul`, `nullBasis`, `mul_nullBasis_eq_zero`, `blockSubmatrix`, `rowBlock` |
| Section 2.5 (BLR, neighborhoods, Uniform BLR) | `Papers/arxiv_2501_05528/Defs.lean` | `closedNeighbors`, `farField`, `oneDimNeighborGraph`, `blockDiagMat`, `UniformBLRFactors`, `discrepancyMatrix` |
| Section 2.4 & 2.5.2 (Range-finding, shared bases) | `Papers/arxiv_2501_05528/UniformBLR.lean` | `rangefinderBasis`, `rangefinder_exact_recovery`, `farFieldRowBlocks`, `farFieldColBlocks`, `farField_block_factorization`, `uniformBLRCompress`, `exists_uniformBLR_of_farField_rank_le` |
| Section 3 & Algorithm 1 (Block nullification) | `Papers/arxiv_2501_05528/BlockNullification.lean` | `neighborTestSubmatrix`, `blockNullProjector`, `rowBlock_mul_blockNullProjector_eq_zero`, `blockNullification_rowSketch_eq`, `blockNullificationBLRFactors`, `blockNullTotalMatvecs_eq` |
| Section 4 & Algorithm 2 (Tagging & complexity) | `Papers/arxiv_2501_05528/Tagging.lean` | `extendedTestMatrix`, `taggingSubmatrix`, `taggingNullMatrix`, `taggingNullVec`, `exists_unit_taggingVec`, `tagging_rowSketch_eq`, `taggingBLRFactors`, `taggingBasisMatvecs`, `taggingTotalMatvecs_eq` |
| Section 5.1–5.3 (Aspect ratios, Plücker, multi-tag) | `Papers/arxiv_2501_05528/PluckerAndAspectRatio.lean` | `projectedTags`, `aspectRatio`, `one_le_aspectRatio`, `cofactorNullVec`, `dotProduct_cofactorNullVec_eq_det`, `mulVec_cofactorNullVec`, `det_snoc_eq_neg_one_pow_mul_dotProduct`, `taggingGrassmannian`, `taggingPluckerPoint`, `aeval_tagging_pluckerQuadric`, `pluckerSpreadObjective`, `multiTagVec`, `twoTagCircleVec` |
| Section 6, Algorithm 3, Table 1, Section 7 tradeoff | `Papers/arxiv_2501_05528/ReconstructionAndComplexity.lean` | `naiveRandSVDMaskedTest`, `reconstructUniformBLR`, `conflictGraph`, `sparseIdentityProbe`, `extractDiscrepancyFromProbes_eq`, `gridConflictColoring`, `figSparseIds_oneDim_eight`, `taggingBasisMatvecs_lt_blockNull_iff`, `sampleComplexity_am_gm`, `sampleComplexity_optimal_balance` |
| Section 7.1–7.2 (2D Laplace & thin-slab Schur) | `Papers/arxiv_2501_05528/Benchmarks.lean` | `laplaceKernel2D`, `laplaceKernel2D_isometry_add`, `helmholtzSchurComplement`, `helmholtzSchurComplement_mulVec`, `fromBlocks_mulVec_elim_internal`, `det_fromBlocks_eq_det_mul_helmholtzSchurComplement` |
| End-to-end witnesses & formalization notes | `Papers/arxiv_2501_05528/WitnessesAndErrata.lean` | `witnessU`, `witnessBLRMatrix`, `witnessBLRFactors_toMatrix_eq`, `witnessTagMatrix`, `erratum1_cramers_rule_and_4by4_counterexample`, `tagging_complexity_exponent_counterexample` |
