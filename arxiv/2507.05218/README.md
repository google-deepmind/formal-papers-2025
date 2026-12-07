# Formalization of `arxiv-2507.05218`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Moreno Pintore and Bruno Després, *A 3D Machine Learning based Volume Of
Fluid scheme without explicit interface reconstruction* (`arXiv:2507.05218v1`).

## Source & Attribution

- **Title**: *A 3D Machine Learning based Volume Of Fluid scheme without explicit interface
  reconstruction*
- **Author(s)**: Moreno Pintore, Bruno Després
- **Copyright**: Copyright © 2025 Moreno Pintore, Bruno Després (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.05218 (`arXiv:2507.05218v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes)
  are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live inside `namespace Papers.arxiv_2507_05218` (exported by
`Papers/arxiv_2507_05218.lean`) and are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

The formalization covers all mathematical definitions, constructions, lemmas, remarks, and
analytical properties of the compiled preprint (`main.tex`,
`arXiv:2507.05218v1`):

- **Sections 1 & 2 (Mesh, volume fractions, neural network architecture, dataset, and loss)**:
  incompressible conservation-to-advection PDE identity, 3D Cartesian cells and volume fractions,
  cubic stencils, feedforward neural network hidden-layer recurrence, ReLU `minmod` realization,
  the five-layer `[28, 50, 50, 50, 50, 1]` VOF-ML network (`9151` trainable parameters), training
  dataset bounds, and MSE/MAE loss functionals.
- **Section 2.2 & Appendix A (Synthetic training geometries and parameterizations)**: Archimedes
  cylinder-to-sphere projection (Remark A.1), Fibonacci spiral sphere discretization and convex-hull
  ellipsoid polytopes (Remark 2.2), 3D Euler rotation matrices, one-/two-/three-plane regions,
  parametric ellipsoids and scaling endpoints, and non-convexity of complementary regions.
- **Section 3.1 & Section 3.1.1 (3D cubic symmetries and symmetry-enforcing networks)**: the
  octahedral group `O_h ≃* S_4 × ℤ_2` (order `48`) via `EuclideanGeometry.SignedPerm 3`,
  generation by `T₁`–`T₄`, the flux-preserving subgroup `S_= ≃* D_4` (order `8`), the `6`-element
  left-coset transversal `T₁ · T₂` (`6 × 8 = 48`), geometric volume-fraction stencil equivariance,
  exact outgoing `x`-flux invariance under `S_=` versus variation under `T₁, T₂`, `6`-fold dataset
  enrichment (`24,000 × 6 = 144,000`, Table 1), Lemmas 3.1 and 3.2, and equal-depth
  `NeuralNetwork.ANN` constructions (`symmetrizedANN`, `additiveANN`, `combinedSymmANN`,
  `sampleCombinedVofmlANN`).
- **Sections 2.4 & 3.2 (Directional splitting, admissibility projection, and DMP)**: six-face
  finite-volume update, directional splitting (`sweepX`/`sweepY`/`sweepZ` and signed sweeps),
  upwind stencil alignment, exact periodic discrete volume conservation, complementary-fluid
  evolution, admissibility interval `[m^x, M^x]`, metric projection bridged to `Set.projIcc`,
  repaired Lemma 3.3 discrete maximum principle, Definition 3.5 final symmetrized+projected VOF-ML
  flux (`vofmlFinalFlux`, `vofmlFinalFluxANN`) with fluid-switch additivity and equivariance, and
  concrete non-vacuity witnesses on `ZMod 4³`.
- **Sections 4, 4.1–4.3 & Appendix B (Benchmarks, reference schemes, Test 3 normalization, and
  hybridization)**: continuous and discrete relative $L^1$ error metrics, Test 1–3 domains,
  geometries, and divergence-free velocity fields (including diagonal-derivative vanishing in Test 2
  and non-vanishing with uniform speed bound `|u_d| ≤ 2` in Test 3), upwind unit-Courant exactness,
  exact 1D sharp-interface advection for Limited Downwind, Section 4.3 coupled two-fluid
  normalization wired to `vofmlFinalFluxANN` and `test3Velocity`, mixed-cell metrics `R_mix` and
  `R_mix^{T/0}`, and the Appendix B hybrid VOF-ML / Limited Downwind scheme with conservation,
  fluid-switch additivity, and unconditional `[0, 1]` preservation.

Empirical numerical simulation outputs, ADAM/BFGS training runs, convergence-rate plots, and
benchmark tables (Tables 2–5 and Figures 8–13 in Section 4) are experimental results rather than
mathematical theorems and are not reproduced numerically; the mathematical definitions, error
metrics, benchmark fields, and analytical properties underlying those experiments are formalized.

Four minor compiled-source discrepancies in `arXiv:2507.05218v1` (Eq. (1.1), stencil cardinality
prose, subgroup terminology for `S_≠`, and the Section 3.2 Lemma 3.3 / Eq. (3.7) / Remark 3.4
post-update superscript and missing `y`/`z` flux hypotheses) are documented with formal counterexample
witnesses and sharp repairs in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Sections | Key Contents |
| --- | --- | --- |
| `Papers/arxiv_2507_05218.lean` | All | Top-level export umbrella |
| `Papers/arxiv_2507_05218/MeshArchitecture.lean` | §1, §2–§2.3, §3.2, §4 | Cartesian cells, volume fractions, stencil cardinality, ANN recurrence, ReLU `minmod`, `[28,50,50,50,50,1]` network (`9151` params), MSE/MAE losses |
| `Papers/arxiv_2507_05218/SyntheticGeometry.lean` | §2.2, Rem. 2.2, App. A, Rem. A.1 | Archimedes sphere map, Fibonacci spiral & convex-hull ellipsoid polytope, Euler rotations, 1-/2-/3-plane & ellipsoid parameterizations |
| `Papers/arxiv_2507_05218/BenchmarkFields.lean` | §1, §4.1–§4.3 | Incompressible conservation-to-advection PDE identity (`divergence`), relative $L^1$ error metrics, Test 1–3 geometries and velocity fields |
| `Papers/arxiv_2507_05218/CubicSymmetries.lean` | §3.1 | `O_h ≃* S_4 × ℤ_2` via `SignedPerm 3`, orthogonal volume-preserving action on `ℝ³`, generators `T₁`–`T₄` |
| `Papers/arxiv_2507_05218/FluxSubgroups.lean` | §3.1 | `S_= ≃* D_4` (order 8), `⟨T₁ ∪ T₂⟩` (order 24), `6`-element transversal `T₁ · T₂` (`6 × 8 = 48`) |
| `Papers/arxiv_2507_05218/StencilSymmetries.lean` | §3.1, §4 Table 1 | 3D stencil `O_h`-actions, geometric stencil equivariance, exact outgoing `x`-flux invariance/variation, `6`-fold dataset enrichment (`144,000`) |
| `Papers/arxiv_2507_05218/SymmetryNetworks.lean` | §3.1.1 (Lem. 3.1, Lem. 3.2) | `symmetrizeFlux`, `additiveFlux`, `combinedSymmFlux`, equal-depth `symmetrizedANN`/`additiveANN`/`combinedSymmANN`, `sampleCombinedVofmlANN` |
| `Papers/arxiv_2507_05218/DirectionalSplitting.lean` | §2.4 (Def. 2.3), §3.2 | 6-face FV update, directional & signed sweeps, `CubeSymmetry` upwind stencil alignment, conservation, `[m^x, M^x]` bounds, `Set.projIcc` bridge |
| `Papers/arxiv_2507_05218/ProjectedScheme.lean` | §3.2 (Lem. 3.3, Rem. 3.4, Def. 3.5) | Repaired DMP, Section 3.2 counterexamples, `vofmlFinalFlux`/`vofmlFinalFluxANN`, fluid-switch additivity & equivariance, `ZMod 4³` witness |
| `Papers/arxiv_2507_05218/HybridScheme.lean` | §4, §4.3, App. B | Upwind & Limited Downwind (exact 1D sharp-interface advection), Test 3 two-fluid normalization wired to `vofmlFinalFluxANN` & `test3Velocity`, mixed-cell metrics, hybrid VOF-ML |

## Formalization Notes

Compiled source: `main.tex` (`arXiv:2507.05218v1`, Moreno Pintore
and Bruno Després, *A 3D Machine Learning based Volume Of Fluid scheme without explicit interface
reconstruction*).

Every discrepancy listed below is a literal statement mismatch in the compiled preprint
`arXiv:2507.05218v1`, accompanied by a formal counterexample or witness theorem proved under
standard Lean axioms inside `namespace Papers.arxiv_2507_05218` together with the repaired
mathematical statement and all downstream results.

### 1. Extraneous trailing factor in the non-conservative advection display (Section 1, Eq. (1.1))

- **Location**: Section 1, Eq. (1.1) (`main.tex:98`, `arXiv:2507.05218v1`).
- **Compiled statement**: Eq. (1.1) writes
  `∂_t α + ∇ · (α u) = ∂_t α + u · ∇α u = 0` for a divergence-free velocity field `∇ · u = 0`,
  containing an extraneous trailing factor `u`.
- **Formal witness and repair**:
  - Repair: `Papers.arxiv_2507_05218.divergence_smul_eq_dotProduct_of_divergence_zero` and
    `Papers.arxiv_2507_05218.conservation_pde_iff_advection_pde` (`BenchmarkFields.lean`) prove
    that for differentiable `α`, `u` with `∇ · u = 0`, `∇ · (α u) = u · ∇α` and hence
    `∂_t α + ∇ · (α u) = 0 ↔ ∂_t α + u · ∇α = 0`.
  - Discrepancy witness: `Papers.arxiv_2507_05218.divergence_smul_ne_advection_mul_vel_witness`
    (`BenchmarkFields.lean`) exhibits a constant divergence-free velocity field `u = (2, 0, 0)` and
    linear scalar field `α(x) = x_0` for which `∇ · (α u) = 2 ≠ 4 = (u · ∇α) u_0`.

### 2. Stencil cardinality written as `m³` instead of `(2m + 1)³` (Section 2, Section 2.1, Section 2.2)

- **Location**: Sections 2, 2.1, and 2.2 (`main.tex:143–145`, `198`, `377`,
  `arXiv:2507.05218v1`).
- **Compiled statement**: Section 2 defines the cubic stencil of margin `m ∈ ℕ` around `C_{i,j,k}`
  as `S_{i,j,k}^m = {(i', j', k') : |i - i'| ≤ m, |j - j'| ≤ m, |k - k'| ≤ m}`, while the
  surrounding prose states that `S_{i,j,k}^m` has `m³` cells and writes `a_0 = m³ + 1` (Section 2.1,
  line 198; Section 2.2, line 377 also writes `α : ℝ^{m³+1} × ℝ → ℝ` for the exact flux map of the
  pair `(x, β)`). By contrast, Section 4 (line 935) correctly sets `a_0 = 3³ + 1 = 28` for the
  `3 × 3 × 3` stencil (`m = 1`).
- **Formal witness and repair**:
  - Repair: `Papers.arxiv_2507_05218.card_stencilIndices` (`MeshArchitecture.lean`) proves
    `card(S_{i,j,k}^m) = (2m + 1)³` for every `m : ℕ` (in particular `27 = 3³` at `m = 1`,
    `card_stencilIndices_one`, matching `inDim_mkVofmlANN_eq_card_stencilIndices_succ`).
  - Discrepancy witness: `Papers.arxiv_2507_05218.card_stencilIndices_ne_pow_three` and
    `Papers.arxiv_2507_05218.card_stencilIndices_two_ne_two_pow_three` (`MeshArchitecture.lean`)
    prove `(2m + 1)³ ≠ m³` for all `m : ℕ` (e.g., `125 ≠ 8` at `m = 2`).

### 3. Flux-varying set `S_≠` described as a subgroup of `O_h` (Section 3.1)

- **Location**: Section 3.1 (`main.tex:615–627`, `arXiv:2507.05218v1`).
- **Compiled statement**: Lines 615–627 refer to both `S_=` (generated by `T_3` and `T_4`) and
  `S_≠` (obtained from `T_1` and `T_2`) as "two sub-groups of the symmetry group", and Section 4
  (line 955) multiplies the dataset size by `6` using `S_≠`.
- **Formal witness and repair**:
  - `Papers.arxiv_2507_05218.fluxPreservingSubgroup` (`S_= = ⟨T_3 ∪ T_4⟩`, `FluxSubgroups.lean`)
    is indeed a subgroup of `O_h` of order `8` (`fluxPreservingSubgroupMulEquivDihedral`,
    `S_= ≃* D_4`).
  - The subgroup generated by `T_1` and `T_2` (`fluxVaryingSubgroup`, `FluxSubgroups.lean`) has
    order `24` (`card_fluxVaryingSubgroup`), whereas the `6`-element product set
    `T_1 · T_2` (`fluxVaryingTransversal`, `card_fluxVaryingTransversal`) used for `6`-fold dataset
    enrichment is an exact left-coset transversal of `S_=` in `O_h` (`transversalMulEquiv`,
    `6 * 8 = 48`) that is not closed under multiplication:
    `Papers.arxiv_2507_05218.not_closed_mul_fluxVaryingTransversal` (`FluxSubgroups.lean`) proves
    `reflX * rotCyclicAxes ∉ fluxVaryingTransversal`.

### 4. Section 3.2 Discrete Maximum Principle statement and post-update superscript `α^x` (Lemma 3.3, Eq. (3.7), and Remark 3.4)

- **Location**: Section 3.2, Lemma 3.3 and Eq. (3.7) (`main.tex:833–846`), and Remark 3.4
  (`main.tex:878–897`) (`arXiv:2507.05218v1`).
- **Compiled statements**:
  1. Lemma 3.3 (lines 833–846) assumes `0 ≤ α_{i,j,k} ≤ 1`, `0 ≤ α^x_{i,j,k} ≤ 1`, and flux bounds
     only for the `x`-direction fluxes `α_{i+1/2,j,k}`, yet concludes that the final three-sweep
     update satisfies `0 ≤ ᾱ_{i,j,k} ≤ 1` without imposing admissibility bounds on the
     `y`- and `z`-sweep fluxes.
  2. Both Eq. (3.7) in Lemma 3.3 (lines 840–842) and the following Remark 3.4 (lines 888–896)
     print the post-update cell value `α^x_{i,j,k}` instead of the pre-update value `α_{i,j,k}`
     inside the admissibility bounds `m^x_{i,j,k} = max(0, 1 - (1/β_x)(1 - α^x_{i,j,k}))` and
     `M^x_{i,j,k} = min(1, (1/β_x) α^x_{i,j,k})`, while Remark 3.4 (lines 895–896) states that the
     upwind choice `α_{i+1/2,j,k} = α_{i,j,k}` satisfies all inequalities under `β_x ≤ 1`.
- **Formal witnesses and repairs**:
  - Counterexample 1: `Papers.arxiv_2507_05218.exists_counterexample_literal_lemma_final_bounds`
    (`ProjectedScheme.lean`) constructs a non-constant `[0, 1]`-valued field on `ZMod 3³`, positive
    mesh/time parameters with `0 < β_x, β_y, β_z ≤ 1`, `x`-fluxes satisfying all literal hypotheses
    of Lemma 3.3, and an explicit ReLU `NeuralNetwork.ANN` (`counterexampleReLUANN`) for the
    unprojected `y`- and `z`-fluxes such that `splitStep3D ... 0 0 0 < 0`.
  - Counterexample 2:
    `Papers.arxiv_2507_05218.exists_counterexample_postupdate_upwind_admissibility`
    (`ProjectedScheme.lean`) constructs a `[0, 1]`-valued field on `ZMod 3³` with `β_x = 3/4` and
    upwind flux `fluxX = α` where `0 ≤ α^x ≤ 1` everywhere, yet `min(1, (1/β_x) α^x_{0,0,0}) <
    fluxX_{0,0,0}`.
  - Sharp repairs: `Papers.arxiv_2507_05218.self_mem_fluxBounds` and
    `Papers.arxiv_2507_05218.fluxLowerBound_le_fluxUpperBound` (`DirectionalSplitting.lean`),
    together with `Papers.arxiv_2507_05218.sweepX_mem_Icc`, `sweepY_mem_Icc`, `sweepZ_mem_Icc`,
    `splitStep3D_mem_Icc`, `vofmlSplitStep3D_mem_Icc`, and `vofmlSplitStep3D_finalANN_mem_Icc`
    (`ProjectedScheme.lean`), establish compatibility of the pre-update bounds
    `[m^x_{i,j,k}, M^x_{i,j,k}]` and the unconditional three-sweep discrete maximum principle once
    pre-update admissibility is enforced in each directional sweep (`x`, `y`, and `z`).
