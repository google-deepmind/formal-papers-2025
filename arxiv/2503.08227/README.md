# arXiv:2503.08227v1 — Meshing Method to Build a Centrosymmetric Matrix for PDEs with Planar Symmetry

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **T. Thuillier**, *"Meshing method to build a centrosymmetric matrix to solve partial differential equations on an irreducible domain including a planar symmetry"* (`arXiv:2503.08227v1`, March 2025).

## Source & Attribution

- **Title**: *Meshing method to build a centrosymmetric matrix to solve partial differential equations on an irreducible domain including a planar symmetry*
- **Author(s)**: T. Thuillier
- **Copyright**: Copyright © 2025 T. Thuillier (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.08227 (`arXiv:2503.08227v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results in `Papers.arxiv_2503_08227` (Sections 1–4 and Appendix A of `arXiv:2503.08227v1`, building atop `PaperLib.LinearAlgebra.Matrix.CentrosymmetricInverse`) are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

- **Compiled-source coverage**: Every mathematical construction, hypothesis, continuous PDE/BC equivariance argument, neighbor-star FDM stencil theorem, FEM elementwise/prism assembly argument, `36 × 36` 3D Poisson numerical example (including its exact identification as a Section 2 neighbor-star matrix), and Good (1970) block-inversion/complexity result in `elsarticle-num-names.tex` is formalized. Note that `fig1.png`–`fig4.png` referenced in the LaTeX source are absent from the staged source directory, while all mathematical definitions, grid coordinates, and equations they illustrate are specified in the compiled LaTeX text and formalized here.

## Formalization Notes

All observations below refer strictly to the compiled text of `elsarticle-num-names.tex` in `arXiv:2503.08227v1` (up to `\end{document}`, excluding `%`-comments). Each minor typographical/indexing issue is accompanied by a Lean 4 counterexample and sharp repair under the paper's standing assumptions.

1. **Index formula in Eq. `\eqref{eq:centrosym}` (`elsarticle-num-names.tex:189`, `arXiv:2503.08227v1`)**:
   - Line 189 prints $M'_{N+1-n} = P_n$ ($n = 1, \dots, N$), whose index $N+1-n$ falls inside $\{1, \dots, N\}$ (already occupied by $M_n$) rather than $\{N+1, \dots, 2N\}$. Line 192 immediately below writes the intended formula $P_n = M'_{N'+1-n}$ ($N' = 2N$, i.e., $M'_{2N+1-n} = P_n$).
   - Formalized repair and counterexample: `Papers.arxiv_2503_08227.centrosymMesh`, `Papers.arxiv_2503_08227.centrosymMesh_inr_rev`, and `Papers.arxiv_2503_08227.eq_centrosym_printed_index_counterexample`.

2. **Repeated $h_y^{-2}$ in the 7-point Laplacian stencil `\eqref{eq:laplacian}` (`elsarticle-num-names.tex:225`, `arXiv:2503.08227v1`)**:
   - Line 225 prints the diagonal term as $-2(h_x^{-2} + h_y^{-2} + h_y^{-2}) f_{i,j,k}$ rather than $-2(h_x^{-2} + h_y^{-2} + h_z^{-2}) f_{i,j,k}$. When $h_y \neq h_z$ (e.g., the Section 3 spacings $h_x = 1/2, h_y = 1/3, h_z = 1/4$), the printed operator evaluates on $f \equiv 1$ to $14 \neq 0$ instead of annihilating constants.
   - Formalized repair and counterexample: `Papers.arxiv_2503_08227.repairedLaplacianStencil`, `Papers.arxiv_2503_08227.poissonStencilCoeff`, and `Papers.arxiv_2503_08227.eq_laplacian_printed_constant_counterexample`.

3. **Section 3 Neumann boundary plane labels and 1-based/0-based index slips (`elsarticle-num-names.tex:217,238,242`, `arXiv:2503.08227v1`)**:
   - Line 217 names `(xOy)` ($z = 0, k = 0$) and `(xOz)` ($y = 0, j = 0$) as the Neumann ($\mathcal{N}$) planes and Dirichlet ($\mathcal{D}$) elsewhere, which places $\mathcal{N}$ BCs on $k = 0$ and $\mathcal{D}$ BCs on its mirror $k = 3$ across $\Pi : z = \frac{3}{2} h_z$, breaking $\Pi$-symmetry of BC types; line 238 writes $\mathcal{D}$ while stating the $\mathcal{N}$ ghost-flux equation on `(yOz)`; and lines 238 and 242 write `j = 1` and `i = 1` while line 243 uses $0$-based grid indices $i \in [0,2], j \in [0,2], k \in [0,3]$. As confirmed by lines 233–242, the two $\Pi$-invariant Neumann faces are `(yOz)` ($i = 0$) and `(xOz)` ($j = 0$), with Dirichlet BCs elsewhere and strictly interior PDE nodes at $(1, 1, 1)$ and $(1, 1, 2)$.
   - Formalized repair and counterexamples: `Papers.arxiv_2503_08227.isDirichletBox`, `Papers.arxiv_2503_08227.boxBCType`, `Papers.arxiv_2503_08227.sec3_printed_bc_planes_not_centrosymmetric`, and `Papers.arxiv_2503_08227.box_neumann_face_zero_index`.

4. **Appendix A typography and complexity scaling note (`elsarticle-num-names.tex:193,283,287,290`, `arXiv:2503.08227v1`)**:
   - Lines 283 and 287 print an extra opening parenthesis in `((B-C)^{-1}` inside the unnumbered equations for $D$ and $E$.
   - Lines 193 and 290 describe both matrix entry storage ($N'^2 = 4N^2$ entries down to $2N^2$ entries in $(B+C, B-C)$ or $(D, E)$) and matrix inversion cost as scaling from $4N^2$ down to $2N^2$; `BlockInversion.lean` formalizes both the exact entry-count halving $4N^2 \to 2N^2$ (`centrosym_storage_complexity_reduction`) and the dense $O(N^3)$ arithmetic scaling $(2N)^3 = 8N^3 \to 2N^3$ (`centrosym_dense_cubic_complexity_reduction`).

## Module Map

| Module | Source Coverage | Key Formalized Declarations |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_2503_08227/Defs.lean) | Sections 1–2 & Appendix A shared types | `symmetryPlane`, `planeReflection`, `centrosymMesh`, `BoundaryCondType`, `IsSymmetricBCType`, `pdeSecondOrderOp`, `coordSecondOrderPDE`, `neumannBCOp`, `neighborStarOffDiag`, `neighborStarStencilMatrix`, `pdeLinearSystemRHS`, `femMassMatrix`, `femStiffnessMatrix`, `femDirichletMatrix`, `femLoadVector`, `femSystemRHS`, `centrosymBlockB`, `centrosymBlockC` |
| [SymmetryMeshing.lean](Papers/arxiv_2503_08227/SymmetryMeshing.lean) | Sections 1–2 & 4 (`\eqref{eq:partial}`, `\eqref{eq:AXB}`, `\eqref{eq:centrosym}`) | `planeReflection_signed_coord`, `strictHalfSpace_disjoint_plane_and_reflection`, `centrosymMesh_injective`, `centrosymMesh_notMem_symmetryPlane`, `not_centrosymMesh_injective_of_mem_symmetryPlane`, `dist_mesh_rev`, `angle_mesh_rev`, `coordSecondOrderPDE_eq_pdeSecondOrderOp`, `pdeSecondOrderOp_comp_affineIsometryEquiv`, `neumannBCOp_comp_affineIsometryEquiv`, `pde_reflection_solution_equivariance`, `neighborStarOffDiag_rev`, `neighborStarStencilMatrix_isCentrosymmetric`, `neighborStarStencilMatrix_system_arbitrary_rhs`, `eq_centrosym_printed_index_counterexample` |
| [FEMCentrosymmetry.lean](Papers/arxiv_2503_08227/FEMCentrosymmetry.lean) | Sections 2 & 4 (FEM, `Π`-overlapping prisms, joint non-vacuity) | `femMassMatrix_isCentrosymmetric`, `femStiffnessMatrix_isCentrosymmetric`, `femDirichletMatrix_isCentrosymmetric`, `femReactionDiffusionMatrix_isCentrosymmetric`, `femDirichletMatrix_system_arbitrary_rhs`, `femElementMesh_union_invariant`, `femMassMatrix_sum_elements_isCentrosymmetric`, `femStiffnessMatrix_sum_elements_isCentrosymmetric`, `femMassMatrix_union_eq_sum_elements`, `femStiffnessMatrix_union_eq_sum_elements`, `rectPrismOverlap_invariant`, `triPrismOverlap_invariant`, `euclidean3D_pde_fdm_fem_nonvacuity_witness` |
| [PoissonBoxExample.lean](Papers/arxiv_2503_08227/PoissonBoxExample.lean) | Section 3 (`\eqref{eq:poisson}`–`\eqref{eq:neumann}`) | `gridPoint`, `planeReflection_gridPoint`, `halfGrid_strict_side`, `classicalGridEquiv`, `centrosymGridEquiv`, `boxBCType`, `boxBCType_centrosym_isSymmetric`, `poissonStencilCoeff`, `poissonBoxMatrix`, `poissonBoxIntMatrix`, `poissonBoxCentrosymMatrix_isCentrosymmetric`, `not_poissonBoxClassicalMatrix_isCentrosymmetric`, `poissonBoxRHS`, `poissonBox_mulVec_dirichlet`, `poissonBox_mulVec_nonDirichlet`, `poissonBox_mulVec_eq_rhs_of_discretePDE`, `poissonBoxMatrix_centrosym_eq_neighborStarStencilMatrix`, `poissonBoxCentrosymMatrix_isCentrosymmetric_of_neighborStar`, `eq_laplacian_printed_constant_counterexample`, `sec3_printed_bc_planes_not_centrosymmetric`, `box_neumann_face_zero_index` |
| [BlockInversion.lean](Papers/arxiv_2503_08227/BlockInversion.lean) | Section 2 (line 193), Section 3 (`36 × 36` invertibility), Appendix A | `centrosym_block_representation`, `centrosym_inv_good_formula`, `centrosym_inv_of_isCentrosymmetric`, `centrosym_linear_system_decoupling`, `centrosym_decoupled_solve_formula`, `centrosym_storage_complexity_reduction`, `centrosym_dense_cubic_complexity_reduction`, `poissonBoxCentrosymMatrix`, `isUnit_poissonBoxCentrosymMatrix`, `poissonBoxCentrosymMatrix_goodBlock_inv`, `poissonBoxCentrosymMatrix_unique_solution_decoupled` |
| `PaperLib.LinearAlgebra.Matrix.CentrosymmetricInverse` | Appendix A & Good (1970) | `Matrix.isCentrosymmetric_adjugate`, `Matrix.isCentrosymmetric_inv`, `Matrix.IsCentrosymmetric.mulVec_reversal`, `Matrix.goodBlockMatrix`, `Matrix.isCentrosymmetric_iff_exists_goodBlockMatrix`, `Matrix.goodBlockMatrix_det`, `Matrix.isUnit_goodBlockMatrix_iff`, `Matrix.centroBlockOrth`, `Matrix.inv_goodBlockMatrix`, `Matrix.inv_goodBlockMatrix_field`, `Matrix.goodBlockMatrix_mulVec_iff` |

## Canonical Foundation Reuse

The formalization builds directly on `Mathlib` Euclidean reflection geometry (`EuclideanGeometry.reflection`), inner-product gradients (`HasGradientAt`, `gradient`), Bochner integrals (`MeasurePreserving.setIntegral_preimage_emb`), and nonsingular matrix inversion (`Matrix.mulVec_injective_iff_isUnit`), `TauCeti` Haar measure invariance (`AffineIsometryEquiv.measurePreserving`), and `PaperLib` centrosymmetric matrix block theory (`PaperLib.LinearAlgebra.Matrix.Centrosymmetric` and `PaperLib.LinearAlgebra.Matrix.CentrosymmetricInverse`).
