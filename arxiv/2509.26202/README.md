# Perron–Frobenius Theorem for Dual Tensors and Its Applications (`arXiv:2509.26202`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every compiled definition, lemma, theorem, four-step procedure, and figure/table computation in Changjiang Bu, Yue Chu, Qingying Zhang, and Jiang Zhou, *Perron-Frobenius theorem for dual tensors and its applications* (`arXiv:2509.26202`, submitted `2025-09-30`, compiled from `0928.tex` up to `\end{document}`, with `graph1.png` and `hypergraph2.png`).

All declarations live strictly inside `namespace Papers.arxiv_2509_26202` and are verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms and zero axiomatized external theorems. Four minor discrepancies identified in the source preprint admit local adjusted formulations so that all main results hold under those repairs; explicit counterexamples and exact amended statements are proved under standard Lean axioms in [`Errata.lean`](Papers/arxiv_2509_26202/Errata.lean) and documented in `## Formalization Notes`.

## Formalization Notes

The notes below record the four minor mathematical discrepancies encountered while formalizing Changjiang Bu, Yue Chu, Qingying Zhang, and Jiang Zhou, *Perron-Frobenius theorem for dual tensors and its applications* (`arXiv:2509.26202`, compiled source `0928.tex`). Each item admits a direct, locally isolated repair under which all downstream theory in Sections 3–5 holds in full. All counterexamples below are proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in [`Errata.lean`](Papers/arxiv_2509_26202/Errata.lean) inside `namespace Papers.arxiv_2509_26202`, with all standing and local hypotheses jointly verified on concrete carriers.

### 1. Theorem 3.2(2): Unit-norm scaling of `y = (x_sᵀ x_s)⁻¹ x_s` (`0928.tex:186-187`, `206`)

- **Compiled statement (`0928.tex:186-187`)**: Theorem 3.2(2) defines $y$ as *"the unique positive unit vector $y$ such that $y^\top M = 0$. Moreover, if $\mathcal{A}_s$ is symmetry, then $y = (x_s^\top x_s)^{-1} x_s$."* The proof (`0928.tex:206`) repeats that $y = (x_s^\top x_s)^{-1} x_s$.
- **Note**: When $\mathcal{A}_s$ is symmetric, $M$ is symmetric and $y_0 = (x_s^\top x_s)^{-1} x_s$ is indeed a positive left nullvector ($y_0^\top M = 0$). However, its Euclidean norm is $\|y_0\|_2 = \|x_s\|_2^{-1}$, which equals $1$ if and only if $\|x_s\|_2 = 1$ (a condition neither assumed in Theorem 3.2 nor satisfied by the Section 4 normalization $\|x_s\|_m = 1$ when $m \ge 3$).
- **Counterexamples (`Errata.lean`)**:
  - `Papers.arxiv_2509_26202.thm3_2_unit_norm_erratum`: on the `2`-uniform symmetric weakly irreducible nonnegative tensor `Hypermatrix.allDistinctTensor 2` over `Fin 2` with $\lambda = 1$ and $x_s = (2, 2)^\top$, the vector $y = (x_s^\top x_s)^{-1} x_s = (1/4, 1/4)^\top$ satisfies $y > 0$ and $y^\top M = 0$, yet $\sum_i y_i^2 = 1/8 \neq 1$.
  - `Papers.arxiv_2509_26202.thm3_2_unit_norm_erratum_normalized_m3`: on the single $3$-edge connected $3$-uniform hypergraph on `Fin 3` normalized by $\|x_s\|_3^3 = 1$, $(x_s^\top x_s)^{-1} x_s$ still fails Euclidean unit norm ($\sum_i y_i^2 = 3^{1/3} \neq 1$).
- **Formalized repair (`DualTensorSpectrum.lean`)**: `thm3_2_of_isDualEigenvector` and `thm3_2` prove that the unique positive Euclidean-unit left nullvector in the symmetric case is $y = \|x_s\|_2^{-1} x_s = (\sqrt{x_s^\top x_s})^{-1} x_s$, while preserving the scale-invariant formula $\lambda_d = (x_s^\top (\mathcal{A}_d x_s^{m-1})) / (x_s^\top x_s^{[m-1]})$.

### 2. Theorem 3.2(4): Group-inverse formula `x_d = M^\# (A_d - λ_d I) x_s^{m-1}` without symmetry (`0928.tex:193`, `223-227`)

- **Compiled statement (`0928.tex:193`)**: Theorem 3.2(4) asserts without assuming symmetry of $\mathcal{A}_s$: *"If $x_s^\top x_d = 0$, then $x_d = M^\#(\mathcal{A}_d - \lambda_d \mathcal{I})x_s^{m-1}$."* The proof (`0928.tex:227`) writes *"Since $x_s^\top M^\# = 0$..."*.
- **Note**: For a general (non-symmetric) weakly irreducible nonnegative tensor $\mathcal{A}_s$, the linearization matrix $M$ need not be symmetric, so $x_s$ need not be a left nullvector of $M$ ($x_s^\top M = 0$ and $x_s^\top M^\# = 0$ can fail, whereas the left nullvector $y^\top M = 0$ satisfies $y^\top M^\# = 0$). Consequently, the orthogonality condition $x_s^\top x_d = 0$ does not eliminate the nullspace component $c x_s$ unless $\mathcal{A}_s$ is symmetric (as in Section 4) or $y^\top x_d = 0$.
- **Counterexample (`Errata.lean`)**:
  - `Papers.arxiv_2509_26202.thm3_2_drazin_unsymmetric_erratum`: for $m = 2$ on `Fin 2` with irreducible nonnegative $\mathcal{A}_s = \bigl(\begin{smallmatrix} 0 & 1 \\ 4 & 0 \end{smallmatrix}\bigr)$, $\mathcal{A}_d = \bigl(\begin{smallmatrix} 1 & 0 \\ 0 & 0 \end{smallmatrix}\bigr)$, $\lambda = 2 + \tfrac{1}{2}\varepsilon$, $x_s = (1, 2)^\top$, and $x_d = (\tfrac{1}{5}, -\tfrac{1}{10})^\top$, all hypotheses of Theorem 3.2(4) hold including $x_s^\top x_d = 0$, yet $M^\# (\mathcal{A}_d - \lambda_d I) x_s = (\tfrac{1}{8}, -\tfrac{1}{4})^\top \neq x_d$.
- **Formalized repairs (`DualTensorSpectrum.lean`)**: `thm3_2_of_isDualEigenvector` and `thm3_2` prove all three sharp statements: (i) $y^\top x_d = 0 \implies x_d = M^\# b$ for any positive left nullvector $y^\top M = 0$; (ii) under symmetry of $\mathcal{A}_s$, $x_s^\top x_d = 0 \implies x_d = M^\# b$ (which suffices for all hypergraph results in Section 4); and (iii) in general under $x_s^\top x_d = 0$, $x_d = M^\# b - \frac{x_s^\top (M^\# b)}{x_s^\top x_s} x_s$.

### 3. Section 4: Omitted minus sign on off-diagonal entries of `M(H, x_s)` (`0928.tex:257-260`)

- **Compiled display (`0928.tex:257-260`)**: The off-diagonal entry ($u \sim v$) of $M(H, x_s)$ is printed as $+\sum_{\{u, v\} \subseteq e \in E(H)} x_s^{e \setminus \{u, v\}}$, omitting the leading minus sign.
- **Note**: In Theorem 3.1 (`0928.tex:138`), $M = (m - 1)(\lambda_s \operatorname{diag}(x_s)^{m-2} - A)$. Substituting $\mathcal{A}_s = \mathcal{A}_H$ (whose non-zero entries are $\frac{1}{(m-1)!}$) produces off-diagonal entries $-\sum_{\{u, v\} \subseteq e \in E(H)} x_s^{e \setminus \{u, v\}}$. With a positive sign, $M(H, x_s)$ is neither a Z-matrix nor a singular M-matrix and fails $M(H, x_s) x_s = 0$, contradicting Theorem 4.1 (`0928.tex:267-276`) and the numerical calculations in Section 5.
- **Counterexamples (`Errata.lean`)**:
  - `Papers.arxiv_2509_26202.hypergraphDualMatrixLiteral_sign_erratum`: on $K_2$ ($m = 2$, `Fin 2`, $\lambda_s = 1$, $x_s = (1, 1)^\top$), the literal unsigned expression `hypergraphDualMatrixLiteral` equals $\bigl(\begin{smallmatrix} 1 & 1 \\ 1 & 1 \end{smallmatrix}\bigr)$, violating `IsZMatrix`, `IsSingularMMatrix`, and $M_{\mathrm{lit}} x_s = 0$, while the repaired `hypergraphDualMatrix` equals $\bigl(\begin{smallmatrix} 1 & -1 \\ -1 & 1 \end{smallmatrix}\bigr)$ and satisfies all required properties.
  - `Papers.arxiv_2509_26202.hypergraphDualMatrixLiteral_sign_erratum_m3`: on the single $3$-edge connected $3$-uniform hypergraph on `Fin 3` ($\lambda_s = 1$, $x_s = (1, 1, 1)^\top$), `hypergraphDualMatrixLiteral` again fails `IsZMatrix`, `IsSingularMMatrix`, and $M_{\mathrm{lit}} x_s = 0$.
- **Formalized repair (`HypergraphCentrality.lean`)**: `hypergraphDualMatrix` incorporates the minus sign on off-diagonal entries and is proved equal to `dualLinearization hm (H.adjTensor m) lam_s xs` (`hypergraphDualMatrix_eq_dualLinearization`), establishing Theorems 4.1–4.2 and reproducing Tables 1, 3, and 4 exactly.

### 4. Section 5: General ranking remark for perturbed hyperedges (`0928.tex:380`)

- **Compiled prose remark (`0928.tex:380`)**: After Table 3, the text concludes *"when a hyperedge $e_1$ is perturbed, and vertices $i \in e_1$, $j \notin e_1$ with $(x_s)_i = (x_s)_j$, then $(x_d)_i > (x_d)_j$."*
- **Note**: While true in the concrete examples of Tables 1, 3, and 4 (all verified in `CentralityExamples.lean`), this inequality does not hold universally across $m$-uniform connected hypergraphs—not even for connected $3$-regular simple graphs ($m = 2$) under symmetric unit-weight perturbation of a single edge $e_1$. By Theorem 4.2, the sign of $(x_d)_i - (x_d)_j$ depends on the full pseudo-inverse action $(e_i^\top - e_j^\top) M(H, x_s)^\# (\mathcal{A}_d - \lambda_d \mathcal{I}) x_s^{m-1}$, so a vertex $j \notin e_1$ adjacent to an endpoint of $e_1$ within a dense local triangle can achieve a strictly larger $x_d$ score than the opposite endpoint $i \in e_1$.
- **Counterexample (`Errata.lean`)**:
  - `Papers.arxiv_2509_26202.hypergraph_perturbed_ranking_erratum`: on the connected $3$-regular graph `errataGraph` on `Fin 12` (treated as a $2$-uniform connected hypergraph $H$), perturbing edge $e_1 = \{2, 3\}$ gives uniform $(x_s)_k = 12^{-1/2}$ with $3 \in e_1$ and $5 \notin e_1$, yet $(x_d)_3 = \frac{34}{36} \cdot 12^{-1/2} < \frac{37}{36} \cdot 12^{-1/2} = (x_d)_5$.
- **Formalization note**: The remark at `0928.tex:380` is not cited by any theorem in Section 4 or Section 5; the exact general comparison criterion is Theorem 4.2 (`Papers.arxiv_2509_26202.thm4_2`), and the concrete Table 1, Table 3, and Table 4 rankings are formally verified in [`CentralityExamples.lean`](Papers/arxiv_2509_26202/CentralityExamples.lean).

## Source & Attribution

- **Title**: *Perron-Frobenius theorem for dual tensors and its applications*
- **Author(s)**: Changjiang Bu, Yue Chu, Qingying Zhang, Jiang Zhou
- **Copyright**: Copyright © 2025 Changjiang Bu, Yue Chu, Qingying Zhang, Jiang Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.26202 (`arXiv:2509.26202v1`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Shared Mathematical Carriers

The formalization builds directly on canonical shared carriers across `Mathlib`, `TauCeti`, and `PaperLib`:

- **Dual numbers**: `DualNumber ℝ` (`ℝ[ε]`, `TrivSqZeroExt`) via `Mathlib.Algebra.DualNumber`, `TauCeti.Algebra.DualNumber.Basic`, and `PaperLib.Algebra.DualNumber.{Basic,Matrix}`.
- **Nonnegative tensors and Perron–Frobenius theory**: `Hypermatrix m V R`, `powVec`, `IsSymmetric`, `IsNonneg`, `IsWeaklyIrreducible`, `contract`, `unitTensor`, `spectralRadius`, `perronEigenvector`, `unitSphereNonneg`, and `uniformVec` via `PaperLib.LinearAlgebra.NonnegativeTensor.{Basic,PerronFrobenius,Digraph,WeaklyIrreducible}`.
- **M-matrices and generalized inverses**: `Matrix.IsZMatrix`, `IsMMatrix`, `IsNonsingularMMatrix`, `IsSingularMMatrix`, `IsAlmostNonsingularMMatrix`, `IsBlockIrreducible`, `IsInnerInverse`, `IsGroupInvertible`, and `drazinInverse` via `PaperLib.LinearAlgebra.Matrix.{GeneralizedInverse,GroupInverse,MMatrix,MMatrixInverse}` and `PaperLib.RingTheory.GeneralizedInverse.Drazin`.
- **Graphs and hypergraphs**: `SimpleGraph`, `SimpleGraph.toHypergraph`, `TauCeti.UniformHypergraph`, `Hypergraph`, `Hypergraph.adjTensor`, `Hypergraph.IsUniform`, `Hypergraph.IsConnected`, and `Hypergraph.IsRegularOfDegree` via `Mathlib.Combinatorics.Hypergraph.Basic`, `TauCeti.Combinatorics.Hypergraph.Basic`, and `PaperLib.Combinatorics.Hypergraph.{Defs,Component,SpectralTensor,SpectralDigraph,TreeLike}`.

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| [`../arxiv_2509_26202.lean`](Papers/arxiv_2509_26202/) | Umbrella export | Re-exports all five modules under `Papers.arxiv_2509_26202` |
| [`MatrixTensorBackground.lean`](Papers/arxiv_2509_26202/MatrixTensorBackground.lean) | §§1–2 (`0928.tex:62-128`) | `IsPosDualNumber`, `IsPosDualVec`, `stdPartVec`, `dualPartVec`, `mkDualVec`, `stdPartTensor`, `dualPartTensor`, `mkDualTensor`, `IsDualEigenvector`, `IsDualEigenvalue`, `lem2_1`, `lem2_2`, `lem2_3`, `assocDigraph`, `isStronglyConnected_assocDigraph_iff_isWeaklyIrreducible`, `lem2_4` |
| [`DualTensorSpectrum.lean`](Papers/arxiv_2509_26202/DualTensorSpectrum.lean) | §3 (`0928.tex:129-246`) | `modeSliceMatrix`, `symmetricTensorMatrix`, `dualLinearization`, `dualLinearization_of_isSymmetric`, `thm3_1`, `thm3_1_isSymmetric`, `thm3_2_of_isDualEigenvector`, `thm3_2`, `thm3_3` |
| [`HypergraphCentrality.lean`](Papers/arxiv_2509_26202/HypergraphCentrality.lean) | §4 (`0928.tex:248-295`) | `hypergraphDualMatrix`, `hypergraphDualMatrixLiteral`, `hypergraphDualMatrix_eq_dualLinearization`, `thm4_1_of_isDualEigenvector`, `thm4_1`, `existsUnique_centralityPair`, `centralityEigenvalue`, `centralityVector`, `stepsCentralityVector`, `stepsCentralityVector_eq`, `thm4_2`, `hypergraphDualMatrix_toHypergraph`, `contract_adjTensor_toHypergraph`, `stdPartVec_centralityVector_eq_uniformVec_of_regular`, `centralityVector_eq_of_solve` |
| [`CentralityExamples.lean`](Papers/arxiv_2509_26202/CentralityExamples.lean) | §5 (`0928.tex:300-400`, `graph1.png`, `hypergraph2.png`, Tables 1, 3, 4) | `stdPartVec_centralityVector_indep`, `fig1Graph`, `fig1Perturb`, `fig1_centrality_exact`, `fig1_table1_bounds`, `fig1_ranking`, `fig2Uniform`, `fig2Hypergraph`, `edgePerturb3`, `fig2_table3_exact`, `fig2_table3_bounds`, `fig2_table3_ranking`, `fig2_table4_exact`, `fig2_table4_bounds`, `fig2_table4_ranking` |
| [`Errata.lean`](Papers/arxiv_2509_26202/Errata.lean) | Source discrepancies | `thm3_2_unit_norm_erratum`, `thm3_2_unit_norm_erratum_normalized_m3`, `thm3_2_drazin_unsymmetric_erratum`, `hypergraphDualMatrixLiteral_sign_erratum`, `hypergraphDualMatrixLiteral_sign_erratum_m3`, `errataGraph`, `hypergraph_perturbed_ranking_erratum` |

## Source-to-Lean Correspondence

- **Section 1–2 definitions & Lemmas 2.1–2.4 (`0928.tex:62-128`)**:
  - Dual number/vector positivity and eigenpairs (`0928.tex:62, 122-128`): `IsPosDualNumber`, `IsPosDualVec`, `IsDualEigenvector`, `IsDualEigenvalue`.
  - Lemma 2.1 (`0928.tex:87-100`): `lem2_1`.
  - Lemma 2.2 (`0928.tex:102-104`): `lem2_2`.
  - Lemma 2.3 (`0928.tex:106-108`): `lem2_3_rank`, `lem2_3_submatrix`, `lem2_3`, together with supporting M-matrix kernel and group-invertibility lemmas (`exists_pos_mulVec_eq_zero_of_isSingularMMatrix`, `existsUnique_pos_unit_vecMul_eq_zero_of_isSingularMMatrix`, `isGroupInvertible_of_isIrreducible_isSingularMMatrix`, `range_mulVec_eq_orthogonal_left_nullvector`, `range_vecMul_eq_orthogonal_right_nullvector`).
  - Associated digraph and Lemma 2.4 (`0928.tex:116-119`): `assocDigraph`, `isStronglyConnected_assocDigraph_iff_isWeaklyIrreducible`, `lem2_4_of_isWeaklyIrreducible`, `lem2_4` (requiring `2 ≤ m` and `[Nontrivial V]` so spectral radii are strictly positive).
- **Section 3 spectral theory (`0928.tex:129-246`)**:
  - Theorem 3.1 (`0928.tex:129-178`): `modeSliceMatrix`, `symmetricTensorMatrix`, `dualLinearization`, `thm3_1`, `thm3_1_isSymmetric`.
  - Theorem 3.2 (`0928.tex:180-228`): `thm3_2_of_isDualEigenvector`, `thm3_2` (including adjusted formulations for symmetric unit-norm left nullvectors and general vs. symmetric group-inverse orthogonality; see `## Formalization Notes`).
  - Theorem 3.3 (`0928.tex:230-246`): `thm3_3`.
- **Section 4 hypergraph dual centrality (`0928.tex:248-295`)**:
  - Hypergraph dual matrix `M(H, x_s)` (`0928.tex:255-261`): `hypergraphDualMatrix` (with repaired off-diagonal minus sign) and `hypergraphDualMatrix_eq_dualLinearization`.
  - Theorem 4.1 (`0928.tex:264-277`): `thm4_1_of_isDualEigenvector`, `thm4_1`.
  - Uniqueness and centrality vector (`0928.tex:278`): `existsUnique_centralityPair`, `existsUnique_centralityVector`, `centralityEigenvalue`, `centralityVector`.
  - Theorem 4.2 (`0928.tex:279-286`): `thm4_2`.
  - Steps 1–4 (`0928.tex:287-295`): `stepsCentralityVector`, `stepsCentralityVector_eq`.
- **Section 5 concrete examples (`0928.tex:300-400`, `graph1.png`, `hypergraph2.png`, Tables 1, 3, 4)**:
  - Invariance of `x_s` under dual perturbation (`0928.tex:300`): `stdPartVec_centralityVector_indep`.
  - Figure 1 and Table 1 (`0928.tex:303-333`, `graph1.png`): `fig1Graph`, `fig1Perturb`, `fig1_centrality_exact` ($\lambda = 3 + \frac{3}{4}\varepsilon$), `fig1_table1_bounds` (within `5e-5`), `fig1_ranking` (`0 = 1 = 7 > 2 = 4 = 6 > 3 = 5` in `Fin 8`, i.e., `1 = 2 = 8 > 3 = 5 = 7 > 4 = 6`).
  - Figure 2 and Tables 3–4 (`0928.tex:351-400`, `hypergraph2.png`): `fig2Uniform`, `fig2Hypergraph`, `fig2_table3_exact`, `fig2_table3_bounds`, `fig2_table3_ranking`, `fig2_table4_exact`, `fig2_table4_bounds`, `fig2_table4_ranking` ($\lambda = 2 + \frac{2}{3}\varepsilon$, exact rationals, bounds within `5e-5`, and rankings `1 = 2 = 3 > 4 = 5 = 6 = 7 = 8 = 9` and `4 = 5 > 6 > 1 > 2 > 7 > 3 > 8 = 9`).
  - Uncompiled `%`-commented draft sections in `0928.tex` (e.g., commented Table 2 and edge-centrality DAWN discussion after line 402) are excluded by compilation scope.
