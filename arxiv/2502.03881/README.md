# Numerical Aspects of the Tensor Product Multilevel Method for High-Dimensional, Kernel-Based Reconstruction on Sparse Grids (`arXiv:2502.03881`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Markus Büttner, Rüdiger Kempf, and Holger Wendland, *"Numerical Aspects of the Tensor Product Multilevel Method for High-Dimensional, Kernel-Based Reconstruction on Sparse Grids"* (`arXiv:2502.03881`, *Journal of Scientific Computing*, 2025).

## Formalization Notes

The following four minor notational slips appear in the compiled LaTeX source (`main.tex`, `arXiv:2502.03881`, 2025). Each item is corrected in the Lean 4 formalization and accompanied by a verifying counterexample in [`ExamplesAndErrata.lean`](Papers/arxiv_2502_03881/ExamplesAndErrata.lean).

---

### 1. Subscript shift $m - 1$ instead of $m + 1$ in `\label{eq:combinedOperatorCoefficient}`

- **Source location**: Section 2.3, Definition `\label{def:TPMLGeneralRepresentation}`, Equation `\label{eq:combinedOperatorCoefficient}`, `main.tex:275–279` (`arXiv:2502.03881`).
- **Source statement**: For $\#\mathfrak{u}^{(j)} > 1$, Equation `\label{eq:combinedOperatorCoefficient}` writes
  $$a^{(j)}(\mathfrak{u}^{(j)}, \mathbf{k}^{(j)}) = \prod_{m=1}^{\#\mathfrak{u}^{(j)} - 1} \chi_{u^{(j)}_m, k^{(j)}_m}\!\left(\mathbf{x}^{(j)}_{u^{(j)}_{m-1}, k^{(j)}_{m-1}}\right).$$
- **Note**: The argument index should be $u^{(j)}_{m+1}, k^{(j)}_{m+1}$ rather than $u^{(j)}_{m-1}, k^{(j)}_{m-1}$ (as written consistently in `\label{thrm:RepresentationMultilevelOperator}`, line 230, and in Appendix A, line 784). With $1$-based indexing $u^{(j)}_1 < \cdots < u^{(j)}_{\#\mathfrak{u}^{(j)}}$, $m = 1$ references the undefined index $u^{(j)}_0, k^{(j)}_0$; under $0$-based indexing, $m - 1$ evaluates $\chi_{u_m, k_m}$ at $\mathbf{x}_{u_{m-1}, k_{m-1}}$ instead of advancing forward to $\mathbf{x}_{u_{m+1}, k_{m+1}}$.
- **Formalization & Counterexample**: [`tpmlPathCoeff`](Papers/arxiv_2502_03881/Defs.lean) uses the forward index $m + 1$ (via `KernelMultilevel.pathCoeff`), while [`tpmlPathCoeffLiteral`](Papers/arxiv_2502_03881/Defs.lean) preserves the literal $m - 1$ formula. In [`erratum_pathCoeff_index_mismatch`](Papers/arxiv_2502_03881/ExamplesAndErrata.lean), for $L = 2$, disjoint site sets $X_1 = \{0\}$ and $X_2 = \{1\}$, Kronecker-delta kernel $\Phi_i(u, v) = \mathbf{1}_{u = v}$, and $\mathfrak{u} = \{1, 2\}$, the true path coefficient equals $0$ whereas `tpmlPathCoeffLiteral` evaluates $\chi_{1,1}(x_{1,1}) = 1 \neq 0$:

```lean
import Papers.arxiv_2502_03881

open Papers.arxiv_2502_03881

#check @erratum_pathCoeff_index_mismatch
```

---

### 2. Spurious $+ d$ in the sign exponent of `\label{thrm:NodalRepresentationTPML}`

- **Source location**: Section 3.2, Theorem `\label{thrm:NodalRepresentationTPML}`, `main.tex:557–564` (`arXiv:2502.03881`).
- **Source statement**: Theorem `\label{thrm:NodalRepresentationTPML}` writes
  $$\mathcal{A}_{\mathcal{I}_{\boldsymbol{\omega}}(\ell, d)}(\mathbf{f}) = \sum_{\mathbf{x} \in \mathcal{H}_{\mathcal{I}_{\boldsymbol{\omega}}(\ell, d)}} \mathbf{f}(\mathbf{x}) \sum_{\substack{\boldsymbol{\lambda} \in \mathcal{J}_{\boldsymbol{\omega}}(\ell, d) \\ \boldsymbol{\lambda} \ge \mathbf{u}(\mathbf{x})}} \sum_{\substack{\boldsymbol{\beta} \in \{0, 1\}^d \\ \boldsymbol{\lambda} + \boldsymbol{\beta} \in \mathcal{I}_{\boldsymbol{\omega}}(\ell, d)}} (-1)^{\|\boldsymbol{\beta}\|_1 + d} \bigotimes_{j=1}^d A^{(j)}_{\{u_j(\mathbf{x}^{(j)}), \dots, \lambda_j\}} \chi^{(j)}_{\lambda_j, k_j(\mathbf{x}^{(j)}, \lambda_j)}.$$
- **Note**: In Smolyak's combination technique (`main.tex:157`), the combination sign is $(-1)^{\|\boldsymbol{\beta}\|_1}$, whereas the $+ d$ in Definition `\label{def:TPMLGeneralRepresentation}` (`main.tex:271`) comes from expanding each univariate multilevel operator $A^{(j)}_{\lambda_j} = \sum_{\mathfrak{u}^{(j)}} (-1)^{\#\mathfrak{u}^{(j)} + 1} \mathcal{I}^{(j)}_{\mathfrak{u}^{(j)}}$ across $j = 1, \dots, d$, since $\sum_{j=1}^d (\#\mathfrak{u}^{(j)} + 1) = d + \sum_{j=1}^d \#\mathfrak{u}^{(j)}$. Once those $d$ signs are absorbed back into $\bigotimes_{j=1}^d A^{(j)}_{\{u_j(\mathbf{x}^{(j)}), \dots, \lambda_j\}}$, the remaining sign factor is $(-1)^{\|\boldsymbol{\beta}\|_1}$ rather than $(-1)^{\|\boldsymbol{\beta}\|_1 + d}$, so the printed formula differs from $\mathcal{A}_{\mathcal{I}_{\boldsymbol{\omega}}(\ell, d)}(\mathbf{f})$ by $(-1)^d$ whenever $d$ is odd.
- **Formalization & Counterexample**: [`tpmlApprox_eq_nodal`](Papers/arxiv_2502_03881/NodalRepresentation.lean) proves the identity with $(-1)^{\|\boldsymbol{\beta}\|_1}$, [`tpmlNodalLiteral_eq_neg_one_pow_mul`](Papers/arxiv_2502_03881/NodalRepresentation.lean) proves that the literal formula [`tpmlNodalLiteral`](Papers/arxiv_2502_03881/NodalRepresentation.lean) equals $(-1)^d \mathcal{A}_{\mathcal{I}_{\boldsymbol{\omega}}(\ell, d)}(\mathbf{f})$, and [`erratum_nodalTPML_sign_factor`](Papers/arxiv_2502_03881/ExamplesAndErrata.lean) exhibits the sign flip $1 \neq -1$ at $d = 1$:

```lean
import Papers.arxiv_2502_03881

open Papers.arxiv_2502_03881

#check @erratum_nodalTPML_sign_factor
```

---

### 3. Omitted cardinal/Lagrange hypothesis in `\label{thrm:NodalRepresentationMultilevel}` and `\label{thrm:NodalRepresentationTPML}`

- **Source location**: Section 2.2 (`main.tex:175–177`) and Section 3.2, Theorems `\label{thrm:NodalRepresentationMultilevel}` and `\label{thrm:NodalRepresentationTPML}` (`main.tex:544–564`, Appendix B `main.tex:852–855`, `arXiv:2502.03881`).
- **Source statement**: Section 2.2 notes that for penalized least-squares approximation ($\lambda_i > 0$ in `\label{eq:coefficientVector}`), *"the functions do not satisfy the Lagrange condition"*, while Section 3.2 states Theorems `\label{thrm:NodalRepresentationMultilevel}` and `\label{thrm:NodalRepresentationTPML}` *"With the notation and assumptions made throughout this paper"* without restricting to interpolation ($\lambda_i = 0$).
- **Note**: The proof in Appendix B (`main.tex:852–855`) uses the cardinal identity $\chi_{L, k(\mathbf{x}, L)}(\mathbf{x}_{u_1, k_1}) = \delta_{k(\mathbf{x}, L), k(\mathbf{x}_{u_1, k_1}, L)}$ (i.e., $\chi_{L, k}(\mathbf{x}_{L, m}) = \delta_{km}$). When $\lambda_L > 0$ in penalized least squares, $\chi_{L, k}$ is not cardinal, so the nodal decomposition does not equal $A_L(f)$.
- **Formalization & Counterexample**: [`multilevelApprox_eq_nodal`](Papers/arxiv_2502_03881/NodalRepresentation.lean) and [`tpmlApprox_eq_nodal`](Papers/arxiv_2502_03881/NodalRepresentation.lean) explicitly assume the finest-level cardinal condition $\chi_{L, k}(\mathbf{x}_{L, m}) = \delta_{km}$ (which holds automatically in the interpolation case via [`levelLagrangeFn_interp_apply_node`](Papers/arxiv_2502_03881/Defs.lean)). [`erratum_nodal_penalized_least_squares`](Papers/arxiv_2502_03881/ExamplesAndErrata.lean) constructs $L = 2$, nested sites $X_1 = \{0\} \subset X_2 = \{0, 1\}$, $\Phi_i(u, v) = \mathbf{1}_{u = v}$, regularization $\lambda_1 = \lambda_2 = 1$, and $f \equiv 1$, where $A_2(f)(0) = \tfrac{3}{4}$ whereas the nodal sum evaluates to $\tfrac{3}{8} \neq \tfrac{3}{4}$:

```lean
import Papers.arxiv_2502_03881

open Papers.arxiv_2502_03881

#check @erratum_nodal_penalized_least_squares
```

---

### 4. Row/column orientation of $\mathbf{A}^{(j)}_i$ in `main.tex:480`

- **Source location**: Section 3.1, `main.tex:480` and Equation `\label{eq:defXXi}`, `main.tex:491` (`arXiv:2502.03881`).
- **Source statement**: Line 480 writes
  $$\mathbf{A}^{(j)}_i = \begin{pmatrix} \boldsymbol{\alpha}^{(j)}_{i,1} \\ \vdots \\ \boldsymbol{\alpha}^{(j)}_{i, N^{(j)}_i} \end{pmatrix}$$
  (and line 491 writes $A^{(j)}_i$ in the top-left diagonal block of `\label{eq:defXXi}`).
- **Note**: Because each $\boldsymbol{\alpha}^{(j)}_{i,k} \in \mathbb{R}^{N^{(j)}_i}$ is defined as a column vector in `\label{eq:coefficientVector}` (`main.tex:190–197`), forming an $N^{(j)}_i \times N^{(j)}_i$ matrix whose $k$-th row is $(\boldsymbol{\alpha}^{(j)}_{i,k})^\top$ (so that $(\mathbf{A}^{(j)}_i \mathbf{v})_k = (\boldsymbol{\alpha}^{(j)}_{i,k})^\top \mathbf{v}$ as required in `\label{eq:defXXi}`, `main.tex:484–501`) requires stacking the row transposes $(\boldsymbol{\alpha}^{(j)}_{i,k})^\top$ rather than the column vectors $\boldsymbol{\alpha}^{(j)}_{i,k}$ themselves.
- **Formalization & Counterexample**: [`alphaRowMatrix`](Papers/arxiv_2502_03881/BlockRepresentation.lean) sets row $k$ equal to $(\boldsymbol{\alpha}_{i,k})^\top$ (`alphaRowMatrix N α i k r = α i k r`), proving the block-diagonal factorization [`xiBlockMatrix_eq_blockDiagonal_mul_largeSMatrix_mul_blockDiagEval`](Papers/arxiv_2502_03881/BlockRepresentation.lean). [`erratum_alpha_matrix_row_col_transpose`](Papers/arxiv_2502_03881/ExamplesAndErrata.lean) exhibits the discrepancy on $N_1 = 2$ with $\boldsymbol{\alpha}_{1,0} = (1, 2)^\top$, $\boldsymbol{\alpha}_{1,1} = (3, 4)^\top$, and $\mathbf{r}_1(z) = (1, 0)^\top$:

```lean
import Papers.arxiv_2502_03881

open Papers.arxiv_2502_03881

#check @erratum_alpha_matrix_row_col_transpose
```

## Source & Attribution

- **Title**: *Numerical Aspects of the Tensor Product Multilevel Method for High-Dimensional, Kernel-Based Reconstruction on Sparse Grids*
- **Author(s)**: Markus Büttner, Rüdiger Kempf, Holger Wendland
- **Copyright**: Copyright © 2025 Markus Büttner, Rüdiger Kempf, Holger Wendland (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.03881 (`arXiv:2502.03881v1`); DOI: https://doi.org/10.1007/s10915-025-03144-0; *Journal of Scientific Computing*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, and corollaries in this formalization are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms and zero `sorry`s.

- **Complete mathematical coverage**: Every formalizable mathematical definition, lemma, theorem, and corollary in Sections 2 and 3 (together with Appendices A and B) of `main.tex` (`arXiv:2502.03881`) is formalized in full generality over arbitrary dimensions $d \ge 1$ (`[NeZero d]`), positive weight vectors $\boldsymbol{\omega} \in \mathbb{R}_+^d$, thresholds $\ell \ge 0$, general domain types $\Omega^{(j)}$ (including Euclidean subdomains), and both interpolation ($\lambda_i = 0$) and penalized least-squares ($\lambda_i > 0$) weight systems. Section 4 consists of numerical PDE/FEM experiments (shallow-water tidal simulation and a seven-parameter cantilever beam benchmark); its compactly supported Wendland radial basis functions $\phi_{1,1}$, $\phi_{1,2}$, and $\phi_{3,1}$ are formalized and used to construct a concrete non-degenerate two-dimensional anisotropic instantiation verifying joint satisfiability of all main theorem hypotheses.
- **Statement discrepancies**: Four minor notational slips in the compiled LaTeX source (`main.tex`) are documented with compiling Lean counterexamples and repairs in `## Formalization Notes`.

## Paper-to-Module Mapping

| Source Location | Mathematical Content | Lean Module & Declarations |
|:--- |:--- |:--- |
| Section 2.1 (`\label{eq:defAnisotropicIndexSet}`, `main.tex:122-163`) | Anisotropic Smolyak index set $\mathcal{I}_{\boldsymbol{\omega}}(\ell, d)$, surface $\mathcal{J}_{\boldsymbol{\omega}}(\ell, d)$, directional maximum level $\lambda_{j,\max}$, combination-technique equivalence, and sparse grid $\mathcal{H}_{\mathcal{I}_{\boldsymbol{\omega}}(\ell, d)}$ | `PaperLib.NumericalAnalysis.SparseGrid.Anisotropic` (`SparseGrid.anisotropicMinWeight`, `SparseGrid.anisotropicMaxLevel`, `SparseGrid.anisotropicOneIdxSet`, `SparseGrid.anisotropicSurface`, `SparseGrid.anisotropicSparseGrid`, `SparseGrid.sum_anisotropicSurface_comb_eq_combTechniqueSum`) |
| Section 2.2 (`\label{eq:definitionRVector}`, `main.tex:179-239`) | Kernel evaluation vector $\mathbf{r}_i$, Gramian $M_i$, interpolation and penalized least-squares weights $\boldsymbol{\alpha}_{i,k}$, Lagrange/cardinal functions $\chi_{i,k}$, ordered level subsets $\mathfrak{u}$, combined operator $\mathcal{I}_{\mathfrak{u}}$, and multilevel representation $A_L(f)$ | `PaperLib.NumericalAnalysis.Approximation.KernelMultilevel` (`KernelMultilevel.gramMatrix`, `KernelMultilevel.kernelEvalVec`, `KernelMultilevel.interpCoeffVec`, `KernelMultilevel.penalizedCoeffVec`, `KernelMultilevel.lagrangeFn`, `KernelMultilevel.combinedOp`, `KernelMultilevel.multilevelResidual_eq_multilevelApprox`), `Papers.arxiv_2502_03881.Defs` (`orderedSubsets`, `levelCoeffVec`, `levelLagrangeFn`) |
| Section 2.3 (`\label{def:TPMLGeneralRepresentation}`, `main.tex:246-289`) | Tensor product multilevel approximation operator $\mathcal{A}_{\mathcal{I}_{\boldsymbol{\omega}}(\ell, d)}(\mathbf{f})$, Smolyak combination factorization, and sparse-grid site evaluation property | `Papers.arxiv_2502_03881.Defs` (`tpmlPathCoeff`, `tpmlSign`, `tpmlApprox`, `tpmlApproxC`, `tensorCombinedOp`, `tensorMultilevelOp`, `tpmlApprox_eq_smolyakCombination`, `tpmlApprox_congr_on_anisotropicSparseGrid`) |
| Section 3.1 & Appendix A (`\label{lem:CombinedOperatorNewRepresentation}`, `main.tex:323-424`, `773-829`) | Offline level-transition product matrices $P_{\mathfrak{u}}$, factorizations of $\mathcal{I}_{\mathfrak{u}}$ and $\bigotimes_{j=1}^d \mathcal{I}^{(j)}_{\mathfrak{u}^{(j)}}$, and grouped intermediate TPML representation | `Papers.arxiv_2502_03881.OfflineMatrix` (`stepMatrix`, `productMatrix`, `combinedOp_eq_sum_alpha_mul_productMatrix_mul_r`, `tensorCombinedOp_eq_sum_prod`, `orderedSubsetsWithMin`, `tpmlApprox_eq_intermediate`) |
| Section 3.1 (`\label{cor:InnermostSum}`, `main.tex:431-529`, `831`) | Sum matrices $S^{(j)}_{m,p}$, level-bound invariance, block matrices $\mathbf{S}^{(j)}$ and $\boldsymbol{\Xi}^{(j)}(x^{(j)})$, three-factor block-diagonal identity, and final offline/online TPML representation | `Papers.arxiv_2502_03881.BlockRepresentation` (`orderedSubsetsWithMinMax`, `sumMatrix`, `sumMatrix_indep_of_le`, `innermostSum_eq_sum_sumMatrix_mulVec`, `alphaRowMatrix`, `largeSMatrix`, `xiBlock`, `xiBlockMatrix`, `xiBlockMatrix_eq_blockDiagonal_mul_largeSMatrix_mul_blockDiagEval`, `tpmlApprox_eq_finalRepresentation`) |
| Section 3.2 & Appendix B (`\label{thrm:NodalRepresentationMultilevel}`, `main.tex:532-571`, `834-873`) | Nested site hierarchies $X^{(j)}_1 \subseteq \cdots \subseteq X^{(j)}_{\lambda_{j,\max}}$, first-appearance level $u_j(y^{(j)})$, localized multilevel operators $A_{\{u(y), \dots, L\}}$, and nodal sparse-grid TPML representation | `Papers.arxiv_2502_03881.NodalRepresentation` (`IsNestedSiteFamily`, `firstLevel`, `sitePos`, `localizedMultilevelOp`, `multilevelApprox_eq_nodal`, `tpmlApprox_eq_nodal`) |
| Section 4 (`main.tex:617-620`, `732-733`) | Compactly supported Wendland kernels $\phi_{1,1}$, $\phi_{1,2}$, $\phi_{3,1}$, non-degenerate 2D anisotropic joint witness, and formalization notes counterexamples | `Papers.arxiv_2502_03881.ExamplesAndErrata` (`wendlandPhi11`, `wendlandPhi12`, `wendlandPhi31Unnorm`, `tpml_twoDim_anisotropic_wendland_witness`, `erratum_*`) |

## Reusable Infrastructure

- `PaperLib.NumericalAnalysis.SparseGrid.Anisotropic`: anisotropic Smolyak index sets $\mathcal{I}_{\boldsymbol{\omega}}(\ell, d)$, surfaces $\mathcal{J}_{\boldsymbol{\omega}}(\ell, d)$, directional maximum levels, lower-set and combination-technique identities, and anisotropic sparse grids $\mathcal{H}_{\mathcal{I}_{\boldsymbol{\omega}}(\ell, d)}$.
- `PaperLib.NumericalAnalysis.Approximation.KernelMultilevel`: kernel Gramian matrices, interpolation and penalized least-squares Lagrange/cardinal functions, Kronecker-delta reproduction, combined multilevel operators over ordered level subsets, and the Kempf–Wendland residual-correction representation theorem.
