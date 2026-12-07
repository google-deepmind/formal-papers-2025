# Lean 4 Formalization of `arXiv:2507.13012v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zhuolin Du and Yisheng Song, *A Nonparallel Support Tensor Machine for
Binary Classification based Large Margin Distribution and Iterative Optimization*
(`arXiv:2507.13012v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source
`STM1.tex` of Zhuolin Du and Yisheng Song,
*A Nonparallel Support Tensor Machine for Binary Classification based Large Margin Distribution
and Iterative Optimization* (`arXiv:2507.13012v1`), together with concrete Lean-verified
counterexamples and adjusted formulations in `Papers/arxiv_2507_13012/`.

---

### 1. Margin Variance Algebra Omits Cross Terms (Section 3.1, Equation (3.2), `STM1.tex:363-386`)

- **Compiled statement**: Equation (3.2) expands the empirical margin variances as
  $$\hat{\gamma}_+ = \frac{1}{m_1}\sum_{p=1}^{m_1}\left(y_1^p\langle\mathcal{W}_2,\mathcal{X}_p\rangle - \bar{\gamma}_+\right)^2 = \left(\frac{m_1 - 1}{m_1^2}\right)\sum_{p=1}^{m_1}\langle\mathcal{W}_2,\mathcal{X}_p\rangle^2,$$
  and symmetrically for $\hat{\gamma}_-$ over $q = 1, \dots, m_2$.
- **Note**: Expanding $\bar{\gamma}_+^2 = \frac{1}{m_1^2}\left(\sum_{p=1}^{m_1} y_1^p\langle\mathcal{W}_2,\mathcal{X}_p\rangle\right)^2$ produces both diagonal and off-diagonal cross terms. Under $y_1^p \in \{-1, +1\}$ (i.e., $(y_1^p)^2 = 1$), the exact identity is
  $$\hat{\gamma}_+ = \frac{1}{m_1}\sum_{p=1}^{m_1}\langle\mathcal{W}_2,\mathcal{X}_p\rangle^2 - \frac{1}{m_1^2}\left(\sum_{p=1}^{m_1} y_1^p\langle\mathcal{W}_2,\mathcal{X}_p\rangle\right)^2,$$
  whose quadratic form matrix is the positive semidefinite centering matrix
  $S_{\mathrm{cent}} = \frac{1}{m_1} I_{m_1} - \frac{1}{m_1^2} y_1 y_1^\top$ (for uniform class labels $y_1 = \pm \mathbf{1}$, $S_{\mathrm{cent}} = \frac{1}{m_1} I_{m_1} - \frac{1}{m_1^2} \mathbf{1}\mathbf{1}^\top$). Dropping the cross terms yields the strictly diagonal matrix $S_{\mathrm{diag}} = \frac{m_1 - 1}{m_1^2} I_{m_1}$, which does not agree with the empirical variance whenever the margins have nonzero mean.
- **Counterexample**: `Papers.arxiv_2507_13012.erratum_marginVariance_counterexample` (`ErrataAndWitnesses.lean`) constructs $m = 2$ pairwise distinct nonzero $2 \times 2 \times 2$ sample tensors (`Function.Injective 𝒳`) and nonzero $\mathcal{W}$ such that `marginVar` vanishes for both standing single-class label vectors `fun _ ↦ 1` ($\mathbf{y}_1$) and `fun _ ↦ -1` ($\mathbf{y}_2$), whereas `marginVarDiag 𝒳 𝒲 = 1 / 2`.
- **Formalization**: The exact empirical margin variance identities are proved in `marginVar_eq_sub_sq_sum` and `marginVar_eq_quadForm_centeringMat` (`Model.lean`). Because both `centeringMat m` and `diagVarMat m` (for $m \ge 1$) are symmetric positive semidefinite (`posSemidef_centeringMat`, `posSemidef_diagVarMat`), the entire formalization (model, Representer theorem, Wolfe dual, and alternating convergence) is parameterized by an arbitrary symmetric positive semidefinite matrix $S$ and instantiated explicitly to both `centeringMat` and `diagVarMat`.

---

### 2. Unconditional Nonsingularity Claim for Coefficient-Space Hessians $G_1, G_2$ (Section 3.1, `STM1.tex:424-429`, and Theorem 3.2, `STM1.tex:682, 700, 722`)

- **Compiled statement**: Section 3.1 (`STM1.tex:424-429`) asserts that adding $\frac{c_i}{2}\|\mathcal{W}_i\|_F^2$ ensures that the matrices in the LMD-NPSTM dual problem are nonsingular "without any additional assumptions and modifications", and the proof of Theorem 3.2 (`STM1.tex:700, 722`) invokes $G_1^{-1}$ and $G_2^{-1}$ unconditionally to derive Equations (3.30)–(3.32).
- **Note**: In the Representer coefficient coordinates $\operatorname{vec}(\tilde{\mathbf{U}}^{(j)}) = \mathbf{V}^{(j)}\bm{\beta}$, the Hessian satisfies the congruence identity
  $$G = (\mathbf{V}^{(j)})^\top Q \mathbf{V}^{(j)},$$
  where the primal Hessian $Q = \tilde{X}\tilde{X}^\top + c_{\mathrm{reg}} I + 2\lambda_{\mathrm{var}}\tilde{Y} S \tilde{Y}^\top$ is unconditionally positive definite for $c_{\mathrm{reg}} > 0$, $\lambda_{\mathrm{var}} \ge 0$, and $S \succeq 0$. Consequently $\ker(G) = \ker(\mathbf{V}^{(j)})$, so $G$ is positive definite (and invertible) if and only if the sample matrix $\mathbf{V}^{(j)} \in \mathbb{R}^{(I_j R) \times (m_1 + m_2)}$ has full column rank (`posDef_coeffHessian_iff`). Whenever $m_1 + m_2 > I_j R$ or the transformed sample vectors are linearly dependent, $G$ is singular regardless of $c_{\mathrm{reg}} > 0$.
- **Counterexample**: `Papers.arxiv_2507_13012.erratum_coeffHessian_singular_counterexample` (`ErrataAndWitnesses.lean`) constructs a $2 \times 2 \times 2$ rank-1 ($R = 1$) instance with $c_{\mathrm{reg}} = 1$, $\lambda_{\mathrm{var}} = 1$, positive definite other-mode Gram matrix $A = (\mathbf{U}^{(-0)})^\top \mathbf{U}^{(-0)} = I_1$, and four pairwise distinct nonzero sample tensors whose mode-0 transformed sample vectors are all nonzero, yet $\det(G) = 0$ and $\neg G.\mathrm{PosDef}$ for both $S = \mathrm{centeringMat}\;2$ and $S = \mathrm{diagVarMat}\;2$, while `primalHessian` is positive definite for both.
- **Formalization**: Two complementary repairs are formalized in `WolfeDual.lean`:
  1. **Unconditional primal-space Wolfe duality** (`wolfeDual_vecSub_unconditional`): works directly with the unconditionally positive definite primal Hessian $Q = \mathrm{primalHessian}$ (with no rank assumption on $\mathbf{V}^{(j)}$).
  2. **Sharp coefficient-space Wolfe duality** (`wolfeDual_coeffSpace`, `wolfeDual_coeffSpace_centeringMat`, `wolfeDual_coeffSpace_diagVarMat`, `wolfeDual_coeffSubOpt`, `wolfeDual_modeSubOpt_representer`): recovers the exact coefficient-space dual and $\bm{\beta} = G^{-1} M^\top(\frac{\lambda_{\mathrm{mean}}}{m_{\mathrm{opp}}} y_{\mathrm{opp}} - \bm{\alpha})$ under the necessary and sufficient hypothesis `Function.Injective (sampleMatrix X_vec Y_vec).mulVec`, together with the primal–coefficient dual matrix equality `canonDualMat_coeff_eq_primal` ($M G^{-1} M^\top = \tilde{Y}^\top Q^{-1} \tilde{Y}$).

---

### 3. Omitted Square Roots in the Decision Function Denominators (Section 3.1, Theorem 3.3, `STM1.tex:729-742`)

- **Compiled statement**: Theorem 3.3 (`STM1.tex:729-742`) writes
  $$\frac{|\langle\mathcal{W}_i,\mathcal{X}\rangle|}{\langle\mathcal{W}_i,\mathcal{W}_i\rangle} = \frac{\left|\operatorname{vec}(\tilde{\mathbf{U}}_i^{(j)})^\top \operatorname{vec}(\tilde{\mathbf{X}}^{(j)})\right|}{\operatorname{vec}(\tilde{\mathbf{U}}_i^{(j)})^\top \operatorname{vec}(\tilde{\mathbf{U}}_i^{(j)})} = \frac{|\mathbf{K}_i\bm{\beta}_i|}{\sqrt{\bm{\beta}_i^\top \mathbf{K}\bm{\beta}_i}},$$
  and the analogous chain for $\mathcal{Y}$.
- **Note**: The Euclidean/Frobenius perpendicular distance from a tensor $\mathcal{X}$ to the hyperplane $\{\mathcal{Z} : \langle\mathcal{W}_i,\mathcal{Z}\rangle = 0\}$ is $|\langle\mathcal{W}_i,\mathcal{X}\rangle| / \|\mathcal{W}_i\|_F = |\langle\mathcal{W}_i,\mathcal{X}\rangle| / \sqrt{\langle\mathcal{W}_i,\mathcal{W}_i\rangle}$, which matches the third denominator $\sqrt{\bm{\beta}_i^\top \mathbf{K}\bm{\beta}_i} = \|\operatorname{vec}(\tilde{\mathbf{U}}_i^{(j)})\|_2 = \|\mathcal{W}_i\|_F$. The first two denominators omit the square root, giving $|\langle\mathcal{W}_i,\mathcal{X}\rangle| / \|\mathcal{W}_i\|_F^2$, which disagrees with the third expression and with perpendicular hyperplane distance whenever $\|\mathcal{W}_i\|_F \ne 1$.
- **Counterexample**: `Papers.arxiv_2507_13012.erratum_decisionFunction_missing_sqrt_counterexample` (`ErrataAndWitnesses.lean`) constructs a nonzero rank-1 CP tensor $\mathcal{W}$ on $2 \times 2 \times 2$ with positive definite other-mode Gram matrix, $\langle\mathcal{W},\mathcal{W}\rangle = 4$, and $\|\mathcal{W}\|_F = 2$, where the unrooted ratios evaluate to $1$ while the perpendicular hyperplane distance and rooted vectorized form evaluate to $2$.
- **Formalization**: `hyperplaneDist` (`DecisionAndConvergence.lean`) defines the perpendicular distance $|\langle\mathcal{W},\mathcal{X}\rangle_F| / \|\mathcal{W}\|_F$, proved to be the exact Frobenius distance to $\{\mathcal{Z} : \langle\mathcal{W},\mathcal{Z}\rangle_F = 0\}$ (`hyperplaneDist_le_frobeniusNorm_sub`, `exists_mem_hyperplane_frobeniusNorm_sub_eq`), and `hyperplaneDist_cpTensor_eq_tilde`, `hyperplaneDist_cpTensor_eq_coeff`, `hyperplaneDist_cpTensor_sameSample`, `hyperplaneDist_cpTensor_oppSample`, `classifyTensor_cpTensor_eq_tilde`, and `classifyTensor_cpTensor_eq_coeff` prove exact equality of all three rooted forms.

## Source & Attribution

- **Title**: *A Nonparallel Support Tensor Machine for Binary Classification based Large Margin Distribution and Iterative Optimization*
- **Author(s)**: Zhuolin Du, Yisheng Song
- **Copyright**: Copyright © 2025 Zhuolin Du, Yisheng Song (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.13012 (`arXiv:2507.13012v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Coverage

Every mathematical definition, identity, theorem, algorithm specification, and convergence result
in Sections 2.1 and 3 of `STM1.tex` (`arXiv:2507.13012v1`) is
formalized under standard Lean axioms in `namespace Papers.arxiv_2507_13012`:

- **Tensor algebra preliminaries** (Section 2.1, Definitions 2.1–2.7, and
  Equations (3.4)–(3.6)): Frobenius inner product and norm, outer products, CP
  decomposition (`Matrix.IsCPDecomp`, `cpTensor`), mode-`j` matricization (`modeMatricize`,
  bridged to `Matrix.modeUnfold` and `RealTensor.modeUnfold`), Kronecker and Khatri–Rao products
  (`Matrix.kronecker`, `Matrix.khatriRao`, `Matrix.piKhatriRao`), and mode-unfolding
  trace/vectorization identities.
- **LMD-NPSTM primal model and mode-`j` change of variables** (Section 3.1, Equations
  (3.1)–(3.21)): empirical margin mean and variance (both the exact centering
  matrix `centeringMat` and the diagonal matrix `diagVarMat`), the primal LMD-NPSTM objective and
  mode-`j` CP subproblem, the $A^{\pm 1/2}$ coordinate change to vectorized form, and exact
  definiteness characterizations of the primal and coefficient-space Hessians.
- **Representer Theorem** (Theorem 3.1 and Equations (3.22)–(3.27)):
  orthogonal subspace decomposition and existence of a sample-span optimal factor for every
  mode-`j` subproblem, plus exact coefficient-space objective and feasibility equivalence.
- **Wolfe Dual Theorem** (Theorem 3.2 and Equations (3.28)–(3.32)):
  KKT necessity, strong Wolfe duality, and universal dual-to-primal recovery for the canonical
  strictly convex hinge-slack QP, instantiated unconditionally in primal space and sharply in
  coefficient space under full column rank of the transformed sample matrix.
- **Decision function, Algorithm 1, and monotone convergence** (Theorem 3.3,
  Algorithm 1, and Section 3.2 Theorem 3.1): end-to-end dual-to-mode-factor recovery,
  perpendicular Frobenius hyperplane distance and nearest-hyperplane binary classifier in
  transformed and kernel-coefficient coordinates, uniform coercivity lower bound, unconditional
  existence of mode-subproblem minimizers and cyclic alternating-projection trajectories, and
  monotone objective convergence for the full sequence, per-mode subsequences, and full-sweep
  subsequences.
- **Formalization notes verification and joint non-vacuity witnesses**: three concrete $2 \times 2 \times 2$
  tensor counterexamples verifying the discrepancies documented in
  `## Formalization Notes`, and concrete rank-2 ($R = 2$) joint witnesses inhabiting all main
  theorem hypotheses and conclusions simultaneously for both `centeringMat` and `diagVarMat`.

Section 2.2 (literature survey of SVM/TWSVM/TWSTM/LDM) and Section 4 (empirical MATLAB benchmarks
on Kaggle image datasets and Friedman–Nemenyi statistical plots) contain no mathematical theorems
and are outside the formal scope.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2507_13012.lean` | Root export module re-exporting all six submodules. |
| `Papers/arxiv_2507_13012/TensorAlgebra.lean` | Tensor Frobenius inner product/norm, outer products, CP decomposition, mode-`j` matricization, Kronecker and Khatri–Rao products, and mode-unfolding identities. |
| `Papers/arxiv_2507_13012/Model.lean` | Margin mean/variance (`centeringMat` and `diagVarMat`), LMD-NPSTM primal objective and mode-`j` CP subproblem, $A^{\pm 1/2}$ coordinate change, and Hessian definiteness. |
| `Papers/arxiv_2507_13012/Representer.lean` | Orthogonal decomposition, Representer Theorem in vectorized and mode-`j` CP forms, and coefficient-space objective/feasibility reduction. |
| `Papers/arxiv_2507_13012/WolfeDual.lean` | Canonical hinge-slack QP duality via KKT, unconditional primal-space Wolfe duality, primal–coefficient dual matrix bridge, and repaired coefficient-space Wolfe duality. |
| `Papers/arxiv_2507_13012/DecisionAndConvergence.lean` | Dual-to-mode-factor recovery bridge, perpendicular hyperplane distance and repaired decision rule, global lower bound, cyclic alternating-projection trajectories, and convergence. |
| `Papers/arxiv_2507_13012/ErrataAndWitnesses.lean` | Concrete $2 \times 2 \times 2$ counterexamples for the three formalization notes in `## Formalization Notes` and rank-2 joint non-vacuity witnesses. |

## Verification

Build and check the complete formalization from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2507_13012
lake exe axioms --module Papers.arxiv_2507_13012
```
