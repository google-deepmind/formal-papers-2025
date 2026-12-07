# A Sketch-and-Project Analysis of Subsampled Natural Gradient Algorithms (`arXiv:2508.21022v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gil Goldshlager, Jiang Hu, and Lin Lin, *"A Sketch-and-Project Analysis of
Subsampled Natural Gradient Algorithms"*, `arXiv:2508.21022v3` (2026). Two literal unguarded
statements in the preprint are formally disproved (`not_expectedWeight_svsPMF_eq_fullSVD_lam_zero`
for Lemma C.1 at `λ = 0`, and `not_conj_spring_unguarded_lam_pos` for Conjecture 6.2 at `λ > 0`)
alongside their verified repairs preserving all downstream claims; see `## Formalization Notes`
below.

## Source & Attribution

- **Title**: *A Sketch-and-Project Analysis of Subsampled Natural Gradient Algorithms*
- **Author(s)**: Gil Goldshlager, Jiang Hu, Lin Lin
- **Copyright**: Copyright © 2026 Gil Goldshlager, Jiang Hu, Lin Lin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.21022 (`arXiv:2508.21022v3`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  - **Open Conjecture 6.2**: Formalized as an explicit `Prop` definition
    `SVSSpringLLQConjecture` in `Papers/arxiv_2508_21022/Acceleration.lean`, scoped to the
    unregularized regime `λ = 0` with `0 < c₀ ≤ 1 / 2` and contraction
    base `1 - c₀ κ(H)⁻¹ min(1, √(α / β) / γ)` (complemented by the proved `λ > 0` counterexample
    `not_conj_spring_unguarded_lam_pos` and unconditional isotropic full-batch convergence
    `expected_norm_sq_springLinearIterPMF_isotropic_fullBatch_eq_zero`).
  - **Strong compatibility hypotheses in Proposition F.1**:
    `svs_sng_llq_commute_convergence` in `Papers/arxiv_2508_21022/CompatibilityAndExt.lean`
    takes the paper's explicit commuting-Hessian hypothesis `H * (J * Jᵀ) = (J * Jᵀ) * H`
    (together with `H.PosDef`, `IsConsistentLLQ H J b`, `0 ≤ η ≤ 1 / ‖H‖`, and
    `θ₀ ∈ range(Jᵀ)`) as explicit theorem hypotheses rather than axioms.
  - **Cited external literature results**: Bottou–Curtis–Nocedal (2018, Theorem 4.10),
    Garrigos–Gower (2023, Lemma 2.29), and the Dereziński–Yang (2024, Lemma 4.1 /
    eq. (4.2) / eq. (5.2)–(5.3)) squared volume sampling formulas are proved completely in Lean
    under standard Lean axioms rather than assumed as axioms.

## Scope & Formalization Notes

- **Formalized scope**: All mathematical definitions, lemmas, propositions, theorems, and
  corollaries from Sections 2–6 and Appendices A–H of `arXiv:2508.21022v3` (including
  `ker_expectedProj_svsPMF_eq` and `expectedProj_svsPMF_mulVec_eq_zero_iff` in `SVSBounds.lean`)
  are formalized in Lean 4.
- **Numerical illustrations**: Empirical experiments and simulation plots (Figures 2–7, Appendix I,
  Appendix J) are empirical benchmarks rather than mathematical statements and are outside the scope
  of this formalization.

## Formalization Notes

1. **Appendix C, Lemma C.1 (`\label{lemma:W}`, `main.tex:587-602`, `arXiv:2508.21022v3`)**:
   Lemma C.1 states that for any matrix $J \in \mathbb{R}^{m \times n}$ with full SVD $J = \mathbf{U}\mathbf{\Sigma}\mathbf{V}^\top$ and $S \sim \mathrm{SVS}(J, k, \lambda)$,
   $$\overline{W} = \mathbb{E}_S[I_S^\top (J_S J_S^\top + \lambda I)^+ I_S] = \mathbf{U}\mathbf{D}\mathbf{U}^\top, \qquad \mathbf{D} = \frac{\mathrm{diag}(p_{k-1}(q_{-1}), \dots, p_{k-1}(q_{-m}))}{p_k(q)},$$
   without requiring $\lambda > 0$ (or nonsingularity of every $k$-row submatrix Gram operator $J_S J_S^\top + \lambda I$).
   - **Behavior at $\lambda = 0$ on $\ker(J^\top)$**: When $\lambda = 0$ and $k \le \mathrm{rank}(J)$, $p_k(q) = \sum_{|S|=k} \det(J_S J_S^\top) > 0$, so $\mathrm{SVS}(J, k, 0)$ is a well-defined probability distribution. However, any singular $k$-row submatrix $J_S$ has $\det(J_S J_S^\top) = 0$ and contributes weight $0$ to $\overline{W}$, whereas indices $i > \mathrm{rank}(J)$ have $q_i = 0$ and can still have $p_{k-1}(q_{-i}) > 0$, yielding nonzero diagonal entries in $\mathbf{D}$ along $\ker(J^\top)$.
   - **Verified counterexample**: In `Papers/arxiv_2508_21022/SVSExpectation.lean`, `Papers.arxiv_2508_21022.errataCounterexampleJ` defines the explicit $3 \times 2$ full-column-rank matrix with rows $(1, 0), (1, 0), (0, 1)$, and `Papers.arxiv_2508_21022.not_expectedWeight_svsPMF_eq_fullSVD_lam_zero` proves at $k = 2$, $\lambda = 0$ that `errataCounterexampleJ.rank = 2`, every row is nonzero, `svsPartition errataCounterexampleJ 2 0 = 2 > 0`, $\mathrm{Tr}(\overline{W}) = 2$, and $\mathrm{Tr}(\mathbf{U}\mathbf{D}\mathbf{U}^\top) = 3$ for every full SVD of $J$, so $\overline{W} \neq \mathbf{U}\mathbf{D}\mathbf{U}^\top$.
   - **Verified repairs preserving all downstream claims**: Under $\forall S,\; 0 < \det(J_S J_S^\top + \lambda I)$ (and in particular whenever $\lambda > 0$), the $m \times m$ identity holds verbatim (`expectedWeight_svsPMF_eq_fullSVD`, `expectedWeight_svsPMF_eq_fullSVD_of_lam_pos`). For all $\lambda \ge 0$, left-multiplying by $J^\top$ annihilates $\ker(J^\top)$, so $J^\top \overline{W} = J^\top (\mathbf{U}\mathbf{D}\mathbf{U}^\top)$ holds unconditionally (`transpose_mul_expectedWeight_svsPMF_eq_fullSVD`), preserving Corollary C.2 (`sngPrecond_svsPMF_eq_compactSVD`), Lemma 4.1 (`integral_svsPMF_regPinv_subVec_eq`), and every downstream theorem (all dependent claims are formalized in full).

2. **Section 6, Conjecture 6.2 (`\label{conj:spring}`, `main.tex:504-511`, `arXiv:2508.21022v3`)**:
   Conjecture 6.2 states that for any consistent linear least-quadratics instance with $\theta_0 \in \mathrm{range}(J^\top)$ and $S \sim \mathrm{SVS}(J, k, \lambda)$, suitable $\eta$ and $\mu$ yield
   $$\mathbb{E}\|\theta_t - \theta^*\|^2 = \mathcal{O}\bigl((1 - \kappa^{-1}(H) \cdot \sqrt{\alpha / \beta}\,/\,\gamma)^t\bigr)\|\theta_0 - \theta^*\|^2$$
   without restricting $\lambda$ or clamping the contraction base.
   - **Behavior when $\lambda > 0$**: As $\lambda \to \infty$, $\alpha = \Theta((1 + \lambda)^{-1})$ and $\gamma = \Theta((1 + \lambda)^{-1})$ while $\beta = \Theta(1)$, so $\sqrt{\alpha / \beta}\,/\,\gamma = \Theta(\sqrt{1 + \lambda}) \to \infty$ and drives the contraction base $1 - c_0 \kappa(H)^{-1}\sqrt{\alpha / \beta}\,/\,\gamma$ negative (and $\max(0, \cdot) = 0$).
   - **Verified counterexample**: In `Papers/arxiv_2508_21022/Acceleration.lean`, `Papers.arxiv_2508_21022.not_conj_spring_unguarded_lam_pos` analyzes $H = \mathrm{diag}(1, 2)$, $J = I_2$, $k = 2$, $b = 0$, $\theta_0 = (1, 1)^\top$ ($\kappa(H) = 2$, $\theta^* = 0$) and proves $\mathbb{E}\|\theta_1 - \theta^*\|^2 \ge \frac{1}{5} > 0$ for all $\lambda > 0$ and $\eta, \mu \in \mathbb{R}$, while $\lambda = 4$ makes the literal $c_0 = 1$ base $1 - \frac{\sqrt{5}}{2} < 0$ and $\lambda = (2 / c_0)^2 > 0$ refutes both the unguarded $\lambda \ge 0$ statement and its $\max(0, \cdot)$-clamped variant for every $c_0 > 0$.
   - **Scoped formalization**: Matching the paper's numerical setup (`\label{fig:spring}`, `main.tex:520`: *"The regularization is set to $\lambda = 0$ for simplicity"*), `Papers.arxiv_2508_21022.SVSSpringLLQConjecture` scopes the open conjecture to $\lambda = 0$, $0 < c_0 \le \frac{1}{2}$, and contraction base $1 - c_0 \kappa(H)^{-1} \min(1, \sqrt{\alpha / \beta}\,/\,\gamma)$, with all paper theorems formalized in full.

## Module Map

- **`PaperLib/LinearAlgebra/Matrix/AdjugateMinor.lean`** (`PaperLib.LinearAlgebra.Matrix.AdjugateMinor`):
  Reusable row-selection matrices, Cauchy–Binet spectral adjugate sums, elementary symmetric
  polynomial ratio inequalities, Tikhonov push-through identities, and simultaneous orthogonal
  diagonalization of commuting real symmetric matrices.
- **`Papers/arxiv_2508_21022.lean`** (`Papers.arxiv_2508_21022`):
  Top-level entry module re-exporting all ten paper submodules.
- **`Papers/arxiv_2508_21022/Defs.lean`**:
  Mini-batches (`RowBatch`), row selection (`batchSelect`, `subMat`, `subVec`), Tikhonov
  pseudoinverses (`regPinv`), NGD / SNG / sketch-and-project / regularized block Kaczmarz /
  two-mini-batch step operators, expected projectors (`expectedProj`), sketch rate (`sketchRate`),
  effective preconditioner (`sngPrecond`), and second-moment constants (`secondMomentGamma`, `accelBeta`).
- **`Papers/arxiv_2508_21022/Models.lean`**:
  Squared volume sampling (`svsPMF`), uniform mini-batch sampling (`unifBatchPMF`), two-batch
  unbiasedness (Appendix A), parametric and linear least-quadratics models (`Problem 2.1`), finite-support
  Markov iterate/trajectory laws, and `range(Jᵀ)` invariance (Lemma E.1).
- **`Papers/arxiv_2508_21022/CompactSVD.lean`**:
  Rank-`J.rank` compact SVD (`IsRankCompactSVD`), full-SVD extension, and spectral formulas for
  Moore–Penrose pseudoinverses and `(Jᵀ J)^{±1/2}`.
- **`Papers/arxiv_2508_21022/SVSExpectation.lean`**:
  Cauchy–Binet partition formula, Lemma C.1 (positive-regularization and range-projected variants),
  explicit `3 × 2` `λ = 0` counterexample (`errataCounterexampleJ`), Corollary C.2, spectral bounds on
  `W̃`, and Lemma 4.1 (`integral_svsPMF_regPinv_subVec_eq`).
- **`Papers/arxiv_2508_21022/SVSBounds.lean`**:
  Expected projector spectral bounds, Loewner dominance `(1/α) Jᵀ J ≽ W̃⁺`,
  and zero-regularization full-column-rank block-ratio and tail-sum lower bounds for `α` (Appendix B).
- **`Papers/arxiv_2508_21022/SketchAndProject.lean`**:
  Regularized projector Loewner/spectral contraction (`P(S) ≼ I`, `‖P̄‖ ≤ 1`, `α ≤ 1`), subspace
  invariance of `(ker P̄)ᗮ`, and regularized randomized block Kaczmarz linear convergence.
- **`Papers/arxiv_2508_21022/Acceleration.lean`**:
  Equivalence of SPRING and accelerated regularized sketch-and-project (Theorem 6.1, Appendix H),
  `λ = 0`-scoped `SVSSpringLLQConjecture` (Conjecture 6.2), explicit `λ > 0` counterexample
  (`not_conj_spring_unguarded_lam_pos`), and unconditional isotropic full-batch convergence.
- **`Papers/arxiv_2508_21022/GlobalConvergence.lean`**:
  Variance bound (Lemma D.1), Bottou–Curtis–Nocedal (2018) Theorem 4.10, global convergence of
  SVS-SNG (Theorem 4.2), LLQ residual growth bound (Proposition D.2), and `Fin 2` non-vacuity witness.
- **`Papers/arxiv_2508_21022/LLQConvergence.lean`**:
  Small-sample linear convergence for consistent LLQ (Theorem 5.1), deterministic NGD specialization
  (Corollary 5.2, proved directly for arbitrary rank `J`), all four `γ` characterizations
  (Proposition 5.3), and a non-scalar `Fin 2` non-vacuity witness.
- **`Papers/arxiv_2508_21022/CompatibilityAndExt.lean`**:
  Simultaneous orthogonal diagonalization of `H` and `J Jᵀ` (Lemma F.2), compact-SVD expected projector
  (Lemma F.3), convergence under strong compatibility `[H, J Jᵀ] = 0` (Proposition F.1), Garrigos–Gower
  Lemma 2.29 co-coercivity, smooth strongly convex possibly inconsistent extension (Theorem G.1), and
  `Fin 2` non-vacuity witnesses.

## Source-to-Lean Correspondence

| Source Reference (`arXiv:2508.21022v3`) | Lean Declaration(s) |
| :--- | :--- |
| Problem 2.1 | `llqLoss`, `llqResidual`, `IsConsistentLLQ`, `llqOptParam` |
| Section 3 | `ngdObj`, `ngdStep`, `isLeast_ngdObj_ngdStep`, `sngStep`, `regProj`, `expectedProj`, `sketchRate` |
| Section 3.3 | `expected_norm_sq_regBlockKaczmarzIterPMF_le` |
| Lemma 4.1 | `integral_svsPMF_regPinv_subVec_eq`, `integral_svsPMF_regPinv_mul_batchSelect_eq` |
| Theorem 4.2 | `svs_sng_global_convergence` |
| Theorem 5.1 | `svs_sng_llq_convergence`, `svs_sng_llq_convergence_of_le_div` |
| Corollary 5.2 | `ngdLinearIter`, `ngd_llq_convergence`, `sngLinearIterPMF_fullBatch_zero_llq_convergence` |
| Proposition 5.3 | `svsPMF_eq_unifBatchPMF_and_secondMomentGamma_of_mul_transpose_eq_one`, `secondMomentGamma_svsPMF_one_le_one`, `secondMomentGamma_svsPMF_one_zero_eq_one`, `secondMomentGamma_fullBatch_le_one`, `secondMomentGamma_unifBatchPMF_le` |
| Theorem 6.1 | `arkOrigIter_eq_arkNewIter`, `arkNewStep_ngdSubproblem_rescaled_eq_springStep` |
| Conjecture 6.2 | `SVSSpringLLQConjecture`, `not_conj_spring_unguarded_lam_pos` |
| Appendix A | `twoBatchStep`, `integral_unifBatchPMF_subMat_transpose_subVec` |
| Appendix B | `sketchRate_svsPMF_zero_ge_block_ratio`, `sketchRate_svsPMF_zero_ge_tail_sum` |
| Lemma C.1 | `expectedWeight_svsPMF_eq_fullSVD`, `expectedWeight_svsPMF_eq_fullSVD_of_lam_pos`, `transpose_mul_expectedWeight_svsPMF_eq_fullSVD`, `not_expectedWeight_svsPMF_eq_fullSVD_lam_zero` |
| Corollary C.2 | `sngPrecond_svsPMF_eq_compactSVD`, `minEigenvalue_diagonal_svsCompactDiagEntry_ge_inv_trace` |
| Lemma D.1 | `integral_svsPMF_norm_sq_regPinv_subVec_le` |
| Proposition D.2 | `exists_llqResidual_norm_sq_le_of_posDef` |
| Lemma E.1 | `sngStep_mem_range_transpose`, `mem_range_transpose_of_mem_support_sngLinearIterPMF` |
| Appendix E | `posSemidef_transpose_mul_self_sub_sketchRate_smul_pinv_sngPrecond` |
| Proposition F.1 | `svs_sng_llq_commute_convergence` |
| Lemma F.2 | `exists_rankCompactSVD_proj_hessian_eq_diagonal`, `exists_rankCompactSVD_proj_hessian_eigenvalue_bounds` |
| Lemma F.3 | `expectedProj_svsPMF_eq_compactSVD_and_posSemidef_sub_sketchRate` |
| Theorem G.1 | `svs_sng_smooth_stronglyConvex_convergence` |
