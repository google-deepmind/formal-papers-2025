# Leveraging Member–Group Relations via Multi-View Graph Filtering for Effective Group Recommendation (`arXiv:2502.09050v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below refer to Chae-Hyun Kim, Yoon-Ryung Choi, Jin-Duk Park, and Won-Yong Shin,
*Leveraging Member–Group Relations via Multi-View Graph Filtering for Effective Group
Recommendation* (`arXiv:2502.09050v1`).

### 1. Simplex Condition $\alpha + \beta < 1$ in Theorem 1 (Section 3.3, Eq. (12))

- **Source statement**: Theorem 1 states that $\mathbf{s}_g$ is an approximate minimizer of
  $$
    \|\mathbf{s} - \mathbf{r}_g\|^2 + \lambda \mathbf{s}^\top \bigl((1 - \alpha - \beta) L_u + \alpha L_g + \beta L_{\mathrm{uni}}\bigr) \mathbf{s},
  $$
  "where $\lambda > 0$ is a regularization parameter and $0 < \alpha, \beta < 1$ are balancing
  parameters."
- **Note**: Without the simplex constraint $\alpha + \beta < 1$ (or $\alpha + \beta \le 1$),
  the weight $1 - \alpha - \beta$ on $L_u$ can be negative even when $0 < \alpha, \beta < 1$. In
  that regime $(1 - \alpha - \beta) L_u + \alpha L_g + \beta L_{\mathrm{uni}}$ need not be positive
  semidefinite, and for sufficiently large $\lambda > 0$ the objective function is unbounded below
  and has no minimizer.
- **Formalization & counterexample**:
  - `Papers.arxiv_2502_09050.groupSmoothnessObj_isMin_and_unique`,
    `Papers.arxiv_2502_09050.groupSmoothnessObj_isMin_and_unique_of_real`,
    `Papers.arxiv_2502_09050.groupGF_approx_minimizer`,
    `Papers.arxiv_2502_09050.groupGF_approx_minimizer_of_real`,
    `Papers.arxiv_2502_09050.groupGF_neumann_approx_minimizer`, and
    `Papers.arxiv_2502_09050.groupGF_neumann_approx_minimizer_of_real` assume $0 < \alpha$, $0 < \beta$,
    and $\alpha + \beta < 1$.
  - `Papers.arxiv_2502_09050.not_bddBelow_groupSmoothnessObj_of_alpha_beta_sum_gt_one` exhibits a
    concrete $1 \times 1$ witness with $\alpha = \beta = 4/5 \in (0, 1)$ ($\alpha + \beta = 8/5 > 1$),
    $R_g = I_1$, $\bar{P}_u = 0$, $\bar{P}_g = I_1$, $\bar{P}_{\mathrm{uni}} = I_1$, and
    $\lambda = 2$, showing that the smoothness objective takes arbitrarily large negative values
    below every bound $B \in \mathbb{R}$.
  - `Papers.arxiv_2502_09050.not_bddBelow_groupSmoothnessObj_of_alpha_beta_sum_gt_one_raw` constructs
    a strictly positive-degree binary witness directly from raw interaction matrices with
    $\mathcal{U} = \mathrm{Fin}\,1$, $\mathcal{I} = \mathrm{Fin}\,1$, $\mathcal{G} = \mathrm{Fin}\,3$,
    all-ones matrices $R_u, R_g, M$, Hadamard exponent $s = 1$, $\alpha = \beta = 4/5$, and
    $\lambda = 40$. All six degree matrices ($D_{\mathcal{U}} = [4]$, $D_{\mathcal{I}_u} = I_4$,
    $D_{\mathcal{G}} = 2 I_3$, $D_{\mathcal{I}_g} = 3 I_2$, $D_{\mathrm{uni}} = I_4$, and
    $D_{\mathcal{I}_{\mathrm{uni}}} = [4]$) are strictly positive and invertible, giving
    $\bar{P}_u = [1/4]$, $\bar{P}_g = [1/2]$, $\bar{P}_{\mathrm{uni}} = [1]$, and
    $L_{\mathrm{agg}} = [-1/20]$.

### 2. General-Coefficient Approximation, Baseline Term, and Hadamard Exponent in Theorem 1 (Section 3.3, Eq. (12))

- **Source statement**: Theorem 1 states that $\mathbf{s}_g$ is an approximate minimizer
  ($\mathbf{s}_g \approx \arg\min_{\mathbf{s}}\{\dots\}$) for arbitrary polynomial filter
  coefficients $a_k, b_k, c_k$ in Eqs. (10)–(11) and real adjustment parameter $s$ in Eqs. (6) and
  (9), and the discussion following Theorem 1 notes that at $\lambda = 0$ the predicted score
  vector equals $\mathbf{r}_g$.
- **Formalization notes**:
  - **Real and natural Hadamard exponents**: Entrywise $[0, 1]$ bounds
    (`adjMemberItemSim_mem_Icc`, `adjGroupItemSim_mem_Icc`, `adjUnifiedItemSim_mem_Icc`) hold for
    all real $s \ge 0$. For **every real $s \ge 1$**, entrywise monotonicity
    $0 \le P_{ij}^s \le P_{ij} \le 1$ preserves $I - \bar{P}_* \succeq 0$
    (`posSemidef_one_sub_adjMemberItemSim`, `posSemidef_one_sub_adjGroupItemSim`,
    `posSemidef_one_sub_adjUnifiedItemSim`), so `posSemidef_aggViewLaplacian_of_real`, exact global
    optimality and uniqueness (`groupSmoothnessObj_isMin_and_unique_of_real`), and the
    $\lambda \to 0^+$ limit (`tendsto_groupSmoothnessMinimizer_zero_of_real`) hold unconditionally
    for all real $s \ge 1$. Moreover, `not_posSemidef_one_sub_adjUnifiedItemSim_half_fin2` proves on
    `Fin 2` (using all-ones binary matrices $R_u = \mathbf{1}\mathbf{1}^\top$ and
    $R_g = \mathbf{1}\mathbf{1}^\top$, so $D_{\mathrm{uni}} = 2 I_4$ and
    $D_{\mathcal{I}_{\mathrm{uni}}} = 4 I_2$ are strictly positive and invertible with
    $\tilde{P}_{\mathrm{uni}} = \frac{1}{2}\mathbf{1}\mathbf{1}^\top$) that
    $I - \bar{P}_{\mathrm{uni}} \succeq 0$ fails at $s = 1/2 < 1$. The lower Loewner
    bound $\bar{P}_* \succeq 0$ (hence $L_* \preceq I$) holds for all natural $k \in \mathbb{N}$
    via the Schur product theorem (`posSemidef_adj*ItemSimNat`) and for real
    $s \ge \max(0, |\mathcal{I}| - 2)$ via the FitzGerald–Horn theorem (`posSemidef_adj*ItemSim`),
    so our quantitative polynomial filter approximation bounds cover both all natural exponents
    $k \ge 1$ and all real exponents $s \ge \max(1, |\mathcal{I}| - 2)$.
  - **Arbitrary polynomial coefficients and Neumann specialization**: Expanding the resolvent
    $(I + \lambda(I - \bar{P}_*))^{-1} = \frac{1}{1+\lambda} I + \sum_{k=1}^\infty \frac{1}{1+\lambda}\bigl(\frac{\lambda}{1+\lambda}\bigr)^k \bar{P}_*^k$
    gives the target Neumann coefficients $a_k^* = b_k^* = c_k^* = (1 + \lambda)^{-1}(\lambda / (1 + \lambda))^k$
    (`neumannPolyCoeff`) plus the zero-order term $(1 + \lambda)^{-1}\mathbf{r}_g$. For **arbitrary**
    polynomial filter coefficients $a_k, b_k, c_k$, `Papers.arxiv_2502_09050.groupGF_approx_minimizer`
    (natural $k \ge 1$) and `Papers.arxiv_2502_09050.groupGF_approx_minimizer_of_real` (real
    $s \ge \max(1, |\mathcal{I}| - 2)$) bound
    $\|(1 + \lambda)^{-1}\mathbf{r}_g + \mathbf{s}_g - \mathbf{s}_g^*\|_2 \le \mathrm{groupGFApproxBound} \cdot \|\mathbf{r}_g\|_2$,
    explicitly tracking the $2\lambda^2$ multi-view decoupling error, the Neumann truncation tail,
    and the weighted $\ell^1$ coefficient deviations $\sum_j |a_j - a_j^*|$, etc.;
    `groupGFScore_sub_minimizer_le` and `groupGFScore_sub_minimizer_le_of_real` give the direct
    unshifted bound on $\|\mathbf{s}_g - \mathbf{s}_g^*\|_2$. Specializing $a = b = c = \mathrm{neumannPolyCoeff}\,\lambda$
    yields the $O(\lambda^2 + (\lambda / (1 + \lambda))^{K+1})$ bounds
    `groupGF_neumann_approx_minimizer` and `groupGF_neumann_approx_minimizer_of_real`.
  - **Zero-order baseline and $\lambda \to 0^+$ behavior**: Since Eq. (11) sums from $k = 1$,
    `neumannGroupGFScore_eq_baseline_add_groupGFScore` records that `neumannGroupGFScore` differs
    from Eq. (11) (`groupGFScore`) solely by $(1 + \lambda)^{-1}\mathbf{r}_g$, and
    `tendsto_groupGFScore_neumann_zero` proves that without this baseline the unshifted Neumann
    score vanishes as $\lambda \to 0^+$, whereas `tendsto_neumannGroupGFScore_zero`,
    `groupSmoothnessMinimizer_zero_lam`, `tendsto_groupSmoothnessMinimizer_zero`, and
    `tendsto_groupSmoothnessMinimizer_zero_of_real` recover $\mathbf{r}_g$.

### 3. Factor of $2$ in the Dirichlet Smoothness Quadratic Form (Section 2.1, Eq. (1))

- **Source statement**: Eq. (1) writes
  $S(\mathbf{x}) = \sum_{i, j} A_{i, j}(x_i - x_j)^2 = \mathbf{x}^\top L \mathbf{x}$ where
  $L = D - A$ and $D = \mathrm{diag}(A \mathbf{1})$.
- **Note**: For a symmetric adjacency matrix $A$, expanding the sum of squares gives
  $\sum_{i, j} A_{i, j}(x_i - x_j)^2 = 2\,\mathbf{x}^\top (D - A)\mathbf{x}$ rather than
  $\mathbf{x}^\top (D - A)\mathbf{x}$.
- **Formalization**: `Papers.arxiv_2502_09050.dotProduct_graphLaplacian_mulVec_eq_half_signalSmoothness`
  proves $\mathbf{x}^\top L \mathbf{x} = \tfrac{1}{2} S(\mathbf{x})$ for every symmetric matrix $A$
  (and `Matrix.two_mul_dotProduct_outLaplacian_mulVec_eq_dirichletSmoothness` establishes the general
  identity $2\,\mathbf{x}^\top L_{\mathrm{out}}(A)\mathbf{x} = S(\mathbf{x}) + \sum_i (d_i^+ - d_i^-) x_i^2$).

### 4. Matrix Concatenation Notation in Eq. (3) (Section 3.1)

- **Source note**: Immediately after Eq. (3) ($\tilde{P} = \tilde{R}^\top \tilde{R};\, \tilde{R} = D_{\mathcal{U}}^{-1/2} R D_{\mathcal{I}}^{-1/2}$), the text states "where the operator | | denotes the concatenation of matrices", which refers to the matrix concatenation operator `||` used in Eq. (4).

### 5. Moore–Penrose Pseudoinverse Convention ($0^{-1} = 0$) for Degree Normalization (Sections 3.1–3.2, Eqs. (3), (5), and (8))

- **Source statement**: Eqs. (3), (5), and (8) normalize interaction matrices via $D_{\mathcal{U}}^{-1/2}$, $D_{\mathcal{I}}^{-1/2}$, $D_{\mathcal{U}}^{-0.5}$, $D_{\mathcal{I}_u}^{-0.5}$, $D_{\mathcal{G}}^{-0.5}$, $D_{\mathcal{I}_g}^{-0.5}$, $D_{\mathrm{uni}}^{-0.5}$, and $D_{\mathcal{I}_{\mathrm{uni}}}^{-0.5}$ without specifying how zero-degree rows or columns are handled.
- **Formalization convention**: `Matrix.biNormalize` / `Matrix.invSqrtDiag` (used in `canonicalIndividualItemSim`, `normAugMemberInteraction`, `normAugGroupInteraction`, `augMemberFullSim`, `augGroupFullSim`, `normUnifiedInteraction`, and `unadjUnifiedItemSim`) scales each entry by `(Real.sqrt (d i))⁻¹`, adopting the Moore–Penrose pseudoinverse (`0⁻¹ = 0`) convention on zero-degree rows and columns. Under this convention, every positive theorem (`posSemidef_one_sub_*`, `posSemidef_adj*`, `groupSmoothnessObj_isMin_and_unique*`, `groupGF_approx_minimizer*`, etc.) holds unconditionally for all entrywise nonnegative matrices without extra degree-positivity hypotheses. Moreover, all concrete `Fin 2` positive witnesses (`multiViewGraphConstruction_fin2_witness`, `multiViewGraphConstruction_real_fin2_witness`, `groupGF_endToEnd_fin2_witness`, `groupGF_real_endToEnd_fin2_witness`) as well as the sharpness counterexamples (`not_bddBelow_groupSmoothnessObj_of_alpha_beta_sum_gt_one_raw` and `not_posSemidef_one_sub_adjUnifiedItemSim_half_fin2`) have strictly positive row and column degrees everywhere (so all diagonal degree matrices are genuinely invertible on those witnesses).

## Source & Attribution

- **Title**: *Leveraging Member–Group Relations via Multi-View Graph Filtering for Effective Group Recommendation*
- **Author(s)**: Chae-Hyun Kim, Yoon-Ryung Choi, Jin-Duk Park, Won-Yong Shin
- **Copyright**: Copyright © 2025 Chae-Hyun Kim, Yoon-Ryung Choi, Jin-Duk Park, and Won-Yong Shin (retained under Creative Commons Attribution 4.0 International)
- **Source**: https://arxiv.org/abs/2502.09050 (`arXiv:2502.09050v1`); *Companion Proceedings of the ACM Web Conference 2025 (WWW Companion '25)*, DOI `10.1145/3701716.3715482`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers the mathematical definitions, constructions, and theoretical analysis of **Sections 2.1, 2.2, 3.1, 3.2, and 3.3** (including **Theorem 1**) of `arXiv:2502.09050v1`, proved completely in Lean 4 **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- **Graph filtering preliminaries (`Papers.arxiv_2502_09050.GraphConstruction`, Section 2.1)**:
  weighted graph Laplacian $L = D - A$, Dirichlet smoothness energy
  $S(\mathbf{x}) = \sum_{i, j} A_{i, j}(x_i - x_j)^2$, graph Fourier transform, and spectral graph
  convolution via continuous functional calculus on real Hermitian matrices.
- **Multi-view item similarity graph construction (`Papers.arxiv_2502_09050.GraphConstruction`, Sections 2.2, 3.1, and 3.2)**:
  - Canonical individual item similarity graph $\tilde{P} = \tilde{R}^\top \tilde{R}$.
  - Augmented member-level and group-level interaction matrices
    $\hat{R}_u = R_u \,\|\, M^\top$ and $\hat{R}_g = R_g \,\|\, M$, symmetric bi-normalization
    $\tilde{R}_u, \tilde{R}_g$, principal item-block extraction
    $\tilde{P}_u^\dagger, \tilde{P}_g^\dagger$, and Hadamard-power adjusted graphs
    $\bar{P}_u, \bar{P}_g$.
  - Unified interaction matrix $R_{\mathrm{uni}} = [R_g;\, R_u]$, bi-normalized matrix
    $\tilde{R}_{\mathrm{uni}}$, unadjusted similarity graph $\tilde{P}_{\mathrm{uni}}$, and
    Hadamard-power adjusted unified graph $\bar{P}_{\mathrm{uni}}$.
  - Entrywise $[0, 1]$ bounds (for real exponents $s \ge 0$), upper Loewner bounds
    $I - \bar{P}_* \succeq 0$ (for all real $s \ge 1$, with a sharpness counterexample at
    $s = 1/2$), and lower Loewner bounds $\bar{P}_* \succeq 0$ (for all natural $k \ge 0$ and for
    real $s \ge \max(0, |\mathcal{I}| - 2)$ via the FitzGerald–Horn theorem) across all three views.
- **Polynomial graph filters and smoothness regularization (`Papers.arxiv_2502_09050.MultiViewFilter`, Section 3.3 and Theorem 1)**:
  - Distinct polynomial graph filters $f_1(\bar{P}_u), f_2(\bar{P}_g), f_3(\bar{P}_{\mathrm{uni}})$,
    verification that $f_2(\bar{P}_g) = 2\bar{P}_g - \bar{P}_g^2$ realizes the spectral filter
    $h(\lambda) = 1 - \lambda^2$ on $L_g = I - \bar{P}_g$, and multi-view score aggregation
    $\mathbf{s}_g = \mathbf{r}_g\bigl((1-\alpha-\beta)f_1(\bar{P}_u) + \alpha f_2(\bar{P}_g) + \beta f_3(\bar{P}_{\mathrm{uni}})\bigr)$.
  - Existence, uniqueness, and closed-form characterization
    $\mathbf{s}_g^* = \bigl(I + \lambda((1-\alpha-\beta)L_u + \alpha L_g + \beta L_{\mathrm{uni}})\bigr)^{-1}\mathbf{r}_g$
    of the global minimizer of the Tikhonov smoothness-regularized objective
    $\|\mathbf{s} - \mathbf{r}_g\|_2^2 + \lambda \mathbf{s}^\top\bigl((1-\alpha-\beta)L_u + \alpha L_g + \beta L_{\mathrm{uni}}\bigr)\mathbf{s}$
    for $0 < \alpha, \beta$ with $\alpha + \beta < 1$, $\lambda > 0$, and both all natural
    $k \ge 1$ and all real $s \ge 1$.
  - Quantitative $\ell^2$ approximation bounds against $\mathbf{s}_g^*$ for **arbitrary**
    polynomial filter coefficients $a_k, b_k, c_k$ (`groupGF_approx_minimizer`,
    `groupGF_approx_minimizer_of_real`, `groupGFScore_sub_minimizer_le`,
    `groupGFScore_sub_minimizer_le_of_real`), specializing under truncated Neumann coefficients
    $a_k = b_k = c_k = (1 + \lambda)^{-1}(\lambda/(1+\lambda))^k$ to error
    $\bigl(2\lambda^2 + (1-\alpha-\beta)(\lambda/(1+\lambda))^{K_u+1} + \alpha(\lambda/(1+\lambda))^{K_g+1} + \beta(\lambda/(1+\lambda))^{K_{\mathrm{uni}}+1}\bigr)\|\mathbf{r}_g\|_2$
    for natural $k \ge 1$ and real $s \ge \max(1, |\mathcal{I}| - 2)$.
  - Exact $\lambda = 0$ identity and $\lambda \to 0^+$ convergence to $\mathbf{r}_g$ (together with
    the $\lambda \to 0^+$ necessity of the $(1 + \lambda)^{-1}\mathbf{r}_g$ baseline), simplex
    sharpness counterexamples (`_raw` and normalized), and end-to-end `Fin 2` witnesses at $s = 2$
    and $s = 3/2$.

Experimental runtime and recommendation accuracy evaluations in Section 4 (on the CAMRa2011,
Mafengwo, and Douban datasets) are empirical benchmarks and are not formalized.

## Module Layout

- `Papers/arxiv_2502_09050/GraphConstruction.lean`: graph filtering preliminaries, augmented
  graphs $\bar{P}_u, \bar{P}_g$, unified graph $\bar{P}_{\mathrm{uni}}$, and Loewner bounds.
- `Papers/arxiv_2502_09050/MultiViewFilter.lean`: polynomial graph filters, multi-view score
  aggregation, Theorem 1 optimality and approximation bounds, and witnesses.
- `## Formalization Notes`: statement discrepancies and formalization notes for
  `arXiv:2502.09050v1`.
