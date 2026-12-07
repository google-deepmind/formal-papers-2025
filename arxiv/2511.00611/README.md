# From Generality to Specificity: Prior-Driven Optimal Sparse Transformation in Compressed Sensing

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results in:

- **Authors**: Zhihan Zhu, Yanhao Zhang, Yong Xia
- **Title**: *From Generality to Specificity: Prior-Driven Optimal Sparse Transformation in Compressed Sensing*
- **Preprint**: `arXiv:2511.00611v1` (arXiv math.OC, 2025)

## Scope

This formalization proves every mathematical theorem, corollary, and quantitative remark in the
compiled manuscript (`scifile.tex`, Sections 1–5) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with the Introduction DFT
identity (`\mathbf{D}_{DFT}^H (1,\dots,1)^H = \sqrt{N}\mathbf{e}_1`, eq. (4), on
`Matrix.dftMatrix`). Remarks 2–4, 10–13, the qualitative/interpretive monotonicity commentary in
Remarks 6(i)–(ii) and 16(i)–(ii), and the Introduction DCT-II mention (which has no matrix
formula in `scifile.tex`) are prose observations without separate formal theorem statements; the
empirical evaluations, plots, and tables in Section 6 (audio sensing, 5G CDL-B channel estimation,
and image compression) are non-theorem experimental results outside the formalization scope.

Three mathematical discrepancies identified in the manuscript—the global-optimality claim for the
sequential construction in Theorem 5, the extension of Theorem 3(a),(c) to arbitrary individual
references in Remark 14, and the multi-reference index-selection claim in Remark 15 under greedy
injective selection without replacement—are documented with compiling counterexamples and sharp
repairs in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2511_00611.lean` | Top-level umbrella re-exporting all modules |
| `Papers/arxiv_2511_00611/Defs.lean` | Core metrics (`l0Norm`, `l1Norm`, `priorSparsityOdd`, `energyConc`, `kEnergyConc`, `relativeError`, `domainCorrelation`, `signalCorrelation`, `multiSignalFidelity`), `PostFeasible`, `MultiPostFeasible`, `hotMatrix`, `multiHotMatrix` |
| `Papers/arxiv_2511_00611/SingleHOT.lean` | Theorem 1 (`theorem_hot_optimal`), Corollary 1 (`hotMatrix_eq_mul_householder`), Remark 1 (`hotMatrix_real_optimal`, `hotMatrix_map_ofReal`), Theorem 2 (`theorem_generalization`), Theorem 4 & Remark 7 (`theorem_selection_equiv_l2`, `theorem_selection_optimal`, `remark_selection_identifies_case_a`), Remark 8 (`remark_selection_inner_ne_zero`), Introduction eq. (4) on `Matrix.dftMatrix` (`dftMatrix_conjTranspose_mul_ones`) |
| `Papers/arxiv_2511_00611/SingleSpecificity.lean` | Metric bounds (`energyConc_bounds`, `priorSparsityOdd_bounds`), Theorem 3 (`theorem_specificity_a`, `theorem_specificity_b`, `theorem_specificity_c_i`, `theorem_specificity_c_ii`), Remarks 5–6 (`remark5_specificity_a_strict`, `remark5_specificity_c_strict`, `remark6_odd_eq_one`, `remark6_odd_eq_sqrt_N`) |
| `Papers/arxiv_2511_00611/MultiHOT.lean` | Sequential multi-HOT invariants (`multiHotMatrix_mem_unitaryGroup`, `validMultiHotAlphas_canonical`, `rank_multiHotMatrix_sub_le`), Theorem 5 (`theorem_multiHot_feasible_and_rank_le`, `theorem_multiPost_global_opt_rank_le`, `counterexample_theorem5_global_optimality`), Remark 9 (`remark9_orthogonal_refs_aligned`, `remark9_orthogonal_refs_l0Norm_eq_one`), Theorem 6 (`theorem_generalization1`) |
| `Papers/arxiv_2511_00611/MultiSpecificity.lean` | Projection & subspace identities (`span_rs_eq_span_colVec_multiHotMatrix`, `norm_restrictVec_T_wPost`), Theorem 7 (`theorem_specificity1_a`, `theorem_specificity1_b`, `theorem_specificity1_c_i`, `theorem_specificity1_c_ii`), Remarks 14–16 (`counterexample_remark14_individual_ref`, `remark14_first_ref_valid`, `remark15_selection_l0_le`, `remark15_greedy_injective_counterexample`, `remark16_odd_ge_sqrt_K_implies_l0_ge_K`, `remark16_odd_eq_sqrt_K`, `remark16_odd_eq_sqrt_N`) |

## Formalization Notes

Source manuscript: Zhihan Zhu, Yanhao Zhang, Yong Xia, *From Generality to Specificity: Prior-Driven
Optimal Sparse Transformation in Compressed Sensing* (`arXiv:2511.00611`, compiled source
`scifile.tex`).

### 1. Theorem 5 (Section "HOT with Multiple Reference Knowledge", `scifile.tex:578-584`)

- **Compiled statement**: Theorem 5 states that for $\mathcal{L}(\mathbf{D}_{\mathrm{post}},
  \mathbf{D}_{\mathrm{prior}}) = \operatorname{rank}(\mathbf{D}_{\mathrm{post}} -
  \mathbf{D}_{\mathrm{prior}})$, "the global optimal solution of (POST1) corresponds to at most
  rank $K$ correction of the prior transform domain $\mathbf{D}_{\mathrm{prior}}$, formulated as
  $\mathbf{D}_{\mathrm{post}} = \mathbf{D}_{\mathrm{prior}} \mathbf{H}_1 \cdots \mathbf{H}_K$",
  where $\mathbf{H}_i = \mathbf{I} - 2\mathbf{v}_i\mathbf{v}_i^H$ are constructed sequentially by
  eq. `(multiHOT)` (`scifile.tex:608-610`).
- **Note**: While the sequential product $\mathbf{D}_{\mathrm{post}} =
  \mathbf{D}_{\mathrm{prior}} \mathbf{H}_1 \cdots \mathbf{H}_K$ is always feasible for `(POST1)`
  and satisfies $\operatorname{rank}(\mathbf{D}_{\mathrm{post}} - \mathbf{D}_{\mathrm{prior}})
  \le K$ (implying that the global minimum value of `(POST1)` is indeed at most $K$), the
  constructed matrix $\mathbf{D}_{\mathrm{post}}$ is not in general a global optimal solution of
  `(POST1)` when $K \ge 2$.
- **Counterexample** (`Papers.arxiv_2511_00611.counterexample_theorem5_global_optimality` in
  `Papers/arxiv_2511_00611/MultiHOT.lean`): Take $N = 3$, $K = 2$,
  $\mathbf{D}_{\mathrm{prior}} = \mathbf{I}_3 \in U(3)$, $\mathbf{r}_1 = \mathbf{e}_1$, and
  $\mathbf{r}_2 = \mathbf{e}_2 + \mathbf{e}_3$. The vectors $\mathbf{r}_1, \mathbf{r}_2$ are
  linearly independent, and $\mathbf{D}_{\mathrm{prior}} = \mathbf{I}_3$ is already feasible for
  `(POST1)` ($\|\mathbf{I}_3^H \mathbf{r}_1\|_0 = 1 \le 1$, $\|\mathbf{I}_3^H \mathbf{r}_2\|_0 =
  2 \le 2$), so the global minimum rank is $0$. However, for every pair of distinct indices
  $j_1, j_2 \in \{1, 2, 3\}$ and every valid phase choice $\alpha_1, \alpha_2$, the sequential
  construction forces $\operatorname{supp}(\mathbf{D}_{\mathrm{post}}^H \mathbf{r}_1) \subseteq
  \{j_1\}$ and $\operatorname{supp}(\mathbf{D}_{\mathrm{post}}^H \mathbf{r}_2) \subseteq
  \{j_1, j_2\}$, which cannot hold for $\mathbf{D}_{\mathrm{post}} = \mathbf{I}_3$; hence
  $\operatorname{rank}(\mathbf{D}_{\mathrm{post}} - \mathbf{D}_{\mathrm{prior}}) \ge 1 > 0$.
- **Formalization**:
  - `theorem_multiHot_feasible_and_rank_le` proves that the sequential construction
    $\mathbf{D}_{\mathrm{post}} = \mathbf{D}_{\mathrm{prior}} \mathbf{H}_1 \cdots \mathbf{H}_K$
    (setting $\mathbf{H}_i = \mathbf{I}$ when the masked residual vanishes) is feasible for
    `(POST1)` and satisfies $\operatorname{rank}(\mathbf{D}_{\mathrm{post}} -
    \mathbf{D}_{\mathrm{prior}}) \le K$.
  - `theorem_multiPost_opt_rank_le` and `theorem_multiPost_global_opt_rank_le` prove that every
    global optimal solution $\mathbf{D}^*$ of `(POST1)` satisfies
    $\operatorname{rank}(\mathbf{D}^* - \mathbf{D}_{\mathrm{prior}}) \le K$.

### 2. Remark 14 (Section "HOT with Multiple Reference Knowledge", `scifile.tex:873-875`)

- **Compiled statement**: Remark 14 states that for the posterior transform domain
  $\mathbf{D}_{\mathrm{post}}$ in the multi-reference HOT framework, "the conclusions in Theorem 3
  (a) and (c) regarding any individual reference knowledge component remain valid."
- **Note**: Because the sequential construction aligns only the first reference
  $\mathbf{r}_1$ to a single column $\alpha_1 \mathbf{D}_{\mathrm{post}, j_1}$, whereas for
  $i \ge 2$ the vector $\mathbf{r}_i$ lies in the $i$-dimensional subspace
  $\operatorname{span}\{\mathbf{D}_{\mathrm{post}, j_1}, \dots, \mathbf{D}_{\mathrm{post}, j_i}\}$,
  the single-reference inequalities of Theorem 3(a) and 3(c) can fail for an individual reference
  $\mathbf{r}_i$ with $i \ge 2$.
- **Counterexample** (`Papers.arxiv_2511_00611.counterexample_remark14_individual_ref` in
  `Papers/arxiv_2511_00611/MultiSpecificity.lean`): Take $N = 3$, $K = 2$,
  $\mathbf{D}_{\mathrm{prior}} = \mathbf{I}_3$, $\mathbf{r}_1 = \frac{1}{\sqrt{2}}(\mathbf{e}_1 +
  \mathbf{e}_2)$, $\mathbf{r}_2 = \mathbf{e}_1$, $(j_1, j_2) = (1, 2)$, and true signal
  $\mathbf{x} = \mathbf{e}_1$ (so $\mathbf{w}_{\mathrm{prior}} = \mathbf{e}_1$,
  $\gamma(\mathbf{w}_{\mathrm{prior}}) = 1$, $\|\mathbf{w}_{\mathrm{prior}}\|_1 = 1$,
  $\mathrm{odd} = 1$). For the second reference $\mathbf{r}_2 = \mathbf{x}$, the correlation is
  $\rho(\mathbf{r}_2, \mathbf{x}) = 1$, satisfying both Theorem 3(a) and 3(c)(i); nevertheless
  $\gamma(\mathbf{w}_{\mathrm{post}}) = \frac{1}{2} < 1 = \gamma(\mathbf{w}_{\mathrm{prior}})$ and
  $\|\mathbf{w}_{\mathrm{post}}\|_1 = \sqrt{2} > 1 = \|\mathbf{w}_{\mathrm{prior}}\|_1$.
- **Adjusted formulation** (`remark14_first_ref_valid` in `Papers/arxiv_2511_00611/MultiSpecificity.lean`):
  Both Theorem 3(a) and Theorem 3(c) hold unconditionally for the first reference component
  $\mathbf{r}_1$ (since $\mathbf{D}_{\mathrm{post}}^H \mathbf{r}_1 = \alpha_1 \mathbf{e}_{j_1}$).

### 3. Remark 15 (Section "HOT with Multiple Reference Knowledge", `scifile.tex:877-882`)

- **Compiled statement**: Remark 15 states that the index tuple $\{j_1, \dots, j_K\}$ selected via
  Remark 11 (referring to Theorem 4) inherently satisfies $\mathbf{r}_i^H \mathbf{D}_{\mathrm{prior}, j_i} \neq 0$,
  yielding $\|\mathbf{w}_{\mathrm{post}}\|_0 \le \|\mathbf{w}_{\mathrm{prior}}\|_0$ whenever
  $\operatorname{supp}(\mathbf{w}_i) \subseteq \operatorname{supp}(\mathbf{w}_{\mathrm{prior}})$.
- **Note**: In multi-reference HOT, $(j_1, \dots, j_K)$ must be distinct indices for
  `multiHotMatrix` to satisfy `MultiPostFeasible`. When $(j_1, \dots, j_K)$ is chosen greedily
  without replacement (setting $j_i \in \arg\max_{j \notin \{j_1, \dots, j_{i-1}\}}
  |\mathbf{r}_i^H \mathbf{D}_{\mathrm{prior}, j}|$), a nonzero reference $\mathbf{r}_i$ whose
  prior support has already been claimed by $\{j_1, \dots, j_{i-1}\}$ can force
  $\mathbf{r}_i^H \mathbf{D}_{\mathrm{prior}, j_i} = 0$, violating Theorem 7(b) and strictly
  increasing $\|\mathbf{w}_{\mathrm{post}}\|_0$ above $\|\mathbf{w}_{\mathrm{prior}}\|_0$.
  Conversely, independent per-reference maximal-correlation selection without the distinctness
  constraint satisfies $\mathbf{r}_i^H \mathbf{D}_{\mathrm{prior}, j_i} \neq 0$ and
  $\|\mathbf{w}_{\mathrm{post}}\|_0 \le \|\mathbf{w}_{\mathrm{prior}}\|_0$, at the cost of
  possibly non-injective indices $(j_1, \dots, j_K)$.
- **Counterexample** (`Papers.arxiv_2511_00611.remark15_greedy_injective_counterexample` in
  `Papers/arxiv_2511_00611/MultiSpecificity.lean`): Take $N = 4$, $K = 2$,
  $\mathbf{D}_{\mathrm{prior}} = \mathbf{I}_4$, $\mathbf{r}_1 = 2\mathbf{e}_1 + \mathbf{e}_2 + \mathbf{e}_3$,
  $\mathbf{r}_2 = \mathbf{e}_1$, and $\mathbf{w}_{\mathrm{prior}} = \mathbf{e}_1 + 2\mathbf{e}_2 + \mathbf{e}_3$.
  Greedy selection without replacement picks $j_1 = 1$ and $j_2 = 4$ (tied maximum over $\{2, 3, 4\}$
  since $\mathbf{r}_2^H \mathbf{e}_j = 0$ for all $j \neq 1$), satisfying
  $\operatorname{supp}(\mathbf{w}_i) \subseteq \operatorname{supp}(\mathbf{w}_{\mathrm{prior}})$
  for $i = 1, 2$; yet $\mathbf{r}_2^H \mathbf{e}_4 = 0$ and
  $\|\mathbf{w}_{\mathrm{post}}\|_0 = 4 > 3 = \|\mathbf{w}_{\mathrm{prior}}\|_0$.
- **Adjusted formulation** (`remark15_selection_l0_le` in `Papers/arxiv_2511_00611/MultiSpecificity.lean`):
  Under independent per-reference maximal-correlation selection ($j_i \in \arg\max_j
  |\mathbf{r}_i^H \mathbf{D}_{\mathrm{prior}, j}|$) with nonzero references $\mathbf{r}_i$, both
  $\mathbf{r}_i^H \mathbf{D}_{\mathrm{prior}, j_i} \neq 0$ and
  $\|\mathbf{w}_{\mathrm{post}}\|_0 \le \|\mathbf{w}_{\mathrm{prior}}\|_0$ hold whenever
  $\operatorname{supp}(\mathbf{w}_i) \subseteq \operatorname{supp}(\mathbf{w}_{\mathrm{prior}})$.

## Source & Attribution

- **Title**: *From Generality to Specificity: Prior-Driven Optimal Sparse Transformation in Compressed Sensing*
- **Author(s)**: Zhihan Zhu, Yanhao Zhang, Yong Xia
- **Copyright**: Copyright © 2025 Zhihan Zhu, Yanhao Zhang, Yong Xia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.00611 (`arXiv:2511.00611`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
