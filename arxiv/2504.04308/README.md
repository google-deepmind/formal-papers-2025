# Gating is Weighting: Understanding Gated Linear Attention through In-context Learning

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results of `arXiv:2504.04308v1` in
`namespace Papers.arxiv_2504_04308`.

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source
(`arxiv_gla.tex`) of Yingcong Li, Davoud Ataee Tarzanagh, Ankit Singh Rawat, Maryam Fazel, and
Samet Oymak, *Gating is Weighting: Understanding Gated Linear Attention through In-context
Learning* (`arXiv:2504.04308v1`), together with the corresponding counterexamples and amended
statements proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in
`namespace Papers.arxiv_2504_04308`.

### 1. Multi-layer GLA recurrence and causal linear-attention corollary (`sec/gla_to_gd.tex`, `supp/multi_layer.tex`)

- **Compiled location**: Section 3.2, Theorem 2 (`lemma:multi layer`, `sec/gla_to_gd.tex`, lines
  106–124), Corollary 1 (`corol multi`, `sec/gla_to_gd.tex`, lines 141–147), and the Appendix B.2
  Theorem (`supp/multi_layer.tex`, lines 162–178).
- **Note**:
  1. In the query-token parameter update $\hat{\boldsymbol{\theta}}_\ell = (1 - \alpha_\ell)\hat{\boldsymbol{\theta}}_{\ell-1} - \mathbf{P}_{q,\ell}(\nabla_{n,\ell} \oslash \mathbf{g}_{n+1})$ (and $(1 + \alpha_\ell)\hat{\boldsymbol{\theta}}_{\ell-1} + \mathbf{P}_{q,\ell}(\nabla_{n,\ell} \oslash \mathbf{g}_{n+1})$ in Appendix B.2), dividing $\nabla_{n,\ell}$ elementwise by $\mathbf{g}_{n+1}$ cancels a factor of $\mathbf{g}_{n+1}$ that is actually retained by the GLA state recurrence (since $\boldsymbol{\Omega}$ has rows $\mathbf{g}_{i:n+1} = \mathbf{g}_{i+1} \odot \cdots \odot \mathbf{g}_{n+1}$).
  2. In Theorem 2, Corollary 1, and the Appendix B.2 Theorem, the layer-$\ell$ gradient term $\nabla_{i,\ell}$ is written using $\mathbf{y}_\ell = \mathrm{diag}(\mathbf{X}\mathbf{B}_\ell^\top)$ (layer index $\ell$) rather than the previous-layer state $\mathbf{y}_{\ell-1} = \mathrm{diag}(\mathbf{X}\mathbf{B}_{\ell-1}^\top)$.
- **Counterexamples**:
  - `Papers.arxiv_2504_04308.multiLayerGLA_paper_spurious_div_gn1` (`GlaMultiLayer.lean`)
  - `Papers.arxiv_2504_04308.multiLayerGLA_paper_off_by_one_y_ell` (`GlaMultiLayer.lean`)
  - `Papers.arxiv_2504_04308.multiLayerLinearAttention_paper_off_by_one_y_ell` (`GlaMultiLayer.lean`)
- **Amended statements**: `Papers.arxiv_2504_04308.multiLayerGLA_repaired_divFree`,
  `Papers.arxiv_2504_04308.multiLayerGLA_repaired`,
  `Papers.arxiv_2504_04308.multiLayerLinearAttention_repaired` (`GlaWpgd.lean`),
  `Papers.arxiv_2504_04308.multiLayerGLA_pos_repaired_divFree`, and
  `Papers.arxiv_2504_04308.multiLayerGLA_pos_repaired` (`GlaMultiLayer.lean`).

### 2. Residual independence in the correlated-task prose (`sec/wpgd.tex`)

- **Compiled location**: Section 4, prose following Definition 1 (`corr task def`, `sec/wpgd.tex`,
  line 22) and Appendix C (`supp/supp_wpgd_unique.tex`, line 41).
- **Note**: The text states that joint Gaussianity of $(\boldsymbol{\theta}_i)_{i=1}^{n+1}$
  with marginal law $\mathcal{N}(\mathbf{0}, \mathbf{I}_d)$ automatically implies that the residual
  $\boldsymbol{\theta}_i - r_{ij}\boldsymbol{\theta}_j$ (where
  $r_{ij} = \mathbb{E}[\boldsymbol{\theta}_i^\top \boldsymbol{\theta}_j] / d$) is independent of
  $\boldsymbol{\theta}_j$. For $d \ge 2$, the cross-covariance $\mathbb{E}[\boldsymbol{\theta}_i \boldsymbol{\theta}_j^\top]$
  of two jointly Gaussian $\mathcal{N}(\mathbf{0}, \mathbf{I}_d)$ vectors need not be a scalar
  multiple of $\mathbf{I}_d$ (for instance, swapping coordinates in $\mathbb{R}^2$ gives
  $r_{12} = 0$ while $\boldsymbol{\theta}_1$ determines $\boldsymbol{\theta}_2$).
- **Counterexample**: `Papers.arxiv_2504_04308.counterexampleSpace_not_residual_indep`
  (`WpgdRisk.lean`).
- **Formalized statement**: `Papers.arxiv_2504_04308.IsCorrelatedTaskLaw` (`WpgdRisk.lean`)
  includes the residual-independence condition explicitly (matching the compiled prose on line 22 of
  `sec/wpgd.tex` and its use on line 41 of `supp/supp_wpgd_unique.tex`), from which isotropic
  cross-covariance $\mathbb{E}[\boldsymbol{\theta}_i \boldsymbol{\theta}_j^\top] = r_{ij}\mathbf{I}_d$
  is derived in `IsCorrelatedTaskLaw.θ_crossCov`.

### 3. Domain and null-eigenspace support conditions in the contraction lemma (`supp/supp_wpgd_unique.tex`)

- **Compiled location**: Appendix C.2, Lemma 2 (`lem:fixedpoint`, `supp/supp_wpgd_unique.tex`, lines
  165–173).
- **Note**: As stated for standalone vectors $\boldsymbol{\lambda} \in \mathbb{R}_+^n$,
  $\mathbf{a} \in \mathbb{R}^n \setminus \{\mathbf{0}\}$, and $\mathbf{s} \in \mathbb{R}_{++}^d$,
  Lemma 2 omits $\gamma \ge 1$ (referenced in `func:g`, `sec/wpgd.tex` line 52, and
  used on line 282 of the proof) and omits the condition $\lambda_i = 0 \implies a_i = 0$ (which
  holds in the multitask model because $\mathbf{r} \in \mathrm{range}(\mathbf{R})$, proved in
  `IsMultitaskLaw.taskCorrVec_eigenvector_decomp`, but is needed in the $\Delta_1, \Delta_2$
  bound at `supp/supp_wpgd_unique.tex`, lines 277–280, when bounding $(\lambda_i - \lambda_j)^2$
  by the nonzero eigenvalue gap $\Delta_{\mathbf{R}}^2$ over $\mathcal{S} = \{i \mid \lambda_i \neq 0\}$).
  If some $a_i \neq 0$ lies in the zero eigenspace $\lambda_i = 0$ while all nonzero eigenvalues of
  $\mathbf{R}$ coincide, $\Delta_{\mathbf{R}} = 0$ whereas $\partial h_1 / \partial \bar{\gamma} \neq 0$.
- **Counterexample**: `Papers.arxiv_2504_04308.lem_fixedpoint_counterexample` and
  `Papers.arxiv_2504_04308.lem_fixedpoint_false_without_range_hyp` (`FixedPoint.lean`).
- **Formalized statement**: `Papers.arxiv_2504_04308.abs_deriv_h1_comp_h2_le_of_one_le` and
  `Papers.arxiv_2504_04308.contractingWith_h1_comp_h2` (`FixedPoint.lean`).

### 4. Preconditioner formula in the WPGD landscape theorems (`sec/wpgd.tex`, `supp/supp_wpgd_unique.tex`)

- **Compiled location**: Section 4, Equation `eqn:pstar_and_wstar` in Theorem 3 (`thm:station:wpgd`)
  and Theorem 4 (`thm:unique:wpgd`, `sec/wpgd.tex`, lines 64–66, 81, 91) and Appendix C
  (`supp/supp_wpgd_unique.tex`, lines 146, 300; see also coercivity remark on line 304).
- **Note**: In Appendix C Equation `eqn:p:opt1` (line 92), the transformed stationary
  preconditioner is $\tilde{\mathbf{P}} \propto (\frac{\gamma^\star}{M}\mathbf{I} + \boldsymbol{\Sigma}^{-1})^{-1}$.
  Inverting $\tilde{\mathbf{P}} = \boldsymbol{\Sigma}^{1/2}\mathbf{P}\boldsymbol{\Sigma}^{1/2}$
  gives $\mathbf{P}^\star = \boldsymbol{\Sigma}^{-1/2}(\frac{\gamma^\star}{M}\mathbf{I} + \boldsymbol{\Sigma}^{-1})^{-1}\boldsymbol{\Sigma}^{-1/2} = (\frac{\gamma^\star}{M}\boldsymbol{\Sigma} + \mathbf{I})^{-1}$,
  whereas `eqn:pstar_and_wstar` writes $\boldsymbol{\Sigma}^{-1/2}(\frac{\gamma^\star}{M}\boldsymbol{\Sigma} + \mathbf{I})^{-1}\boldsymbol{\Sigma}^{-1/2}$,
  which introduces an extra factor of $\boldsymbol{\Sigma}^{-1}$ whenever $\boldsymbol{\Sigma} \neq c\mathbf{I}$.
  (Additionally, line 304 of `supp/supp_wpgd_unique.tex` invokes coercivity of $\mathcal{L}(\mathbf{P}, \boldsymbol{\omega})$
  to deduce existence of a global minimizer, whereas $\mathcal{L}(t\mathbf{P}, t^{-1}\boldsymbol{\omega}) = \mathcal{L}(\mathbf{P}, \boldsymbol{\omega})$
  is invariant along hyperbolic rays by `wpgdRiskPoly_smul_inv`; existence of a global minimizer
  holds instead by compactness of the unit sphere `‖ω‖ = 1` in `exists_isWpgdGlobalMin`.)
- **Counterexample**: `Papers.arxiv_2504_04308.thm_station_wpgd_paper_formula_false` on the
  non-isotropic `IsMultitaskLaw` space `ceCovXSpace` (`WpgdCounterexample.lean`).
- **Amended statements**: `Papers.arxiv_2504_04308.thm_station_wpgd`,
  `Papers.arxiv_2504_04308.isWpgdStationary_nonzero_iff`,
  `Papers.arxiv_2504_04308.isWpgdStationary_classification`, and
  `Papers.arxiv_2504_04308.thm_unique_wpgd` (`WpgdLandscape.lean`).

### 5. Context-only gating parameter domain in the one-layer GLA theorems (`sec/gla_landscape.tex`, `supp/supp_gla_optim.tex`)

- **Compiled location**: Section 5.2, Theorem 5 (`thm:gla optim`, `sec/gla_landscape.tex`, lines
  80–94) and Theorem 6 (`thm:gla optim vector`, `sec/gla_landscape.tex`, lines 104–110).
- **Note**: The theorem statements let $\mathbf{w}_g \in \mathbb{R}^{d+p+1}$ (respectively
  $\mathbf{W}_g \in \mathbb{R}^{(d+p+1)\times(d+p+1)}$) vary over all token coordinates, whereas
  the proofs in Appendix D (`supp/supp_gla_optim.tex`, lines 12–16 and 39–43) restrict gating to
  the contextual feature coordinates $\mathbf{w}_g = [\mathbf{0}_{d+1}^\top \;\; \tilde{\mathbf{w}}_g^\top]^\top$
  so that the induced sample weights $\boldsymbol{\omega}$ are deterministic. When $\mathbf{w}_g$
  (or $\mathbf{W}_g$) is allowed to read the in-context label coordinate $y_i$, nonlinear
  data-dependent gating can achieve strictly smaller population mean-squared error than the optimal
  deterministic WPGD risk $\mathcal{L}_{\mathrm{WPGD}}^\star = \mathcal{L}_{\mathrm{WPGD}}^{\star,\mathcal{W}}$.
  In addition, because Assumption B (`assum delimiter gate`) allows activations such as the logistic
  sigmoid whose range is $(0, 1)$ rather than $[0, 1]$, the optimal GLA risk over gating parameters
  is formulated as an infimum (`sInf`), with exact parameter attainment proved whenever
  $0, 1 \in \mathrm{range}(\phi)$.
- **Counterexample**: `Papers.arxiv_2504_04308.thm_gla_optim_unrestricted_gating_false` on
  `ceUnrestrictedGateSpace` (`GlaCounterexamples.lean`).
- **Amended statements**: `Papers.arxiv_2504_04308.thm_gla_optim` and
  `Papers.arxiv_2504_04308.thm_gla_optim_vector` (`GlaLandscape.lean`).

### 6. Off-diagonal indexing and nonnegativity in the task-order assumption (`sec/gla_landscape.tex`)

- **Compiled location**: Section 5.2, Assumption C (`assum order`, `sec/gla_landscape.tex`, lines
  66–68) and Theorem 5 (`thm:gla optim`), Equation `gla=wpgd` (`sec/gla_landscape.tex`, lines 90–93).
- **Note**:
  1. Assumption C writes $\mathbb{E}[\boldsymbol{\theta}_i^\top \boldsymbol{\theta}_j] = 0$
     for all $1 \le i \le j \le K$, which at $i = j$ contradicts $\boldsymbol{\theta}_i \sim \mathcal{N}(\mathbf{0}, \mathbf{I}_d)$
     ($\mathbb{E}[\boldsymbol{\theta}_i^\top \boldsymbol{\theta}_i] = d > 0$); as used in Appendix D
     (`supp/supp_gla_optim.tex`, lines 57–65), pairwise orthogonality applies to distinct context
     tasks ($i \neq j$).
  2. Assumption C writes $\mathbb{E}[\boldsymbol{\theta}_i^\top \boldsymbol{\theta}] \le \mathbb{E}[\boldsymbol{\theta}_j^\top \boldsymbol{\theta}]$
     without requiring $\mathbb{E}[\boldsymbol{\theta}_i^\top \boldsymbol{\theta}] \ge 0$. When
     $\mathbf{r}$ has mixed signs (e.g. $r_1 = -1/\sqrt{2} < 0 < 1/\sqrt{2} = r_2$), no nonzero
     scalar multiple of $\boldsymbol{\omega}^\star \propto \mathbf{r}$ belongs to the nonnegative
     monotone cone $\mathcal{W} \subseteq [0, 1]^n$, so $\mathcal{L}_{\mathrm{GLA}}^\star > \mathcal{L}_{\mathrm{WPGD}}^\star$.
- **Counterexamples**:
  - `Papers.arxiv_2504_04308.assum_order_diagonal_false` and
    `Papers.arxiv_2504_04308.assum_order_literal_le_false` (`GlaCounterexamples.lean`)
  - `Papers.arxiv_2504_04308.thm_gla_optim_mixed_sign_r_false` on `ceMixedSignSpace`
    (`GlaCounterexamples.lean`)
- **Formalized statement**: `Papers.arxiv_2504_04308.IsTaskOrderAssum` and
  `Papers.arxiv_2504_04308.thm_gla_optim_part2` (`GlaLandscape.lean`).

### 7. Equal task block lengths in the gating-benefit corollary (`sec/gla_landscape.tex`)

- **Compiled location**: Section 5.2, Corollary 4 (`corol:att vs gla`, `sec/gla_landscape.tex`, lines
  137–142).
- **Note**: The second claim of Corollary 4 invokes Equation `gla=wpgd` of
  Theorem 5 (`thm:gla optim`) to equate $\mathcal{L}_{\mathrm{att}}^\star - \mathcal{L}_{\mathrm{GLA}}^\star$
  with $d \cdot \mathbf{r}^\top (\mathbf{R}_+^{-1} - \frac{\mathbf{1}\mathbf{1}^\top}{\mathbf{1}^\top \mathbf{R}_+ \mathbf{1}})\mathbf{r}$,
  but omits the equal-block-length hypothesis $n_i = n_j$ from Theorem 5 (as well as
  context-only gating and nonnegative query correlations). When $n_1 < n_2$ and both tasks have
  equal positive correlation with the query task ($r_1 = r_2 = 1/\sqrt{2}$), the unconstrained
  WPGD optimizer assigns smaller per-sample weight to the larger block ($\omega_1^\star > \omega_2^\star$),
  outside $\mathcal{W}$, so $\mathcal{L}_{\mathrm{att}}^\star - \mathcal{L}_{\mathrm{GLA}}^\star = 0$
  whereas the displayed quadratic form is strictly positive ($1 / 132$).
- **Counterexample**: `Papers.arxiv_2504_04308.corol_att_vs_gla_unequal_blocks_false` on
  `ceUnequalBlockSpace` (`GlaCounterexamples.lean`).
- **Formalized statement**: `Papers.arxiv_2504_04308.corol_att_vs_gla` (`GlaLandscape.lean`).

## Source & Attribution

- **Title**: *Gating is Weighting: Understanding Gated Linear Attention through In-context Learning*
- **Author(s)**: Yingcong Li, Davoud Ataee Tarzanagh, Ankit Singh Rawat, Maryam Fazel, Samet Oymak
- **Copyright**: Copyright © 2025 Yingcong Li, Davoud Ataee Tarzanagh, Ankit Singh Rawat, Maryam Fazel, Samet Oymak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.04308 (`arXiv:2504.04308v1`, LaTeX entrypoint `arxiv_gla.tex`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized content**: Every compiled mathematical definition, construction, lemma, theorem, and
  corollary of `arXiv:2504.04308v1` (Sections 1–5 and Appendices B–D, compiled from `arxiv_gla.tex`)
  is formalized on canonical `Mathlib` and `TauCeti` matrix, spectral, topology, calculus, and
  Gaussian probability carriers. Where compiled statements in `arXiv:2504.04308v1` require
  mathematical adjustments, `## Formalization Notes` documents each point alongside both a formal
  counterexample on genuine model carriers and the proved amended statement.
- **Empirical boundary**: Empirical training plots and numerical experiments (Figure 1 in
  Section 5.1, and Figure 2 / Section 6 / Appendix A) are experimental illustrations rather than
  mathematical theorems; the theoretical identities and strict risk separations illustrated in
  Figure 1 are proved formally in `GlaLandscape.lean`, `GlaCounterexamples.lean`, and
  `Witnesses.lean`.

## Module Overview

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2504_04308.lean` | Top-level umbrella re-exporting all modules of the formalization. |
| `Papers/arxiv_2504_04308/GlaWpgd.lean` | GLA 2D recurrence (`glaState`, `glaOutput`), prompt encoding (`inputPrompt`), feature-wise and sample-wise WPGD equivalence (`gla_eq_wpgd`, `gla_construction2_eq_wpgd`, `gla_scalarGating_eq_sampleWpgd`), and multi-layer GLA (`multiLayerGLA`, `multiLayerGLA_repaired`, `multiLayerLinearAttention_repaired`). |
| `Papers/arxiv_2504_04308/GlaMultiLayer.lean` | Appendix B.2 (`+P_{q,ℓ}`) multi-layer GLA (`multiLayerGLAPos`, `multiLayerGLA_pos_repaired_divFree`, `multiLayerGLA_pos_repaired`) and multi-layer source-discrepancy counterexamples. |
| `Papers/arxiv_2504_04308/WpgdRisk.lean` | `MultitaskSpace`, `IsCorrelatedTaskLaw`, `IsMultitaskLaw`, fourth-moment Gaussian trace identities, closed-form population risk expansion (`wpgdRisk_eq_wpgdRiskPoly`), and `counterexampleSpace_not_residual_indep`. |
| `Papers/arxiv_2504_04308/FixedPoint.lean` | Spectral gaps (`specGap`, `nzSpecGap`), fixed-point functions `h1` and `h2`, IVT existence (`exists_fixedPoint_h1_comp_h2`), derivative bound (`abs_deriv_h1_comp_h2_le_of_one_le`), contraction and uniqueness (`contractingWith_h1_comp_h2`, `existsUnique_fixedPoint_h1_comp_h2`), and `lem_fixedpoint_counterexample`. |
| `Papers/arxiv_2504_04308/WpgdStationary.lean` | Basis-free spectral maps `h1Mat` and `h2Mat`, `IsCorrVecInEigenspace`, `wpgdOptRisk`, `IsWpgdGlobalMin`, Fréchet gradients `wpgdRiskGradP` and `wpgdRiskGradW`, and `IsWpgdStationary`. |
| `Papers/arxiv_2504_04308/WpgdConvexity.lean` | Preconditioner square completion (`wpgdRiskPoly_complete_square_P`, `wpgdRiskPoly_optP_le`, `wpgdRiskPoly_optP_val`, `wpgdRiskPoly_optP_identity`), hyperbolic scaling invariance (`wpgdRiskPoly_smul_inv`), and global-minimizer existence (`exists_isWpgdGlobalMin`). |
| `Papers/arxiv_2504_04308/WpgdLandscape.lean` | Stationary-point existence and classification (`thm_station_wpgd`, `isWpgdStationary_nonzero_iff`, `isWpgdStationary_classification`), global uniqueness up to hyperbolic rescaling (`thm_unique_wpgd`, `thm_unique_wpgd_spectrum`), and isotropic specialization (`coroll_unique`). |
| `Papers/arxiv_2504_04308/WpgdCounterexample.lean` | Non-isotropic `IsMultitaskLaw` space `ceCovXSpace` and `thm_station_wpgd_paper_formula_false` refuting the printed `P*` formula. |
| `Papers/arxiv_2504_04308/GaussianModel.lean` | Product-space Gaussian `MultitaskSpace` realization (`mkGaussianMultitaskSpace`, `mkGaussianMultitaskSpace_isMultitaskLaw`). |
| `Papers/arxiv_2504_04308/GlaPrompt.lean` | Multi-task delimiter prompt (`mtlPrompt`), extended attention matrices, `IsDelimiterGateAssum`, `IsBlockMultitask`, `monotoneWeightSet`, `scalarGateWeightSet`, `blockConstWeightSet`, block-averaging reduction (`wpgdRisk_blockAvgWeight_le`), and weight realization (`exists_contextScalarWeights_approx`, `exists_contextScalarWeights_eq`). |
| `Papers/arxiv_2504_04308/GlaLandscape.lean` | Population GLA and linear-attention risks, `IsTaskOrderAssum`, scalar-gating theorem (`thm_gla_optim`), vector-gating theorem (`thm_gla_optim_vector`), linear-attention corollary (`corol_att`), and gating-benefit corollary (`corol_att_vs_gla`). |
| `Papers/arxiv_2504_04308/GlaCounterexamples.lean` | Counterexamples on `IsMultitaskLaw` spaces (`assum_order_diagonal_false`, `thm_gla_optim_mixed_sign_r_false`, `corol_att_vs_gla_unequal_blocks_false`, `thm_gla_optim_unrestricted_gating_false`). |
| `Papers/arxiv_2504_04308/Witnesses.lean` | Concrete non-degenerate (`d = 2`, `K = 2`, `n ∈ {3, 4}`, `Real.sigmoid`) joint-satisfiability witnesses for all main theorems. |

## Source-to-Lean Correspondence

| Source result (`arXiv:2504.04308v1`) | Principal Lean declaration(s) |
|:--- |:--- |
| Section 3.1, Theorem 1 (`thm:gla=wpgd`) & Construction 2 (`pred d dim`, `gate d dim`) | `gla_eq_wpgd`, `gla_construction2_coord`, `gla_construction2_eq_wpgd`, `gla_scalarGating_eq_sampleWpgd` |
| Section 3.2, Theorem 2 (`lemma:multi layer`), Corollary 1 (`corol multi`) & Appendix B.2 | `multiLayerGLA_repaired_divFree`, `multiLayerGLA_repaired`, `multiLayerGLA_pos_repaired_divFree`, `multiLayerGLA_pos_repaired`, `multiLayerLinearAttention_repaired` |
| Section 4, Definitions 1–3 (`corr task def`, `def:multitask`, `eqn:spec:gap`) & Appendix C (`app:loss`) | `MultitaskSpace`, `IsCorrelatedTaskLaw`, `IsMultitaskLaw`, `specGap`, `nzSpecGap`, `wpgdRisk_eq_wpgdRiskPoly` |
| Appendix C, Lemma 1 (`lem:exist:fixedpoint`) & Lemma 2 (`lem:fixedpoint`) | `exists_fixedPoint_h1_comp_h2`, `abs_deriv_h1_comp_h2_le_of_one_le`, `contractingWith_h1_comp_h2`, `existsUnique_fixedPoint_h1_comp_h2` |
| Section 4, Theorem 3 (`thm:station:wpgd`), Theorem 4 (`thm:unique:wpgd`), Corollary 2 (`coroll:unique`) | `thm_station_wpgd`, `isWpgdStationary_nonzero_iff`, `isWpgdStationary_classification`, `thm_unique_wpgd`, `thm_unique_wpgd_spectrum`, `coroll_unique` |
| Section 5.2, Theorem 5 (`thm:gla optim`) & Appendix D.1 | `thm_gla_optim_part1`, `thm_gla_optim_part2`, `thm_gla_optim` |
| Section 5.2, Theorem 6 (`thm:gla optim vector`) & Appendix D.2 | `thm_gla_optim_vector` |
| Section 5.2, Corollary 3 (`corol:att`) & Corollary 4 (`corol:att vs gla`) | `corol_att`, `corol_att_vs_gla` |
