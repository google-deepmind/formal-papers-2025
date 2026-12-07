# Exact Sequence Interpolation with Transformers (`arXiv:2502.02270v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Exact Sequence Interpolation with Transformers* by Albert Alcalde,
Giovanni Fantuzzi, and Enrique Zuazua (`arXiv:2502.02270v4`; author accepted manuscript in
*Math. Found. Mach. Learn.* 2, 2 (2026)).

## Source & Attribution

- **Title**: *Exact Sequence Interpolation with Transformers*
- **Author(s)**: Albert Alcalde, Giovanni Fantuzzi, Enrique Zuazua
- **Copyright**: Copyright © 2026 Albert Alcalde, Giovanni Fantuzzi, Enrique Zuazua (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.02270 (`arXiv:2502.02270v4`); DOI: https://doi.org/10.1007/s44439-026-00005-y; arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, propositions, theorems, and corollaries in
`arXiv:2502.02270v4` (`sn-article.tex`) are formalized and verified
under standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`), with no external
megatheorems or conditional conjecture hypotheses. All declarations reside in
`namespace Papers.arxiv_2502_02270`.

In Section 2 (Example 2.2 and Figure 1), the squared Hausdorff loss, its single-point reduction
$f(X, \{y\}) = \max_{x \in X} \|x - y\|_2^2$, the squared $\ell^2$ parameter regularizer, and the
associated Tikhonov convergence guarantees (`tikhonov_regularization_convergence_sqHausdorff_l2`,
`tikhonov_regularization_convergence_lowRank_sqHausdorff_l2`) are formalized; the empirical Adam
optimization trajectories plotted in Figure 1 are numerical illustrations rather than deductive
claims. A sign/orientation note regarding an intermediate matrix display in Section 6.3 versus
Figure 8 is documented under `## Formalization Notes` below; Theorem 1.8 holds verbatim as stated in the paper.

## Module Map

- `Papers/arxiv_2502_02270.lean`: Root export module importing all submodules below.
- `Papers/arxiv_2502_02270/Architecture.lean`: Sections 1.2, 1.5, 3.1–3.3, 6.1, and 7.2.3–7.2.4 —
  Euclidean tokens `Token d`, finite sequences `TokenSeq d n`, discrete Hausdorff distance
  `seqHausdorffDist` and its bridge `seqHausdorffDist_eq_hausdorffDist` to `Metric.hausdorffDist`,
  single-token set equality `range_eq_singleton_iff` (Remark 1.4), sequential datasets `SeqDataset`
  and admissibility `IsAdmissibleDataset` (Assumption 1.5), ReLU feed-forward layers `FFLayer`,
  hardmax and softmax self-attention layers `SALayer`, matrix subspaces
  `SALayer.InSubspacesVA` ($\mathcal{V}, \mathcal{A}$), query-key factorization
  `inner_matVec_transpose_mul`, zero-temperature convergence
  (`SALayer.tendsto_evalSoftmax_nhdsWithin_zero`,
  `SALayer.tendsto_evalSoftmax_of_hardmaxCluster_eq_singleton`), multi-block transformers
  `Transformer`, `Transformer.effectiveParamCount`, temperature rescaling (`Transformer.rescaleTemp`,
  `Transformer.evalSoftmax_one_rescaleTemp`), block-order invariance (`SAFirstBlock`,
  `SAFirstTransformer`, `exists_saFirst_eq_evalHardmax_and_evalSoftmax`), feed-forward-only
  impossibility (`not_exists_evalFFOnly_interp_of_shared_token`), multi-head attention
  `MultiHeadSALayer`, masked self-attention (`SALayer.evalMaskedHardmax`,
  `SALayer.evalMaskedSoftmax`), and causal prefix operators (`causalHardmaxFromPrefix`,
  `causalSoftmaxFromPrefix`).
- `Papers/arxiv_2502_02270/Asymptotics.lean`: Section 4.1 and Sections 5.2 & 5.4 — discrete-time
  hardmax self-attention dynamics `hardmaxDynamics`, rank-one convergence and equilibrium/cluster
  structure (`tendsto_hardmaxDynamics_rankOne`, `hardmaxDynamics_rankOneEquilibrium_eq`,
  `rankOneEquilibrium_cluster_card_eq_add`, and the exact `v4` bundled statement
  `lemma_rank1_asymptotics`, Lemma 4.1), scalar-identity full clustering and equilibrium
  (`tendsto_hardmaxDynamics_fullConc`, `hardmaxDynamics_const_eq`, Lemma 4.2), hypersphere
  fixed-point equilibrium (`hardmaxDynamics_noConc_eq`, Lemma 4.3), partial clustering,
  equilibrium, and explicit permutation form (`tendsto_hardmaxDynamics_partialConc`,
  `hardmaxDynamics_partialClusterEquilibrium_eq`, `exists_perm_partialClusterEquilibrium`,
  Lemma 4.4), single-step box/upper-corner collapse (`evalHardmax_collapse_box_upperCorner`), and
  concrete $\mathbb{R}^2$ non-vacuity witnesses (`exists_witness_rank1_asymptotics`,
  `exists_witness_fullConc`, `exists_witness_noConc`, `exists_witness_partialConc`).
- `Papers/arxiv_2502_02270/StructuralLemmas.lean`: Section 4.2 — extreme-point characterization of
  attention leaders (`exists_matrix_isLeader_iff_mem_extremeTokens`, Lemma 4.5), simultaneous
  rank-one single-leader directions (`exists_single_leader_direction`, Lemma 4.6), feed-forward
  leader placement (`exists_ff_choose_leader`, Lemma 4.7), width-$3$ ReLU hat interpolation on
  finite token sets (`exists_hat_ff_layer`, `exists_hat_ff_layer_finset`, Lemma 4.8), and width-$4$
  concatenation of hat and shift feed-forward layers (`exists_ff_combo_w4_shift_after_hat`,
  `exists_ff_combo_w4_hat_after_shift`, `exists_ff_combo_w4`, Lemma 4.9).
- `Papers/arxiv_2502_02270/Tikhonov.lean`: Section 2 — canonical parameter decodings
  `decodeTransformer` and `decodeLowRankTransformer` (grounding `Transformer.effectiveParamCount`
  via `effectiveParamCount_eq_mul_lowRankBlockParamDim`) with parameter continuity
  (`continuous_evalSoftmax_decodeTransformer`, `continuous_evalSoftmax_decodeLowRankTransformer`),
  existence of regularized global minimizers (`exists_isMinOn_tikhonovObjective`,
  `exists_isMinOn_tikhonovObjective_of_coercive`), the four-part Tikhonov regularization
  convergence theorem (`tikhonov_regularization_convergence`,
  `tikhonov_regularization_convergence_of_coercive`, Proposition 2.1), and its specializations
  `tikhonov_regularization_convergence_sqHausdorff_l2` and
  `tikhonov_regularization_convergence_lowRank_sqHausdorff_l2` to squared Hausdorff loss and squared
  $\ell^2$ regularization (Example 2.2).
- `Papers/arxiv_2502_02270/Separation.lean`: Section 5.2 and Section 6.1 — constructive hardmax
  sequence separation (`exists_hardmax_separation_transformer`, Lemma 5.1) and uniform
  low-temperature softmax sequence separation (`exists_softmax_separation_transformer`) using at
  most $1 + 2(N - 1)$ low-rank/scalar blocks of width $4$.
- `Papers/arxiv_2502_02270/LeaderInterpolation.lean`: Sections 5.3–5.5 and Section 6.2 — uniform
  hypercube shifting (`exists_shift_mem_closedHypercube`), $\delta$-projection-separated leader
  targets (`exists_delta_separated_leader_targets`), feed-forward leader placement chains
  (`exists_leader_placement_ff_chain`), single-block hardmax collapse
  (`hardmaxCollapseBlock`, `range_evalHardmax_hardmaxCollapseBlock_leaderPlacedSeq`), and exact
  output interpolation (`exists_interpolation_transformer`).
- `Papers/arxiv_2502_02270/SoftmaxCollapse.lean`: Section 6.3 — piecewise linear ReLU collapse step
  `softmaxCollapseStepFF` and $N$-block softmax ball collapse transformer
  `exists_softmax_ball_collapse_transformer`, along with `printedSoftmaxCollapseFF`,
  `not_exists_params_printedSoftmaxCollapseFF`, and its non-vacuity witness
  `exists_witness_not_exists_params_printedSoftmaxCollapseFF` (see `## Formalization Notes`).
- `Papers/arxiv_2502_02270/MainResults.lean`: Sections 1.3, 2, 5.6, 6, 7.2.2, and 7.2.4 — Theorem
  1.6 (`exists_hardmax_interpolating_transformer`), Theorem 1.8
  (`exists_softmax_interpolating_transformer`) and its $\tau = 1$ temperature-normalized corollary
  (`exists_softmax_interpolating_transformer_tau_one`), consistency-deduplicated variants
  (`exists_hardmax_interpolating_transformer_of_consistent`,
  `exists_softmax_interpolating_transformer_of_consistent`), Tikhonov training corollaries for
  admissible datasets (`nonempty_interpolatingParamSet_decodeTransformer`,
  `nonempty_interpolatingParamSet_decodeLowRankTransformer`,
  `exists_tikhonov_convergence_for_admissible_dataset`,
  `exists_tikhonov_convergence_lowRank_for_admissible_dataset`), probability-vector output
  interpolation (`exists_probVector_hardmax_interpolating_transformer`,
  `exists_probVector_softmax_interpolating_transformer`), causal prefix interpolation
  (`exists_causal_hardmax_interpolating_transformer`,
  `exists_causal_softmax_interpolating_transformer`,
  `exists_causal_hardmax_interpolating_transformer_of_consistent`,
  `exists_causal_softmax_interpolating_transformer_of_consistent`), and concrete intended-domain
  dataset witnesses in $\mathbb{R}^2$ (`exampleDataset`, `exists_softmax_tau_one_exampleDataset`,
  `causalExampleDataset`, `isAdmissibleDataset_causalExampleDataset`,
  `not_exists_ffOnly_causalExampleDataset`, `exists_causal_hardmax_transformer_exampleDataset`,
  `exists_causal_softmax_transformer_exampleDataset`).

## Formalization Notes

### 1. Section 6.3 (*Softmax collapse*, `sn-article.tex:1117`–`1142` vs. Figure 8)

- **Location in `arXiv:2502.02270v4`**: Section 6.3, unnumbered display on
  `sn-article.tex:1117`–`1136` and bullet list on `sn-article.tex:1138`–`1142`, compared with the
  right panel of Figure 8 (`sn-article.tex:1099`–`1104`).
- **Statement discrepancy**: Fixing the unit direction $w \in \mathbb{R}_{<0}^d$ from the leader
  selection step, the display in `sn-article.tex:1117`–`1136` writes the non-residual ($\eta = 0$)
  width-$3$ ReLU feed-forward layer as
  $$
  \mathrm{FF}(x) =
  \begin{bmatrix} -w & \bigl(\frac{c}{d_0} + 1\bigr) w & -\frac{c}{2 d_0} w \end{bmatrix}
  \sigma\!\left(
  \begin{bmatrix} -w^\top \\ -w^\top \\ -w^\top \end{bmatrix} x +
  \begin{bmatrix} s + c \\ s \\ s - d_0 \end{bmatrix}
  \right)
  $$
  (writing $d_0 > 0$ for the scalar breakpoint parameter denoted $d$ in lines 1121–1137) and states
  that for suitable $s \in \mathbb{R}$ and $c, d_0 > 0$, this map simultaneously collapses the
  primary leader ball $B_\delta(\hat{x}_1^1)$ around $\hat{x}_1^1 \in \mathbb{R}_{>0}^d$ to $0$
  (line 1139) while projecting secondary leaders $\hat{x}_i^j \in \mathbb{R}_{<0}^d$ ($i \ne 1$) to
  positive multiples of $w$, keeping them in $\mathbb{R}_{<0}^d$ (line 1141).

  Writing $z = -\langle w, x \rangle$, each ReLU unit $\max(0, z + b_k)$ vanishes as $z \to -\infty$
  and activates as $z \to +\infty$. Consequently, the scalar coefficient $\psi(z)$ of $w$ in the
  displayed formula satisfies $\psi(z) = 0$ for all $z \le -s - c$, is strictly negative on
  $(-s - c, -s + d_0)$, and is strictly positive on $(-s + d_0, \infty)$. Collapsing any open ball
  $B_\delta(\hat{x}_1^1)$ ($\delta > 0$) to $0$ forces $-\langle w, \hat{x}_1^1 \rangle \le -s - c$.
  However, since $w \in \mathbb{R}_{<0}^d$, every $\hat{x}_1^1 \in \mathbb{R}_{>0}^d$ satisfies
  $-\langle w, \hat{x}_1^1 \rangle > 0$, whereas every secondary leader
  $q_2 \in \mathbb{R}_{<0}^d$ satisfies $-\langle w, q_2 \rangle < 0 < -\langle w, \hat{x}_1^1 \rangle
  \le -s - c$, so $\mathrm{FF}(q_2) = 0 \notin \mathbb{R}_{<0}^d$.
- **Verified Lean counterexample**: Formalized in `Papers/arxiv_2502_02270/SoftmaxCollapse.lean` as
  `Papers.arxiv_2502_02270.printedSoftmaxCollapseFF`,
  `Papers.arxiv_2502_02270.not_exists_params_printedSoftmaxCollapseFF`, and its concrete
  non-vacuity witness `Papers.arxiv_2502_02270.exists_witness_not_exists_params_printedSoftmaxCollapseFF`,
  proving that for every $d \ge 1$, unit $w \in \mathbb{R}_{<0}^d$, $x_1 \in \mathbb{R}_{>0}^d$,
  $q_2 \in \mathbb{R}_{<0}^d$, and $\delta > 0$, no parameters $s \in \mathbb{R}$ and $c, d_0 > 0$
  satisfy both conditions simultaneously.
- **Resolution in the formalization**: Replacing the input rows $-w^\top$ with $+w^\top$ (so the
  pre-activations are $\langle w, x \rangle + z_B = z_B - z$ and $\langle w, x \rangle + z_A =
  z_A - z$ for breakpoints $0 < z_A < z_B$) realizes the piecewise linear profile shown in the
  right panel of Figure 8 (`Papers.arxiv_2502_02270.softmaxCollapseStepFF`), which vanishes on
  $[z_B, \infty)$, decreases linearly on $(z_A, z_B)$ to map intermediate balls to disjoint positive
  segments along $-w$, and stays strictly positive on $(-\infty, 0]$ so all negative-orthant
  secondary leaders remain in $\mathbb{R}_{<0}^d$ with distinct projections. This establishes the
  $N$-block collapse construction (`Papers.arxiv_2502_02270.exists_softmax_ball_collapse_transformer`)
  and Theorem 1.8 (`Papers.arxiv_2502_02270.exists_softmax_interpolating_transformer`) verbatim without any modification to Theorem 1.8's statement.
