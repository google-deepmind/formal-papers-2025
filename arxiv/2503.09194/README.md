# Addressing Pitfalls in Implicit Unobserved Confounding Synthesis Using Explicit Block Hierarchical Ancestral Sampling (`arXiv:2503.09194v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the mathematical definitions, structural equation
model transformations, spectral bounds, and ancestral mixed-graph constructions from
`arXiv:2503.09194v2`.

## Source & Attribution

- **Title**: *Addressing pitfalls in implicit unobserved confounding synthesis using explicit block
  hierarchical ancestral sampling*
- **Author(s)**: Xudong Sun, Alex Markham, Pratik Misra, Carsten Marr
- **Copyright**: Copyright © 2025 Xudong Sun, Alex Markham, Pratik Misra, Carsten Marr (retained
  under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.09194 (`arXiv:2503.09194v2`); arXiv stat.ML (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2503_09194.lean`,
  `Papers/arxiv_2503_09194/ImplicitExplicitSEM.lean`,
  `Papers/arxiv_2503_09194/BlockTransformations.lean`,
  `Papers/arxiv_2503_09194/CanonicalDAGModels.lean`,
  `Papers/arxiv_2503_09194/SpectralBounds.lean`,
  `Papers/arxiv_2503_09194/PartialCorrelationResiduals.lean`,
  `Papers/arxiv_2503_09194/PartialCorrelationBounds.lean`,
  `Papers/arxiv_2503_09194/CausalGraphSemantics.lean`, and
  `Papers/arxiv_2503_09194/AncestralHierarchy.lean`) and companion `README.md` are an AI-generated
  mathematical formalization adapted from the source preprint `arXiv:2503.09194v2`. No endorsement
  by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in this formalization are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external megatheorem axioms. The
formalization covers every formalizable mathematical definition, lemma, proposition, theorem,
corollary, algorithm, and example across Sections 1–4 and Appendices A–E of `arXiv:2503.09194v2`,
while reusing shared canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib`
(`PaperLib.Statistics.Causal.DSeparation`, `PaperLib.Statistics.Causal.AncestralGraph`,
`PaperLib.LinearAlgebra.Matrix.DiagDominant`,
`PaperLib.LinearAlgebra.Matrix.GershgorinDisc`,
`PaperLib.LinearAlgebra.Matrix.SchurComplement`,
`TauCeti.Probability.Distributions.Wishart.Nonsingular`, and
`TauCeti.Analysis.SpecialFunctions.MultivariateGamma.Basic`). Source-statement discrepancies
identified during formalization are documented with formalized counterexamples and sharp repaired
statements under `## Formalization Notes` below. Section 5 (`Conclusion`, `conclusion.tex`) is a
prose summary outside the theorem-proving scope.

1. **Implicit and Explicit Structural Equation Models and the Trek Rule** (Section 2.1–2.3;
   `Papers/arxiv_2503_09194/ImplicitExplicitSEM.lean`):
   - Strictly lower triangular matrices, permutation similarity $W = P L P^T$, source-vertex
     existence, nilpotency $W^n = 0$, unipotent resolvent expansion
     $(I - W)^{-1} = \sum_{k=0}^{n-1} W^k$, and unit diagonal $((I - W)^{-1})_{i,i} = 1$
     (`IsStrictlyLowerTriangular`, `permMatrix`, `IsDAGWeightMatrix`,
     `IsDAGWeightMatrix.exists_zero_row`, `IsDAGWeightMatrix.inv_one_sub_eq_geom_sum`,
     `IsDAGWeightMatrix.inv_one_sub_diag_eq_one`).
   - Linear structural equation model equivalence
     $Y = W Y + \epsilon_Y \iff Y = (I - W)^{-1} \epsilon_Y$, probability-space second-moment
     matrix $\mathbb{E}(Z Z^T)$, and observable covariance
     $\Sigma = \mathbb{E}(Y Y^T) = (I - W)^{-1} \Omega (I - W)^{-T}$ (`implicitSEM_eq_iff`,
     `secMomMat`, `secMomMat_posSemidef`, `implicitObsCov`, `implicitObsCov_eq_secMomMat`,
     `implicitObsCov_eq_secMomMat_of_sem`, `implicitObsCov_posDef`).
   - Bidirected positive-definite cone $\mathcal{C}_B$ (`bidirectedPDCone`), implicit confounding
     (`HasImplicitConfounding`), the general joint $(W, \Omega)$ space $\mathcal{S}_B$
     (`generalJointSpace`), the ancestral-restricted joint spaces $\mathcal{A}_B$
     (`ancestralRestrictedJointSpace`, `ancestralRestrictedResolventSpace`), and Proposition 1
     proving strict inclusion in both $W$ and $(I - W)^{-1}$ forms
     (`generalJointSpace_diff_ancestralRestricted_nonempty`,
     `generalJointSpace_diff_ancestralRestrictedResolvent_nonempty`).
   - Directed walk weights, vanishing of non-injective walks in a DAG, trek terms, trek monomials
     (Definition 6), and the Trek Rule (Proposition 2) over both walks and simple directed paths
     (`directedWalkWeight`, `IsDAGWeightMatrix.directedWalkWeight_eq_zero_of_not_injective`,
     `trekTerm`, `trekMonomial`, `implicitObsCov_apply_eq_trek_sum`,
     `implicitObsCov_apply_eq_sum_trekMonomials`,
     `implicitObsCov_apply_eq_sum_injective_trekMonomials`).
   - Explicit latent-confounder reformulation
     $\Omega = \Lambda \Sigma_\xi \Lambda^T + \Sigma_{\epsilon_O}$ and its strict positive
     definiteness in both algebraic and probability-space `MeasureTheory.IsProbabilityMeasure`
     forms (Lemma 1, `explicitIdioCov_posDef`, `explicitIdioCov_posDef_of_indep`, plus the
     PSD-vs-PD witness `explicitLatentGram_posSemidef_not_posDef_witness`), the converse
     representation remark (`exists_explicitIdioCov_eq_of_posDef`), Proposition 3
     (`IsConfounderLoading`, `explicitSEM_to_implicitSEM`,
     `explicitIdioCov_mem_bidirectedPDCone_of_unique`,
     `explicitIdioCov_mem_bidirectedPDCone_of_nonneg`, `prop_explicit_dgp_counterexample`,
     `prop_explicit_dgp_standing_nonempty`), Proposition 4 and explicit block covariance identities
     (`explicitBlockAdj`, `explicitBlockSEM_iff`, `inv_one_sub_explicitBlockAdj`,
     `explicitBlockCov_blocks_general`, `explicitBlockCov_blocks`), and Corollary 1
     (`explicitDAG_zero_latent_rows_iff_source`,
     `explicitDAG_zero_latent_rows_iff_edges_into_obs`, `explicitBlockAdj_zero_bipartite`).

2. **Block Congruence, Schur Diagonalization, Gaussian Pushforward, and Similarity Equivariance**
   (Appendix D.1; `Papers/arxiv_2503_09194/BlockTransformations.lean`):
   - Block covariance congruence invariance preserving $\Sigma_{11}$ (Proposition 8 and Corollary 6,
     `congruentTransformTopLeft_eq_iff`, `congruentTransformTopLeft_upperTriangular`).
   - Schur-complement block diagonalization built on
     `PaperLib.LinearAlgebra.Matrix.SchurComplement` (Lemma 10, Corollary 8, and precision
     congruence remark: `schurComplement`, `schurCongruenceQ`, `schurCongruenceQInv`,
     `schurComplement_congruence_transform`, `schurCongruenceQ_congruence_toBlocks₂₂`,
     `schurComplement_inv_congruence`).
   - Multivariate Gaussian pushforward corollary on `ProbabilityTheory.multivariateGaussian` showing
     that upper-triangular / Schur linear transformations preserve the observable marginal
     distribution (`multivariateGaussian_upperTriangular_preserves_obsMarginal`,
     `multivariateGaussian_schurTransform_preserves_obsMarginal`).
   - Block similarity transformations of $W'$ (Theorem 1: `transformedAdjW₁`, `transformedAdjW₂`,
     `transformedAdjW₁_eq_mul`, `transformedAdjW₂_eq_mul`, `trueSimilarAdjW₁_eq`,
     `trueSimilarAdjW₂_eq`, `trueSimilarAdjW₁_sem_iff`, `trueSimilarAdjW₂_sem_iff`,
     `trueSimilarAdjW₁_obsCov_eq`, `trueSimilarAdjW₂_obsCov_eq`, and the `Fin 2 / Fin 1`
     standing-hypothesis counterexample `thm_w_transform_counterexample`), exact necessary and
     sufficient diagonal noise preservation for Corollary 9 (`congruent_diagonal_isDiag_iff`,
     `congruent_diagonal_isDiag_iff_exists_orthogonal_mul_diagonal`,
     `coro9_right_scaled_orthogonal_counterexample`), orthogonal-shift solutions (Lemma 11 and
     Corollary 10, `completion_of_squares_Q21`, `orthogonal_shift_Q21_solution`,
     `congruentTransformTopLeft_orthogonal_shift`), and Conjecture 1 as an explicit `Prop`
     (`ExistsGeneralDiagonalNoiseSimilarTransform`).

3. **Canonical DAG Isomorphism and Parametric Unidentifiability** (Appendix D.2;
   `Papers/arxiv_2503_09194/CanonicalDAGModels.lean`):
   - Canonical DAG construction linked to `Statistics.DirectedMixedGraph.canonicalDAG`
     (`starThreeADMG_canonicalDAG_iso`, `canonicalThreeDAG_isAcyclic`).
   - Example 2 semi-algebraic trek inequality $\Sigma_{23}\Sigma_{24}\Sigma_{34} \ge 0$ connected
     directly to `implicitObsCov` (`starThreeObsCov_offDiag_eq`, `canonicalThreeObsCov_offDiag_eq`,
     `starThreeCov_prod_nonneg`, `exists_canonicalThreeCov_prod_neg`,
     `starThreeModel_ssubset_canonicalThreeModel`), plus full $3 \times 3$ positive definite model
     comparisons (`starThreePDModel`, `canonicalThreePDModel`, `starThreeHighNoisePDModel`,
     `starThreeHighNoisePDModel_ssubset_canonicalThreePDModel`,
     `canonicalThreePDModel_diff_starThreePDModel_nonempty`,
     `starThreePDModel_diff_canonicalThreePDModel_nonempty`).

4. **Diagonal Dominance, Gershgorin, Varah, Hillar--Lin--Wibisono, and Hermitian Rayleigh Spectral
   Bounds** (Section 3.1–3.3 and Appendix E; `Papers/arxiv_2503_09194/SpectralBounds.lean`):
   - Row dominance margins (`rowDomMargin_real_eq`, `isRowDiagDominant_real_iff`), Corollary 2
     (`HasUnitMarginDiagDom`, `HasUnitMarginDiagDom.posDef`), the $2 \times 2$ positive-definite
     non-diagonally-dominant witness (`nonDiagDomPosDefCounterexample`,
     `exists_posDef_offDiag_ne_zero_not_isRowDiagDominant`), correlation rescaling (`corrMatrix`),
     and Proposition 5 (`isRowDiagDominant_corrMatrix_of_const_diag`).
   - Lemma 2 ($0 < \rho(\Omega) \le 2 \max_i |\Omega_{i,i}|$,
     `abs_eigenvalue_le_two_mul_sup_diag_of_isRowDiagDominant`,
     `pos_and_sup_abs_eigenvalues_le_two_mul_sup_diag`), Corollary 3 ($0 < \rho(R_\epsilon) \le 2$,
     `pos_and_sup_abs_eigenvalues_le_two_of_corr`), and Remark 6 comparing against the full
     correlation spectrum $[0, |V|]$ (`eigenvalues_mem_Icc_zero_card_of_posSemidef_corr`,
     `allOnesCorrMatrix_hasEigenvalue_card`).
   - Lemma 3 (Varah's bound on $\Omega^{-1}$: `abs_eigenvalue_inv_le_sup_inv_rowDomMargin`,
     `abs_eigenvalue_inv_lt_one_of_one_lt_rowDomMargin`, and the non-diagonal $\mathcal{C}_B$
     boundary witness `unitMarginDiagDom_inv_eigenvalue_eq_one_witness`), Remark 7 Zhan's eigenvalue
     spread bound (`abs_sub_eigenvalue_le_sqrt_two_mul_card`), Remark 8 Hillar--Lin--Wibisono
     positive-entry precision bounds (`hillarBound`, `hillarExtremalMatrix`,
     `eigenvalue_inv_lt_hillarBound_of_pos_entries`,
     `inv_rowSum_abs_le_hillarBound_of_card_eq_three`,
     `inv_rowSum_abs_le_hillarBound_of_card_eq_four`), Remark 9 general `Fin n` diagonal congruence
     scaling (`diagPowMatrix`, `exists_diagPowMatrix_congruence_strictlyRowDiagDominant`,
     `posSemidef_congruence`), and Hermitian Rayleigh helpers.

5. **Partial Correlation Residuals, Variational Optimality, and Kanto Duality** (Section 3.3 and
   Appendix E; `Papers/arxiv_2503_09194/PartialCorrelationResiduals.lean`):
   - Full- and pair-regression residuals (`fullRegResidual`, `pairRegResidual`) together with
     variational least-squares optimality (`isLeast_fullRegResidual_quadForm`,
     `eq_fullRegResidual_of_quadForm_eq`, `isLeast_pairRegResidual_quadForm`,
     `eq_pairRegResidual_of_quadForm_eq`), Kanto's two-step residual projection identity (Lemma 4,
     `partialCorr_eq_neg_normed_fullRegResidual_cov`, `partialCorr_eq_normed_pairRegResidual_cov`,
     `fullRegResidual_step_down_eq`), and precision-matrix partial correlation formulas and
     correlation scale invariance (Lemma 5, `partialCorr`, `partialCorrMatrix`, `sem_precision_eq`,
     `sem_precision_typo_counterexample`, `sem_partialCorr_typo_counterexample`,
     `partialCorrMatrix_corrMatrix_eq`).

6. **Partial Correlation Spectral Bounds and Counterexamples** (Section 3.3 and Appendix E;
   `Papers/arxiv_2503_09194/PartialCorrelationBounds.lean`):
   - Support-degree bound for $W + W^T$ (Lemma 7,
     `abs_eigenvalue_add_transpose_le_maxSupportDeg_mul_of_noTwoCycles`) and Schur-test bound for
     $W^T W$ (`mulVec_dotProduct_self_le_maxSupportDeg_sq_of_noTwoCycles`), variance inflation factor
     lower bounds (Lemma 8 and Corollary 5, `inv_diag_le_inv_apply_of_posDef`,
     `one_le_inv_apply_of_posDef_corr`), and Remark 10 (`eigenvalue_partialCorrMatrix_bounds_of_posDef`).
   - Closed-form repaired Corollary 4 (`abs_eigenvalue_sem_precision_le_of_isDAG`) and closed-form
     repaired Theorem 2 (`abs_eigenvalue_partialCorrMatrix_sem_le_of_isDAG`) directly from DAG
     weight matrices and strictly diagonally dominant positive definite $\Omega$, alongside general
     Ostrowski–Rayleigh congruence theorems and the counterexamples `lemma5_coro4_counterexample`,
     `lemma8_thm2_step_counterexample`, and the direct `Fin 50` disproof of literal Theorem 2
     `thm_spectrum_par_corr_counterexample`.

7. **DAG Conditional Independence Semantics and Ancestral Mixed Graphs** (Appendices A–C;
   `Papers/arxiv_2503_09194/CausalGraphSemantics.lean`):
   - Local causal Markov, I-maps, minimality, faithfulness, Markov equivalence, and latent
     non-representability (Figure 6 / Spirtes example, `no_observable_digraph_matches_spirtesLatentDAG`).
   - Recalls and concrete instantiations of `Statistics.DirectedMixedGraph` from
     `PaperLib.Statistics.Causal.{DirectedMixedGraph,MSeparation,AncestralGraph}`: $m$-separation,
     inducing paths, Spirtes–Glymour–Scheines Theorem 6.1
     (`sgs_thm6_1_not_isMSeparated_of_hasInducingPath`), DAG-is-MAG
     (`isMAG_pureDirected_of_isAcyclic`), MAG inducing-path invariance
     (`isMAG_inducingPathGraph_univ_eq`), general `MixedGraph` with undirected edges
     (`nonAncestralRightExampleGraph`, `not_isAncestral_nonAncestralRightExampleGraph`), Figures
     7–9 (`spirtesInducingPathDAG`, `nonAncestralExampleADMG`), Example 1 (`almostCycleLatentDAG`,
     `not_isAncestral_inducingPathGraph_almostCycleLatentDAG`), and $O$-Markov / distribution
     equivalence.

8. **Block-Hierarchical DAG Synthesis, Wishart Density, and Algorithm 1** (Section 4;
   `Papers/arxiv_2503_09194/AncestralHierarchy.lean`):
   - Block-hierarchical DAG synthesis and acyclicity preservation (`blockHierarchicalDigraph`,
     `isAcyclic_blockHierarchicalDigraph`, `fig1GlobalDAG`), the full normalized Wishart density
     bridged to `TauCeti.multivariateGamma` and `TauCeti.Probability.nonsingularWishartPDFReal`
     (`multivariateGamma`, `wishartDensity`, `wishartDensity_eq_nonsingularWishartPDFReal`,
     `wishartDensity_pos`, `wishartDensity_eq_at_dim_add_one`), and Algorithm 1
     (`dagToAncestralADMG`, `elimHiddenStep`, `isAncestral_elimHiddenList`,
     `isAncestral_dagToAncestralADMG`, `algo1_literal_reversed_not_isAncestral_counterexample`,
     `algo1_standing_nonempty`, Figures 2–5, and verification of both Fig. 2 conditional
     independences $C \perp B \mid D$ and $A \perp D \mid \{B, C\}$ in both the original DAG and
     the transformed ancestral graph).

## Module Structure

| File | Description |
| :--- | :--- |
| `Papers/arxiv_2503_09194.lean` | Top-level paper umbrella module |
| `Papers/arxiv_2503_09194/ImplicitExplicitSEM.lean` | Section 2.1–2.3: implicit/explicit SEMs, probability-space Lemma 1, trek monomials & trek rule, and explicit block covariances |
| `Papers/arxiv_2503_09194/BlockTransformations.lean` | Appendix D.1: block congruence, Schur diagonalization, Gaussian pushforward, Theorem 1, Corollary 9, Lemma 11, Corollary 10, and Conjecture 1 |
| `Papers/arxiv_2503_09194/CanonicalDAGModels.lean` | Appendix D.2: canonical DAG isomorphism and Example 2 off-diagonal and full $3 \times 3$ PD model comparisons |
| `Papers/arxiv_2503_09194/SpectralBounds.lean` | Section 3.1–3.3 & App. E: diagonal dominance, Gershgorin, Varah, Zhan, Hillar--Lin--Wibisono bounds, congruence recovery, and Rayleigh helpers |
| `Papers/arxiv_2503_09194/PartialCorrelationResiduals.lean` | Section 3.3 & App. E: variational least-squares regression residuals, Kanto duality, precision formulas, and correlation scale invariance |
| `Papers/arxiv_2503_09194/PartialCorrelationBounds.lean` | Section 3.3 & App. E: support-degree and Schur-test bounds, VIF bounds, Remark 10, repaired Corollary 4 & Theorem 2, and counterexamples |
| `Papers/arxiv_2503_09194/CausalGraphSemantics.lean` | Appendices A–C: DAG CI semantics, `Statistics.DirectedMixedGraph` and `MixedGraph` recalls/examples, inducing paths, MAGs, and $O$-Markov equivalence |
| `Papers/arxiv_2503_09194/AncestralHierarchy.lean` | Section 4: block-hierarchical DAGs, Wishart density via `TauCeti`, Algorithm 1 stepwise invariance, counterexample, and Figures 2–5 |

## Formalization Notes

During formalization of the compiled source of `arXiv:2503.09194v2`, several localized statement
and derivation discrepancies were identified. In each case, the formalization provides a public
zero-`sorry` counterexample theorem proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) satisfying the paper's standing hypotheses, together with the
corresponding sharp repaired theorem(s).

1. **Multi-confounder off-diagonal cancellation in Proposition 3 (`sem_explicit_reformulate.tex:30-42`, `app_proof.tex:19-21`, `arXiv:2503.09194v2`)**:
   - Proposition 3 requires each unobserved confounder $u \in J_U$ to
     have at least two nonzero loadings (`IsConfounderLoading`) and concludes that
     $\Omega' = \Lambda \mathbb{E}(\xi\xi^T) \Lambda^T + \mathbb{E}(\epsilon_O\epsilon_O^T)$
     belongs to the bidirected PD cone $\mathcal{C}_B$ (has a nonzero off-diagonal entry). When
     $|J_U| \ge 2$ and $\Lambda$ has mixed signs, distinct confounders can cancel across every
     off-diagonal pair.
   - **Formalized counterexample & standing witness**:
     `Papers.arxiv_2503_09194.prop_explicit_dgp_counterexample` ($\Lambda = \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$ on `Fin 2`, $\Sigma_\xi = \Sigma_{\epsilon_O} = I_2$, giving $\Omega' = 3 I_2 \notin \mathcal{C}_B$) and `Papers.arxiv_2503_09194.prop_explicit_dgp_standing_nonempty`.
   - **Repaired statements**:
     `Papers.arxiv_2503_09194.explicitIdioCov_mem_bidirectedPDCone_of_unique` ($|J_U| = 1$) and
     `Papers.arxiv_2503_09194.explicitIdioCov_mem_bidirectedPDCone_of_nonneg` ($\Lambda_{v,u} \ge 0$).

2. **Bipartite graph condition in Corollary 1 (`sem_explicit_reformulate.tex:82-91`, `app_proof.tex:26-35`, `arXiv:2503.09194v2`)**:
   - Corollary 1 asserts a three-way equivalence between (i) zero
     latent rows ($W_{UO} = 0, W_{UU} = 0$), (ii) $\xi$ having no parents (source vertices), and
     (iii) the explicit DAG being bipartite across $(\xi, Y_O)$. While (i) $\iff$ (ii) holds
     unconditionally (`Papers.arxiv_2503_09194.explicitDAG_zero_latent_rows_iff_source`), (iii)
     fails whenever $W_o \neq 0$ (inter-observable edges inside $J_O$).
   - **Formalized counterexample & sharp characterization**:
     `Papers.arxiv_2503_09194.coro_explicit_dag_bipartite_counterexample` ($J_O = \mathrm{Fin}\ 2$,
     $J_U = \mathrm{Fin}\ 1$, $W_o = \begin{pmatrix} 0 & 0 \\ 1 & 0 \end{pmatrix}$,
     $\Lambda = (1, 1)^T$, where latent rows vanish yet an intra-$J_O$ edge exists) and
     `Papers.arxiv_2503_09194.explicitDAG_bipartite_iff` (bipartite directed edges from $J_U$ to
     $J_O$ iff $W_{OO} = 0 \land W_{UO} = 0 \land W_{UU} = 0$).

3. **Inverse-transpose factor in Theorem 1 (`thm_w_transform.tex:10-100`, `subsec_connect_explicit2implicit.tex:102,191,199,248-305`, `arXiv:2503.09194v2`)**:
   - With $Q = \begin{bmatrix} I & \Sigma_{11}^{-1}\Sigma_{12} \\ 0 & I \end{bmatrix}$,
     `subsec_connect_explicit2implicit.tex:199` equates $(Q^T)^{-1}$ with $Q^{-1}$ rather than
     $(Q^{-1})^T = \begin{bmatrix} I & 0 \\ -\Sigma_{21}\Sigma_{11}^{-T} & I \end{bmatrix}$, so the
     displayed formulas $W''_1, W''_2$ equal $Q^T W' Q^{-1}$ and $Q^{-1} W' Q^T$ rather than true
     similarity transforms.
   - **Formalized counterexample**: `Papers.arxiv_2503_09194.thm_w_transform_counterexample` on
     $J_O = \mathrm{Fin}\ 2$, $J_U = \mathrm{Fin}\ 1$ with $W_o = 0$, $\Lambda = (1, 1)^T$,
     $\Sigma_\epsilon = I_2$, $\Sigma_\xi = I_1$, proving $Q^T W' Q^{-T} \neq W''_1$,
     $Q^{-T} W' Q^T \neq W''_2$, and failure to preserve $\Sigma_{11}$.
   - **Repaired statements**: `Papers.arxiv_2503_09194.transformedAdjW₁_eq_mul` and
     `Papers.arxiv_2503_09194.transformedAdjW₂_eq_mul` verify the literal block products, while
     `Papers.arxiv_2503_09194.trueSimilarAdjW₁_eq`, `Papers.arxiv_2503_09194.trueSimilarAdjW₂_eq`,
     `Papers.arxiv_2503_09194.trueSimilarAdjW₁_sem_iff`,
     `Papers.arxiv_2503_09194.trueSimilarAdjW₂_sem_iff`,
     `Papers.arxiv_2503_09194.trueSimilarAdjW₁_obsCov_eq`, and
     `Papers.arxiv_2503_09194.trueSimilarAdjW₂_obsCov_eq` prove the exact transpose-corrected
     similarity transforms and observable-covariance invariance.

4. **Left vs. right scaling and column norms in Corollary 9 (`subsec_connect_explicit2implicit.tex:324-349`, `arXiv:2503.09194v2`)**:
   - Corollary 9 states that among invertible $Q$,
     only diagonal $Q^T$ or right-scaled orthogonal $Q \sqrt{\mathrm{diag}(d)}$ preserve diagonality
     of $Q^T \mathrm{diag}(d) Q$. The exact necessary and sufficient condition for $d > 0$ is
     left-scaled column orthogonality: $Q = \mathrm{diag}(\sqrt{d})^{-1} U \mathrm{diag}(\sigma)$
     for orthogonal $U$ and $\sigma > 0$.
   - **Formalized counterexamples & exact characterization**:
     `Papers.arxiv_2503_09194.coro9_right_scaled_orthogonal_counterexample` (showing on `Fin 2`
     with $d = (1, 4)$ both a diagonal-preserving non-diagonal $Q_1$ whose scalings are not
     orthogonal, and a $Q_2$ with $Q_2 \mathrm{diag}(\sqrt{d})$ orthogonal that fails to keep
     $Q_2^T \mathrm{diag}(d) Q_2$ diagonal) and
     `Papers.arxiv_2503_09194.congruent_diagonal_isDiag_iff_exists_orthogonal_mul_diagonal`.

5. **Boundary case $\Delta_i(\Omega) = 1$ in Lemma 3 and precision matrix formula in Lemma 5 Eq. (21) (`previous_dgp_sem.tex:49-60,134-146`, `app_proof.tex:55-79`, `arXiv:2503.09194v2`)**:
   - In Lemma 3, Varah's bound yields weak
     inequality $|\mu| \le \max_i \Delta_i(\Omega)^{-1}$, and for $\Delta_i(\Omega) = 1$ the
     non-diagonal matrix $\Omega = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix} \in \mathcal{C}_B$
     attains eigenvalue $\mu = 1$ of $\Omega^{-1}$
     (`Papers.arxiv_2503_09194.unitMarginDiagDom_inv_eigenvalue_eq_one_witness`); strict
     inequality $|\mu| < 1$ holds whenever $\Delta_i(\Omega) > 1$
     (`Papers.arxiv_2503_09194.abs_eigenvalue_inv_le_sup_inv_rowDomMargin`,
     `Papers.arxiv_2503_09194.abs_eigenvalue_inv_lt_one_of_one_lt_rowDomMargin`).
   - In Eq. (21) (`previous_dgp_sem.tex:144`), the precision matrix is
     expanded inside the ratio as $(I - W)^{-1} \Omega^{-1} (I - W)^{-T}$ instead of
     $(I - W)^T \Omega^{-1} (I - W)$ (used in `proof_inv_Sigma_spectrum.tex:4`). We formalize the
     counterexamples `Papers.arxiv_2503_09194.sem_precision_typo_counterexample` and
     `Papers.arxiv_2503_09194.sem_partialCorr_typo_counterexample` alongside the exact identity
     `Papers.arxiv_2503_09194.sem_precision_eq`.

6. **Omitted quadratic $W^T W$ term and resolvent row-norm factor in Lemma 6, Corollary 4, Lemma 9, and Theorem 2 (`previous_dgp_sem.tex:163-258`, `proof_inv_Sigma_spectrum.tex:44-47`, `app_proof.tex:94-157`, `arXiv:2503.09194v2`)**:
   - In `proof_inv_Sigma_spectrum.tex:44-47`, the quadratic term $W^T W$ in
     $(I - W)^T (I - W) = I - W - W^T + W^T W$ is dropped via $(P L^T P^T)(P L P^T) = P L^2 P^T = 0$,
     whereas $P L^T L P^T$ vanishes only when $W = 0$. In `app_proof.tex:106-116`, Ostrowski's
     theorem on $\Sigma = (I - W)^{-1} \Omega (I - W)^{-T}$ omits the squared row norms of
     $(I - W)^{-1}$ (though the needed precision-diagonal bound
     $((\Sigma^{-1})_{i,i})^{-1} \le 2 \max_k |\Omega_{k,k}|$ does hold directly for every
     loop-free $W$ via `Papers.arxiv_2503_09194.inv_sem_precision_diag_le_of_loopFree`).
   - **Formalized counterexamples**:
     `Papers.arxiv_2503_09194.lemma5_coro4_counterexample` (2-vertex DAG refuting Lemma 6 /
     Corollary 4), `Papers.arxiv_2503_09194.lemma8_thm2_step_counterexample` (2-vertex DAG
     refuting $\Sigma_{i,i} \le 2 \max_k |\Omega_{k,k}|$), and
     `Papers.arxiv_2503_09194.thm_spectrum_par_corr_counterexample` (direct `Fin 50` disproof of
     the literal inequality of Theorem 2 under all standing hypotheses).
   - **Repaired statements**: `Papers.arxiv_2503_09194.abs_eigenvalue_sem_precision_le_of_isDAG`
     (repaired Corollary 4 including the $(d_{\max} M_W)^2$ term),
     `Papers.arxiv_2503_09194.sem_cov_diag_le_two_mul_sup_diag_mul_row_sq` (repaired Lemma 9), and
     `Papers.arxiv_2503_09194.abs_eigenvalue_partialCorrMatrix_sem_le_of_isDAG` (closed-form
     repaired Theorem 2).

7. **Reversed edge orientation in Algorithm 1 line 18 (`algorithm_dag2ancestral.tex:17-18`, `arXiv:2503.09194v2`)**:
   - Line 18 writes "If $d_1 \notin \mathrm{an}(d_2)$ but $d_2 \in \mathrm{an}(d_1)$, add edge
     $d_1 \rightarrow d_2$", which points from descendant to ancestor and creates a directed cycle,
     whereas Figures 2–3 orient the edge $C \rightarrow A$ from ancestor to descendant.
   - **Formalized counterexample & standing witness**:
     `Papers.arxiv_2503_09194.not_isAcyclic_fig2LiteralReversedDigraph`,
     `Papers.arxiv_2503_09194.algo1_literal_reversed_not_isAncestral_counterexample`, and
     `Papers.arxiv_2503_09194.algo1_standing_nonempty`.
   - **Repaired transformation**: `Papers.arxiv_2503_09194.dagToAncestralADMG`,
     `Papers.arxiv_2503_09194.elimHiddenStep`,
     `Papers.arxiv_2503_09194.isAncestral_dagToAncestralADMG`, and
     `Papers.arxiv_2503_09194.isAncestral_elimHiddenList`.

8. **Additional localized remarks**:
   - **Absolute-value repair in Lemma 7 (`previous_dgp_sem.tex`, `arXiv:2503.09194v2`)**:
     The source statement of Lemma 7 bounds the spectral radius of $W + W^T$ in terms of
     $\max_{i,j} W_{i,j}$ rather than $\max_{i,j} |W_{i,j}|$, which does not control negative
     weights; `Papers.arxiv_2503_09194.abs_eigenvalue_add_transpose_le_maxSupportDeg_mul_of_noTwoCycles`
     repairs this bound by replacing $\max_{i,j} W_{i,j}$ with $\max_{i,j} |W_{i,j}|$.
   - **Example 2 full $3 \times 3$ PD model containment (`parameter_unidentifiability.tex:34-43`, `arXiv:2503.09194v2`)**:
     The parameter substitution in lines 37–43 matches all off-diagonal covariances
     (`Papers.arxiv_2503_09194.starThreeModel_ssubset_canonicalThreeModel`) and embeds the
     high-noise regime strictly
     (`Papers.arxiv_2503_09194.starThreeHighNoisePDModel_ssubset_canonicalThreePDModel`), while
     for small error variances the doubled latent variance contributions on the diagonal create a
     trace obstruction (`Papers.arxiv_2503_09194.starThreePDModel_diff_canonicalThreePDModel_nonempty`).
   - **Figure 4 caption (`sec_illustration_block_hierarchy.tex:12`, `arXiv:2503.09194v2`)**:
     The prose caption mentions `$X_0$` while the rendered `ancestral`/`subDAG` panels hide root
     vertex `1` ($X_1$); `Papers.arxiv_2503_09194.dagToAncestralADMG_fig45DAG_root_properties`
     formalizes the rendered graph hiding vertex `1`.
   - **Notational typos in Section 2.1 (`sem_intro_implicit.tex:64` and `trek.tex:16`, `arXiv:2503.09194v2`)**:
     `sem_intro_implicit.tex:64` writes $[W^{-1}]_{i,j}$ where $W$ is nilpotent and the intended
     ancestral reachability matrix is the resolvent $[(I - W)^{-1}]_{i,j}$
     (`Papers.arxiv_2503_09194.ancestralRestrictedResolventSpace`); `trek.tex:16` displays
     $(I - W)^{-T} \Omega (I - W)^{-1}$ where the paper's convention $Y = (I - W)^{-1}\epsilon$
     (`sem_intro_implicit.tex:20`, `proof_trek_rule.tex:2-4`) gives
     $\Sigma = (I - W)^{-1} \Omega (I - W)^{-T}$ (`Papers.arxiv_2503_09194.implicitObsCov`).
