# Compositional Distributed Learning for Multi-View Perception: A Maximal Coding Rate Reduction Perspective (`arXiv:2511.08707v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the sound mathematical definitions, algorithm constructions, coding-rate
bounds, and SVD subspace-fusion consistency theorems of Zhuojun Tian and Mehdi Bennis,
*"Compositional Distributed Learning for Multi-View Perception: A Maximal Coding Rate Reduction
Perspective"*, `arXiv:2511.08707v1` (2025), together with formal counterexamples refuting the
unqualified heterogeneous class-wise coding-rate claims in Lemma 2 and Theorem 1 and repairing the unshifted-denominator Wedin proof step in Theorem 2. Every declaration in `Papers.arxiv_2511_08707` is proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), and unqualified heterogeneous class-wise
extensions depending on the refuted Lemma 2 / Theorem 1 claims are omitted rather than proved
conditionally; see `## Formalization Notes`.

## Source & Attribution

- **Title**: *Compositional Distributed Learning for Multi-View Perception: A Maximal Coding Rate Reduction Perspective*
- **Author(s)**: Zhuojun Tian, Mehdi Bennis
- **Copyright**: Copyright © 2025 Zhuojun Tian, Mehdi Bennis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.08707 (`arXiv:2511.08707v1`); arXiv eess.IV (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalized Content

- **Formalized Scope**: Sections II–IV and the Supplementary Materials (`Full.tex:89-284, 493-582`)
  are formalized in `namespace Papers.arxiv_2511_08707`. This includes the multi-view network and
  MCR² equations (Eqs. (1)–(3)), the full periodic SVD basis fusion pipeline and Algorithm 1
  (`CDL-MVP`, Eq. (4), Lemma 1, Eq. (5), top-left singular basis characterizations for both local
  and fused SVD steps), the sound uniform-projection Lemma 2 and Theorem 1, class-conditional
  monotonicity $R^c(\bm{Z}_i^P) \le R^c(\bm{Z}_i)$ for arbitrary per-class projections, a sound
  $O(\sqrt{\varepsilon_i})$ heterogeneous perturbation bound, formal refutations of the unqualified
  heterogeneous class-wise Lemma 2 / Theorem 1 claims, and Theorem 2 with both its repaired
  factor-2 / shifted-gap Wedin proofs and PSD covariance Davis–Kahan derivation.
- **Out of Theorem Scope**: Section V (`Full.tex:285-400`, Figures 2–3, Table I) consists of
  empirical neural-network experiments on CIFAR-10 and ModelNet-10 and contains no mathematical
  theorems.

## Formalization Notes

1. **Loewner-Order Step and Heterogeneous Class-Wise Scope in Lemma 2 (`\label{l2}`, `Full.tex:214-215, 494-507`, `arXiv:2511.08707v1`)**:
   - In the proof of Lemma 2 (`Full.tex:502`), the text states that for an orthogonal projection
     matrix $\bm{P}$ and a positive semidefinite matrix $\bm{S} \succeq 0$, one has
     $\bm{P}\bm{S}\bm{P} \preceq \bm{S}$ in the Loewner order. Across heterogeneous per-class
     projections $\tilde{\bm{P}}_i = \mathrm{diag}(\{\bm{P}_{i,k}\})$ producing
     $\bm{Z}_i^P = \tilde{\bm{P}}_i \bm{Z}_i$ (`Full.tex:214-215`), Lemma 2 (`Full.tex:496`) is
     invoked to conclude $R(\bm{Z}_i^P, \epsilon) \le R(\bm{Z}_i, \epsilon)$.
   - Under standard Lean axioms, `Papers.arxiv_2511_08707.loewner_proj_sandwiched_not_le`
     exhibits $\bm{P} = \mathrm{diag}(1, 0)$ and
     $\bm{S} = \begin{pmatrix}1 & 1 \\ 1 & 1\end{pmatrix} \succeq 0$, where
     $\bm{S} - \bm{P}\bm{S}\bm{P} = \begin{pmatrix}0 & 1 \\ 1 & 1\end{pmatrix}$ evaluates to $-3 < 0$
     on $(-2, 1)^\top$ and hence is not positive semidefinite. Likewise,
     `Papers.arxiv_2511_08707.lemma2_classwise_projected_codingRate_refuted` exhibits two distinct
     unit-norm class feature blocks (`Z_k 0 ≠ Z_k 1`) in $\mathbb{R}^2$ (`d = 2, K = 2, m_k = 1`,
     $\epsilon = 1/2$) projected by two distinct rank-1 orthogonal projections (`P_k 0 ≠ P_k 1`)
     such that $R(\bm{Z}_i, \epsilon) < R(\bm{Z}_i^P, \epsilon)$. Joint non-vacuity of the standing
     hypotheses is verified in `Papers.arxiv_2511_08707.lemma2_and_theorem1_hypotheses_nonvacuous`.
   - **Sound scope and repair**: For a single ambient orthogonal projection
     $\bm{P} \in \mathbb{R}^{d \times d}$, the inequality $R(\bm{P}\bm{Z}, \epsilon) \le
     R(\bm{Z}, \epsilon)$ holds via Sylvester's determinant identity
     $\det(\bm{I}_d + \alpha \bm{Z}\bm{Z}^\top) = \det(\bm{I}_m + \alpha \bm{Z}^\top\bm{Z})$ and the
     Gramian orthogonal decomposition
     $\bm{Z}^\top \bm{Z} = (\bm{P}\bm{Z})^\top(\bm{P}\bm{Z}) + ((\bm{I}-\bm{P})\bm{Z})^\top((\bm{I}-\bm{P})\bm{Z})$
     (`det_codingMatrix_projected_le`, `lemma2_codingRate_projected_le`). For arbitrary per-class
     projections $\{\bm{P}_{i,k}\}_{k=1}^K$, the class-conditional coding rate still satisfies
     $R^c(\bm{Z}_i^P, \epsilon \mid \bm{\Pi}_i) \le R^c(\bm{Z}_i, \epsilon \mid \bm{\Pi}_i)$
     (`lemma2_blockClassCodingRate_projected_le`, `lemma2_classCodingRate_blockProjected_le`). The
     unqualified heterogeneous whole-space monotonicity claim
     $R(\bm{Z}_i^P, \epsilon) \le R(\bm{Z}_i, \epsilon)$ (`Full.tex:214-215, 494-497`) does not
     hold in general and is omitted.

2. **Linear Residual Bound under Heterogeneous Projections in Theorem 1 (`\label{t1}`, `Full.tex:223-231, 509-531`, `arXiv:2511.08707v1`)**:
   - Theorem 1 (`Full.tex:223-230, 509-531`) asserts that for $\bm{Z}_i^P = \tilde{\bm{P}}_i \bm{Z}_i$
     with per-class projections $\tilde{\bm{P}}_i = \mathrm{diag}(\{\bm{P}_{i,k}\})$,
     $\big|\mathcal{M}(\bm{Z}_i) - \mathcal{M}(\bm{Z}_i^P)\big| \le
     \frac{d}{m_i\epsilon^2}\varepsilon_i + \sum_{k=1}^K \frac{d}{m_i\epsilon^2}\varepsilon_{i,k}$
     and consequently scales as $O(\delta + \sum_k \delta_k)$ when $\varepsilon_i \le \delta_i$ and
     $\varepsilon_{i,k} \le \delta_{i,k}$, relying at `Full.tex:511` on the Loewner comparison
     $\bm{B} \preceq \bm{A}$.
   - Because $R(\bm{Z}_i^P, \epsilon)$ can increase linearly in the rotation angle $s$ while the
     residual energy $\varepsilon_i$ scales as $O(s^2)$, both the literal linear trace bound and any
     $O(\varepsilon_i + \sum_k \varepsilon_{i,k})$ scaling fail for class-dependent orthogonal
     projections even when every feature vector lies on the unit sphere (`d = 2, K = 2, m_k = 1`).
     These claims are refuted by `Papers.arxiv_2511_08707.theorem1_classwise_linear_bound_refuted`
     and `Papers.arxiv_2511_08707.theorem1_classwise_asymptotic_linear_refuted`.
   - **Sound scope and alternative**:
     - *Uniform-projection case* ($\bm{P}_{i,k} = \bm{P}$ for all classes $k$): the theorem holds
       with a sharper factor of $1/2$ (`theorem1_mcr2_projection_bound_uniform_sharp`) and in the
       paper's stated form (`theorem1_mcr2_projection_bound_uniform`,
       `theorem1_mcr2_projection_bound_concat`, `theorem1_mcr2_tolerance_bound_uniform`), proved via
       Sylvester's determinant identity and the concavity inequality
       $\log\det \bm{M}_2 - \log\det \bm{M}_1 \le \mathrm{Tr}(\bm{M}_1^{-1}(\bm{M}_2 - \bm{M}_1))$
       for $\bm{M}_2 - \bm{M}_1 \succeq 0$ (`Matrix.log_det_le_add_trace_mul_sub`).
     - *Heterogeneous per-class projections*: a sound perturbation bound holds at order
       $O(\|\bm{Z}_i\|_F \sqrt{\varepsilon_i} + \varepsilon_i)$
       (`codingRate_blockProjected_abs_sub_le_sqrt`, `mcr2_blockProjected_abs_sub_le_sqrt`, and
       `mcr2_blockProjected_abs_sub_le_sqrt_of_normalized` giving
       $\frac{d}{m_i\epsilon^2}\sqrt{m_i}\sqrt{\varepsilon_i} + \frac{d}{m_i\epsilon^2}\varepsilon_i$
       under Eq. (5) normalization). The unqualified linear heterogeneous claims (`Full.tex:223-229, 509-529`)
       and the heterogeneous $O(\delta + \sum_k \delta_k)$ tolerance corollary (`Full.tex:230, 530`)
       are omitted.

3. **Unshifted-Denominator Wedin Step in the Proof of Theorem 2 (`\label{t2}`, `Full.tex:559-570`, `arXiv:2511.08707v1`)**:
   - `Full.tex:559-563` invokes Yu–Wang–Samworth (`\cite{yu2015useful}`) to write
     $\|\sin\Theta(\widehat{\mathcal{U}}, \mathcal{U}^*)\|_2 \le \|\bm{E}\|_2 / \mathrm{gap}_\star$
     with unshifted population gap $\mathrm{gap}_\star = \beta$ and leading constant $1$, yielding
     $C = \sqrt{2N} L / \beta$ at `Full.tex:570`.
   - An unconditional factor-$1$ bound with unshifted denominator
     $\mathrm{gap}_\star = \sigma_R(\bm{B}^*) - \sigma_{R+1}(\bm{B}^*)$ does not hold without a
     small-noise hypothesis: `Papers.arxiv_2511_08707.wedin_unshifted_ratio_refuted` proves for
     $\bm{B}^* = \mathrm{diag}(1, 0)$ and $\bm{B} = \mathrm{diag}(1/2, 3/5)$ that
     $\mathrm{gap}_\star = 1$,
     $\|\bm{B} - \bm{B}^*\|_2 / \mathrm{gap}_\star = 3/5 < 1 = d_{\mathrm{Gr}}(\widehat{\mathcal{U}}, \mathcal{U}^*)$.
   - **Repair**: Theorem 2 itself holds unconditionally as stated ("there exists a constant $C > 0$
     depending only on $(L, \beta, N)$", `Full.tex:272-277`) with the Yu–Wang–Samworth factor-2
     constant $C = 2\sqrt{2N}L / \beta$ (`theorem2_svd_fusion_explicit_bound`,
     `theorem2_svd_fusion_consistency`, `theorem2_svd_fusion_exists_const`,
     `theorem2_svd_fusion_consistency_in_probability`, and
     `theorem2_svd_fusion_covariance_consistency`), and with factor $1$ under the shifted Wedin
     denominator $\beta - \sqrt{2N}L\Delta_{\max} > 0$ (`theorem2_svd_fusion_wedin_gap_bound`).

## Module Map

| Module | Paper Section(s) | Main Formalized Items |
| :--- | :--- | :--- |
| `Papers/arxiv_2511_08707/Defs.lean` | Section II (`Full.tex:89-119`) | Decentralized multi-agent network (`MultiViewNetwork`), whole-space coding rate $R(\bm{Z}, \epsilon)$ (Eq. (1), `codingRate`, `codingRate_pos`), class-conditional coding rate $R^c(\bm{Z}, \epsilon \mid \bm{\Pi})$ (Eq. (2), `classCodingRate`, `blockClassCodingRate`, `classCodingRate_eq_blockClassCodingRate`), $\text{MCR}^2$ objective $\mathcal{M}(\bm{Z})$ (Eq. (3), `mcr2Objective`, `blockMcr2Objective`), and `multiViewNetwork_and_mcr2_nonvacuous`. |
| `Papers/arxiv_2511_08707/Algorithm.lean` | Section III (`Full.tex:121-208`) | Constructive full-SVD local principal components (`localPrincipalBasis`, `isTopLeftSingularBasis_localPrincipalBasis`), concatenated basis matrix $\tilde{\bm{U}}_k$ (`Matrix.sigmaFromCols`), fused basis $\hat{\bm{U}}_{\mathrm{fuse},k}$ (Eq. (4), `fusedBasis`, `isTopLeftSingularBasis_fusedBasis`), per-round SVD complexity (`svdRoundComplexity`), projection operator $\bm{P}_k = \bm{U}_{\mathrm{fuse},k}\bm{U}_{\mathrm{fuse},k}^\top$ (`projMatrix`), **Lemma 1** (`\label{l1}`, `lemma1_projMatrix_apply_of_mem`, `lemma1_orthogonal_projection`), local objective $\mathcal{L}_i$ (Eq. (5), `localLoss`, `blockLocalLoss`, `localLoss_eq_blockLocalLoss`), unit-sphere normalization (`HasUnitSphereColumns`, `isFeatureNormalized_of_hasUnitSphereColumns`), and **Algorithm 1** (`\label{Alg1}`, `CDLMVPRound`, `cdlMvpInit`, `cdlMvpStep`, `cdlMvpTrajectory`, `cdlMvpTrajectory_localBases_isTopLeftSingularBasis`, `algorithm1_trajectory_nonvacuous`). |
| `Papers/arxiv_2511_08707/CodingRateBound.lean` | Section IV & Suppl. (`Full.tex:211-236, 493-531`) | Orthogonal projections (`P.IsSymm ∧ IsIdempotentElem P`, `isOrthogonalProjMatrix_blockDiagonal`, `isOrthogonalProjMatrix_blockDiagonal'`, `projectedFeatures`, `blockProjectedFeatures`, `projResidualEnergy`, `blockProjResidualEnergy`), trace identities, sound uniform/per-class **Lemma 2** (`\label{l2}`, `lemma2_codingRate_projected_le`, `lemma2_blockClassCodingRate_projected_le`, `lemma2_classCodingRate_blockProjected_le`), uniform **Theorem 1** (`\label{t1}`, `theorem1_mcr2_projection_bound_uniform_sharp`, `theorem1_mcr2_projection_bound_uniform`, `theorem1_mcr2_projection_bound_concat`, `theorem1_mcr2_tolerance_bound_uniform`), heterogeneous refutations (`loewner_proj_sandwiched_not_le`, `lemma2_classwise_projected_codingRate_refuted`, `theorem1_classwise_linear_bound_refuted`, `theorem1_classwise_asymptotic_linear_refuted`, `lemma2_and_theorem1_hypotheses_nonvacuous`), and sound $O(\sqrt{\varepsilon_i})$ heterogeneous bounds (`codingRate_blockProjected_abs_sub_le_sqrt`, `mcr2_blockProjected_abs_sub_le_sqrt`, `mcr2_blockProjected_abs_sub_le_sqrt_of_normalized`). |
| `Papers/arxiv_2511_08707/SubspaceAlignment.lean` | Section IV & Suppl. Steps 1–3 (`Full.tex:238-264, 533-557`) | Canonical column space `Matrix.colSubspace` (`finrank_colSubspace_eq_rank`, `finrank_colSubspace_of_isOrthonormalCols`), block column concatenation `Matrix.sigmaFromCols` (`Matrix.mul_sigmaFromCols`), Grassmann distance `Submodule.projectionGap` and spectral-norm identity (`projectionGap_colSubspace_eq_spectralNorm`), Steps 1–2 (`rank_mul_sigmaFromCols_eq_R`, `isTopLeftSingularBasis_mul_sigmaFromCols`, `spectralNorm_sigmaFromCols_le_sqrt_sum_sq`, `spectralNorm_sigmaFromCols_le_sqrt_mul_max`), and Step 3 orthogonal Procrustes alignment (`exists_orthogonal_procrustes_spectralNorm_le`, `singularValue_sigmaFromCols_mul_orthogonal`, `exists_procrustes_aligned_sigmaFromCols_perturbation_bound`). |
| `Papers/arxiv_2511_08707/SVDFusionConsistency.lean` | Section IV & Suppl. Step 4 (`Full.tex:265-284, 559-582`) | **Theorem 2** (`\label{t2}`, `svdFusionConst`, `theorem2_svd_fusion_explicit_bound`, `theorem2_svd_fusion_wedin_gap_bound`, `theorem2_svd_fusion_consistency`, `theorem2_svd_fusion_exists_const`, `theorem2_svd_fusion_consistency_in_probability`), Algorithm 1 wiring (`theorem2_fusedBasis_consistency`, `theorem2_cdlMvp_fusedBases_consistency`), PSD covariance Davis–Kahan stability (`IsTopEigenbasis`, `isTopEigenbasis_iff_isTopLeftSingularBasis`, `projectionGap_colSubspace_le_two_mul_div_of_isTopLeftSingularBasis`, `davis_kahan_cov_subspace_bound`, `theorem2_svd_fusion_covariance_consistency`), unshifted-Wedin refutation (`wedin_unshifted_ratio_refuted`), and $d=3, R=2, N=2$ witness (`svd_fusion_consistency_witness`). |
