# Formalization of *Optimal Experimental Design Criteria for Data-Consistent Inversion* (`arXiv:2506.12157v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory and algorithms in *Optimal Experimental Design
Criteria for Data-Consistent Inversion* (`arXiv:2506.12157v1`), developed strictly inside
`namespace Papers.arxiv_2506_12157` and verified under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry` and no custom axioms.

## Source & Attribution

- **Title**: *Optimal Experimental Design Criteria for Data-Consistent Inversion*
- **Author(s)**: Troy Butler, John Jakeman, Michael Pilosov, Scott Walsh, Timothy Wildey
- **Copyright**: Copyright © 2025 Troy Butler, John Jakeman, Michael Pilosov, Scott Walsh, Timothy
  Wildey (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.12157 (`arXiv:2506.12157v1`); arXiv `stat.ME` / `math.PR`
  (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, assumptions, lemmas, theorems, corollaries, and the
greedy algorithm from the compiled source (`OED-SVD-main.tex` and
its `\input` appendices `sections/appendix-dimension-proof.tex` and
`sections/appendix-scaling-skewness-proofs.tex` of `arXiv:2506.12157v1`):

- In `DCI.lean`, `PredictabilityAssumption` unifies the `C_\alpha` and `C_p` subscript typo in
  `assump:dom` (`OED-SVD-main.tex:366-367`) into a single constant `C > 0`.
- In `EffectiveDim.lean`, `thm_local_inverse` formalizes `thm:local_inverse` (`1 ≤ r`) on
  nonempty measurable domains under locally finite product measures `Measure.pi μi` with
  `Measure.pi μi (Λ ∩ Q ⁻¹' E) < ⊤`, and `thm_local_inverse_zero_of_isPreconnected` proves the
  `r = 0` case on open preconnected domains.
- Sections `S:Example` and `sec:greedy_results` (Sections 8–9) describe finite-element PDE and
  Monte Carlo simulations (MrHyDE) and contain no formal theorems; their stated
  component-permutation invariance (`OED-SVD-main.tex:1341-1342`) is proved in
  `ScalingSkewness.lean`, and analytical end-to-end witnesses (3D coordinate greedy OED on
  `[0, 1]³` and a nonlinear QoI with non-constant Jacobian and DCI pullback on `[0, 1]²`) are
  proved in `OEDWitnesses.lean`.

## Formalization Notes

- **Formula inversion in `Cor:Skewness_as_scaling_update` (`OED-SVD-main.tex:1103-1109`, `arXiv:2506.12157v1`)**:
  The compiled statement writes
  $$SK_Q(\lambda) = \frac{SE_Q(\lambda)}{\|\mathrm{diag}(\|\mathbf{j}_k\|)\,\mathbf{SE}_{Q,m-1}\|_\infty}.$$
  Under `Cor:singular_values` (`OED-SVD-main.tex:1025-1031`) and `def:local-scaling`
  (`OED-SVD-main.tex:738-746`), when $J_Q(\lambda)$ has full row rank $m \ge 1$, the $k$-th entry
  of the skewness vector satisfies
  $[\mathbf{SK}_Q(\lambda)]_k = \|\mathbf{j}_k\|\,SE_Q(\lambda)/SE_{Q,k}(\lambda) = SE_Q(\lambda)/(\|\mathbf{j}_k\|^{-1} SE_{Q,k}(\lambda))$,
  so taking the maximum over $1 \le k \le m$ gives
  $$SK_Q(\lambda) = \frac{SE_Q(\lambda)}{\min_{1 \le k \le m}\bigl(\|\mathbf{j}_k\|^{-1} SE_{Q,k}(\lambda)\bigr)} = SE_Q(\lambda) \max_{1 \le k \le m}\bigl(\|\mathbf{j}_k\|\,SE_{Q,k}(\lambda)^{-1}\bigr).$$
  The displayed formula at `OED-SVD-main.tex:1106` has two inversions: $\|\mathbf{j}_k\|$ in
  place of $\|\mathbf{j}_k\|^{-1}$ and $\|\cdot\|_\infty = \max_k$ in place of $\min_k$.
  - **Disproof against the literal formula**:
    `Papers.arxiv_2506_12157.disproof_cor_skewness_as_scaling_update` (in `SkewnessUpdate.lean`)
    shows on $J = \mathrm{diag}(2, 3) \in \mathbb{R}^{2\times 2}$ (and $Q(x) = J x$) that
    $\mathrm{rank}(J) = 2$, $SE(J) = 6^{-1}$, and $SK(J) = 1$, while the literal RHS evaluates to
    $9^{-1} \ne 1$.
  - **Disproof showing $\|\mathbf{j}_k\| \mapsto \|\mathbf{j}_k\|^{-1}$ alone is insufficient
    while retaining $\sup_k$**:
    `Papers.arxiv_2506_12157.disproof_cor_skewness_sup_inv` (in `SkewnessUpdate.lean`) shows on
    $J = \begin{pmatrix} 1 & 0 & 0 \\ 1 & 1 & 0 \\ 0 & 0 & 1 \end{pmatrix} \in \mathbb{R}^{3\times 3}$
    (and $Q(x) = J x$) that $\mathrm{rank}(J) = 3$, $SE(J) = 1$, and $SK(J) = \sqrt{2}$, while
    $SE(J)/\max_k(\|\mathbf{j}_k\|^{-1} SE_{Q,k}) = 1 \ne \sqrt{2}$.
  - **Sharp repairs** (proved in `SkewnessUpdate.lean`):
    `Papers.arxiv_2506_12157.cor_skewness_as_scaling_update` (`ℝ≥0∞` infimum-denominator form),
    `Papers.arxiv_2506_12157.cor_skewness_as_scaling_update_sup` (supremum-product form),
    `Papers.arxiv_2506_12157.cor_skewness_as_scaling_update_real` (real-valued form), and
    `Papers.arxiv_2506_12157.qoiLocalSkewness_eq_scaling_update` (pointwise differentiable QoI
    map form). No downstream theorem or step of `alg:greedy` depends on the literal formula of
    `Cor:Skewness_as_scaling_update`.

## Module Map

| Module | Paper correspondence (`arXiv:2506.12157v1`) | Key declarations (`Papers.arxiv_2506_12157`) |
| :--- | :--- | :--- |
| [`../arxiv-2506.12157.lean`](Papers/arxiv_2506_12157/) | Barrel re-export | Re-exports all 8 submodules below |
| [`DCI.lean`](Papers/arxiv_2506_12157/DCI.lean) | `sec:DCI-review`: `eq:consistent`, `assump:dom`, `eq:upd_dens`, `E_init(r) = 1` | `IsConsistent`, `initMeas`, `predMeas`, `predDens`, `PredictabilityAssumption`, `updatedMeas`, `updatedMeas_isConsistent`, `lintegral_updateRatio_eq_one`, `ae_updateRatio_le_of_predictability`, `withDensity_comp_eq_updatedMeas_of_isConsistent`, `updatedMeas_example_isConsistent` |
| [`EffectiveDim.lean`](Papers/arxiv_2506_12157/EffectiveDim.lean) | `sec:QoI_practical_restrictions`, `thm:local_inverse`, `app:dimension_assump_theorem` | `boxIoc`, `IsGenRect`, `IsPiecewiseAffine`, `IsPiecewiseAffineRankOn`, `exists_finset_boxIoc_measure_symmDiff_lt`, `linear_local_inverse_exact`, `thm_local_inverse`, `thm_local_inverse_zero_of_isPreconnected`, `thm_local_inverse_witness_unitSquare` |
| [`ParallelepipedVolume.lean`](Papers/arxiv_2506_12157/ParallelepipedVolume.lean) | `eq:fudnamental_inverse_scaling`, `lem:prod_singvals`, `cor:cross_section` | `rowVec`, `rowSpace`, `parallelepipedJ`, `subspaceVol`, `eq_fundamental_inverse_scaling`, `lem_prod_singvals`, `pinv_eq_of_fullRowRank`, `cor_cross_section` |
| [`ParallelepipedDecomp.lean`](Papers/arxiv_2506_12157/ParallelepipedDecomp.lean) | `sec:skewness_quantifying`, `thm:fundamental_decomp` | `otherRowSpace`, `rowProj`, `rowPerp`, `rank_lt_iff_exists_rowPerp_eq_zero`, `thm_fundamental_decomp`, `prod_singularValue_eq_norm_rowPerp_mul`, `witnessJ_verifies_theorems` |
| [`ScalingSkewness.lean`](Papers/arxiv_2506_12157/ScalingSkewness.lean) | `def:local-scaling`, `def:scaling`, `def:skew`, `Cor:singular_values`, `def:avgskew`, `OED-SVD-main.tex:1341-1342` | `qoiJacobian`, `localScalingEffect`, `harmonicMean`, `expectedScalingEffect`, `skewnessVec`, `localSkewness`, `cor_singular_values`, `qoiLocalSkewness`, `expectedSkewness`, `singularValue_submatrix_equiv`, `skewJ_verifies_exact`, `orthoJ_verifies_scaling_skewness` |
| [`SkewnessUpdate.lean`](Papers/arxiv_2506_12157/SkewnessUpdate.lean) | `subsec:greedy`: `Cor:Skewness_as_scaling_update` (disproofs & sharp repairs) | `disproof_cor_skewness_as_scaling_update`, `disproof_cor_skewness_sup_inv`, `skewnessVec_eq_scaling_ratio`, `cor_skewness_as_scaling_update`, `cor_skewness_as_scaling_update_sup`, `cor_skewness_as_scaling_update_real`, `qoiLocalSkewness_eq_scaling_update` |
| [`OEDGreedy.lean`](Papers/arxiv_2506_12157/OEDGreedy.lean) | `sec:oed` (`def:oed`, `eq:qopt`, `eq:utility`) & `subsec:greedy` (`alg:greedy`) | `IsOED`, `exists_isOED_of_finset`, `scalingUtility`, `skewnessUtility`, `isOED_scalingUtility_iff`, `isOED_skewnessUtility_iff`, `liftQoI`, `greedyQoISpace`, `GreedyResult`, `greedyOED`, `greedyOED_first_isOED`, `greedyOED_step_isOED`, `greedyOED_stop_spec`, `greedyOED_step_distinct_eval` |
| [`OEDWitnesses.lean`](Papers/arxiv_2506_12157/OEDWitnesses.lean) | Analytical end-to-end non-vacuity witnesses | `coordGreedy_verifies`, `nlQ_verifies_oed_and_dci` |
