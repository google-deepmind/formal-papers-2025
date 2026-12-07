# Sparse Variational Regularization with Oversmoothing Penalty Term in the Scale of Sequence Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2510.16821` (staged source dated 2026-04-22) in `namespace Papers.arxiv_2510_16821`.

## Formalization Notes

No mathematical statement discrepancies were found in the compiled source of Robert Plato and Bernd Hofmann, *"Sparse variational regularization with oversmoothing penalty term in the scale of sequence spaces"* (`arXiv:2510.16821`, staged source dated 2026-04-22). Every definition, lemma, proposition, theorem, corollary, remark, and example in `main.tex` is formalized as stated under standard Lean axioms.

## Source & Attribution

- **Title**: *Sparse variational regularization with oversmoothing penalty term in the scale of sequence spaces*
- **Author(s)**: Robert Plato, Bernd Hofmann
- **Copyright**: Copyright © 2026 Robert Plato, Bernd Hofmann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.16821 (`arXiv:2510.16821v1`); DOI: https://doi.org/10.1088/1361-6420/ae57d4; *Inverse Problems*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, propositions, corollaries, examples, remarks, Figure 1 operator-class relationships, and the main theorem of the compiled paper are formalized and proved in Lean 4 **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom megatheorems and zero unproven hypotheses.

Sequence spaces $\ell_s(\mathbb{N}, \mathbb{R})$ ($0 \le s < \infty$) are represented directly on Mathlib's canonical `lp (fun _ : ℕ ↦ ℝ) (ENNReal.ofReal s)` and `ℓ⁰(ℕ, ℝ)` carriers, weak topologies on `WeakSpace ℝ`, the $\ell_1 \simeq c_0^*$ weak$^*$ topology via `ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ` and `WeakDual ℝ C₀(ℕ, ℝ)`, and reusable $\ell_p$-scale interpolation, Radon–Riesz convergence, hard thresholding, weak$^*$-to-weak continuity, and Goldberg–Thorp strict singularity prerequisites in `PaperLib.Analysis.SequenceSpace.LpScale` and `PaperLib.Analysis.SequenceSpace.LpScaleOperators`.

## Module Structure

- `Papers/arxiv_2510_16821/Defs.lean`:
  - Section 1 sequence-scale monotonicity (`norm_inclusion_ofReal_le`), zero-exponent limit (`tendsto_norm_rpow_nhdsGT_zero`), interpolation inequality (`sequence_interpolation_ineq`), Proposition 1 Radon–Riesz property (`radon_riesz_lp`), and inclusion-chain compatibility (`inclusion_chain_parameters`).
  - Definition 3 Nashed well-posedness and type I/II ill-posedness (`IsNashedWellPosed`, `IsNashedIllPosed`, `IsNashedIllPosedTypeI`, `IsNashedIllPosedTypeII`) and Definition 4 Banach-space strict singularity characterizations (`isStrictlySingular_iff_no_closed_inf_isomorphism`, `isStrictlySingular_iff_not_isClosed_range_and_injective`).
  - Two-sided conditional stability $d_1 \|u\|_a \le \|A u\|_V \le d_2 \|u\|_a$ (`HasTwoSidedStability`), canonical bounded invertible extension $B : \ell_a(\mathbb{N}, \mathbb{R}) \to V$ onto its closed range (`stabilityExtension`, `stabilityExtensionRangeEquiv`), and intermediate scale operators (`scaleOperator`).
  - Oversmoothing Tikhonov functional $T_\alpha^\delta(u) = \|A u - v^\delta\|_V^\sigma + \alpha \mathcal{R}_p(u)$ (`tikhonovFunctional`, extended `[0, ∞]`-valued `tikhonovExtended` on $\ell_r(\mathbb{N}, \mathbb{R})`, `IsTikhonovMinimizer`) and rate/threshold parameters $\gamma_1, \gamma_2, \alpha_\delta, N, \beta(\alpha), \kappa, \beta_\delta, \widehat{u}_\alpha, v_{\beta_\delta}^\delta$ (`convRateGamma1`, `stabRateGamma2`, `aprioriAlpha`, `auxDenomN`, `auxThresholdBeta`, `auxExponentKappa`, `postProcBeta`, `auxElement`, `postProcElement`).
- `Papers/arxiv_2510_16821/IllPosedness.lean`:
  - Section 2.1 and Figure 1 operator classification (`nashed_trichotomy_of_injective`, `nashed_trichotomy_exclusive`, `isStrictlySingular_iff_range_no_closed_inf_subspace`, `isNashedIllPosedTypeII_iff_isStrictlySingular`, `isStrictlySingular_and_typeII_of_isCompactOperator`, `hilbert_isStrictlySingular_and_typeII_iff_isCompactOperator`, `inclusionCLM_strictlySingular_nonCompact_typeII`).
  - Section 2.2 model scheme on $(U, V, W)$ and on $(\ell_r, V, \ell_a)$ (`modelScheme_triad`, `comp_inclusionCLM_modelScheme`, `HasTwoSidedStability.illPosed_modelScheme`, and Footnote 1 limiting case $r = a$ `hasTwoSidedStability_self_wellPosed`).
  - Lemma 2 norm-to-norm, weak-to-weak, and $\ell_1 = c_0^*$ weak$^*$-to-weak continuity across $1 \le s \le a$ (`exists_pos_norm_scaleOperator_le`, `tendsto_toWeakSpace_scaleOperator`, `tendsto_toWeakSpace_scaleOperator_one_of_tendsto_weakStar`, `HasTwoSidedStability.tendsto_toWeakSpace_of_tendsto_weakStar`).
- `Papers/arxiv_2510_16821/WellPosedness.lean`:
  - Lemma 6 weak lower semicontinuity of $\|\cdot\|_0$ (`wei_sparsity_weak_lsc`, `memℓp_zero_of_tendsto_weak_lp`, `norm_zero_le_liminf_of_tendsto_weak_lp`).
  - Proposition 5 global minimizer existence and subsequential strong $\ell_r$ convergence of minimizing sequences across all three regimes $0 < p \le r$ ($r > 1$), $0 < p \le 1 = r$, and $p = 0$ (`exists_tikhonovMinimizer`, `exists_subseq_tendsto_tikhonovMinimizer`, `exists_subseq_tendsto_tikhonovMinimizer_of_isTikhonovMinimizer`).
  - Remark 1 on stability of regularized solutions with respect to norm perturbations of $v^\delta \in V$ (`exists_subseq_tendsto_tikhonovMinimizer_of_tendsto_data`, `exists_subseq_tendsto_weak_lp_a_of_tendsto_data`).
- `Papers/arxiv_2510_16821/ConvergenceRates.lean`:
  - Proposition 8 Jackson and Bernstein estimates for hard thresholding (`hardThreshold_jackson_bernstein`, `norm_hardThreshold_sub_rpow_le`, `powerGauge_hardThreshold_le`) and auxiliary element bounds (`auxElement_estimates`).
  - Proposition 9 (`exists_tikhonovFunctional_minimizer_le`) and Corollary 10 (`exists_minimizer_weak_error_and_powerGauge_le`).
  - Theorem 7 uniform quantitative bounds and asymptotic $\mathcal{O}(\delta^{\gamma_1})$ and $\mathcal{O}(\delta^{-\gamma_2})$ convergence rates (`exists_apriori_convergence_rates`, `apriori_convergence_rates_isBigO`), Remark 2 specializations (`apriori_linear_convergence_sparse_isBigO`, `apriori_linear_convergence_wellPosed_isBigO`, `apriori_convergence_rate_penalty_independent_isBigO`, `apriori_norm_zero_isBigO`), and Remark 3 non-oversmoothing case $q = p$ (`exists_nonOversmoothing_convergence_rates`, `nonOversmoothing_convergence_rates_isBigO`).
- `Papers/arxiv_2510_16821/PostProcessing.lean`:
  - Example 1 ($r = 2$, $1 < q < 2 < a$ with $1/q + 1/a = 1$): rate $\gamma_1 = 1/2$ (`convRateGamma1_conjugate_two`, `apriori_convergence_rate_conjugate_two_isBigO`), surjectivity of $B^*$ (`surjective_precomp_stabilityExtension`), and adjoint range identity $\mathcal{R}(A^*) = \ell_q$ (`range_adjoint_eq_range_inclusionCLM`).
  - Corollary 11 sparse hard-thresholding post-processing (`exists_postProcessing_convergence_rates`, `postProcessing_convergence_rates_isBigO`, `memℓp_zero_postProcSeq`).
  - Concrete infinite-dimensional oversmoothing witness $u^\dagger_n = (n + 1)^{-1} \in \ell_{3/2}(\mathbb{N}, \mathbb{R}) \setminus \ell_p(\mathbb{N}, \mathbb{R})$ ($0 \le p \le 1$, $r = 2$, $a = 3$, $\sigma = 2$) simultaneously instantiating Proposition 5, Theorem 7, Example 1, and Corollary 11 (`oversmoothing_model_joint_nonvacuity`).
