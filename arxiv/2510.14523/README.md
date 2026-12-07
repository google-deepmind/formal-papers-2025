# Prior Predictive Moment Matching for Tensor Rank Identifiability (`arXiv:2510.14523v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On the Identifiability of Tensor Ranks via Prior Predictive Matching*
(`arXiv:2510.14523v2`) by Eliezer da Silva, Arto Klami, Diego Mesquita, and Iñigo Urteaga, carried
out strictly inside `namespace Papers.arxiv_2510_14523` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

**Truthful Scope Disclosure**: This formalization establishes all sound framework results, PARAFAC/CP
identifiability, repaired Tensor Train and Tensor Ring identifiability, circulant DFT invertibility,
and pipeline/SNR/delta-method properties under standard Lean axioms, while **formally refuting**
under standard Lean axioms the paper's key Tucker non-identifiability results
(`lemma:tucker_moments`, `lem:tucker_identity`, `thm:tucker-appendix`, and `thm:tucker:complete`) —
proving instead that Tucker ranks are uniquely identifiable from second moments for all orders
$M \ge 3$ — and documenting local statement repairs for Tensor Train, Tensor Ring, and Appendix B
in `## Formalization Notes`. Conditional derivations of Tucker non-identifiability assuming
the refuted moment identities are omitted.

## Formalization Notes

Formalization notes documenting mathematical discrepancies found in *On the Identifiability of
Tensor Ranks via Prior Predictive Matching* (`arXiv:2510.14523v2`, compiled source
`main_aistats2026_cameraready.tex`), all verified in Lean 4 under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### Part I — Tucker Analysis

The Tucker model analysis in Section 3 (`sec:tucker_analysis`) and Appendix A.2 (`app:tucker`)
contains moment formulas and identifiability conclusions that are not valid as stated under the
standing hypotheses of Section 2 and Section 3 (jointly inhabited on a genuine `StandardBorelSpace`
probability space by `Papers.arxiv_2510_14523.tucker_standing_hypotheses_nonvacuous`).
Downstream conditional deductions claiming Tucker non-identifiability from the inaccurate moment
monomials or log-identity (`thm:tucker:complete` and `thm:tucker-appendix` in Section 3 /
Appendix A.2) are omitted rather than wrapped conditionally; their literal claims are disproved
unconditionally under the standing hypotheses in `TuckerRefutations.lean`.

1. **`lemma:tucker_moments` (Section 3, `main_aistats2026_cameraready.tex:398`) and
   `lem:tucker-monomials-appendix` / `eq:tuck-vG`, `eq:tuck-vp`, `eq:tuck-vGp` (Appendix A.2,
   `main_aistats2026_cameraready.tex:977`)**:
   - **Printed claim**: $v_{\{G\}} = \sigma_G^2 \prod_{q=1}^M (r_q^2 \mu_q^2)$ and
     $v_{\{G,p\}} = \sigma_G^2 (r_p \sigma_p^2) \prod_{q \neq p} (r_q^2 \mu_q^2)$, while treating
     $v_{\{p\}} = \mu_G^2 (r_p \sigma_p^2) \prod_{q \neq p} (r_q^2 \mu_q^2)$ as an observable pure
     term with $C_\emptyset = 0$.
   - **Note**: Because `G` shares all `M` latent indices $(k_1,\dots,k_M)$, any variance term
     involving `G` forces $k = k'$ across every mode, collapsing all rank exponents to
     $\prod_{q=1}^M r_q$ (`Papers.arxiv_2510_14523.tucker_rateCov_true`,
     `tuckerBookkeeping_vG_eq_coreTerm`, `tuckerBookkeeping_vGp_eq_coreTerm`). Moreover,
     $C_\emptyset = v_{\{G\}} \neq 0$ when $\sigma_G^2 > 0$ (`tucker_obsCov_empty`), so observable
     Möbius pure terms mix core and factor contributions (`tucker_obsPureTerm_singleton`).
   - **Counterexample and formalization**: `Papers.arxiv_2510_14523.disprove_lemma_tucker_moments`.

2. **`lem:tucker_identity` / `eq:tucker_id` (Section 3, `main_aistats2026_cameraready.tex:415`) and
   `eq:tucker-identity` (Appendix A.2, `main_aistats2026_cameraready.tex:1020`)**:
   - **Printed claim**: $\log v_{\{p\}} - 2 \log E[Y] = \log v_{\{G,p\}} - \log v_{\{G\}}$.
   - **Note**: With the corrected rank exponents in $v_{\{G\}}$ and $v_{\{G,p\}}$,
     $(\log v_{\{G,p\}} - \log v_{\{G\}}) - (\log v_{\{p\}} - 2 \log E[Y]) = \log r_p$
     (`Papers.arxiv_2510_14523.tuckerBookkeeping_log_identity_gap`), which is nonzero whenever
     $r_p \ge 2$ (and similarly fails when replacing $v_{\{p\}}$ and $v_{\{G\}}$ by observable
     `pureTerm C_obs {p}` and `C_obs ∅`).
   - **Counterexample and formalization**: `Papers.arxiv_2510_14523.disprove_lem_tucker_identity`.

3. **`thm:tucker-appendix` (Appendix A.2, `main_aistats2026_cameraready.tex:1024`)**:
   - **Printed claim**: In the log-linear system formed from $(E[Y])^2$, $v_{\{G\}}$, $v_{\{p\}}$,
     and $v_{\{G,p\}}$, the $M$ log-rank columns lie in the span of the nuisance columns and reduce
     to the zero matrix $\mathbf{A}_{\text{red}} = 0$.
   - **Note**: In the corrected system, subtracting `rowVG` and `rowVp p` from
     `rowEY + rowVGp p` eliminates every nuisance column and recovers the $M \times M$ identity
     matrix $\mathbf{A}_{\text{red}} = I_M$ (`tuckerTrueReducedMatrix_eq_one`,
     `tuckerTrueReducedMatrix_injective`, `tuckerTrue_rank_cols_not_in_nuisance_span`).
   - **Counterexample and formalization**: `Papers.arxiv_2510_14523.disprove_thm_tucker_appendix`.

4. **`thm:tucker:complete` (Section 3, `main_aistats2026_cameraready.tex:433`)**:
   - **Printed claim**: The Tucker ranks $(r_1, \dots, r_M)$ are not identifiable directly from the
     second moments of the tensor data.
   - **Note**: For every order $M \ge 3$ with $N_m \ge 2$, $r_m \ge 2$, $\sigma_G^2 > 0$,
     $\mu_G \neq 0$, $\sigma_p^2 > 0$, and $\mu_p \neq 0$, the observable normalized covariances
     yield $g_0 = C_\emptyset / (E[Y])^2$ and $\Delta_{p,q} = z_p z_q$ where
     $z_p = (r_p - 1)/(1 + g_0 r_p)$, giving explicit closed-form recovery
     $r_p = (1 + z_p)/(1 - g_0 z_p)$ via $z_p = \sqrt{\Delta_{p,q}\Delta_{p,s}/\Delta_{q,s}}$ for
     distinct $q, s \neq p$ (`tucker_identifiable_of_M_ge_3`,
     `tucker_second_moments_uniquely_determine_ranks`, `tucker_ranks_unique_of_obsCov_eq`).
   - **Counterexample and formalization**: `Papers.arxiv_2510_14523.disprove_thm_tucker_complete`.

---

### Part II — Amended Statement Discrepancies in TT, TR, and Pipeline Appendices

#### Tensor Train (`sec:tt:main`, `app:tensor_train`, `app:comp_stat_est`)

5. **`lem:TT-monomials` (Section 4.2), `eq:TT-int-id1` (Appendix A.3),
   and `thm:TT-interior-estimator` / `eq:tt:closed` (Section 4.2, Appendix A.3, Appendix B.1,
   `main_aistats2026_cameraready.tex`)**:
   - **Note**: `lem:TT-monomials` omits the outer factor $\prod_{\ell} r_\ell^2$ and shifts
     neighboring exponents (e.g., $r_{p+2}$ vs. $r_{p+2}^2$). Moreover, by `prop:TT-monomial`
     (`Papers.arxiv_2510_14523.prop_TT_monomial_obs`), $\alpha_{p-1}(\{p,p+1\}) = 1$ whereas
     $\alpha_{p-1}(\{p+1\}) = 2$, so $v_{\{p,p+1\}}/v_{\{p+1\}} = r_{p-1}^{-1}\sigma_p^2/\mu_p^2$
     (`tt_int_id1_true`), and the stated interior formula evaluates to $r_p / r_{p-1}$ rather than
     $r_p$ (`tt_paper_interior_estimator_eq_ratio`).
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_2510_14523.disproof_lem_TT_monomials`,
     `Papers.arxiv_2510_14523.disproof_eq_TT_int_id1`,
     `Papers.arxiv_2510_14523.disproof_thm_TT_interior_estimator`.
   - **Repairs**:
     - Pure-covariance interior repair (`1 < p < M - 1`, `M ≥ 4`):
       `Papers.arxiv_2510_14523.tt_interior_rank_repair` establishes
       $r_p = (v_{\{p-1,p,p+1\}} v_{\{p-1,p+2\}}) / (v_{\{p-1,p+1\}} v_{\{p-1,p,p+2\}})$.
     - Universal mean-plus-covariance estimator (`M ≥ 3`, all bonds):
       `Papers.arxiv_2510_14523.tt_universal_mean_cov_identifiability` establishes
       $r_p = (E[Y])^2 v_{\{p,p+1\}} / (v_{\{p\}} v_{\{p+1\}})$.

6. **Right-boundary intermediate identities and `M = 3` index guard
   (`eq:TT-right-id1`, `eq:TT-right-id2`, `thm:TT-boundary-estimators`, Appendix A.3,
   `main_aistats2026_cameraready.tex`)**:
   - **Note**: For $M \ge 4$, $v_{\{M-1,M\}}/v_{\{M\}} = r_{M-2}^{-1}\sigma_{M-1}^2/\mu_{M-1}^2$
     (`tt_right_id1_true`) and $v_{\{M-3,M-1\}}/v_{\{M-3\}} = r_{M-2}^{-1} r_{M-1}^{-1} \sigma_{M-1}^2 / \mu_{M-1}^2$
     (`tt_right_id2_true`). The two $r_{M-2}^{-1}$ factors cancel in the right-boundary estimator for
     $M \ge 4$ (`tt_right_boundary_identifiability`), whereas `thm:TT-boundary-estimators` states
     `M ≥ 3` while indexing mode `M - 3 = 0` (requiring $M \ge 4$, as noted in Appendix B.1).
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_2510_14523.disproof_eq_TT_right_id1_and_id2`,
     `Papers.arxiv_2510_14523.disproof_thm_TT_boundary_estimators_m3`.

7. **Appendix B.1 TT special-case formulas (`app:cov_v_pure`, `main_aistats2026_cameraready.tex`)**:
   - **Note**: At $M=3$, the printed formula for $r_2$ evaluates to $r_2 / r_1$
     (`tt_paper_m3_r2_eq_ratio`). At $M=4$, the printed formula for $r_2$ evaluates to $r_2 / r_1$
     (`tt_paper_m4_r2_eq_ratio`) and the printed formula for $r_3$ evaluates to $r_1$
     (`tt_paper_m4_r3_eq_r0`).
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_2510_14523.disproof_appB_m3_r2`,
     `Papers.arxiv_2510_14523.disproof_appB_m4_r2_and_r3`; repaired by
     `Papers.arxiv_2510_14523.tt_m3_r2_repair`, `tt_m4_r2_repair`, `tt_m4_r3_repair`.

#### Tensor Ring (Section 4.2 remark and `app:tensor_ring`)

8. **`lem:TR-moments` (`eq:TR-singleton`, `eq:TR-adjacent`)
   and `prop:TR-rank-ratio` (`eq:TR-ratio`, `eq:TR-circulant-eq`, `eq:tr:circulant`,
   Appendix A.4, `main_aistats2026_cameraready.tex`)**:
   - **Note**: In TR, a shared core $\theta^{(p)}_{s_{p-1}, i_p, s_p}$ ties both its incoming
     link $s_{p-1}$ and outgoing link $s_p$, so $\alpha_\ell^{\mathrm{TR}}(S) = 2 - \mathbf{1}\{\ell \in S \lor \ell + 1 \in S\}$
     (`trAlpha`, `tr_pureTerm_obs`). Hence $v_{\{p\}}$ carries $r_{p-1} r_p$ (not $r_{p-1} r_p^2$),
     and for $M \ge 4$, $v_{\{p,p+1\}}$ retains $r_k^2$ for $k \notin \{p-1,p,p+1\}$ rather than
     $\prod_{k=1}^M r_k$ (`tr_obsPureTerm_singleton_true`, `tr_obsPureTerm_adj_true`). Substituting
     the true monomials yields $\xi_p = (E[Y])^2 v_{\{p,p+1\}} / (v_{\{p\}} v_{\{p+1\}}) = r_p$
     directly rather than $r_p r_{p-1} / r_{p+1}$, so $\mathbf{C}\log\mathbf{r} \neq \log\boldsymbol{\xi}$
     whenever $r_{p-1} \neq r_{p+1}$.
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_2510_14523.disprove_lem_TR_moments_final_single`,
     `Papers.arxiv_2510_14523.disprove_lem_TR_moments_final_adj`,
     `Papers.arxiv_2510_14523.disprove_prop_TR_rank_ratio`.
   - **Repairs**: Circulant DFT invertibility (`Papers.arxiv_2510_14523.thm_TR_ident`) holds
     unconditionally for $M \ge 3$, and TR ranks are directly identified by
     `Papers.arxiv_2510_14523.tr_xi_eq_rank` and `Papers.arxiv_2510_14523.tr_direct_log_rank_unique`.

#### Pipeline, SNR, and Delta-Method Bias (`app:comp_stat_est`)

9. **Appendix B.2 TT exponent typo (`app:tt-variance-snr`, `main_aistats2026_cameraready.tex`)**:
   - **Note**: Printed $e_\ell(S) = \mathbf{1}\{\ell \in S \text{ or } \ell+1 \in S\} + 1$
     reverses the true exponent $\alpha_\ell(S) = 2 - \mathbf{1}\{\ell \in S \text{ or } \ell+1 \in S\}$
     (`ttAlpha_add_ttExponentTypo`, `ttAlpha_ne_ttExponentTypo`).

10. **Appendix B.2 Gamma prior fourth moment and SNR (`app:tt-variance-snr`, `main_aistats2026_cameraready.tex`)**:
    - **Note**: Printed $m_4 / \mu^4 = 1 + 6\,\mathrm{cv}^2 + 3\,\mathrm{cv}^4$ is the
      Gaussian fourth-moment relation; for $\mathrm{Gamma}(a, r)$ ($\mathrm{cv}^2 = 1/a$),
      $m_4 / \mu^4 = 1 + 6\,\mathrm{cv}^2 + 11\,\mathrm{cv}^4 + 6\,\mathrm{cv}^6$
      (`gamma_m4_over_mu_pow_four`, gap $8\,\mathrm{cv}^4 + 6\,\mathrm{cv}^6 > 0$ in
      `gamma_fourth_moment_gap`), and the extra $\mu^{|S|}$ factor in the printed Gamma SNR
      formula cancels when evaluating $\sigma^2/\sqrt{m_4}$ (`ttLeadingSNR_gammaMeasure_eq`).
    - **Lean 4 counterexample and formalization**: `Papers.arxiv_2510_14523.disprove_gamma_fourth_moment_formula`,
      `Papers.arxiv_2510_14523.disprove_paperGammaSNR_of_one_le_mu`,
      `Papers.arxiv_2510_14523.disprove_paperGammaSNR_at_mu_one`, repaired by
      `Papers.arxiv_2510_14523.gammaSNR_corrected` and `ttLeadingSNR_gammaMeasure_eq`.

11. **Appendix B.3 mean normalization and `eq:delta-bias` (`app:bias_analysis`, `main_aistats2026_cameraready.tex`)**:
    - **Note**: Replacing $v_S$ by $\tilde{v}_S = v_S / (E[Y])^2$ leaves degree-0 TT ratios
      invariant for any nonzero scale (`meanNorm_tt_eq`), whereas CP/TR estimators have degree $-1$ in
      $v_S$ so invariance requires setting $(E[Y])^2 \mapsto 1$ and $\varepsilon_E = 0$
      (`meanNorm_cp_eq`, `cp_meanNorm_scale_mismatch`, `meanNorm_tr_eq`). In `eq:delta-bias`, two
      terms replace $\mu_Y + \varepsilon_p$ by $\mu_Y$ as a small-$\varepsilon_p$ approximation
      (`ratioTaylor2`, `deltaMethodTaylorMean_eq`, `deltaMethodBiasExpansion`,
      `deltaMethodBias_vs_paper_approx`).

## Source & Attribution

- **Title**: *On the Identifiability of Tensor Ranks via Prior Predictive Matching*
- **Author(s)**: Eliezer da Silva, Arto Klami, Diego Mesquita, Iñigo Urteaga
- **Copyright**: Copyright © 2026 Eliezer da Silva, Arto Klami, Diego Mesquita, Iñigo Urteaga (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.14523 (`arXiv:2510.14523v2`); AISTATS 2026 / arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

Root module: [`Papers/arxiv_2510_14523.lean`](Papers/arxiv_2510_14523/).

| Module | Source Coverage | Summary |
|:--- |:--- |:--- |
| `Defs.lean` | Section 2, Appendix A.1 | `IsCondObsTensor`, `IsFactorPrior`, `rateOfFactors`, Möbius `pureTerm`, general exponent-counting (`general_rateCov_eq_sum_nonempty`), `LogLinearSystem`, `ReducedLogLinearSystem`, `identifiable_iff_exists_reduced_injective` |
| `Parafac.lean` | Section 4.1, Appendix B.1 | CP outer-product bridge (`Matrix.IsCPDecomp`), monomials, closed-form estimator (`cpEstimator_eq_rank`), log-linear reduction, `StandardBorelSpace` witness |
| `Tucker.lean` | Section 3, Appendix A.2 | `Matrix.TuckerDecomp` bridge, corrected Tucker moments, $M \ge 3$ triangulation identifiability and uniqueness |
| `TuckerRefutations.lean` | Section 3, Appendix A.2 | Standing-hypothesis non-vacuity (`tucker_standing_hypotheses_nonvacuous`), corrected log-linear system ($A_{\mathrm{red}} = I_M$), disproofs of all 4 Tucker claims |
| `TensorTrain.lean` | Section 4.2, Appendix A.3 | `TensorTrain.TTDecomposition` bridge, general monomial theorem (`prop_TT_monomial_obs`), ratio algebra |
| `TensorTrainRepairs.lean` | Section 4.2, Appendix A.3, B.1 | Valid TT laws (`tt_int_id2`, left/right boundaries), exact ratios of inaccurate formulas, sharp covariance-only and mean-plus-covariance repairs |
| `TensorTrainWitness.lean` | Section 4.2, Appendix A.3, B.1 | Concrete `StandardBorelSpace` disproofs and $M=4, r=(2,3,2)$ joint non-vacuity witness |
| `TensorRing.lean` | Section 4.3, Appendix A.4 | Cyclic trace contraction (`trRate_eq_sum_prod`) and corrected TR general monomial formula (`tr_pureTerm_obs`) |
| `TensorRingIdentifiability.lean` | Section 4.3, Appendix A.4, B.1 | Direct TR rank identifiability (`tr_xi_eq_rank`), direct log-linear recovery, circulant DFT invertibility (`thm_TR_ident` via `Matrix.det_rowCirculant_eq_prod_dftCirculantEigenvalue`) |
| `TensorRingWitness.lean` | Appendix A.4 | Concrete `StandardBorelSpace` disproofs (`lem:TR-moments`, `prop:TR-rank-ratio`) and $M=3, r=(2,3,4)$ joint witness |
| `Pipeline.lean` | Section 5, Appendix B.1–B.3 | Empirical estimators, denominator regularization, mean-normalization invariance, TT SNR, exact Gamma fourth-moment correction (`TauCeti.Probability.integral_pow_gammaMeasure`), delta-method bias |

## Upstream Canonical Carriers

- `Mathlib.Probability.*`: `iIndepFun`, `iCondIndepFun`, `covariance`, `variance`, `gammaMeasure`.
- `TauCeti.Probability.Moments.Covariance` & `.Distributions.Gamma.Basic`:
  `TauCeti.covariance_congr_ae`, `TauCeti.Probability.integral_pow_gammaMeasure`,
  `integral_id_gammaMeasure`, `integral_sq_gammaMeasure`, `variance_id_gammaMeasure`.
- `PaperLib.Order.MobiusInversion.SubsetInclusion`: `Finset.sum_powerset_mobius_iff`.
- `PaperLib.Probability.Moments.ConditionalCovariance`: `integral_condCov_add_covariance_condExp`,
  `condCov_ae_eq_condExp_mul_sub_mul_condExp`.
- `PaperLib.LinearAlgebra.TensorProduct.Rank`: `Matrix.outerProd`, `Matrix.IsCPDecomp`,
  `Matrix.TuckerDecomp`.
- `PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain`: `TensorTrain.TTDecomposition`.
- `PaperLib.LinearAlgebra.Matrix.CirculantDFT`: `Matrix.rowCirculant`,
  `Matrix.dftCirculantEigenvalue`, `Matrix.det_rowCirculant_eq_prod_dftCirculantEigenvalue`.

## Scope Notes

- Section 6 (`sec:empirical_validation`) and Appendix C (`app:sec:further`) contain synthetic
  Gamma–Poisson empirical benchmark experiments and plots rather than formal mathematical claims.
- Every theorem, repair, disproof, and non-vacuity witness across all 11 modules compiles with zero
  `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
