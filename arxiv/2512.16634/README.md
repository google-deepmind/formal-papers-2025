# Wasserstein Error Bounds for Aggregations of Continuous-Time Markov Chains

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Fabian Michel, *"Wasserstein error bounds for aggregations of continuous-time Markov chains"* (`arXiv:2512.16634`, submitted 2025-12-18).

## Formalization Notes

- **Proofs and standard Lean axioms**: All 13 formal statements (Propositions 4 and 18; Lemmas 7, 9–11, and 13; Corollaries 8, 12, and 14–16; Theorem 17) and supporting definitions/examples are formalized with complete proofs using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Danskin right-derivative generalization (Lemma 7, `lem:wdderivative`)**: In `DanskinDerivative.lean`, `hasDerivWithinAt_wassersteinVec_of_isProbDist` and `hasDerivWithinAt_wassersteinVec` establish the right-hand derivative formula directly via compactness of `IsBoundedLipPot` and uniform slope convergence, without requiring continuity or local boundedness of the right derivatives on a neighborhood `(0, ε)`.
- **Truncated translation-invariant CTMCs (Proposition 18, `prop:transl_inv_ctmc_nonneg_ricci`)**: `TranslationInvariant.lean` formalizes both the Euclidean axis-aligned integer box theorem (`minRicciCurvatureCTMC_truncatedTransInvGenerator_box_nonneg`) and the general contractive-projection subtraction-metric remark (`minRicciCurvatureCTMC_truncatedTransInvGenerator_nonneg_of_sub_map`), proving semigroup Wasserstein non-expansiveness via uniformization (`hasSum_exp_smul_uniformizedChain_apply`) for arbitrary `PMF` jump laws on `ℤ^d` with `0 ≤ lam`.
- **Discrete-metric monotonicity (Corollary 14, `cor:wdderiv_error_discrmet`)**: `derivWithin_wassersteinVec_exp_smul_nonpos_of_discrete` in `RicciCurvature.lean` holds on arbitrary nonempty finite pseudometric spaces with the discrete metric, and `minRicciLowerBound_nonneg_of_discrete` / `minRicciCurvatureCTMC_nonneg_of_discrete` / `linearRicciUpperBound_eq_zero_of_discrete` hold on nontrivial finite metric spaces.
- **Scope boundaries**: All theoretical results and analytical worked examples (the 6-state line example, 3-state toy CTMC, 9-state 2D grid witness, and RSVP graph/ambient-box diameter) are formalized; empirical numerical simulations and plots in §§3.1.7–3.1.8 and the informal open research sketch for continuous-time continuous-state processes in §5.2.1 are out of scope.

## Source & Attribution

- **Title**: *Wasserstein error bounds for aggregations of continuous-time Markov chains*
- **Author(s)**: Fabian Michel
- **Copyright**: Copyright © 2025 Fabian Michel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.16634 (`arXiv:2512.16634v1`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized content**: All theoretical definitions, propositions, lemmas, theorems, corollaries, and analytical worked examples in `arXiv:2512.16634` (Sections 1, 2, 3.1.1–3.1.7, 3.2, and 5), including:
  - finite-state CTMC/DTMC aggregation and disaggregation, Kantorovich–Rubinstein duality on Polish and finite metric spaces, and Wasserstein matrix norms (§2.1–2.2.1);
  - linear programming strong duality and optimal coupling/potential structure (`prop:wasserstein_equiv`, §2.2.2) and the six-state line example (§2.2.3);
  - DTMC and CTMC coarse Ricci curvature (§2.3) and right-hand Danskin derivative of `W₁(p_t, q_t)` (`lem:wdderivative`, §3.1);
  - accumulated-error and approximation-error derivative bounds (§3.1.1–3.1.2), the main CTMC error growth theorem (`thm:wasserstein_error_growth_bound`, §3.1.3), integrated linear and Grönwall/Duhamel exponential bounds (§1, §3.1.3, §3.1.5, §3.1.7), and discrete-metric recovery of total-variation bounds;
  - non-negative Ricci curvature for truncated translation-invariant CTMCs on Euclidean grids (`prop:transl_inv_ctmc_nonneg_ricci`, §3.1.4) and a concrete 9-state two-dimensional Euclidean grid witness;
  - the three-state toy CTMC worked example under both weighted and discrete metrics (§3.1.6);
  - the RSVP mobile-node graph metric and ambient six-component state-space diameter (`= 20` vs `18` on the 842-state reachable subset, §3.1.7);
  - one-step and iterated Wasserstein error bounds for aggregated DTMCs (§3.2);
  - continuous-state Markov process preview, finite-state semigroup/generator specialization, mixture convexity, and discrete-time kernel disaggregation bounds (§5).
- **Out of scope**: Empirical numerical plots and SciPy simulation runs in Sections 3.1.7–3.1.8 (the 842-state RSVP CTMC, the workstation-cluster model, the 841-state almost-translation-invariant 2D grid with extra root-state transitions, and the CGMY Lévy process simulation, whose full rate matrices and numerical solver outputs are not tabulated in the preprint) are not formalized; Section 5.2.1 (informal open research sketch for continuous-time continuous-state process bounds, which the preprint itself notes is left to future work) is reflected only through its finite-state semigroup specialization and measure-disaggregation framework.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §2.1, §2.2 | `Papers.arxiv_2512_16634.Preliminaries` | `isMarkovGenerator_fusedMatrix_of_isMarkovSection`, `wassersteinVec`, `wassersteinVec_eq_sSup_isBoundedLipPot`, `wassersteinVec_eq_sSup_isLipOne`, `wassersteinVec_eq_tvDistVec_of_discrete`, `wassersteinVec_le_stateDiam_mul_tvDistVec` |
| §2.2.1 | `Papers.arxiv_2512_16634.WassersteinNorm` | `rowWassersteinNorm`, `wassersteinMatrixNorm`, `linftyMatrixNorm`, `wassersteinMatrixNorm_toReal_eq_half_linftyMatrixNorm_of_discrete` |
| §2.2.2 | `Papers.arxiv_2512_16634.LinearProgramDuality` | `IsWassersteinPrimalLPFeasible`, `IsWassersteinDualFlowFeasible`, `HasNoSimulInOutFlow`, `wasserstein_lp_strong_duality`, `exists_optimal_potential_and_coupling_equiv` (`prop:wasserstein_equiv`) |
| §2.2, §2.2.3, §5.2.2 | `Papers.arxiv_2512_16634.PolishAndMixture` | `exists_isOptimalCoupling_of_lowerSemicontinuous`, `transportCost_eq_iSup_of_lowerSemicontinuous`, `transportCost_eq_iSup_of_lowerSemicontinuous_measurable`, `wassersteinEDist_one_eq_iSup_bounded_lipschitz`, `wassersteinEDist_one_eq_iSup_polish`, `LineSixState`, `wassersteinVec_lineSixP_lineSixQ`, `wassersteinEDist_one_disagg_mixture_le`, `wassersteinVec_sum_smul_le` |
| §2.3, §3.1.1 | `Papers.arxiv_2512_16634.RicciCurvature` | `ricciCurvatureDTMC`, `ricciCurvatureCTMC`, `minRicciCurvatureCTMC`, `ricciCurvatureCTMC_eq_neg_sSup_ricciLPSet_div`, `ricciLowerBoundEntry`, `minRicciLowerBound`, `derivWithin_wassersteinVec_exp_smul_le_neg_minRicciCurvatureCTMC`, `ricciLowerBoundEntry_eq_add_of_discrete`, `minRicciLowerBound_nonneg_of_discrete` |
| §3.1 | `Papers.arxiv_2512_16634.DanskinDerivative` | `optimalPotentials`, `optimalPotentialsDerivSup`, `hasDerivWithinAt_wassersteinVec`, `hasDerivWithinAt_wassersteinVec_at` (`lem:wdderivative`) |
| §3.1.2, §3.1.3, §3.1.5, §3.1.7 | `Papers.arxiv_2512_16634.ErrorBounds` | `ctmcTransient`, `ctmcApproxTransient`, `hasDerivWithinAt_wassersteinVec_ctmc`, `derivWithin_wassersteinVec_ctmc_le_matrixNorm_minRicciCurvatureCTMC` (`thm:wasserstein_error_growth_bound`), `wassersteinVec_ctmc_le_exp_minRicciCurvatureCTMC`, `wassersteinVec_ctmc_le_matrixNorm_add_linearRicciUpperBound`, `localExactRicciUpperBound`, `localLinearRicciUpperBound` |
| §3.1.4 | `Papers.arxiv_2512_16634.TranslationInvariant` | `translationInvariant_dist_iff_exists_sub_map`, `IsUniqueClosestProj`, `truncatedTransInvGenerator`, `minRicciCurvatureCTMC_truncatedTransInvGenerator_box_nonneg` (`prop:transl_inv_ctmc_nonneg_ricci`), `minRicciCurvatureCTMC_gridTwo_nonneg` |
| §3.1.6 | `Papers.arxiv_2512_16634.ToyExample` | `ToyThreeState`, `ToyThreeStateDisc`, `toyGen`, `toyTheta`, `minRicciCurvatureCTMC_toyGen`, `minRicciLowerBound_toyGen`, `wassersteinMatrixNorm_toyResidual`, `toyError_linear_bound`, `toyError_exp_bound`, `toyError_curv_exp_bound`, `toyApproxTransient_eq` |
| §3.1.7, §5 | `Papers.arxiv_2512_16634.RSVPAndProcessPreview` | `rsvpMobileGraph`, `rsvpMobileDist`, `RSVPMobileNode`, `RSVPState`, `stateDiam_rsvpState`, `stateDiam_rsvpState_seven_five`, `finiteCTMC_semigroup_operator_laws`, `ctmcDisaggMeasure`, `dtmcDisaggMeasure`, `dtmcDisaggMeasure_wassersteinEDist_succ_le` |
| §3.2 | `Papers.arxiv_2512_16634.DTMCErrorBounds` | `dtmcTransient`, `dtmcApproxTransient`, `wassersteinVec_dtmc_step_le`, `wassersteinVec_dtmc_step_le_matrixNorm`, `wassersteinVec_dtmc_iterated_le` |
| Umbrella | `Papers.arxiv_2512_16634` | Re-exports all 11 leaf modules above |
