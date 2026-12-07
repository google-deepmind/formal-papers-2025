# SurvSurf: A Partially Monotonic Neural Network for First-Hitting Time Prediction of Intermittently Observed Discrete and Continuous Sequential Events (`arXiv:2504.04997v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, neural network architecture, partial
derivative and order-level monotonicity guarantees, sequential-event loss function (`LossDyDg`),
intermittent-observation implied truths, implied-truth-imputed Integrated Brier Score
($\mathrm{IBS}^{\mathrm{ipcw}}_{\mathrm{iti}}$), monotonicity violation metrics, and simulated
6-state disease-progression Markov chains from Yichen Kelly Chen, Sören Dittmer, Kinga
Bernatowicz, Josep Arús-Pous, Kamen Bliznashki, John Aston, James H.F. Rudd, Carola-Bibiane
Schönlieb, James Jones, and Michael Roberts, *"SurvSurf: a partially monotonic neural network for
first-hitting time prediction of intermittently observed discrete and continuous sequential
events"* (`arXiv:2504.04997v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: SurvSurf: a partially monotonic neural network for first-hitting time prediction of
  intermittently observed discrete and continuous sequential events
- **Authors**: Yichen Kelly Chen, Sören Dittmer, Kinga Bernatowicz, Josep Arús-Pous, Kamen
  Bliznashki, John Aston, James H.F. Rudd, Carola-Bibiane Schönlieb, James Jones, and Michael
  Roberts
- **Copyright**: Copyright © 2025 Yichen Kelly Chen, Sören Dittmer, Kinga Bernatowicz, Josep
  Arús-Pous, Kamen Bliznashki, John Aston, James H.F. Rudd, Carola-Bibiane Schönlieb, James Jones,
  and Michael Roberts (retained under the Creative Commons Attribution 4.0 International license;
  template placeholder `\copyrightyear{XXXX}` in `main.tex`).
- **Source**: `arXiv:2504.04997v1` (<https://arxiv.org/abs/2504.04997>); staged LaTeX source in
  `main.tex`.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/> (legal text:
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: The original paper and this adaptation are provided without
  warranties of any kind (see Section 5 of CC BY 4.0 at
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2504_04997.lean`
  and `Papers/arxiv_2504_04997/*.lean`) and its accompanying documentation (`README.md`,
  `## Formalization Notes`) are an AI-generated formalization adapted from the source preprint, translating and
  formalizing the mathematical statements and proofs into Lean 4. No endorsement by or affiliation
  with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, analytical expressions, and theoretical
guarantees of `arXiv:2504.04997v1` in `namespace Papers.arxiv_2504_04997` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero external megatheorems or
open-conjecture assumptions, reusing canonical upstream carriers (`Real.sigmoid`, `Real.tanh`
calculus from `PaperLib.Analysis.SpecialFunctions.Trigonometric.TanhCalculus`,
`ProbabilityTheory.survivalFun` and `ProbabilityTheory.cdf`, `ProbabilityTheory.kaplanMeier` and
`ProbabilityTheory.censorKaplanMeier`, and `Statistics.brierScore`):

1. **Sequential first hitting times and cumulative incidence functions (Introduction,
   `text/intro.tex`)**: Preordered event grades $g$, sequential ordering $T_{g_1}(\omega) \le
   T_{g_2}(\omega)$ for $g_1 \le g_2$, survival probability $S_g(t) = \mu(T_g > t)$ bridged to
   `ProbabilityTheory.survivalFun`, cumulative incidence function
   $\mathrm{CIF}_g(t) = \mu(T_g \le t) = 1 - S_g(t)$ bridged to `ProbabilityTheory.cdf`,
   monotonicity of $\mathrm{CIF}_g(t)$ in time $t$, and antitonicity of $\mathrm{CIF}_g(t)$ in
   event grade $g$.
2. **Simulated 6-state disease-progression Markov chains (Section 2.1, `text/data.tex`, Figure
   `simulation`)**: Binarization of the 32nd feature coordinate, the 3-layer ($32 \xrightarrow{\tanh}
   32 \xrightarrow{\tanh} 32 \xrightarrow{\mathrm{sigmoid}} 16$) feature-to-transition neural
   network using `Real.sigmoid`, the 16-parameter tridiagonal $6 \times 6$ transition matrix with
   progression scale $\pi = p \lambda_{\mathrm{prog}}$ and stay scale $\varphi =
   f \lambda_{\mathrm{stay}}$ (`Sim-Main`: $\lambda_{\mathrm{prog}} = 2, \lambda_{\mathrm{stay}} =
   1$; `Sim-LackProg`: $\lambda_{\mathrm{prog}} = 0.02, \lambda_{\mathrm{stay}} = 1$), column
   positivity and stochastic normalization, adjacency restriction ($|r - s| > 1 \implies P_{r,s} =
   0$), absorbing terminal grade $5$, normalized trajectory distribution ($\sum_\omega P(\omega) =
   1$), exact $[0, 1]$-valued trajectory-aggregated true $\mathrm{CIF}_g(t)$ with monotonicity in
   $t$ and antitonicity in $g$, and a concrete non-vacuity witness.
3. **SurvSurf partially monotonic neural network and Appendix A monotonicity proofs (Section 3.1,
   `text/method.tex`, Eq. `eq:z_k_full`; Section 3.4; and Appendix A,
   `text/proof__layer_spec_monotone.tex`, Eq. `eq:z_k_simplified` and Theorems 1–4)**: The
   non-monotonic feature branch $f_k(z_0) = \sigma^{\mathrm{HardSigm}}(C_k f_{k-1}(z_0) + B_k z_0 +
   c_k^{z_0}) - 0.5$ with $f_0(z_0) = 0$, the time-grade interaction term $h_k(t, g) =
   [\sigma^{\mathrm{sigm}}(M_k^{\mathrm{time}} t + c_k^{\mathrm{time}}) -
   \sigma^{\mathrm{sigm}}(c_k^{\mathrm{time}})] \diamond
   \sigma^{\mathrm{sigm}}(-M_k^{\mathrm{grade}} g + c_k^{\mathrm{grade}})$ satisfying $h_k(0, g) =
   0$ and $h_k(t, g) \ge 0$ for $t \ge 0$, the multi-layer recurrence $z_k$ with hidden $\tanh$
   layers ($k < k_{\max}$) and identity output layer ($k = k_{\max}$) enforced structurally by
   `SurvSurfHiddenStack` and `SurvSurfNetwork` under non-negative weights $\alpha_k, \gamma_k,
   M_k^{\mathrm{time}}, M_k^{\mathrm{grade}}, A_k \ge 0$, the raw output $M_{\mathrm{raw}} =
   z_{k_{\max}}$, centered output $M(t, g, z_0) = M_{\mathrm{raw}}(t, g, z_0) -
   M_{\mathrm{raw}}(0, g, z_0)$, and predicted cumulative incidence function
   $\widehat{\mathrm{CIF}}(t, g, z_0) = \tanh(M(t, g, z_0))$ satisfying
   $\widehat{\mathrm{CIF}}(0, g, z_0) = 0$ and $0 \le \widehat{\mathrm{CIF}}(t, g, z_0) < 1$ for
   $t \ge 0$, together with complete chain-rule and inductive proofs of all four theorems in
   Appendix A ($\frac{\partial M}{\partial t} = \frac{\partial M_{\mathrm{raw}}}{\partial t} \ge
   0$ and $\frac{\partial M}{\partial g} = \frac{\partial M_{\mathrm{raw}}}{\partial g} \le 0$ for
   $t \ge 0$), strict positivity and strict grade-antitonicity criteria, and concrete 4-layer
   instantiations for the 32-feature/32-unit (`Sim-Main`, `Sim-LackProg`) and 52-feature/64-unit
   (`RW-TRAE`, `RW-Property`) architectures of Section 3.4.
4. **Sequential-event loss `LossDyDg` and monotonicity violation metrics (Section 3.2, Section 3.3
   line 100, Section 4, and Section 5)**: The grade increment $\Delta \widehat{\mathrm{CIF}}_g =
   \widehat{\mathrm{CIF}}(t, g_{i,t}, x_i) - \widehat{\mathrm{CIF}}(t, g_{i,t} + \delta_g, x_i)$,
   the global grade-extrapolation inequality $\widehat{\mathrm{CIF}}(t, g_{\mathrm{low}}, x_i) -
   \widehat{\mathrm{CIF}}(t, g_{\mathrm{high}}, x_i) \ge \Delta \widehat{\mathrm{CIF}}_g \ge 0$ for
   $g_{\mathrm{low}} \le g_{i,t}$ and $g_{\mathrm{high}} \ge g_{i,t} + \delta_g$, pointwise and
   batch `LossDyDg` with sharp branch-specific non-negativity and concrete non-vacuity witnesses
   showing $0 < \Delta \widehat{\mathrm{CIF}}_g < 1$ on the 4-layer SurvSurf networks, and the
   proof that the extent of monotonicity violation vanishes identically for any grade-antitone
   model and hence for every non-negative SurvSurf network.
5. **Intermittent-observation implied truths and $\mathrm{IBS}^{\mathrm{ipcw}}_{\mathrm{iti}}$
   (Section 3.3, Equations 5–6, and Sections 4.1–4.2)**: Intermittent observation records
   `IntermittentObs`, observable Implied Truth 1 (`ImpliedNotOccurred`) and Implied Truth 2
   (`ImpliedOccurred`), soundness and mutual exclusivity with respect to true sequential hitting
   times, exact uncertainty-interval characterization
   $\neg \mathrm{IsObservablyCertain}(\mathrm{obs}, k, t) \iff t \in (t_{\mathrm{early}},
   t_{\mathrm{late}})$ for missing intermediate events, right-censoring certainty
   $\mathrm{IsObservablyCertain}(\mathrm{obs}, k, t) \iff t \le C_i$ for never-reached events, a
   concrete missing-intermediate-event witness, the IPCW and unweighted implied-truth-imputed Brier
   score $\mathrm{BS}^{\mathrm{ipcw}}_{\mathrm{iti}}(t)$ and integrated Brier score
   $\mathrm{IBS}^{\mathrm{ipcw}}_{\mathrm{iti}} = \int_{t_{\min}}^{t_{\max}}
   \frac{\mathrm{BS}^{\mathrm{ipcw}}_{\mathrm{iti}}(t)}{t_{\max}}\, dt$ instantiated on canonical
   `ProbabilityTheory.censorKaplanMeier` and `ProbabilityTheory.kaplanMeier`, equivalence of the
   unweighted score to canonical `Statistics.brierScore` (yielding $\mathrm{BS}_{\mathrm{iti}}(t)
   \le 1$), and simulated-data $\mathrm{MSE}$.

Empirical dataset preprocessing pipelines and numerical benchmark training runs on external datasets
(`RW-TRAE` from Project Data Sphere NCT00981058 and `RW-Property` from UK Office for National
Statistics / UK Census data in Sections 2.1.1, 2.2, 3.4, and 4) are empirical experiments rather than
mathematical theorems; the neural network architectures, hyperparameter constants, evaluation
metrics, and theoretical guarantees governing those experiments are formalized in full.

## Section-to-Module Mapping

| Source location (the source archive) | Module | Key Lean declarations (`Papers.arxiv_2504_04997.*`) |
|:--- |:--- |:--- |
| Section 1 (`text/intro.tex`, lines 1–6) | `SimulationMarkov.lean` | `IsSequentialHittingTime`, `sequentialSurvivalProb`, `sequentialTrueCIF`, `sequentialSurvivalProb_eq_survivalFun_map`, `sequentialTrueCIF_eq_cdf_map`, `sequentialTrueCIF_mono_time`, `sequentialTrueCIF_anti_grade`, `sequentialTrueCIF_eq_one_sub_sequentialSurvivalProb` |
| Section 2.1 (`text/data.tex`, lines 4–18) | `SimulationMarkov.lean` | `binarizeLastFeature`, `simFeatureNet`, `SimMarkovNetOutputs`, `simNetOutputMatrix`, `simRateMultiplierMatrix`, `simTransitionMatrix`, `simColumnSum_pos`, `sum_simTransitionMatrix_col`, `simTransitionMatrix_eq_zero_of_dist_gt_one`, `simTransitionMatrix_absorbing_last`, `sum_markovTrajectoryProb_eq_one`, `markovTrueCIF`, `markovTrueCIF_le_one`, `markovTrueCIF_mono_time`, `markovTrueCIF_anti_grade`, `exists_simFeatureNet_transition_and_cif` |
| Section 3.1 (`text/method.tex`) | `SurvSurfModel.lean` | `hardSigmoid`, `survSurfH`, `survSurfH_zero_time`, `survSurfH_nonneg`, `deriv_survSurfH_time_nonneg`, `deriv_survSurfH_grade_nonpos`, `SurvSurfLayerParams`, `survSurfFeatureStep`, `survSurfHiddenLayerEval`, `survSurfOutputLayerEval`, `SurvSurfHiddenStack`, `SurvSurfNetwork`, `survSurfRawOutput`, `survSurfCenteredOutput`, `survSurfCIF` |
| Section 3.4 & Appendix A (`text/proof__layer_spec_monotone.tex`, Theorems 1–4) | `SurvSurfMonotonicity.lean` | `survSurfRawOutput_zero_eq_of_grade`, `deriv_survSurfCenteredOutput_time_eq`, `deriv_survSurfCenteredOutput_grade_eq`, `deriv_survSurfRawOutput_time_nonneg`, `deriv_survSurfRawOutput_grade_nonpos`, `deriv_survSurfCenteredOutput_time_nonneg_and_grade_nonpos`, `deriv_survSurfCIF_time_nonneg`, `deriv_survSurfCIF_grade_nonpos`, `survSurfCIF_mono_time`, `survSurfCIF_anti_grade`, `survSurfSimFourLayerNet`, `survSurfRealWorldFourLayerNet`, `survSurfSimFourLayerNet_cif_guarantees`, `survSurfRealWorldFourLayerNet_cif_guarantees` |
| Section 3.2, Section 3.3 (line 100), Section 4, Section 5 (`text/discussion.tex`) | `LossEvaluation.lean` | `deltaCIFg`, `deltaCIFg_le_diff_of_anti_grade`, `lossDyDg`, `lossDyDg_progressed_nonneg`, `lossDyDg_no_progression_nonneg`, `lossDyDgBatch`, `survSurfSimFourLayerNet_lossDyDg_witness`, `monotonicityViolationAt`, `maxMonotonicityViolation`, `survSurfCIF_maxMonotonicityViolation_eq_zero` |
| Section 3.3 & Sections 4.1–4.2 | `ImpliedTruthBrier.lean` | `predictedSurvival`, `censoringIndicator`, `IntermittentObs`, `ImpliedNotOccurred`, `ImpliedOccurred`, `IsObservablyCertain`, `missingIntermediateEvent_not_certain_iff_mem_Ioo`, `isObservablyCertain_iff_le_censorTime_of_never_reached`, `exists_missingIntermediateEvent_uncertainty_witness`, `brierScoreIPCWIti`, `integratedBrierScoreIPCWIti`, `brierScoreIPCWIti_censorKaplanMeier_nonneg`, `brierScoreIPCWIti_kaplanMeier_nonneg`, `brierScoreIti_eq_statistics_brierScore`, `brierScoreIti_le_one`, `cifMeanSquaredError` |

## Verification

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system 'Papers.arxiv_2504_04997'`
- `lake exe axioms --module 'Papers.arxiv_2504_04997'`
- See `## Formalization Notes` for formalization notes (none).
