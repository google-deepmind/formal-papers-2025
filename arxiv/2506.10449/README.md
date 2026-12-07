# A note on the properties of the confidence set for the local average treatment effect obtained by inverting the score test (`arXiv:2506.10449v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ezequiel Smucler, Ludovico Lanni, and David Masip, *"A note on the properties of the confidence set for the local average treatment effect obtained by inverting the score test"* (`arXiv:2506.10449v1`, submitted `2025-06-12`, announced `2025-06-13`; source file `scoreconfidence.tex`). All theorems are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *A note on the properties of the confidence set for the local average treatment effect obtained by inverting the score test*
- **Author(s)**: Ezequiel Smucler, Ludovico Lanni, David Masip
- **Copyright**: Copyright © 2025 Ezequiel Smucler, Ludovico Lanni, David Masip (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.10449v1 (`arXiv:2506.10449v1`); arXiv math.ST (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Formalizes all mathematical definitions, assumptions, lemmas, propositions, theorems, and corollaries in the compiled source (`scoreconfidence.tex`, lines 1–646), covering Sections 2–5 (Setup, The score confidence set, Asymptotic behaviour of the score confidence set at a fixed law, and Weak instrument asymptotics for the DRML estimator) and their Appendix proofs. Sections 6–7 (Simulations and An analysis of Glovo experiments) present empirical Monte Carlo simulation plots and platform A/B experiment summaries without mathematical theorems.

## Formalization Notes

- **Proposition 1, item 6 (Section 3, `arXiv:2506.10449v1`)**: The printed statement writes that $\Delta = 0$ and $a \ne 0$ implies $C_n = \{-b/(2a)\}$. This holds when $a > 0$ (`Papers.arxiv_2506_10449.scoreConfSet_eq_singleton_of_disc_eq_zero_a_pos`), whereas when $\Delta = 0$ and $a < 0$ the quadratic is everywhere nonpositive and $C_n = \mathbb{R}$ (`Papers.arxiv_2506_10449.scoreConfSet_eq_univ_of_disc_eq_zero_a_neg`). An explicit counterexample under `IsTrueNuisance` is proved in `Papers.arxiv_2506_10449.prop1_case6_counterexample`.
- **Lemma 2 (Appendix) and Theorem 2 (Section 5, Equation (7), `arXiv:2506.10449v1`)**:
  In the Appendix derivation of Lemma 2, $\sqrt{n}(E_{P_n}\psi_{a,\eta_{P_n}} - \mathbb{P}_n\psi_{a,\eta_{P_n}}) = -Z_{n,a}$ was rearranged with the opposite sign, yielding $c_a - N_a$ in Lemma 2 and $\frac{c_a N_b + c_b N_a}{c_a^2 - c_a N_a}$ in Equation (7) of Theorem 2 instead of $\frac{N_b + c_b}{c_a + N_a} - \frac{c_b}{c_a}$ and $\frac{c_a N_b - c_b N_a}{c_a^2 + c_a N_a}$. Both unamended formulas are refuted under all standing hypotheses (`IsTrueNuisance` for all $n \ge 1$, `WeakIVCondition`, row-wise i.i.d. observations, and `WeakIVNuisanceCondition`) by `Papers.arxiv_2506_10449.not_unamended_lemma2_weakIV` and `Papers.arxiv_2506_10449.not_unamended_theorem2_weakIV` (together with `Papers.arxiv_2506_10449.unamended_vs_repaired_lemma2_law_ne` and `Papers.arxiv_2506_10449.unamended_vs_repaired_weakIV_law_ne`), while the repaired limits are proved in `Papers.arxiv_2506_10449.tendstoInDistribution_oracle_ratio_sub_weakIV` and `Papers.arxiv_2506_10449.tendstoInDistribution_drmlEst_sub_weakIV`.
- **Minor notation and intermediate display slips**:
  - Section 2 (`scoreconfidence.tex:81`): The exclusion restriction is printed as $Y(z,a) = Y(z)$ where $Y(z,a) = Y(a)$ (matching $Y(a)$ in the preceding paragraph and Imbens–Angrist identification) is intended; `Papers.arxiv_2506_10449.lateFunctional_eq_localAvgTreatmentEffect` formalizes the intended exclusion restriction under almost-sure overlap $P(Z = 1 \mid X) \in (0, 1)$.
  - Appendix, Proof of Theorem 1, Equation (8) (`scoreconfidence.tex:410`): The intermediate display prints $E_P\{\psi_{b,\eta_P} + \varphi(P)\psi_{a,\eta_P}\}^2$ with a $+$ sign instead of $-\varphi(P)\psi_{a,\eta_P}$ (cf. Equation (11)).
  - Appendix, Proof of Theorem 1 (`scoreconfidence.tex:453`): In the $4 z_{1-\alpha/2}^4$ numerator term of $\Delta_n$, the second subtracted product is printed as $[\mathbb{P}_n\psi_{a,\widehat{\eta}}]^2[\mathbb{P}_n\psi_{b,\widehat{\eta}}]^2$ instead of $\mathbb{P}_n[\psi_{a,\widehat{\eta}}]^2\,\mathbb{P}_n[\psi_{b,\widehat{\eta}}]^2$; neither intermediate slip affects the statement of Theorem 1.
- **Explicit non-degeneracy and coupled LAN submodel hypotheses (Section 4, Theorem 1 and Corollary 1)**:
  - **Theorem 1** (`theorem1_scoreConfSet_asymptotic_wald_equiv`) and **Corollary 1** (`corollary1_diam_scoreConfSet_lt_wald`) explicitly include the positivity assumptions $0 < \sigma^2_{P_0}$ (`0 < asympVar P₀ m₀ r₀ g₀`) and $0 < z$ (`0 < z`), which are implicitly assumed in the source text via $z = z_{1-\alpha/2} > 0$ ($\alpha \in (0,1)$) and the variance denominators in the Proof of Theorem 1 (e.g., `scoreconfidence.tex:410,462`).
  - **Corollary 1** (`corollary1_diam_scoreConfSet_lt_wald`) couples the LAN parametric submodel `(Q θ, m_sub θ, r_sub θ, g_sub θ)` on `Obs 𝒳` and `P_sub n θ` on the same sample space `Ω n` (with i.i.d. marginals `Q θ` under `O n` and `P_sub n θ₀ = P n`) directly to `lateFunctional (Q θ) (r_sub θ) (g_sub θ)` and `phiTilde` at rate $\sqrt{n}$, matching the semiparametric submodel setup of Section 4 (`scoreconfidence.tex:225–237`), with almost-sure propensity overlap bounds matching Equation (4).

## Module Map

- `Papers/arxiv_2506_10449/Basic.lean` (Section 2: Setup):
  - Observable data carrier `Obs 𝒳 := ℝ × Bool × Bool × 𝒳`, projections (`outcome`, `treatment`, `instrument`, `instrumentSign`, `covariate`), sub-$\sigma$-algebras (`covarSigma`, `covarInstSigma`), true conditional-expectation nuisance predicate `IsTrueNuisance`, LATE target functional `lateFunctional`, unnormalized influence components `psiB` and `psiA`, and nonparametric influence function `nonparamInfluenceFn`.
  - Unbiasedness identities (`integral_psiB_true_eq`, `integral_psiA_true_eq`, `lateFunctional_eq_div_integral_psi`, `integral_nonparamInfluenceFn_eq_zero`), genuine covariate-conditional Imbens–Angrist LATE identification via `CondIndepFun` (`lateFunctional_eq_localAvgTreatmentEffect`), and nontrivial witnesses (`exists_trueNuisance_witness`, `exists_lateIdentification_witness`).
- `Papers/arxiv_2506_10449/ScoreConfidenceSet.lean` (Section 3: The score confidence set):
  - Empirical mean `empiricalMean`, score test statistic `scoreStat` ($S_n(\theta)$), score confidence set `scoreConfSet` ($C_n$), quadratic coefficients `quadA`, `quadB`, `quadC`, discriminant `quadDisc`, roots `quadRoot1` and `quadRoot2`, and first-stage test statistic `firstStageStat` ($D_n(\theta)$).
  - Exact quadratic inequality equivalence `mem_scoreConfSet_iff_quad_le`, complete seven-branch geometric classification `scoreConfSet_seven_forms` (**Proposition 1**), counterexample `prop1_case6_counterexample`, and unboundedness equivalences `not_isBounded_scoreConfSet_iff_quadA_le_zero` and `quadA_le_zero_iff_firstStageStat_le`.
- `Papers/arxiv_2506_10449/StochasticOrder.lean` (Section 4: Fixed-law asymptotics):
  - DRML point estimator `drmlEst` ($\widehat{\varphi}$), asymptotic variance estimator `drmlVarEst` ($\widehat{\sigma}^2$), population asymptotic variance `asympVar` ($\sigma^2_P$), Wald interval `waldInterval` ($W_n$), `TendstoInProb` ($o_{P_n}(1)$), and `IsBigOProb` (abbreviating `ProbabilityTheory.IsBigOProb` from `PaperLib.Probability.Concentration.StochasticOrder`).
- `Papers/arxiv_2506_10449/SampleSplitting.lean` (Section 4: Fixed-law asymptotics):
  - Sample-splitting $L^2$ + conditional Markov weak law `sampleSplit_psi_moments_tendstoInProb` under Equations (2)–(6) (with almost-sure overlap bounds, `MemLp` $L^2(P_0)$ guards, and no bounded nuisance hypotheses), and consistency `drmlEst_tendstoInProb` and `drmlVarEst_tendstoInProb`.
- `Papers/arxiv_2506_10449/FixedLawAsymptotics.lean` (Section 4: Fixed-law asymptotics):
  - Eventual positivity `tendsto_measureReal_quadA_pos_and_quadDisc_pos`, $O_{P_n}(1/n)$ endpoint approximations `isBigOProb_quadCenter_sub_drmlEst` and `isBigOProb_quadRadius_sub_waldRadius`, moment-based asymptotic interval equivalence `scoreConfSet_asymptotic_wald_equiv`, Hájek–Le Cam efficiency variance domination `asympVar_lt_of_hajek_inefficient`, and asymptotic diameter dominance `tendsto_measureReal_diam_scoreConfSet_lt_wald`.
- `Papers/arxiv_2506_10449/FixedLawMain.lean` (Section 4: Fixed-law asymptotics):
  - End-to-end **Theorem 1** (`theorem1_scoreConfSet_asymptotic_wald_equiv`) and coupled **Corollary 1** (`corollary1_diam_scoreConfSet_lt_wald`) wired directly from Equations (2)–(6) and Hájek–Le Cam, plus unconditional non-degenerate coupled joint-hypothesis witness `exists_fixedLaw_asymptotics_witness`.
- `Papers/arxiv_2506_10449/WeakIVAsymptotics.lean` (Section 5: Weak instrument asymptotics):
  - Joint influence vector `influenceVec`, covariance matrix `influenceCovMatrix`, weak-IV triangular-array condition `WeakIVCondition` (**Condition 1**), and nuisance rate condition `WeakIVNuisanceCondition` (**Condition 2**).
  - Bivariate Lindeberg–Feller CLT `tendstoInDistribution_sqrt_empDiff_multivariateGaussian` (**Lemma 1**), oracle ratio convergence `tendstoInDistribution_oracle_ratio_sub_weakIV` (**Lemma 2**, repaired sign), and non-normal DRML limiting law `tendstoInDistribution_drmlEst_sub_weakIV` and `tendstoInDistribution_drmlEst_sub_lateFunctional_weakIV` (**Theorem 2**, Equation (7), repaired sign).
- `Papers/arxiv_2506_10449/WeakIVCounterexample.lean`:
  - Explicit weak-IV sequence `weakIVTrueMeasure` on `Obs Bool` satisfying `IsTrueNuisance` for all $n \ge 1$, **Condition 1**, and **Condition 2**, full public disproofs `not_unamended_lemma2_weakIV` and `not_unamended_theorem2_weakIV` of the printed denominator sign in **Lemma 2** and **Theorem 2**, and `weakIVWitnessMeasure_properties` / law-separation theorems.
- `Papers/arxiv_2506_10449/WeakIVMoments.lean` (Section 5, remark following Theorem 2):
  - Marsaglia infinite-mean / non-integrability theorems `not_integrable_weakIV_limit` and `not_integrable_weakIV_ratio_limit` for the weak-IV limiting distribution.
