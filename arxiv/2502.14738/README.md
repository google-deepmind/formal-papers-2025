# Robust Information Selection for Hypothesis Testing with Misclassification Penalties

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in **Jayanth Bhargav, Shreyas Sundaram, and Mahsa Ghasemi**, *"Robust Information Selection for Hypothesis Testing with Misclassification Penalties"*, `arXiv:2502.14738v2` (2025).

## Source & Attribution

- **Title**: *Robust Information Selection for Hypothesis Testing with Misclassification Penalties*
- **Author(s)**: Jayanth Bhargav, Shreyas Sundaram, Mahsa Ghasemi
- **Copyright**: Copyright © 2025 Jayanth Bhargav, Shreyas Sundaram, Mahsa Ghasemi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.14738 (`arXiv:2502.14738v2`); arXiv stat.ML (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical scope**: Covers Sections 2–4 of `arXiv:2502.14738v2` (`main.tex`), including Assumption 1, Equation (1), Definition 1 (observational equivalence, Equations (2)–(4)), Theorem 1 (asymptotic Bayesian belief convergence), Assumption 2, Problem 1 (R-MPIS) and Problem 2 (M-RMPIS) min-max/max-min formulations, Definitions 2–7, Remarks 1–3, Lemmas 1–4, Proposition 1, Algorithms 1–2, Theorems 2–3, and the analytical note on $h(K, A)$.
- **Statement discrepancies and repairs**: Six compiled statements in Sections 3–4 of `arXiv:2502.14738v2` require mathematical refinements (inequality directions where finite-sum or ratio bounds are strict, active-marginal non-degeneracy in Lemma 2(i), exact ceiling-rounded stage counts in Theorem 2, row-sum normalization in Lemma 4, and the $2/(K+1)$ vs. $2/(K+2)$ minimum and monotonicity intervals in the Note on $h(K, A)$). Both the sharp repaired theorems and explicit finite counterexamples on genuine observation and penalty models are proved; see [Formalization Notes](#formalization-notes).
- **Empirical evaluation boundary**: Section 5 (`Empirical Evaluation`, `main.tex:675–793`) reports numerical brute-force benchmark ratios and plots on a 10-class maritime surveillance case study and randomly sampled synthetic instances rather than mathematical theorems, and is outside the theorem scope. Concrete non-degenerate finite instances verifying joint hypothesis satisfiability and strict positivity of the resulting bounds are proved in `BayesianConvergence.lean`, `MaxPenaltyGreedy.lean`, and `SurrogateGreedy.lean`.

## Module Map

All paper-specific declarations live inside `namespace Papers.arxiv_2502_14738` and are re-exported by [`Papers/arxiv_2502_14738.lean`](Papers/arxiv_2502_14738/):

| Module | Contents |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2502_14738/Defs.lean) | Section 2 & Section 4 foundations: `ObservationModel`, `subsetLikelihood`, `subsetPMF`, `subsetMeasure`, `stepMeasure`, infinite-horizon product measure `obsMeasure`, `uniformPrior`, `bayesianBelief` (Eq. 1), KL-divergence `obsEquivSet` (Def. 1, Eqs. 3–4), `IsPenaltyMatrix`, `HasUniquePenalties`, `classUtility` ($f_{\theta_p}$), `rmpisObjective` ($\Lambda$), Problem 1 (`IsRmpisMinMaxOpt` / `IsRmpisMaxMinOpt`), `totalPenalty` ($\rho_{\theta_p}$), `surrogateClassUtility` ($g_{\theta_p}$), `mrmpisObjective` ($\Gamma$), and Problem 2 (`IsMrmpisMinMaxOpt` / `IsMrmpisMaxMinOpt`). |
| [`BayesianConvergence.lean`](Papers/arxiv_2502_14738/BayesianConvergence.lean) | Section 2, Theorem 1: posterior invariance on `obsEquivSet`, strict negativity of expected log-likelihood ratios via Gibbs' inequality, Kolmogorov strong law (`ProbabilityTheory.strong_law_ae`) on trajectory log-likelihood ratios, almost-sure convergence `thm_bayesian_belief_convergence`, and witness `benchmarkObsModel_bayesian_convergence`. |
| [`MaxPenaltyRatios.lean`](Papers/arxiv_2502_14738/MaxPenaltyRatios.lean) | Section 3.1: `globalSubmodularityRatio` (Def. 3), `remark_submodularityRatio` (Remark 1), `minPenaltyGap`, `maxPenaltyGap`, `classSubmodBound`, `lma_approx_submod` (Lemma 1), `lma_ratios_invGenCurvature`, `lma_ratios_superadditivity`, `lma_ratios_bipartite` (Lemma 2), `remark_kappa` (Remark 2), unconditional subadditivity `bipartiteSubadditivityRatio_classUtility_eq_one` and `bipartiteSubadditivityRatio_rmpisObjective_eq_one` ($\kappa = 1$), `prop_overall_*` (Proposition 1), and Section 3.1 counterexamples. |
| [`MaxPenaltyGreedy.lean`](Papers/arxiv_2502_14738/MaxPenaltyGreedy.lean) | Section 3.2: Algorithm 1 (`rmpisStageOneCard`, `IsRmpisAlg1Run`, `rmpisRobustGreedySet`), Theorem 2 (`thm_main_thm`, `thm_main_thm_opt`, `thm_main_thm_of_exact_mul`, `thm_main_thm_closed_form`), ceiling-exponent counterexample `counterexample_thm_main_thm_ceil_exponent`, and non-trivial guarantee witness `exists_nontrivial_rmpis_robust_greedy_guarantee`. |
| [`SurrogateCurvature.lean`](Papers/arxiv_2502_14738/SurrogateCurvature.lean) | Section 4.1: marginal-gain set-difference identity `surrogateClassUtility_insert_sub`, Lemma 3 (`lma_surr`, `mrmpisObjective_submodular`), Definition 7 (`eq_curvature_formula`, `eq_curvature_mrmpisObjective`), repaired Lemma 4 curvature bounds (`minOffDiagPenalty`, `minPairwisePenaltyDiff`, `repairedClassCurvBound`, `lma_surrogate_curvature`), and counterexamples `counterexample_lma_cgp_formula` and `counterexample_lma_cGamma_strict`. |
| [`SurrogateGreedy.lean`](Papers/arxiv_2502_14738/SurrogateGreedy.lean) | Section 4.2: Algorithm 2 operational loop traces (`IsAlg2Stage1Trace`, `IsAlg2Stage2Trace`, `IsMrmpisAlg2Run`, `mrmpisRobustGreedySet`) and equivalence with `Optimization.IsResilientGreedyRun`, Theorem 3 (`thm_surr_opt`, `thm_surr_opt_pos_curv`, `thm_surr_opt_repaired_curv`), $h(K, A)$ properties (`resilientBalanceFactor_bounds`, monotonicity, and `counterexample_resilientBalanceFactor_note`), Remark 3 (`remark_robust_submod_curv_one`, `remark_robust_submod_alg1_on_mrmpis`), and witness `exists_nontrivial_mrmpis_robust_greedy_guarantee`. |

### Reusable Discrete-Optimization Prerequisite Modules (`PaperLib`)

Paper-independent curvature definitions and general robust greedy approximation theorems are formalized in `namespace Optimization` under `PaperLib/Optimization/SubmodularityRatio/`:

- `PaperLib/Optimization/SubmodularityRatio/GeneralizedCurvature.lean`: `submodularCurvature`, `invGenCurvature`, `superadditivityRatio`, `bipartiteSubadditivityRatio`, `[0, 1]` bounds, marginal/union inequalities, and finite-sum aggregation bounds.
- `PaperLib/Optimization/SubmodularityRatio/CurvatureGreedy.lean`: Conforti–Cornuéjols (1984) total-curvature greedy guarantee `(1 - exp(-c)) / c` over downward-closed feasible families (`curvatureGreedyFactor`, `curvatureExpFactor`, `IsGreedyFamilyRun.approx_of_submodularCurvature`).
- `PaperLib/Optimization/SubmodularityRatio/Resilient.lean`: Bogunovic–Zhao–Cevher (2018) oblivious-plus-greedy weak-submodular deletion-robust guarantee (`IsObliviousGreedyRun.approx`, `obliviousGreedyFactor`) and Tzoumas–Jadbabaie–Pappas (2018) two-stage curvature-resilient submodular greedy guarantee (`IsResilientGreedyRun.approx`, `resilientBalanceFactor`, `resilientGreedyFactor`).

## Source-to-Lean Summary

| Paper Item (`arXiv:2502.14738v2`) | Primary Lean Declarations |
| :--- | :--- |
| Assumption 1 & i.i.d. trajectory model (`main.tex:140–145`) | `ObservationModel`, `subsetLikelihood`, `subsetPMF`, `obsMeasure` |
| Equation (1) (`main.tex:147–151`) | `uniformPrior`, `bayesianBelief`, `bayesianBelief_succ_eq_bayes_full`, `bayesianBelief_succ_rec` |
| Definition 1 & Equations (2)–(4) (`main.tex:155–171`) | `obsEquivSet`, `mem_obsEquivSet_iff_subsetLikelihood`, `mem_obsEquivSet_iff_forall_mem`, `obsEquivSet_union` |
| Theorem 1 (`main.tex:174–184`) | `thm_bayesian_belief_convergence`, `bayesianBelief_tendsto_zero_ae`, `bayesianBelief_tendsto_inv_card_ae` |
| Penalty matrix, Problem 1 (R-MPIS), & Assumption 2 (`main.tex:172, 189–208, 259`) | `IsPenaltyMatrix`, `HasUniquePenalties`, `classUtility`, `rmpisObjective`, `IsRmpisMinMaxOpt`, `IsRmpisMaxMinOpt`, `isRmpisMinMaxOpt_iff_isRmpisMaxMinOpt` |
| Definitions 2–3 & Remark 1 (`main.tex:216–231`) | `Monotone`, `globalSubmodularityRatio`, `remark_submodularityRatio` |
| Definitions 4–6 (`main.tex:233–253`) | `Optimization.invGenCurvature`, `Optimization.superadditivityRatio`, `Optimization.bipartiteSubadditivityRatio` |
| Lemma 1 (`main.tex:261–267`) | `minPenaltyGap`, `maxPenaltyGap`, `classSubmodBound`, `lma_approx_submod`, `lma_approx_submod_global` |
| Lemma 2 & Remark 2 (`main.tex:328–391`) | `lma_ratios_invGenCurvature`, `lma_ratios_superadditivity`, `lma_ratios_bipartite`, `remark_kappa`, `bipartiteSubadditivityRatio_classUtility_eq_one` |
| Proposition 1 (`main.tex:395–402`) | `prop_overall_invGenCurvature`, `prop_overall_superadditivity`, `prop_overall_bipartite`, `prop_overall_submodularityRatio` |
| Algorithm 1 & Theorem 2 (`main.tex:483–507`) | `IsRmpisAlg1Run`, `rmpisRobustGreedySet`, `thm_main_thm`, `thm_main_thm_opt`, `thm_main_thm_of_exact_mul`, `thm_main_thm_closed_form` |
| Problem 2 (M-RMPIS) (`main.tex:523–548`) | `totalPenalty`, `surrogateClassUtility`, `mrmpisObjective`, `IsMrmpisMinMaxOpt`, `IsMrmpisMaxMinOpt`, `isMrmpisMinMaxOpt_iff_isMrmpisMaxMinOpt` |
| Algorithm 2 (`main.tex:553–578`) | `IsAlg2Stage1Trace`, `IsAlg2Stage2Trace`, `IsMrmpisAlg2Run`, `IsMrmpisAlg2Run.isResilientGreedyRun`, `mrmpisRobustGreedySet` |
| Lemma 3 (`main.tex:581–605`) | `surrogateClassUtility_insert_sub`, `lma_surr`, `mrmpisObjective_submodular` |
| Definition 7 & Lemma 4 (`main.tex:606–656`) | `Optimization.submodularCurvature`, `eq_curvature_formula`, `repairedClassCurvBound`, `lma_surrogate_curvature` |
| Theorem 3, Note, & Remark 3 (`main.tex:658–673`) | `thm_surr_opt`, `thm_surr_opt_pos_curv`, `thm_surr_opt_repaired_curv`, `resilientBalanceFactor_bounds`, `counterexample_resilientBalanceFactor_note`, `remark_robust_submod_curv_one`, `remark_robust_submod_alg1_on_mrmpis` |

## Formalization Notes

This section records six mathematical statement discrepancies identified while formalizing Jayanth Bhargav, Shreyas Sundaram, and Mahsa Ghasemi, *"Robust Information Selection for Hypothesis Testing with Misclassification Penalties"*, `arXiv:2502.14738v2` (`main.tex`). For each item, both an explicit finite counterexample satisfying all standing and local assumptions of the preprint and the corresponding sharp repaired statement are proved in `namespace Papers.arxiv_2502_14738` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Lemma 1 (`main.tex:261–267`), Lemma 2(ii)–(iii) (`main.tex:328–334`), and Remark 2 (`main.tex:388–391`) — Lower Bounds vs. Exact Ratio Equalities

- **Compiled statement**: Under Definitions 3, 5, and 6 (`main.tex:220–254`), the submodularity ratio $\gamma_p$, superadditivity ratio $\check{\nu}_p \in [0, 1]$, and bipartite subadditivity ratio $\kappa_p \in [0, 1]$ of $f_{\theta_p} : 2^{\mathcal{D}} \to \mathbb{R}_{\ge 0}$ are defined as the **largest** scalars satisfying their respective set-function inequalities. Lemma 1 and Lemma 2(ii)–(iii) write exact equalities
  \[
    \gamma_p = \frac{\underline{\xi}_p}{\bar{\xi}_p}, \qquad
    \check{\nu}_p = \frac{1 - \max_{\theta_j \in \Theta} \xi_{pj}}{|\mathcal{D}|\bigl(1 - \min_{\theta_j \in \Theta} \xi_{pj}\bigr)}, \qquad
    \kappa_p = \frac{2\bigl(1 - \max_{\theta_j \in \Theta} \xi_{pj}\bigr)}{1 - \min_{\theta_j \in \Theta} \xi_{pj}},
  \]
  and Remark 2 adds the condition $1 - \min_{\theta_j \in \Theta} \xi_{pj} \ge 2(1 - \max_{\theta_j \in \Theta} \xi_{pj})$ so that the expression for $\kappa_p$ does not exceed $1$.
- **Discrepancy**: As noted in the proof discussion (`main.tex:368`), separately bounding numerators and denominators yields lower bounds rather than exact values for the supremal ratios $\gamma_p$, $\check{\nu}_p$, and $\kappa_p$. In addition, for every row-stochastic zero-diagonal penalty matrix (`IsPenaltyMatrix`), $f_{\theta_p}$ is subadditive ($f_{\theta_p}(A \cup B) \le f_{\theta_p}(A) + f_{\theta_p}(B)$ for all $A, B \subseteq \mathcal{D}$): either an off-diagonal maximizer of $\xi_{p,\cdot}$ on $F_{\theta_p}(A \cup B) = F_{\theta_p}(A) \cap F_{\theta_p}(B)$ already belongs to $F_{\theta_p}(A)$ and $F_{\theta_p}(B)$, or $F_{\theta_p}(A \cup B) = \{\theta_p\}$ while $\sum_{\theta_j \in \Theta} \xi_{pj} = 1 \ge \max_{j \in F_{\theta_p}(A)} \xi_{pj} + \max_{k \in F_{\theta_p}(B)} \xi_{pk}$ because $F_{\theta_p}(A) \cap F_{\theta_p}(B) = \{\theta_p\}$ forces any positive maximizers on $A$ and $B$ to be distinct hypotheses. Consequently, $\kappa_p = 1$ and $\kappa = 1$ hold unconditionally without Remark 2's penalty restriction.
- **Counterexamples (`MaxPenaltyRatios.lean`)**: On the 3-hypothesis (`Fin 3`), 2-sensor (`Fin 2`), binary-observation model `twoSensorObsModel` and unique-row-penalty matrix `threeHypPenaltyMatrix` (which also satisfies Remark 2's condition on every row):
  - `counterexample_lma_approx_submod_strict`: at $\theta_p = 1$, $\gamma_1 = 1 > 1/2 = \underline{\xi}_1 / \bar{\xi}_1$.
  - `counterexample_lma_ratios_strict`: at $\theta_p = 0$, $\check{\nu}_0 = 1 > 1/6$ and $\kappa_0 = 1 > 2/3$.
- **Repaired Lean declarations (`MaxPenaltyRatios.lean`)**: `lma_approx_submod`, `lma_approx_submod_global`, `lma_ratios_superadditivity`, `lma_ratios_bipartite` (clamped at $1$ via $\min(1, \cdot)$), `remark_kappa`, `classUtility_subadditive`, `bipartiteSubadditivityRatio_classUtility_eq_one`, and `bipartiteSubadditivityRatio_rmpisObjective_eq_one`. Because the oblivious-greedy approximation factor in Theorem 2 is monotone non-decreasing in $\gamma$, $\check{\nu}$, and $\kappa$, these lower bounds compose directly into the closed-form guarantee.

---

### 2. Lemma 2(i) (`main.tex:331, 336–368`) — Inverse Generalized Curvature and Zero-Marginal Base Sets

- **Compiled statement**: Lemma 2(i) claims that under Assumption 2, the inverse generalized curvature $\check{\alpha}_p$ of $f_{\theta_p}$ equals $1 - \underline{\xi}_p / \bar{\xi}_p$.
- **Discrepancy**: In `main.tex:354–360`, the proof argues that $f_{\theta_p}((S \setminus \{i\}) \cup V \cup \{i\}) - f_{\theta_p}((S \setminus \{i\}) \cup V) > 0$ implies $f_{\theta_p}(S) - f_{\theta_p}(S \setminus \{i\}) \ge \underline{\xi}_p > 0$. However, for the maximum-penalty utility $f_{\theta_p}(\mathcal{I}) = 1 - \max_{\theta_j \in F_{\theta_p}(\mathcal{I})} \xi_{pj}$, sensor $i$ can fail to eliminate the highest-penalty confusable hypothesis $\theta_{\max}$ on $S \setminus \{i\}$ (giving $f_{\theta_p}(S) - f_{\theta_p}(S \setminus \{i\}) = 0$) while eliminating a lower-penalty confusable hypothesis $\theta_{\mathrm{mid}}$ that becomes the maximizer on $(S \setminus \{i\}) \cup V$ once $V$ eliminates $\theta_{\max}$ (giving $f_{\theta_p}(S \cup V) - f_{\theta_p}((S \setminus \{i\}) \cup V) > 0$). On such triples $(S, V, i)$, the inverse generalized curvature ratio in the proof of Lemma 2(i) (`main.tex:340`) vanishes and forces $\check{\alpha}_p = 1$.
- **Counterexample (`MaxPenaltyRatios.lean`)**: `counterexample_lma_ratios_invGenCurvature` proves on `twoSensorObsModel` and `threeHypPenaltyMatrix` (satisfying Assumption 1, Assumption 2, and Remark 2's penalty condition) that $\check{\alpha}_0 = 1 > 1/2 = 1 - \underline{\xi}_0 / \bar{\xi}_0$.
- **Repaired Lean declaration (`MaxPenaltyRatios.lean`)**: `lma_ratios_invGenCurvature` proves the sharp upper bound $\check{\alpha}_p \le 1 - \underline{\xi}_p / \bar{\xi}_p$ under the active-marginal non-degeneracy hypothesis that whenever $f_{\theta_p}(S \cup V) > f_{\theta_p}((S \setminus \{i\}) \cup V)$ for $i \in S \setminus V$, one also has $f_{\theta_p}(S) > f_{\theta_p}(S \setminus \{i\})$.

---

### 3. Proposition 1 (`main.tex:395–402`) — Aggregate Ratio Bounds vs. Exact Equalities

- **Compiled statement**: Proposition 1 states that for $\Lambda(\mathcal{I}) = \sum_{\theta_p \in \Theta} f_{\theta_p}(\mathcal{I})$,
  \[
    \check{\alpha} = \max_{\theta_p \in \Theta} \check{\alpha}_p, \qquad
    \check{\nu} = \min_{\theta_p \in \Theta} \check{\nu}_p, \qquad
    \kappa = \min_{\theta_p \in \Theta} \kappa_p, \qquad
    \gamma = \min_{\theta_p \in \Theta} \gamma_p.
  \]
- **Discrepancy**: Summing the per-hypothesis inequalities over $\theta_p \in \Theta$ in `main.tex:421–475` establishes the one-sided bounds $\check{\alpha} \le \max_{\theta_p} \check{\alpha}_p$, $\check{\nu} \ge \min_{\theta_p} \check{\nu}_p$, $\kappa \ge \min_{\theta_p} \kappa_p$, and $\gamma \ge \min_{\theta_p} \gamma_p$. When distinct hypotheses $\theta_p \in \Theta$ achieve their worst-case marginal or subset ratios on different subsets of $\mathcal{D}$, cancellation across the sum makes the inequalities strict.
- **Counterexample (`MaxPenaltyRatios.lean`)**: `counterexample_prop_overall_ratios_strict` proves on `twoSensorObsModel` and `threeHypPenaltyMatrix` that $\check{\alpha}(\Lambda) = 0 < 1 = \max_{\theta_p} \check{\alpha}_p$, $\check{\nu}(\Lambda) = 9/13 > 3/5 = \min_{\theta_p} \check{\nu}_p$, and $\gamma(\Lambda) = 1 > 1/2 = \min_{\theta_p} \gamma_p$.
- **Repaired Lean declarations (`MaxPenaltyRatios.lean`)**: `prop_overall_invGenCurvature`, `prop_overall_superadditivity`, `prop_overall_bipartite`, `prop_overall_submodularityRatio`, and `prop_overall_globalSubmodularityRatio` (backed by the general finite-sum bounds in `PaperLib/Optimization/SubmodularityRatio/GeneralizedCurvature.lean`). All four inequalities point in the exact monotone directions required by Theorem 2.

---

### 4. Theorem 2 (`main.tex:501–507`) — Ceiling-Rounding Stage-Count Exponent and Closed Parameter Domain

- **Compiled statement**: Theorem 2 states that for $A = \lceil c K \rceil$ with $c \in (0, 1)$, $\beta > 1$ with $\lceil \beta A \rceil \le K$, and ratios $\gamma, \kappa, \check{\alpha}, \check{\nu} \in (0, 1)$, Algorithm 1 returns $\mathcal{I} \subseteq \mathcal{D}$ of size $K$ satisfying
  \[
    \Lambda(\mathcal{I} \setminus \mathcal{I}') \ge
    \frac{\kappa P \bigl(1 - e^{-\gamma \frac{1 - \beta c}{1 - c}}\bigr)}{1 + P \bigl(1 - e^{-\gamma \frac{1 - \beta c}{1 - c}}\bigr)}
    \Lambda(\mathcal{I}^* \setminus \mathcal{I}'^*).
  \]
- **Discrepancy**:
  1. In Theorem 1 of Bogunovic, Zhao, and Cevher (2018), Stage 2 runs $K - |S_0| = K - \lceil \beta A \rceil$ standard greedy iterations against residual budget $K - A$, producing the exponential factor $1 - \exp(-\gamma (K - \lceil \beta A \rceil)/(K - A))$. When $A = \lceil c K \rceil$ holds with strict ceiling rounding ($c K < A$, or $\beta A < \lceil \beta A \rceil$), the unrounded ratio $(1 - \beta c)/(1 - c)$ exceeds $(K - \lceil \beta A \rceil)/(K - A)$ — for example, when $\lceil \beta A \rceil = K$, Stage 2 takes zero greedy steps while $1 - \beta c$ can remain close to $1$.
  2. Restricting $\kappa \in (0, 1)$ would exclude every R-MPIS instance, since $\kappa(\Lambda, \mathcal{D}) = 1$ identically (`bipartiteSubadditivityRatio_rmpisObjective_eq_one`).
- **Counterexample (`MaxPenaltyGreedy.lean`)**: `counterexample_thm_main_thm_ceil_exponent` constructs a 12-hypothesis (`Fin 12`), 17-sensor (`Fin 17`) `ObservationModel` and unique-row-penalty `IsPenaltyMatrix` with $K = 9$, $A = 1$, $\beta = 17/2 \in (1, K/A)$, $\lceil \beta A \rceil = 9 \le K$, $c = 1/1000 \in (0, 1)$, $A = \lceil c K \rceil$, and $\gamma = 1$, on which the unrounded display bound strictly exceeds $\Lambda(\mathcal{I} \setminus \mathcal{I}')$ against a global R-MPIS optimizer $(\mathcal{I}^*, \mathcal{I}'^*)$.
- **Repaired Lean declarations (`MaxPenaltyGreedy.lean`)**: `thm_main_thm`, `thm_main_thm_globalSubmodularityRatio`, `thm_main_thm_worstCase`, `thm_main_thm_opt`, and `thm_main_thm_closed_form` prove the guarantee over the full `[0, 1]` ratio domain using the exact stage-count exponent $-\gamma (K - \lceil \beta A \rceil)/(K - A)$, and `thm_main_thm_of_exact_mul` recovers the display exponent $-\gamma (1 - \beta c)/(1 - c)$ whenever $A = c K$ and $\lceil \beta A \rceil = \beta A$ without rounding slack.

---

### 5. Lemma 4 (Equations (48)–(52), `main.tex:616–656`) — Surrogate Curvature Formula and Aggregate Bound

- **Compiled statement**: Lemma 4 states that for the total-penalty surrogate $g_{\theta_p}(\mathcal{I}) = 1 - \sum_{\theta_i \in F_{\theta_p}(\mathcal{I})} \xi_{pi}$ and $\Gamma(\mathcal{I}) = \sum_{\theta_p \in \Theta} g_{\theta_p}(\mathcal{I})$, one has $c_\Gamma = \max_{\theta_p \in \Theta} c_{gp}$ (Equation (48)) where (Equation (49))
  \[
    c_{gp} =
    \begin{cases}
      1 & \text{if } g_{\theta_p}(\mathcal{D}) = g_{\theta_p}(\mathcal{D} \setminus \{i\}) \text{ for some } i \in \mathcal{D}, \\
      1 - \dfrac{\min_{\theta_i, \theta_j \in \Theta} \lvert \xi_{pi} - \xi_{pj} \rvert}{\max_{\theta_j \in \Theta} \xi_{pj}} & \text{otherwise.}
    \end{cases}
  \]
- **Discrepancy**:
  1. In Equation (49), omitting $\theta_i \ne \theta_j$ makes $\min_{\theta_i, \theta_j \in \Theta} \lvert \xi_{pi} - \xi_{pj} \rvert = 0$ (evaluated at $\theta_i = \theta_j$), collapsing the second branch to $1$.
  2. Even with $\theta_i \ne \theta_j$, Equations (50)–(52) in the proof (`main.tex:638–652`) substitute the maximum-penalty R-MPIS differences $\max_{\theta_j \in F_{\theta_p}(\cdot)} \xi_{pj}$ in place of the total-penalty surrogate $g_{\theta_p}$. For $g_{\theta_p}$, the singleton utility $g_{\theta_p}(\{e\}) = \sum_{\theta_i \notin F_{\theta_p}(\{e\})} \xi_{pi}$ can exceed $\max_{\theta_j \in \Theta} \xi_{pj}$ (up to the unit row sum $1$), so dividing by $\max_{\theta_j \in \Theta} \xi_{pj}$ can yield a value **strictly smaller** than the true curvature $c_{gp}$ — the opposite direction of what is needed for the monotone decreasing curvature factor in Theorem 3. Moreover, when $g_{\theta_p}(\mathcal{D}) > g_{\theta_p}(\mathcal{D} \setminus \{e\})$, the marginal numerator $g_{\theta_p}(\mathcal{D}) - g_{\theta_p}(\mathcal{D} \setminus \{e\}) = \sum_{\theta_j \in F_{\theta_p}(\mathcal{D} \setminus \{e\}) \setminus F_{\theta_p}(\mathcal{D})} \xi_{pj}$ is bounded below by $\min_{\theta_j \ne \theta_p} \xi_{pj} \ge \min_{\theta_i \ne \theta_j} \lvert \xi_{pi} - \xi_{pj} \rvert$, while $g_{\theta_p}(\{e\}) \le 1$. (Inactive sources with $g_{\theta_p}(\{i\}) = 0$ also satisfy $g_{\theta_p}(\mathcal{D}) = g_{\theta_p}(\mathcal{D} \setminus \{i\})$ without contributing to active curvature.)
  3. As in Proposition 1(i), summing over $\theta_p \in \Theta$ in Equation (48) yields the upper bound $c_\Gamma \le \max_{\theta_p \in \Theta} c_{gp}$ rather than equality.
- **Counterexamples (`SurrogateCurvature.lean`)**:
  - `counterexample_lma_cgp_formula`: constructs a 4-hypothesis (`Fin 4`), 2-sensor (`Fin 2`) instance satisfying `IsPenaltyMatrix`, `HasUniquePenalties`, $g_0(\{e\}) \ne 0$ for all $e \in \mathcal{D}$, and $g_0(\mathcal{D}) \ne g_0(\mathcal{D} \setminus \{i\})$ for all $i \in \mathcal{D}$, on which the true curvature is $c_{g_0} = 5/6$, the un-guarded formula evaluates to $1 \ne 5/6$, and the distinct-pair formula $1 - \min_{\theta_i \ne \theta_j} \lvert \xi_{0i} - \xi_{0j} \rvert / \max_{\theta_j} \xi_{0j}$ evaluates to $4/5 < 5/6$.
  - `counterexample_lma_cGamma_strict`: constructs a 3-hypothesis (`Fin 3`), 2-sensor (`Fin 2`) instance satisfying `IsPenaltyMatrix`, `HasUniquePenalties`, and nonzero singleton utilities, on which $c_\Gamma(\mathcal{D}) = 3/5 < 1 = \max_{\theta_p \in \Theta} c_{gp}(\mathcal{D})$.
- **Repaired Lean declarations (`SurrogateCurvature.lean`, `SurrogateGreedy.lean`)**: `repairedClassCurvBound`, `submodularCurvature_surrogateClassUtility_le_one_sub_minOffDiagPenalty`, `submodularCurvature_surrogateClassUtility_le_one_sub_minPairwisePenaltyDiff`, and `lma_surrogate_curvature` establish $c_{gp} \le 1 - \min_{\theta_j \ne \theta_p} \xi_{pj} \le 1 - \min_{\theta_i \ne \theta_j} \lvert \xi_{pi} - \xi_{pj} \rvert$ on non-redundant instances and $c_\Gamma \le \max_{\theta_p \in \Theta} c_{gp}$, composing via `Optimization.resilientGreedyFactor_anti` into the closed-form M-RMPIS guarantee `thm_surr_opt_repaired_curv`.

---

### 6. Note on $h(K, A)$ (`main.tex:668`) — Minimum Value and Monotonicity Intervals

- **Compiled statement**: Following Theorem 3 (`main.tex:658, 668`), the Note defines $h(K, A) = \max[1/(1 + A), 1/(K - A)]$ and asserts: *"The minimum value of $h(K, A)$ is $2/(K + 2)$ (which occurs at $A = K/2$) and the maximum value is $1$. For a fixed $K$, $h(K, A)$ is decreasing with respect to $A$ in the interval $0 \le A \le K/2$ and increasing with respect to $A$ in the interval $K/2 + 1 \le A < K$."*
- **Discrepancy**: Because $(1 + A) + (K - A) = K + 1$, one has $\min(1 + A, K - A) \le (K + 1)/2$ and hence
  \[
    h(K, A) = \max\!\left(\frac{1}{1 + A},\, \frac{1}{K - A}\right) \ge \frac{2}{K + 1} > \frac{2}{K + 2}
  \]
  for every $0 \le A < K$ (which matches Tzoumas, Jadbabaie, and Pappas 2018, where the balanced term $\max(1/(1+A), 1/(K-A))$ satisfies $h(K, A) \ge 2/(K+1)$ rather than $2/(K+2)$). At the midpoint $A = (K - 1)/2$, $1 + A = K - A = (K + 1)/2$; thus for even $K = 2r$ at $A = K/2 = r$, $h(2r, r) = 1/r > 2/(2r + 2)$ and $h(2r, r - 1) = 1/r = h(2r, r)$ (so $h$ is non-strictly decreasing rather than strictly decreasing on $0 \le A \le K/2$), while for odd $K = 2r + 1$ the integer turning point occurs at $(K - 1)/2 = r$ so $h$ is already increasing from $A = r = (K - 1)/2$ to $A = r + 1$.
- **Counterexample (`SurrogateGreedy.lean`)**: `counterexample_resilientBalanceFactor_note` proves:
  - at $(K, A) = (4, 2)$ ($A = K/2$), $2 / (4 + 2) = 1/3 < 1/2 = h(4, 2)$;
  - at $(K, A) = (4, 1)$ vs. $(4, 2)$, $h(4, 1) = 1/2 = h(4, 2)$ (not strictly decreasing on $0 \le A \le K/2$);
  - at odd $K = 5$, $h(5, 2) = 1/3 < 1/2 = h(5, 3)$ (increasing from $(K - 1)/2 = 2 < K/2 + 1$).
- **Repaired Lean declarations (`SurrogateGreedy.lean`)**: `resilientBalanceFactor_bounds`, `resilientBalanceFactor_zero`, `resilientBalanceFactor_sub_one`, `two_div_add_two_lt_resilientBalanceFactor` ($2/(K+2) < 2/(K+1) \le h(K, A)$ for all $A < K$), `resilientBalanceFactor_anti_of_two_mul_le` (non-increasing on $0 \le A_1 \le A_2 \le K/2$), and `resilientBalanceFactor_mono_of_le_two_mul_add_one` (non-decreasing on $(K - 1)/2 \le A_1 \le A_2 < K$).
