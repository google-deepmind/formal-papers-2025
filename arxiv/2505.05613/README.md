# Optimal Regret of Bernoulli Bandits under Global Differential Privacy

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of **Achraf Azize, Yulian Wu, Junya Honda, Francesco Orabona, Shinji Ito, and Debabrota Basu**, *Optimal Regret of Bernoulli Bandits under Global Differential Privacy* (`arXiv:2505.05613v1`).

## Source & Attribution

- **Title**: *Optimal Regret of Bernoulli Bandits under Global Differential Privacy*
- **Author(s)**: Achraf Azize, Yulian Wu, Junya Honda, Francesco Orabona, Shinji Ito, Debabrota Basu
- **Copyright**: Copyright © 2025 Achraf Azize, Yulian Wu, Junya Honda, Francesco Orabona, Shinji Ito, Debabrota Basu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.05613 (`arXiv:2505.05613v1`); arXiv stat.ML (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Axioms**: Every theorem and lemma is proved `sorry`-free under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound` only; zero custom axioms).
- **Namespace & Entrypoint**: All declarations live inside `namespace Papers.arxiv_2505_05613` and are publicly exported through [`Papers/arxiv_2505_05613.lean`](Papers/arxiv_2505_05613/).
- **Canonical Upstream Carriers**: Statements are formulated directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` types:
  - Bernoulli distributions `Ber((1 : ℝ), 0, p)` and Laplace measures `TauCeti.Probability.laplaceMeasure` (`TauCeti.Probability.Distributions.{Bernoulli,Laplace}.Basic`),
  - Binary and general Kullback–Leibler divergences `InformationTheory.binaryKLDiv` and `InformationTheory.klDiv` (`PaperLib.Statistics.Sequential.InformationBound`, `Mathlib.InformationTheory.KullbackLeibler.Basic`),
  - Differential privacy predicates and kernels `InformationTheory.IsPureDP`, `InformationTheory.IsApproxDP`, `InformationTheory.IsDifferentiallyPrivate`, `InformationTheory.IsDiscreteMarkovKernel`, `InformationTheory.AdjacentDatasets`, and product Laplace measures `InformationTheory.laplacePiMeasure` (`PaperLib.InformationTheory.DifferentialPrivacy.{Defs,Basic,GroupPrivacy,LaplaceMechanism,Replicability}`),
  - Total variation distance `MeasureTheory.Measure.tvDist`, maximal couplings `ProbabilityTheory.IsMaximalCoupling`, and sub-Gaussian MGFs `ProbabilityTheory.HasSubgaussianMGF` (`Mathlib.MeasureTheory.Measure.TotalVariation.Defs`, `PaperLib.Probability.Coupling.MaximalCoupling`, `Mathlib.Probability.Moments.SubGaussian`).
- **Mathematical Coverage**: Covers every compiled mathematical definition, algorithm, lemma, proposition, theorem, corollary, and remark in `main.tex` (`arXiv:2505.05613v1`), Sections 1–4 and Appendices B–F and H, with the omitted $\mu^\star(\nu) < 1$ hypothesis in Theorem 5 and the $\delta = 0$ / geometric $\delta$-slack condition in Proposition 28 repaired and accompanied by machine-checked counterexamples (`exists_consistent_dp_policy_regret_zero_at_optimalMean_eq_one` for Theorem 5, and `exists_approxDP_not_pure_group_privacy_bound` / `exists_differentiallyPrivate_not_pure_group_privacy_bound` for Proposition 28; Theorems 9, 25, and 26 already assume $\mu^\star(\nu) < 1$ in the source). Empirical simulation figures in Section 5 (`sections/experiments.tex`) and Appendix G (`appendix/extended_exp.tex`) are non-theorem experimental benchmarks and are outside the mathematical scope; uncompiled draft blocks inside `\begin{comment}...\end{comment}` are excluded.
- **Source Discrepancies**: Two statement-level omissions (Theorem 5 in `sections/lower_bound.tex`, lines 4–17; Proposition 28 in `appendix/usefull_lemmas.tex`, lines 8–13) and four discrepancies in intermediate proof steps of compiled `appendix/ub_proof.tex` (`arXiv:2505.05613v1`, lines 252–302, 376–400, 505–506, 603, and 770) are repaired in the formalization and accompanied by machine-checked counterexamples on genuine carriers and sharp repairs in [`LowerBound.lean`](Papers/arxiv_2505_05613/LowerBound.lean), [`AdaptivePrivacy.lean`](Papers/arxiv_2505_05613/AdaptivePrivacy.lean), [`Errata.lean`](Papers/arxiv_2505_05613/Errata.lean), and [Formalization Notes](#formalization-notes).

## Module Overview

| Module | Role |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2505_05613/Defs.lean) | Sequential bandit policies `BanditPolicy`, `BernoulliBandit`, interaction distributions, expected pull counts, `regret`, `IsConsistentPolicySeq`, `bernoulliKLInf`, `viewMechanism`, `tableMechanism`, `IsTableDP`/`IsViewDP`, deterministic randomized-policy representations (`DeterministicPolicy`, `BanditPolicy.ofRandomized`, `runStack`). |
| [`TransportDivergence.lean`](Papers/arxiv_2505_05613/TransportDivergence.lean) | Private Bernoulli KL divergence `bernoulliKL`, private transport divergence `privateTransportDiv` ($d_\epsilon$), distribution-class divergences `classTransportDiv` and `classInfTransportDiv` ($d_{\epsilon,\inf}$), explicit piecewise solution (Lemma 22), convexity/monotonicity, small-$\epsilon$ expansion $d_\epsilon(\mu,\mu')/\epsilon \to \lvert\mu-\mu'\rvert$, tilted MGF identities, and unit-interval clipping `unitClip`. |
| [`AdaptivePrivacy.lean`](Papers/arxiv_2505_05613/AdaptivePrivacy.lean) | Adaptive continual release adversaries `RewardFeedingAdversary`, tree reward inputs `RewardTree`, adaptive continual pure/approximate DP and zCDP, equivalence of Table DP, View DP, Tree DP, and Adaptive Continual Pure DP (Proposition 4, Remarks 12–13, Reduction, Proposition 14), plus post-processing, group privacy (with $\delta = 0$ and geometric $\delta$-slack counterexamples and repairs for Proposition 28), simple/parallel composition, and Laplace continual release (Propositions 27–29, Lemma 30, Theorem 31). |
| [`TransportCalculus.lean`](Papers/arxiv_2505_05613/TransportCalculus.lean) | First- and second-argument derivatives of $d_\epsilon(\mu, \mu')$ (Lemmas 23–24), strict monotonicity and Lipschitz bounds, and the DP-KLUCB index `klucbScore` with compactness, attainability, measurability, and threshold equivalences. |
| [`Concentration.lean`](Papers/arxiv_2505_05613/Concentration.lean) | Bernoulli KL Chernoff bounds (Lemma 32), asymptotic maximal Hoeffding inequality (Lemma 33), cumulative Laplace tail bounds (Lemma 18), finite-sample convolution concentration for private sums (Lemma 19), and uniform/stream private-mean concentration bounds (Proposition 7, Corollary 20). |
| [`LowerBound.lean`](Papers/arxiv_2505_05613/LowerBound.lean) | Maximal coupling and double-change-of-environment lemmas (Definition 6, Lemmas 15–17), asymptotic instance-dependent and class-infimum regret lower bounds under View DP, Table DP, and Adaptive Continual Pure DP (Theorem 5, with explicit $\mu^\star(\nu) < 1$ hypothesis), and the $\mu^\star = 1$ boundary counterexample. |
| [`Algorithms.lean`](Papers/arxiv_2505_05613/Algorithms.lean) | Geometric batch schedules `geomBatchSize`, batched state transitions `BatchState`, DP-KLUCB (`dpKLUCBPolicy`) and DP-IMED (`dpIMEDPolicy`) (Algorithm 1), and their $\epsilon$-View DP, $\epsilon$-Table DP, and $\epsilon$-Adaptive Continual Pure DP guarantees (Proposition 8, Lemma 21). |
| [`UpperBoundCommon.lean`](Papers/arxiv_2505_05613/UpperBoundCommon.lean) | Infinite reward-and-noise probability space `BanditStreamSpace` (`banditStreamMeasure`), measurability and pushforward bridges from finite-horizon stacked policies, geometric batch-epoch counting bounds, strict gap lemma for $d_\epsilon(u, \mu^\star - \delta)$, and pre-/post-convergence stream expectations. |
| [`UpperBound.lean`](Papers/arxiv_2505_05613/UpperBound.lean) | Deterministic batched branch dichotomies for DP-IMED and DP-KLUCB, parametric and asymptotic $O(\log T)$ regret upper bounds in `limsup`, $o(\log T)$, and `classInfTransportDiv` forms (Theorems 9, 25, and 26), consistency on $\{\nu : \mu^\star(\nu) < 1\}$, and a joint non-vacuity and near-optimality witness (`exists_optimal_dpBanditPolicies_witness`). |
| [`Errata.lean`](Papers/arxiv_2505_05613/Errata.lean) | Machine-checked counterexamples on genuine carriers and sharp repaired theorems for the four intermediate proof discrepancies in compiled `appendix/ub_proof.tex`. |

## Source-to-Lean Correspondence

| Compiled Source Item (`arXiv:2505.05613v1`) | Source Location | Lean Declaration(s) in `Papers.arxiv_2505_05613` |
| :--- | :--- | :--- |
| **Definition 1** (Policy, interaction, regret, consistency) | `sections/background.tex` (`def:pol`) | `BanditPolicy`, `BernoulliBandit`, `bernoulliInteractionDist`, `expectedPulls`, `regret`, `IsConsistentPolicySeq`, `bernoulliKLInf` (`Defs.lean`) |
| **Definition 2** ($\epsilon$-DP) | `sections/background.tex` (`Def_DP`) | `InformationTheory.IsPureDP` (`PaperLib`), `IsTableDPOn`, `IsViewDPOn` (`Defs.lean`) |
| **Definition 3** (Table DP and View DP) | `sections/background.tex` (`def:table_view_dp`) | `viewMechanism`, `tableMechanism`, `IsTableDP`, `IsViewDP`, `IsTableDPOn`, `IsViewDPOn` (`Defs.lean`) |
| **Proposition 4** ($\epsilon$-global DP equivalence) | `sections/background.tex` (`prop:tab_view`) | `isTableDPOn_iff_isViewDPOn`, `isTableDP_iff_isViewDP` (`Defs.lean`) |
| **Theorem 5** (Regret lower bound under $\epsilon$-global DP) | `sections/lower_bound.tex` (`thm:low_bound`) | `regret_lower_bound_viewDPOn`, `regret_lower_bound_viewDP`, `regret_lower_bound_tableDP`, `regret_lower_bound_adaptiveContinualPureDP`, `regret_lower_bound_classInfTransportDiv`, `exists_consistent_dp_policy_regret_zero_at_optimalMean_eq_one` (`LowerBound.lean`) |
| **Definition 6** (Maximal couplings) | `sections/lower_bound.tex` (`def:max_coup`) | `ProbabilityTheory.IsMaximalCoupling`, `ProbabilityTheory.dobrushinCoupling` (`PaperLib`), `coupledStackPMF` (`LowerBound.lean`) |
| **Proposition 7** (Concentration bound of private mean) | `sections/upper_bound.tex` (`prop:conc`) | `exists_uniform_privateMean_concentration`, `exists_privateMean_concentration`, `exists_stream_privateMean_concentration` (`Concentration.lean`) |
| **Algorithm 1** (DP-KLUCB and DP-IMED) | `sections/upper_bound.tex` (`alg_DP`) | `geomBatchSize`, `klucbArmScore`, `imedArmScore`, `dpKLUCBPolicy`, `dpIMEDPolicy` (`Algorithms.lean`) |
| **Proposition 8** (Privacy analysis of DP-KLUCB and DP-IMED) | `sections/upper_bound.tex` (`prop:priv`) | `isViewDPOn_dpKLUCBPolicy`, `isTableDPOn_dpKLUCBPolicy`, `isAdaptiveContinualPureDPOn_dpKLUCBPolicy`, `isViewDPOn_dpIMEDPolicy`, `isTableDPOn_dpIMEDPolicy`, `isAdaptiveContinualPureDPOn_dpIMEDPolicy` (`Algorithms.lean`) |
| **Theorem 9** (Regret upper bound of DP-IMED and DP-KLUCB) | `sections/upper_bound.tex` (`thm:upp_bound`) | `regret_upper_bound_dpIMED_and_dpKLUCB`, `isConsistentPolicySeq_dpIMEDPolicy`, `isConsistentPolicySeq_dpKLUCBPolicy` (`UpperBound.lean`) |
| **Definition 10** (Reward-feeding adversary) | `appendix/interactive_dp_def.tex` | `RewardFeedingAdversary`, `advLeftRewards`, `advRightRewards`, `advViewLeft`, `advViewRight` (`AdaptivePrivacy.lean`) |
| **Definition 11** (DP in the adaptive continual release model) | `appendix/interactive_dp_def.tex` (`def:adap_cont_dp`) | `IsAdaptiveContinualApproxDP`, `IsAdaptiveContinualPureDP`, `IsAdaptiveContinualApproxDPOn`, `IsAdaptiveContinualPureDPOn`, `IsAdaptiveContinualZCDP` (`AdaptivePrivacy.lean`) |
| **Remark 12** (Expanding the view of the adversary) | `appendix/interactive_dp_def.tex` (`rem:int_cont`) | `advViewLeft_eq_viewMechanism`, `advViewRight_eq_viewMechanism`, `isAdaptiveContinualPureDP_iff_pointwise` (`AdaptivePrivacy.lean`) |
| **Remark 13** (Reward-feeding adversary as a tree reward input) | `appendix/interactive_dp_def.tex` (`rem:tree_input`) | `RewardTree`, `treeView`, `AdjacentRewardTrees`, `IsTreeApproxDP`, `IsTreePureDP`, `isAdaptiveContinualApproxDP_iff_isTreeApproxDP`, `isAdaptiveContinualPureDP_iff_isTreePureDP` (`AdaptivePrivacy.lean`) |
| **Reduction** (Reducing Table DP to a reward-feeding adversary) | `appendix/interactive_dp_def.tex` (`red:table_to_adv`) | `tableToAdversary`, `advViewLeft_tableToAdversary`, `advViewRight_tableToAdversary`, `sum_advView_tableToAdversary` (`AdaptivePrivacy.lean`) |
| **Proposition 14** (Adaptive continual release, View DP, and Table DP) | `appendix/interactive_dp_def.tex` (`prop:adap_table_view`) | `IsAdaptiveContinualApproxDP.isApproxDP_tableMechanism`, `IsAdaptiveContinualZCDP.isDiscreteZCDP_tableMechanism`, `isAdaptiveContinualPureDPOn_iff_isTableDPOn`, `isAdaptiveContinualPureDPOn_iff_isViewDPOn`, `isAdaptiveContinualPureDP_iff_isTableDP`, `isAdaptiveContinualPureDP_iff_isViewDP` (`AdaptivePrivacy.lean`) |
| **Lemma 15** (Double change of environment on $\Omega \cap L \cap A$) | `appendix/lb_proof.tex` (`lem:doub_env`) | `doubleChange_event_bound`, `doubleChange_consistency_bound` (`LowerBound.lean`) |
| **Lemma 16** (Controlling $\mathbb{P}_{\gamma\pi}(\Omega \cap L \cap A^c)$) | `appendix/lb_proof.tex` (`lem:p_omega_L_A_c`) | `tendsto_coupled_omega_inter_L_inter_A_compl` (`LowerBound.lean`) |
| **Lemma 17** (Controlling $\mathbb{P}_{\gamma\pi}(\Omega \cap L^c)$) | `appendix/lb_proof.tex` (`lem:p_omega_L_c`) | `tendsto_coupled_omega_inter_L_compl` (`LowerBound.lean`) |
| **Lemma 18** (Tail bound of cumulative Laplacian noise) | `appendix/conc_proof.tex` (`lem:TailCumLap`) | `laplaceTailExponent`, `measureReal_sum_laplace_ge_le`, `measureReal_sum_pi_laplace_ge_le` (`Concentration.lean`) |
| **Lemma 19** (Concentration bound of private summation) | `appendix/conc_proof.tex` | `measureReal_privateSum_ge_le_exp_mul`, `measureReal_privateSum_le_le_exp_mul`, `measureReal_privateSum_ge_le`, `measureReal_privateSum_le_le` (`Concentration.lean`) |
| **Corollary 20** (Concentration bound of private mean) | `appendix/conc_proof.tex` (`corol`) | `exists_uniform_privateMean_concentration`, `exists_privateMean_concentration` (`Concentration.lean`) |
| **Lemma 21** (Continual release of noisy rewards) | `appendix/privacy_analysis.tex` (`lem:priv`) | `PhasePartition`, `noisyPartialSumMechanism`, `cumulativeSumMap`, `continualReleaseMechanism`, `isDifferentiallyPrivate_continualReleaseMechanism` (`AdaptivePrivacy.lean`) |
| **Lemma 22** (Explicit solution of $d_\epsilon$) | `appendix/ub_proof.tex` | `lowPrivacyThreshold`, `highPrivacyThreshold`, `privateTransportDiv_eq_of_le`, `privateTransportDiv_eq_of_ge`, `privateTransportDiv_eq_piecewise` (`TransportDivergence.lean`) |
| **Lemma 23** (First-argument derivative of $d_\epsilon$) | `appendix/ub_proof.tex` (`lem_deriv_first`) | `privateTransportDivDerivFirst`, `hasDerivAt_privateTransportDiv_first`, `privateTransportDivDerivFirst_bounds_of_le`, `privateTransportDivDerivFirst_bounds_of_ge`, `abs_privateTransportDivDerivFirst_le` (`TransportCalculus.lean`) |
| **Lemma 24** (Second-argument derivative of $d_\epsilon$) | `appendix/ub_proof.tex` (`lem_deriv_second`) | `privateTransportDivDerivSecond`, `hasDerivAt_privateTransportDiv_second`, `privateTransportDivDerivSecond_nonneg`, `privateTransportDivDerivSecond_le`, `privateTransportDiv_sub_div_le` (`TransportCalculus.lean`) |
| **Theorem 25** (Regret upper bound of DP-IMED) | `appendix/ub_proof.tex` (`thm:dp_imed` / `thm:regretUpper`) | `regret_upper_bound_dpIMED_parametric`, `regret_upper_bound_dpIMED_limsup`, `regret_upper_bound_dpIMED_o_log`, `regret_upper_bound_dpIMED_classInfTransportDiv` (`UpperBound.lean`) |
| **Theorem 26** (Regret upper bound of DP-KLUCB) | `appendix/ub_proof.tex` (`thm:regretUpper_klucb`) | `regret_upper_bound_dpKLUCB_parametric`, `regret_upper_bound_dpKLUCB_limsup`, `regret_upper_bound_dpKLUCB_o_log`, `regret_upper_bound_dpKLUCB_classInfTransportDiv` (`UpperBound.lean`) |
| **Proposition 27** (Post-processing) | `appendix/usefull_lemmas.tex` (`prp:post_proc`) | `IsPureDP.postProcess`, `IsApproxDP.postProcess`, `IsDifferentiallyPrivate.postProcess_map` (`AdaptivePrivacy.lean`) |
| **Proposition 28** (Group privacy) | `appendix/usefull_lemmas.tex` (`prp:grp_priv`) | `IsPureDP.group_privacy_hammingDist`, `IsApproxDP.group_privacy_hammingDist`, `IsDifferentiallyPrivate.group_privacy_hammingDist_approx`, `exists_approxDP_not_pure_group_privacy_bound`, `exists_differentiallyPrivate_not_pure_group_privacy_bound` (`AdaptivePrivacy.lean`) |
| **Proposition 29** (Simple composition) | `appendix/usefull_lemmas.tex` (`prp:compo`) | `IsPureDP.piKernel_simpleComposition`, `IsApproxDP.piKernel_simpleComposition`, `IsZCDP.simpleComposition` (`AdaptivePrivacy.lean`) |
| **Lemma 30** (Parallel composition) | `appendix/usefull_lemmas.tex` (`lem:paral_compo`) | `IsPureDP.piKernel_parallel`, `IsApproxDP.piKernel_parallel`, `IsZCDP.parallelComposition_of_le`, `IsZCDP.parallelComposition_sup`, `IsZCDP.parallelComposition` (`AdaptivePrivacy.lean`) |
| **Theorem 31** (The Laplace mechanism) | `appendix/usefull_lemmas.tex` (`thm:laplace`) | `laplaceMechanism`, `isDifferentiallyPrivate_laplaceMechanism_of_l1Sensitivity` (`AdaptivePrivacy.lean`) |
| **Lemma 32** (Chernoff tail bound via KL divergence) | `appendix/usefull_lemmas.tex` (`lem:ChernoffKL`) | `measureReal_sum_bernoulli_ge_le`, `measureReal_sum_bernoulli_le_le` (`Concentration.lean`) |
| **Lemma 33** (Asymptotic maximal Hoeffding inequality) | `appendix/usefull_lemmas.tex` (`lem:asum_hoeff`) | `measureReal_exists_sum_range_gt_le`, `tendsto_measureReal_max_sum_div_le_one` (`Concentration.lean`) |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2505_05613'
lake exe axioms --module 'Papers.arxiv_2505_05613'
```

## Formalization Notes

This document records six mathematical discrepancies identified in the compiled LaTeX source of **Achraf Azize, Yulian Wu, Junya Honda, Francesco Orabona, Shinji Ito, and Debabrota Basu**, *Optimal Regret of Bernoulli Bandits under Global Differential Privacy* (`arXiv:2505.05613v1`) — two statement-level omissions (in Theorem 5 and Proposition 28) and four intermediate proof-step discrepancies (in `appendix/ub_proof.tex`) — together with machine-checked Lean 4 counterexamples (on genuine carriers satisfying every standing and local assumption of the paper) and sharp repaired statements formalized in [`LowerBound.lean`](Papers/arxiv_2505_05613/LowerBound.lean), [`AdaptivePrivacy.lean`](Papers/arxiv_2505_05613/AdaptivePrivacy.lean), and [`Errata.lean`](Papers/arxiv_2505_05613/Errata.lean).

The main theorems of the paper hold once Theorem 5 includes the hypothesis $\mu^\star(\nu) < 1$, Proposition 28 restricts to $\delta = 0$ or includes the geometric $\delta$-slack, and the four intermediate steps in `appendix/ub_proof.tex` are repaired as detailed below.

---

### 1. Omitted $\mu^\star(\nu) < 1$ Hypothesis in the Regret Lower Bound (`sections/lower_bound.tex`, lines 4–17, Theorem 5)

### Source Statement (`arXiv:2505.05613v1`)
Theorem 5 (`sections/lower_bound.tex`, lines 4–17) states that for every $\epsilon$-global DP consistent policy $\pi$ over the class of Bernoulli bandits $\nu$,
$$\liminf_{T \to \infty} \frac{\mathrm{Reg}_T(\pi, \nu)}{\log T} \ge \sum_{a : \Delta_a > 0} \frac{\Delta_a}{\mathrm{d}_\epsilon(\mu_a, \mu^\star)},$$
where $\mathrm{d}_\epsilon(x, y) := \inf_{z \in [x \wedge y, x \vee y]} \{\epsilon \lvert z - x \rvert + \mathrm{kl}(z, y)\}$ for $x \in \mathbb{R}$, $y \in [0, 1]$, without assuming $\mu^\star(\nu) < 1$. (By contrast, Theorems 9, 25, and 26 explicitly assume $\mu^\star(\nu) < 1$.)

### Discrepancy and Counterexample
When $\mu^\star(\nu) = 1$ and $\mu_a < 1$, $\mathrm{kl}(z, 1) = +\infty$ for $z < 1$ and $\mathrm{kl}(1, 1) = 0$, so Eq. `\eqref{eq:d_eps}` evaluates to
$$\mathrm{d}_\epsilon(\mu_a, 1) = \epsilon (1 - \mu_a) = \epsilon \Delta_a > 0,$$
making the right-hand side of Theorem 5 equal to $\lvert\{a : \Delta_a > 0\}\rvert / \epsilon > 0$. On the $2$-armed Bernoulli bandit $\nu = (1, 0)$ ($\mu_0 = 1$, $\mu_1 = 0$, $\mu^\star(\nu) = 1$, $\Delta_1 = 1$), the right-hand side equals $1/\epsilon > 0$. Yet the deterministic-exploration lock-in policy (`boundaryCounterexamplePolicy` in [`LowerBound.lean`](Papers/arxiv_2505_05613/LowerBound.lean)), which explores each arm up to $M_T = \min(\lfloor T/2 \rfloor, \lceil (\log T)^2 \rceil)$ rounds and locks onto arm $0$ whenever its noisy reward sum exceeds $M_T - \frac{2}{\epsilon}\log T$, satisfies pure $\epsilon$-View DP (`isViewDP_boundaryCounterexamplePolicy`), Table DP, and Adaptive Continual Pure DP, is consistent over *all* $2$-armed Bernoulli bandits (`isConsistentPolicySeq_boundaryCounterexamplePolicy`), and satisfies $\mathrm{Reg}_T(\pi, (1, 0)) \le \frac{1}{2T}$, hence
$$\lim_{T \to \infty} \frac{\mathrm{Reg}_T(\pi, (1, 0))}{\log T} = 0 < \frac{1}{\epsilon}.$$
(In the proof in `appendix/lb_proof.tex`, Lemma 15 applies a double change of measure to an alternative bandit $\nu''$ with $\mu_i'' > \mu^\star(\nu)$, which requires $\mu^\star(\nu) < 1$ so that $(\mu^\star(\nu), 1)$ is nonempty.)

Verified in [`LowerBound.lean`](Papers/arxiv_2505_05613/LowerBound.lean) (`exists_consistent_dp_policy_regret_zero_at_optimalMean_eq_one`):
```lean
theorem exists_consistent_dp_policy_regret_zero_at_optimalMean_eq_one {ε : ℝ} (hε : 0 < ε) :
    let ν : BernoulliBandit 2 :=
      ⟨fun a ↦ if a = 0 then 1 else 0, fun a ↦ by fin_cases a <;> norm_num⟩
    optimalMean ν = 1 ∧ ∃ π : ∀ T : ℕ, BanditPolicy 2 T, (∀ T, IsViewDP (π T) ε) ∧
      (∀ T, IsTableDP (π T) ε) ∧ (∀ T, IsAdaptiveContinualPureDP (π T) ε) ∧
      IsConsistentPolicySeq π univ ∧ Tendsto (fun T : ℕ ↦ regret (π T) ν / Real.log (T : ℝ))
        atTop (𝓝 0) ∧ Filter.liminf (fun T : ℕ ↦ ENNReal.ofReal
          (regret (π T) ν / Real.log (T : ℝ))) atTop < ENNReal.ofReal (∑ a ∈ Finset.univ.filter
            (fun a : Fin 2 ↦ 0 < suboptimalityGap ν a), suboptimalityGap ν a /
              privateTransportDiv ε (ν.μ a) (optimalMean ν))
```

### Sharp Repair
Adding the hypothesis $\mu^\star(\nu) < 1$ (`hopt : optimalMean ν < 1`) makes the asymptotic regret lower bound hold across View DP, Table DP, Adaptive Continual Pure DP, and the distribution-class formulation (`regret_lower_bound_viewDPOn`, `regret_lower_bound_viewDP`, `regret_lower_bound_tableDP`, `regret_lower_bound_adaptiveContinualPureDP`, and `regret_lower_bound_classInfTransportDiv` in [`LowerBound.lean`](Papers/arxiv_2505_05613/LowerBound.lean)).

---

### 2. Omitted $\delta = 0$ Restriction / Additive $\delta$-Slack in $(\epsilon, \delta)$-DP Group Privacy (`appendix/usefull_lemmas.tex`, lines 8–13, Proposition 28)

### Source Statement (`arXiv:2505.05613v1`)
Proposition 28 (`appendix/usefull_lemmas.tex`, lines 8–13) states that if $\mathcal{M}$ is $(\epsilon, \delta)$-DP on $\mathcal{X}^n$, then for any datasets $D, D' \in \mathcal{X}^n$ and any event $E \in \mathcal{F}$ (written $A$ in Eq. `\eqref{eq:grp_DP}`),
$$\mathcal{M}_D(A) \le e^{\epsilon d_{\mathrm{Ham}}(D, D')} \mathcal{M}_{D'}(A).$$

### Discrepancy and Counterexample
The purely multiplicative inequality without an additive $\delta$-slack holds for pure $\epsilon$-DP ($\delta = 0$) — which is the only case invoked in the lower-bound proof in `appendix/lb_proof.tex` — but fails for $(\epsilon, \delta)$-DP whenever $\delta > 0$. Specifically, for any $n \ge 1$, $\epsilon \ge 0$, and $\delta \in (0, 1)$, consider the discrete Markov kernel $M : \{0, 1\}^n \to \{0, 1\} \to \mathbb{R}$ given by $M(D) = \mathrm{Ber}(\delta \cdot \mathbf{1}_{D_0 = 1})$. For any $D, D'$ and event $S \subseteq \{0, 1\}$, $M_D(S) \le M_{D'}(S) + \delta \le e^\epsilon M_{D'}(S) + \delta$, so $M$ is $(\epsilon, \delta)$-DP. Yet for $D' = (0, \dots, 0)$, $D = (1, 0, \dots, 0)$ ($d_{\mathrm{Ham}}(D, D') = 1$), and $A = \{1\}$,
$$e^{\epsilon d_{\mathrm{Ham}}(D, D')} M_{D'}(A) = e^\epsilon \cdot 0 = 0 < \delta = M_D(A).$$

Verified in [`AdaptivePrivacy.lean`](Papers/arxiv_2505_05613/AdaptivePrivacy.lean) (`exists_approxDP_not_pure_group_privacy_bound` and `exists_differentiallyPrivate_not_pure_group_privacy_bound`):
```lean
theorem exists_approxDP_not_pure_group_privacy_bound {n : ℕ} [NeZero n] {ε δ : ℝ} (hε : 0 ≤ ε)
    (hδ : δ ∈ Set.Ioo 0 1) :
    ∃ (M : (Fin n → Bool) → Bool → ℝ) (D D' : Fin n → Bool) (A : Finset Bool),
      InformationTheory.IsDiscreteMarkovKernel M ∧
      InformationTheory.IsApproxDP InformationTheory.AdjacentDatasets M ε δ ∧
      hammingDist D D' = 1 ∧
      Real.exp (ε * (hammingDist D D' : ℝ)) * (∑ y ∈ A, M D' y) < ∑ y ∈ A, M D y
```

### Sharp Repair
For pure $\epsilon$-DP ($\delta = 0$), the multiplicative bound $\mathcal{M}_D(A) \le e^{\epsilon d_{\mathrm{Ham}}(D, D')} \mathcal{M}_{D'}(A)$ holds (`IsPureDP.group_privacy_hammingDist` and `IsDifferentiallyPrivate.group_privacy_hammingDist_pure` in [`AdaptivePrivacy.lean`](Papers/arxiv_2505_05613/AdaptivePrivacy.lean)). For general $(\epsilon, \delta)$-DP, induction along a shortest Hamming path yields the sharp bound with geometric $\delta$-slack (`IsApproxDP.group_privacy_hammingDist` and `IsDifferentiallyPrivate.group_privacy_hammingDist_approx` in [`AdaptivePrivacy.lean`](Papers/arxiv_2505_05613/AdaptivePrivacy.lean)):
$$\mathcal{M}_D(A) \le e^{\epsilon d_{\mathrm{Ham}}(D, D')} \mathcal{M}_{D'}(A) + \delta \sum_{i = 0}^{d_{\mathrm{Ham}}(D, D') - 1} e^{i \epsilon}.$$

---

### 3. Reversed Inequality Direction for the $\delta'$-Shifted Divergence (`appendix/ub_proof.tex`, lines 376–400, proof of Theorem 25)

### Source Statement (`arXiv:2505.05613v1`)
In the pre-convergence analysis of $\mathrm{DP\text{-}IMED}$ (`appendix/ub_proof.tex`, lines 376–386), for $\tilde{\mu}_{j,m} < \mu^\star - \delta$ and $\delta' = \delta / (1 - \mu^\star)$, the authors apply the second-argument derivative upper bound (Lemma 24, `lem_deriv_second`) on $[\mu^\star - \delta, \mu^\star]$ to obtain the lower bound
$$\mathrm{d}_\epsilon([\tilde{\mu}_{j, m_j}]_0^1, \mu^\star - \delta) \ge \mathrm{d}_\epsilon([\tilde{\mu}_{j, m_j}]_0^1, \mu^\star) - \frac{\delta}{1 - \mu^\star} = \mathrm{d}_\epsilon([\tilde{\mu}_{j, m_j}]_0^1, \mu^\star) - \delta'.$$
At lines 393–400, the inequality direction is reversed to upper-bound the exponential moment:
$$\mathbb{E}\!\left[\mathbf{1}_{\tilde{\mu}_{j,m} < \mu^\star - \delta}\, n_m e^{n_m \mathrm{d}_\epsilon([\tilde{\mu}_{j,m}]_0^1, \mu^\star - \delta)}\right] \le \mathbb{E}\!\left[\mathbf{1}_{\tilde{\mu}_{j,m} < \mu^\star - \delta}\, n_m e^{n_m (\mathrm{d}_\epsilon([\tilde{\mu}_{j,m}]_0^1, \mu^\star) - \delta')}\right].$$

### Discrepancy and Counterexample
Because $\mathrm{d}_\epsilon(u, \cdot)$ is non-decreasing on $[u, 1]$ with derivative in $[0, 1/(1-\mu^\star)]$ on $[\mu^\star - \delta, \mu^\star]$, $\mathrm{d}_\epsilon(u, \mu^\star) - \delta'$ is a *lower* bound on $\mathrm{d}_\epsilon(u, \mu^\star - \delta)$, not an *upper* bound. Whenever $\delta' > \mathrm{d}_\epsilon(\mu^\star - \delta, \mu^\star)$ (for instance, $\epsilon = 1$, $\mu^\star = 1/2$, $\delta = 1/4$, $\delta' = 1/2$, $n_m = 1$, and $u = 1/4 \in [0, \mu^\star - \delta]$), we have $\mathrm{d}_1(1/4, 1/4) = 0$ whereas $\mathrm{d}_1(1/4, 1/2) \le 1 \cdot \lvert 1/4 - 1/2\rvert = 1/4$, so
$$\mathrm{d}_1(1/4, 1/4) = 0 > -1/4 \ge \mathrm{d}_1(1/4, 1/2) - \delta' \quad\text{and}\quad e^{\mathrm{d}_1(1/4, 1/4)} = 1 > e^{\mathrm{d}_1(1/4, 1/2) - \delta'}.$$

Verified in [`Errata.lean`](Papers/arxiv_2505_05613/Errata.lean) (`erratum1_counterexample_transportDiv_sub`):
```lean
theorem erratum1_counterexample_transportDiv_sub :
    ∃ (ε μStar δ u : ℝ) (n_m : ℕ),
      0 < ε ∧ μStar ∈ Set.Ioo 0 1 ∧ 0 < δ ∧ δ < μStar ∧
      u ∈ Set.Icc 0 (μStar - δ) ∧ 1 ≤ n_m ∧
      let δ' := δ / (1 - μStar)
      privateTransportDiv ε u (μStar - δ) > privateTransportDiv ε u μStar - δ' ∧
      (n_m : ℝ) * Real.exp ((n_m : ℝ) * privateTransportDiv ε u (μStar - δ)) >
        (n_m : ℝ) * Real.exp ((n_m : ℝ) * (privateTransportDiv ε u μStar - δ'))
```

### Sharp Repair
Using the convexity and strict positivity of $\mathrm{d}_\epsilon(\mu^\star - \delta, \mu^\star)$ (`exists_privateTransportDiv_sub_strict_gap` in [`UpperBoundCommon.lean`](Papers/arxiv_2505_05613/UpperBoundCommon.lean), `erratum1_repaired_strict_gap` in [`Errata.lean`](Papers/arxiv_2505_05613/Errata.lean)), for every $\epsilon > 0$, $\mu^\star \in (0, 1)$, and $0 < \delta < \mu^\star$, there exists $\eta > 0$ depending only on $(\epsilon, \mu^\star, \delta)$ such that for all $u \in [0, \mu^\star - \delta]$ and $n_m \in \mathbb{N}$,
$$\mathrm{d}_\epsilon(u, \mu^\star - \delta) \le \mathrm{d}_\epsilon(u, \mu^\star) - \eta \quad\text{and}\quad n_m e^{n_m \mathrm{d}_\epsilon(u, \mu^\star - \delta)} \le n_m e^{n_m (\mathrm{d}_\epsilon(u, \mu^\star) - \eta)}.$$
Choosing $a = \eta / 2 > 0$ in Proposition 7 restores the exponential decay $O(n_m^2 e^{-n_m \eta / 2})$ in the pre-convergence sum.

---

### 4. Optimal-Arm vs. Empirical-Maximum Split and Clipping in $\mathrm{DP\text{-}IMED}$ (`appendix/ub_proof.tex`, lines 252–255, 301–302, and 505–506, proof of Theorem 25)

### Source Statement (`arXiv:2505.05613v1`)
In the proof of Theorem 25 (`appendix/ub_proof.tex`, lines 252–255), selection rounds $t \in \mathcal{T}$ with $i(t) = i$ are partitioned according to whether a fixed optimal arm $j$ satisfies $\tilde{\mu}_j(t) < \mu^\star - \delta$ (term (A)) or $\tilde{\mu}_j(t) \ge \mu^\star - \delta$ (term (B)). The proof then claims:
1. At lines 301–302 (when $\tilde{\mu}_j(t) < \mu^\star - \delta$):
   $$I_i(t) = I^\star(t) \le I_j(t) \le N_j(t-1)\mathrm{d}_\epsilon([\tilde{\mu}_j(t)]_0^1, \mu^\star - \delta) + \log N_j(t).$$
2. At lines 505–506 (when $\tilde{\mu}_j(t) \ge \mu^\star - \delta$):
   $$I^\star(t) = I_i(t) \ge n_m \mathrm{d}_\epsilon([\tilde{\mu}_i(t)]_0^1, [\tilde{\mu}^\star(t)]_0^1) = n_m \mathrm{d}_\epsilon([\tilde{\mu}_i(t)]_0^1, \mu^\star - \delta).$$

### Discrepancy and Counterexamples
1. **Pre-convergence branch (line 302)**: Since $I_j(t) = N_j(t-1)\mathrm{d}_\epsilon([\tilde{\mu}_j(t)]_0^1, [\tilde{\mu}^\star(t)]_0^1) + \log N_j(t-1)$ and $\mathrm{d}_\epsilon(u, \cdot)$ is strictly increasing on $[u, 1]$, replacing $[\tilde{\mu}^\star(t)]_0^1$ by $\mu^\star - \delta$ requires $[\tilde{\mu}^\star(t)]_0^1 \le \mu^\star - \delta$, not merely $\tilde{\mu}_j(t) < \mu^\star - \delta$. When $K = 3$, $\epsilon = 1$, $\mu^\star = 3/4$, $\delta = 1/4$ ($\mu^\star - \delta = 1/2$), optimal arm $j = 0$, $N_j(t-1) = 1$, and empirical means $\tilde{\mu} = (1/4, 3/5, 3/4)$, we have $\tilde{\mu}_j = 1/4 < 1/2$ while $[\tilde{\mu}^\star]_0^1 = 3/4 > 1/2$, so
   $$\mathrm{d}_1([\tilde{\mu}_j]_0^1, [\tilde{\mu}^\star]_0^1) = \mathrm{d}_1(1/4, 3/4) > \mathrm{d}_1(1/4, 1/2) = \mathrm{d}_1([\tilde{\mu}_j]_0^1, \mu^\star - \delta).$$
   (In addition, line 302 writes $\log N_j(t)$ in place of $\log N_j(t-1)$.)
2. **Post-convergence branch (lines 505–506)**: First, $[\tilde{\mu}^\star(t)]_0^1$ is a random empirical maximum rather than identically equal to $\mu^\star - \delta$. Second, even as an inequality $\mathrm{d}_\epsilon([\tilde{\mu}_i(t)]_0^1, [\tilde{\mu}^\star(t)]_0^1) \ge \mathrm{d}_\epsilon([\tilde{\mu}_i(t)]_0^1, \mu^\star - \delta)$ under $[\tilde{\mu}^\star(t)]_0^1 \ge \mu^\star - \delta$, it holds only when $[\tilde{\mu}_i(t)]_0^1 \le \mu^\star - \delta$. When $K = 2$, $\epsilon = 1$, $\mu^\star = 3/4$, $\delta = 1/4$ ($\mu^\star - \delta = 1/2$), $n_m = 1$, and $\tilde{\mu} = (3/4, 3/4)$, we have $\tilde{\mu}_j = 3/4 \ge 1/2$ and $[\tilde{\mu}^\star]_0^1 = 3/4$, yet
   $$\mathrm{d}_1([\tilde{\mu}_i]_0^1, [\tilde{\mu}^\star]_0^1) = \mathrm{d}_1(3/4, 3/4) = 0 < \mathrm{d}_1(3/4, 1/2) = \mathrm{d}_1([\tilde{\mu}_i]_0^1, \mu^\star - \delta).$$

Verified in [`Errata.lean`](Papers/arxiv_2505_05613/Errata.lean) (`erratum2a_counterexample_imed_pre` and `erratum2b_counterexample_imed_post`):
```lean
theorem erratum2a_counterexample_imed_pre :
    ∃ (ε μStar δ : ℝ) (B : ℕ → ℕ) (ep : Fin 3 → ℕ) (μTilde : Fin 3 → ℝ) (i j : Fin 3),
      0 < ε ∧ μStar ∈ Set.Ioo 0 1 ∧ 0 < δ ∧ δ < μStar ∧ (∀ m, 0 < B m) ∧
      i ≠ j ∧ μTilde j < μStar - δ ∧
      let maxMean := Finset.univ.sup' Finset.univ_nonempty μTilde
      (cumBatch B (ep j) : ℝ) *
          privateTransportDiv ε (unitClip (μTilde j)) (μStar - δ) <
        (cumBatch B (ep j) : ℝ) *
          privateTransportDiv ε (unitClip (μTilde j)) (unitClip maxMean)

theorem erratum2b_counterexample_imed_post :
    ∃ (ε μStar δ : ℝ) (B : ℕ → ℕ) (ep : Fin 2 → ℕ) (μTilde : Fin 2 → ℝ) (i j : Fin 2),
      0 < ε ∧ μStar ∈ Set.Ioo 0 1 ∧ 0 < δ ∧ δ < μStar ∧ (∀ m, 0 < B m) ∧
      i ≠ j ∧ μStar - δ ≤ μTilde j ∧
      let maxMean := Finset.univ.sup' Finset.univ_nonempty μTilde
      (cumBatch B (ep i) : ℝ) *
          privateTransportDiv ε (unitClip (μTilde i)) (unitClip maxMean) <
        (cumBatch B (ep i) : ℝ) *
          privateTransportDiv ε (unitClip (μTilde i)) (μStar - δ)
```

### Sharp Repair
Partitioning selection rounds on $[\tilde{\mu}^\star(t)]_0^1 < \mu^\star - \delta$ versus $[\tilde{\mu}^\star(t)]_0^1 \ge \mu^\star - \delta$ (`dpIMEDDet_branch_dichotomy` in [`UpperBound.lean`](Papers/arxiv_2505_05613/UpperBound.lean), `erratum2_repaired_imed_dichotomy` in [`Errata.lean`](Papers/arxiv_2505_05613/Errata.lean)) repairs both branches simultaneously:
- When $[\tilde{\mu}^\star(t)]_0^1 < \mu^\star - \delta$, we have $[\tilde{\mu}_j(t)]_0^1 \le [\tilde{\mu}^\star(t)]_0^1 < \mu^\star - \delta$, so monotonicity in the second argument yields $N_j(t-1)\mathrm{d}_\epsilon([\tilde{\mu}_j(t)]_0^1, [\tilde{\mu}^\star(t)]_0^1) \le N_j(t-1)\mathrm{d}_\epsilon([\tilde{\mu}_j(t)]_0^1, \mu^\star - \delta)$ and $\tilde{\mu}_j(t) < \mu^\star - \delta$.
- When $[\tilde{\mu}^\star(t)]_0^1 \ge \mu^\star - \delta$, either $[\tilde{\mu}_i(t)]_0^1 \ge \mu^\star - \delta$ holds directly (which already implies $\tilde{\mu}_{i,n_m} \ge \mu_i + \delta'/\epsilon$ when $\delta + \delta'/\epsilon \le \mu^\star - \mu_i$), or $[\tilde{\mu}_i(t)]_0^1 < \mu^\star - \delta \le [\tilde{\mu}^\star(t)]_0^1$, in which case $n_m \mathrm{d}_\epsilon([\tilde{\mu}_i(t)]_0^1, \mu^\star - \delta) \le n_m \mathrm{d}_\epsilon([\tilde{\mu}_i(t)]_0^1, [\tilde{\mu}^\star(t)]_0^1) \le I_i(t) \le \log T$.

---

### 5. Optimal Mean $\mu^\star$ Instead of Arm Mean $\mu_i$ in Concentration Exponent (`appendix/ub_proof.tex`, line 603, proof of Theorem 25)

### Source Statement (`arXiv:2505.05613v1`)
In bounding the post-convergence tail probability $\Pr[\tilde{\mu}_{i,m} \ge \mu_i + \delta'/\epsilon]$ for suboptimal arm $i$'s private empirical mean $\tilde{\mu}_{i,m}$ (whose true mean is $\mu_i$), line 603 writes
$$\sum_{m=m^*}^\infty B_{m+1}\Pr[\tilde{\mu}_{i,m} \ge \mu_i + \delta'/\epsilon] \le \sum_{m=m^*}^\infty B_{m+1} A_{a'} e^{a' n_m} e^{-n_m (\mathrm{d}_\epsilon(\mu_i + \delta'/\epsilon, \mu^\star))}$$
and defines $\Lambda = \frac{n_0(\mathrm{d}_\epsilon(\mu_i + \delta'/\epsilon, \mu^\star) - a')}{\alpha - 1}$ at line 636.

### Discrepancy and Counterexample
Corollary 20 (`corol`) bounds the upper tail $\Pr[\tilde{\mu}_{i,m} \ge x]$ of arm $i$'s private mean around its *own* true mean $\mu_i$ (for $x \ge \mu_i$), yielding exponent $-n_m \mathrm{d}_\epsilon(x, \mu_i)$, not $-n_m \mathrm{d}_\epsilon(x, \mu^\star)$. In the proof, $\delta'$ is chosen small enough that $\mu_i + \delta'/\epsilon \le \mu^\star$; in particular, on the 2-arm Bernoulli bandit $\nu = (3/4, 1/4)$ ($\mu^\star = 3/4$, $\mu_1 = 1/4$) with $\epsilon = 1$ and $\delta = 1/8$ ($\delta' = \delta / (1 - \mu^\star) = 1/2$), we have $\mu_1 + \delta'/\epsilon = 3/4 = \mu^\star$, so
$$\mathrm{d}_1(\mu_1 + \delta'/\epsilon, \mu^\star) = \mathrm{d}_1(3/4, 3/4) = 0,$$
making $\mathrm{d}_1(\mu_1 + \delta'/\epsilon, \mu^\star) - a' = -a' < 0$ (and $\Lambda < 0$) for every $a' > 0$, so the series at line 615 diverges exponentially rather than converging. (Lines 586, 600, and 603 also write $\tilde{\mu}_{i,m}$ for the $m$-th batch mean $\tilde{\mu}_{i,n_m}$ of $n_m$ pulls.)

Verified in [`Errata.lean`](Papers/arxiv_2505_05613/Errata.lean) (`erratum3_counterexample_wrong_mean_exponent`):
```lean
theorem erratum3_counterexample_wrong_mean_exponent :
    ∃ (ν : BernoulliBandit 2) (i : Fin 2) (ε δ : ℝ),
      0 < ε ∧ optimalMean ν ∈ Set.Ioo 0 1 ∧ 0 < suboptimalityGap ν i ∧
      0 < δ ∧ δ < optimalMean ν ∧
      let δ' := δ / (1 - optimalMean ν)
      ν.μ i + δ' / ε ≤ 1 ∧
      privateTransportDiv ε (ν.μ i + δ' / ε) (optimalMean ν) = 0 ∧
      ∀ a' > 0, privateTransportDiv ε (ν.μ i + δ' / ε) (optimalMean ν) - a' < 0
```

### Sharp Repair
Applying Corollary 20 with arm $i$'s true mean $\mu_i$ in the second argument (`exists_postConvergence_stream_bound` in [`UpperBoundCommon.lean`](Papers/arxiv_2505_05613/UpperBoundCommon.lean), `erratum3_repaired_true_mean_exponent` in [`Errata.lean`](Papers/arxiv_2505_05613/Errata.lean)) gives $\mu_i + \delta'/\epsilon > \mu_i$, hence $\mathrm{d}_\epsilon(\mu_i + \delta'/\epsilon, \mu_i) > 0$. Setting $a' = \frac{1}{2}\mathrm{d}_\epsilon(\mu_i + \delta'/\epsilon, \mu_i) > 0$ yields $\mathrm{d}_\epsilon(\mu_i + \delta'/\epsilon, \mu_i) - a' > 0$ and $\Lambda > 0$, so the geometric-epoch series converges to a finite constant.

---

### 6. Unconditional Implication from $\bar{\mu}_i(t) \ge \mu^\star - \delta$ in $\mathrm{DP\text{-}KLUCB}$ (`appendix/ub_proof.tex`, line 770, proof of Theorem 26)

### Source Statement (`arXiv:2505.05613v1`)
In the post-convergence analysis of $\mathrm{DP\text{-}KLUCB}$ (`appendix/ub_proof.tex`, lines 759–772), the proof writes:
$$\{\bar{\mu}_i(t) \ge \mu^\star - \delta\} \Leftrightarrow \left\{\sup\left\{\mu : \mathrm{d}_\epsilon([\tilde{\mu}_j(t)]_0^1, \mu) \le \frac{\log t}{N_j(t)}\right\} \ge \mu^\star - \delta\right\} \Rightarrow \left\{\mathrm{d}_\epsilon([\tilde{\mu}_i(t)]_0^1, \mu^\star - \delta) \le \frac{\log t}{N_i(t)}\right\}.$$

### Discrepancy and Counterexample
Aside from writing $j$ and $N_i(t)$ in place of $i$ and $N_i(t-1)$, the implication $\bar{\mu}_i(t) \ge \mu^\star - \delta \Rightarrow \mathrm{d}_\epsilon([\tilde{\mu}_i(t)]_0^1, \mu^\star - \delta) \le \frac{\log t}{N_i(t-1)}$ fails whenever $[\tilde{\mu}_i(t)]_0^1 > \mu^\star - \delta$. Because $\mathrm{d}_\epsilon(u, u) = 0 \le \frac{\log t}{N_i(t-1)}$, the $\mathrm{DP\text{-}KLUCB}$ index always satisfies $\bar{\mu}_i(t) \ge [\tilde{\mu}_i(t)]_0^1$. With $\epsilon = 1$, $\mu^\star = 3/4$, $\delta = 1/4$ ($\mu^\star - \delta = 1/2$), round $t = 1$ ($\log t = 0$), prior pull count $N_i(0) = 1$, and $\tilde{\mu}_i(1) = 3/4$, we have
$$\bar{\mu}_i(1) = 3/4 \ge 1/2 = \mu^\star - \delta, \qquad\text{yet}\qquad \mathrm{d}_1([\tilde{\mu}_i(1)]_0^1, \mu^\star - \delta) = \mathrm{d}_1(3/4, 1/2) > 0 = \frac{\log 1}{1}.$$

Verified in [`Errata.lean`](Papers/arxiv_2505_05613/Errata.lean) (`erratum4_counterexample_klucb_implication`):
```lean
theorem erratum4_counterexample_klucb_implication :
    ∃ (ε μStar δ x : ℝ) (B : ℕ → ℕ) (t : ℕ) (ep : Fin 2 → ℕ) (μTilde : Fin 2 → ℝ) (i : Fin 2),
      0 < ε ∧ μStar ∈ Set.Ioo 0 1 ∧ 0 < δ ∧ δ < μStar ∧ (∀ m, 0 < B m) ∧
      μTilde i = x ∧
      μStar - δ ≤ klucbArmScore ε B t ep μTilde i ∧
      Real.log ((t + 1 : ℕ) : ℝ) / (cumBatch B (ep i) : ℝ) <
        privateTransportDiv ε (unitClip (μTilde i)) (μStar - δ)
```

### Sharp Repair
For any $\epsilon \ge 0$, $x \in \mathbb{R}$, $B \ge 0$, and $y \in [0, 1]$, the $\mathrm{DP\text{-}KLUCB}$ index satisfies the exact equivalence (`le_klucbScore_iff` in [`TransportCalculus.lean`](Papers/arxiv_2505_05613/TransportCalculus.lean), `erratum4_repaired_klucb_equivalence` in [`Errata.lean`](Papers/arxiv_2505_05613/Errata.lean))
$$y \le \mathrm{klucbScore}(\epsilon, x, B) \iff y \le [x]_0^1 \;\lor\; \mathrm{d}_\epsilon([x]_0^1, y) \le B.$$
Thus $\bar{\mu}_i(t) \ge \mu^\star - \delta$ implies the disjunction
$$[\tilde{\mu}_i(t)]_0^1 \ge \mu^\star - \delta \quad\text{or}\quad \mathrm{d}_\epsilon([\tilde{\mu}_i(t)]_0^1, \mu^\star - \delta) \le \frac{\log t}{N_i(t-1)},$$
which preserves the post-convergence analysis (`dpKLUCBDet_branch_dichotomy` in [`UpperBound.lean`](Papers/arxiv_2505_05613/UpperBound.lean)) because $[\tilde{\mu}_i(t)]_0^1 \ge \mu^\star - \delta$ directly implies $\tilde{\mu}_{i,n_m} \ge \mu^\star - \delta \ge \mu_i + \delta'/\epsilon$.
