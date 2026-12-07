# Markov Decision Processes with Value-at-Risk Criterion (`arXiv:2507.22355`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (with standard axioms `propext`, `Classical.choice`, `Quot.sound`) of the theoretical results and policy-iteration algorithms for steady-state and finite-horizon Value-at-Risk (VaR) Markov decision processes from Li Xia and Jinyan Pan, *Markov Decision Processes with Value-at-Risk Criterion*.

## Formalization Notes

None.

All compiled theorems, propositions, lemmas, and corollaries in `VaR_MDP_v11.tex` (up to `\end{document}`, `arXiv:2507.22355`, staged 2025-07-30) formalize faithfully under their stated hypotheses under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Routine formalization conditions (such as restricting the confidence level $\alpha$ to $(0, 1]$ and requiring nonempty state spaces `Nonempty S` inside ergodicity) are standard standing assumptions of the paper's finite-MDP VaR setting and are stated explicitly on the Lean declarations without representing mathematical discrepancies.

## Source & Attribution

- **Title**: *Markov Decision Processes with Value-at-Risk Criterion*
- **Author(s)**: Li Xia, Jinyan Pan
- **Copyright**: Copyright © 2025 Li Xia, Jinyan Pan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.22355 (`arXiv:2507.22355v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all theoretical assumptions, definitions, lemmas, propositions, theorems, corollaries, optimization equivalences, necessary and sufficient optimality rules, and finite-step policy-iteration convergence proofs of Sections 2–5 (problems $\mathcal{M}_1, \mathcal{M}_2, \mathcal{M}_3, \mathcal{M}_4$) in `VaR_MDP_v11.tex`, together with concrete non-vacuity and policy-separation benchmarks in `Examples.lean`:

- **Section 2 (`Preliminaries.lean`, `MDPModel.lean`)**: Discrete and measurable random-variable VaR (`rvVaR`), finite-state CDF (`finCdf`), quantile bridges (`rvVaR_eq_quantile_map`, `finVaR_eq_rvVaR'`), Galois bounds (`rvVaR_le_iff_of_finite_range`, `lt_rvVaR_iff_of_finite_range`), left-predecessor threshold (`leftPred`), and duality lemmas (`varMax_duality_lt`, `varMax_duality_ge` for Lemma 1; `varMin_duality_ge`, `varMin_duality_lt` for Lemma 2) in Section 2.1; finite MDPs (`FiniteMDP S A`), all six policy spaces (`RHPolicy`, `RMPolicy`, `RSPolicy`, `DHPolicy`, `DMPolicy`, `DSPolicy`), canonical finite-horizon trajectory measure `trajProb` via Ionescu–Tulcea, and accumulated-reward backward evaluation (`policyEvalFrom`) in Section 2.2.
- **Section 3 (`SteadyStateVaR.lean`)**: Standing ergodicity assumption (`FiniteMDP.IsErgodic`, Assumption 1), ergodic state-action limit (`tendsto_trajProb_state_action`), steady-state VaR maximization $\mathcal{M}_1$ (`FiniteMDP.steadyVaR`, `FiniteMDP.steadyOptimalVaR`, Definition 1), auxiliary probabilistic minimization $\hat{\mathcal{M}}_1(\lambda)$ (`FiniteMDP.steadyProbMinOpt`, `steadyProbMin_attained_by_DS`), optimization equivalence (`steadyVaRMax_equiv`, Theorem 1), policy improvement (`steadyVaRMax_policyImprove`, Theorem 2), optimality criterion (`steadyVaRMax_opt_iff`, Theorem 3), and finite-step termination of Algorithm 1 at an optimal deterministic stationary policy (`steadyVaRMax_pi_terminates_optimal`, Theorem 4).
- **Section 4 (`FiniteHorizonVaR.lean`)**: Finite-horizon VaR maximization $\mathcal{M}_2$ (`FiniteMDP.horizonVaR`, `FiniteMDP.horizonOptimalVaR`, Definition 2), augmented state-space MDP $\tilde{\mathcal{M}}_2$ (`AugHistory`, `AugPolicy`, `AugRMPolicy`, `AugDMPolicy`), backward dynamic programming (`augDP_eval`, `augDP_opt`, Lemma 3), policy correspondence and value equivalence (`horizonCdf_augDMToDH_eq_augPolicyValue`, `horizonProbMin_eq_augOptValue_and_attained`, Lemma 4), optimization equivalence (`horizonVaRMax_equiv`, `horizonVaRMax_equiv_at`, Theorem 5), deterministic history-dependent attainment (`exists_dhPolicy_horizonVaR_eq_horizonOptimalVaR_forall`), policy improvement (`horizonVaRMax_policyImprove`, `horizonVaRMax_policyImprove_forall`, Corollary 1), optimality condition (`horizonVaRMax_opt_iff`, `horizonVaRMax_opt_iff_at`, Corollary 2), and finite-step convergence of Algorithm 2 (`horizonVaRMax_pi_terminates_optimal`, Theorem 6).
- **Section 5 (`VaRMinimization.lean`)**: Steady-state VaR minimization $\mathcal{M}_3$ and finite-horizon VaR minimization $\mathcal{M}_4$, dual equivalence theorems (`steadyVaRMin_equiv`, Theorem 7; `horizonVaRMin_equiv`, `horizonVaRMin_equiv_at`, Theorem 9), policy improvement and optimality rules (`steadyVaRMin_policyImprove`, `steadyVaRMin_opt_iff`, Theorem 8; `horizonVaRMin_policyImprove`, `horizonVaRMin_opt_iff`, `horizonVaRMin_opt_iff_at`, Theorem 10), and finite-step optimal convergence of the modified policy-iteration algorithms (`steadyVaRMin_pi_terminates_optimal`, `horizonVaRMin_pi_terminates_optimal`).
- **Examples & Scope of Section 6 (`Examples.lean`)**: Concrete 3-state, 2-action finite ergodic MDP (`ex1MDP`, `ex1MDP_isErgodic`) and finite-horizon MDP (`ex2MDP`) demonstrating strict steady-state VaR improvement and joint non-vacuity across $\mathcal{M}_1$–$\mathcal{M}_4$, plus a 5-state, 2-action horizon-4 counterexample (`ex3MDP`, `ex3DHPolicy`, `ex3_dh_strictly_beats_all_rm`) formally verifying the Remark after Lemma 4 that deterministic history-dependent policies in $\mathcal{U}^{\mathrm{DH}}$ can strictly beat every Markov policy in $\mathcal{U}^{\mathrm{RM}}$ (and $\mathcal{U}^{\mathrm{DM}}$). The Python empirical timing and CDF experiments (Tables 1–2, Figures 3–7 in Sections 6.1–6.2) and the discretized 1,116-state NREL/IESO microgrid simulation study (Figures 8–10 in Section 6.3) are empirical numerical experiments not replicated in Lean.

## Section-to-Module Mapping

| Source Section | Theorem / Result | Lean Module & Declaration |
|:--- |:--- |:--- |
| §2.1 (Eq. `eq_var-def`, `equ:pred`) | Discrete VaR, Galois bounds, `leftPred` | `Preliminaries.lean`: `rvVaR`, `rvVaR_le_iff_of_finite_range`, `lt_rvVaR_iff_of_finite_range`, `leftPred` |
| §2.1 (Lemmas 1–2: `lem_VaRmax`, `lem_VaRmin`) | VaR maximization and minimization duality | `Preliminaries.lean`: `varMax_duality_lt`, `varMax_duality_ge`, `varMin_duality_ge`, `varMin_duality_lt` |
| §2.2 & §4 | Finite MDP, policies, trajectory measure, $\Lambda_0$ | `MDPModel.lean`: `FiniteMDP`, `RHPolicy`, `RMPolicy`, `RSPolicy`, `DHPolicy`, `DMPolicy`, `DSPolicy`, `trajProb`, `policyEvalFrom`, `horizonRewardSupport` |
| §2.3 & §3 (Assump. 1, Def. 1, Eq. `equ:steady`) | Ergodicity, steady-state limit, $\mathcal{M}_1$ | `SteadyStateVaR.lean`: `FiniteMDP.IsErgodic`, `tendsto_trajProb_state_action`, `FiniteMDP.steadyVaR`, `FiniteMDP.steadyOptimalVaR` |
| §3 (Eq. `equ:promdp_s`, Thm. 1 `thm:equiva_s`) | Auxiliary $\hat{\mathcal{M}}_1(\lambda)$ attainment & equivalence | `SteadyStateVaR.lean`: `steadyProbMin_attained_by_DS`, `steadyVaRMax_equiv` |
| §3 (Thms. 2–4 & Alg. 1) | Policy improvement, optimality, finite termination | `SteadyStateVaR.lean`: `steadyVaRMax_policyImprove`, `steadyVaRMax_opt_iff`, `steadyVaRMax_pi_terminates_optimal` |
| §2.3 & §4 (Def. 2, Lemma 3 `lem:dp`) | Finite-horizon $\mathcal{M}_2$ & backward DP for $\tilde{\mathcal{M}}_2$ | `FiniteHorizonVaR.lean`: `FiniteMDP.horizonVaR`, `augDP_eval`, `augDP_opt` |
| §4 (Lemma 4 `lem:optpolicy`, Remark) | Augmented value equivalence & $\mathcal{U}^{\mathrm{DH}}$ vs $\mathcal{U}^{\mathrm{RM}}$ separation | `FiniteHorizonVaR.lean`: `horizonCdf_augDMToDH_eq_augPolicyValue`, `horizonProbMin_eq_augOptValue_and_attained`; `Examples.lean`: `ex3_dh_strictly_beats_all_rm` |
| §4 (Thm. 5 `thm:equiva`) | Equivalence $\mathcal{M}_2 \leftrightarrow \tilde{\mathcal{M}}_2$ | `FiniteHorizonVaR.lean`: `horizonVaRMax_equiv`, `horizonVaRMax_equiv_at`, `exists_dhPolicy_horizonVaR_eq_horizonOptimalVaR_forall` |
| §4 (Cor. 1–2, Alg. 2 & Thm. 6) | Policy improvement, optimality, finite termination | `FiniteHorizonVaR.lean`: `horizonVaRMax_policyImprove`, `horizonVaRMax_policyImprove_forall`, `horizonVaRMax_opt_iff`, `horizonVaRMax_pi_terminates_optimal` |
| §5.1 (Thms. 7–8 & mod. Alg. 1) | Steady-state VaR minimization $\mathcal{M}_3$ | `VaRMinimization.lean`: `steadyVaRMin_equiv`, `steadyVaRMin_policyImprove`, `steadyVaRMin_opt_iff`, `steadyVaRMin_pi_terminates_optimal` |
| §5.2 (Thms. 9–10 & mod. Alg. 2) | Finite-horizon VaR minimization $\mathcal{M}_4$ | `VaRMinimization.lean`: `horizonVaRMin_equiv`, `horizonVaRMin_policyImprove`, `horizonVaRMin_opt_iff`, `horizonVaRMin_pi_terminates_optimal` |
| §2–§5 Benchmarks | Joint non-vacuity witnesses for $\mathcal{M}_1$–$\mathcal{M}_4$ | `Examples.lean`: `ex1MDP_isErgodic`, `ex1_steadyVaR_strict_improve`, `ex2_dh_nonvacuous`, `ex1_ex2_minimization_nonvacuous` |
