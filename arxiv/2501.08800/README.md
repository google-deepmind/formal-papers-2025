# Formalization of `arXiv:2501.08800`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Markov Decision Processes: On the Convergence of the Monte-Carlo First-Visit Algorithm* by Sylvain Delattre and Nicolas Fournier.

## Formalization Notes

See `## Formalization Notes` for two minor source discrepancies identified during formalization (a false intermediate display in Step 1 of the proof of Theorem 3, repaired without affecting Theorem 3, and a display subscript typo in Section 8).

Source manuscript: `3revision.tex` (`arXiv:2501.08800`, Sylvain Delattre and Nicolas Fournier, *Markov Decision Processes: On the Convergence of the Monte-Carlo First-Visit Algorithm*).

### 1. Intermediate identity in Step 1 of the proof of Theorem 3 (`3revision.tex:1064–1066`)

- **Source claim**: In Section 5, Step 1 of the proof of Theorem 3, the manuscript writes
  $$V_{\hat\pi^k}(x) = \sum_{a \in \mathcal{A}_x} Q_{\hat\pi^k}(x, a)\,\hat\pi^k(x, a) = \frac{\varepsilon_k(x)}{|\mathcal{A}_x|}\sum_{a \in \mathcal{A}_x} Q_{\hat\pi^k}(x, a) + (1 - \varepsilon_k(x)) \max_{a \in \mathcal{A}_x} Q_{\hat\pi^k}(x, a).$$
- **Issue**: The second equality does not hold in general. By definition, $\hat\pi^k = \pi^{\varepsilon_k}_{\hat Q^k}$ places the greedy weight $1 - \varepsilon_k(x)$ on $\mathrm{arg\,max}_{a \in \mathcal{A}_x} \hat Q^k(x, a)$, not on $\mathrm{arg\,max}_{a \in \mathcal{A}_x} Q_{\hat\pi^k}(x, a)$, and the two argmax sets can be disjoint.
- **Formal counterexample**: `Papers.arxiv_2501_08800.exists_counterexample_step1_intermediate_eq` (in `Papers/arxiv_2501_08800/Contraction.lean`, proved under standard Lean axioms) exhibits a one-state, two-action `FiniteMDP Unit (fun _ ↦ Bool)` with $\gamma = 0 < 1/2$, deterministic rewards $r(e, \text{false}) = 0$, $r(e, \text{true}) = 1$, $\varepsilon = 0$, and $q(e, \text{false}) = 1$, $q(e, \text{true}) = 0$, for which $V_{\pi^\varepsilon_q}(e) = 0 \ne 1 = \max_a Q_{\pi^\varepsilon_q}(e, a)$.
- **Formalization**: The Step 1 conclusion $\lim_{k \to \infty} V_{\hat\pi^k}(x) = V^*(x)$ remains completely valid. Because $\hat Q^k \to Q^*$ on the finite set $\mathcal{Z}$, eventually $\mathrm{arg\,max}_a \hat Q^k(x, a) \subseteq \mathrm{arg\,max}_a Q^*(x, a)$ (`Papers.arxiv_2501_08800.eventually_argmaxSet_subset_of_tendsto`), so the greedy component satisfies $\sum_a Q^*(x, a)\,\pi_{\hat Q^k}(x, a) = \max_a Q^*(x, a) = V^*(x)$. Combining this with $Q_{\hat\pi^k} \to Q^*$ (Lemma 9) and $\sum_a |\pi^{\varepsilon_k}_{\hat Q^k}(x, a) - \pi_{\hat Q^k}(x, a)| \le 2\varepsilon_k(x) \to 0$ yields $V_{\hat\pi^k}(x) \to V^*(x)$ (`Papers.arxiv_2501_08800.FiniteMDP.tendsto_valueSM_epsGreedyPolicy_of_tendsto`). All downstream claims (Theorems 3 and 5 and Remark 8) hold unmodified.

### 2. Typographical subscript in Section 8 (`3revision.tex:1351`)

- **Source claim**: In Section 8, the unreferenced display at `3revision.tex:1349–1351` prints $Q_{\pi_0}(e, 1) = 1$ on line 1349 and then $Q_{\pi_0}(e, 1) = \frac{1}{1-\gamma}$ on line 1351 alongside $V_{\pi_1}(e) = \frac{1}{1-\gamma}$ and $Q_{\pi_1}(e, 0) = \frac{\gamma}{1-\gamma}$.
- **Issue**: Line 1351 has a typographical subscript $\pi_0$ in place of $\pi_1$: for $\gamma \in (0, 1)$, $Q_{\pi_0}(e, 1) = 1 \ne \frac{1}{1-\gamma} = Q_{\pi_1}(e, 1)$.
- **Formal disproof & verification**: Under standard Lean axioms in `Papers/arxiv_2501_08800/CounterexampleSetup.lean`, `Papers.arxiv_2501_08800.qValueSM_counterexPi0_true_ne_inv_one_sub` directly refutes the printed identity $Q_{\pi_0}(e, 1) = \frac{1}{1-\gamma}$ for every $\gamma \in (0, 1)$, alongside both exact evaluations `Papers.arxiv_2501_08800.qValueSM_counterexPi0_true` ($Q_{\pi_0}(e, 1) = 1$) and `Papers.arxiv_2501_08800.qValueSM_counterexPi1_true` ($Q_{\pi_1}(e, 1) = 1/(1-\gamma)$). As noted in the manuscript itself, this display is illustrative and not used in the proof of Proposition 4.

## Source & Attribution

- **Title**: *Markov Decision Processes: On the Convergence of the Monte-Carlo First-Visit Algorithm*
- **Author(s)**: Sylvain Delattre, Nicolas Fournier
- **Copyright**: Copyright © 2026 Sylvain Delattre, Nicolas Fournier (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.08800 (`arXiv:2501.08800v2`); DOI: https://doi.org/10.1137/25m1726200; SIAM Journal on Control and Optimization (Rank #63)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes all compiled settings, algorithms, assumptions, lemmas, propositions, theorems, remarks, and appendix proofs of `3revision.tex` (the final revised manuscript corresponding to `arXiv:2501.08800`, including the diagram `Dessin.pdf`), using canonical `Mathlib` probability kernels (`ProbabilityTheory.Kernel.trajMeasure`, Ionescu–Tulcea trajectory measures, `PMF`, filtrations, conditional expectations, and `Lp` spaces) and the reusable asynchronous stochastic-approximation module `PaperLib.Probability.StochasticApproximation.AsynchronousContractionExt`.

All results are proved with zero `sorry`s under standard Lean axioms. Two minor source discrepancies in `3revision.tex` (an intermediate identity in Step 1 of the proof of Theorem 3 and a display subscript typo in Section 8) are documented with formal witnesses and repairs in `## Formalization Notes`.

## Statement Correspondence

Compiled numbering follows the shared `[thm]` counter in `3revision.tex`.

| Paper item | Source location | Lean declaration(s) |
| --- | --- | --- |
| Setting 1 & Subsections 2.1–2.2 | `3revision.tex:250–338` | `Papers.arxiv_2501_08800.FiniteMDP`, `Policy`, `SMPolicy`, `FiniteMDP.episodeLaw`, `FiniteMDP.episodeLawFromInit`, `FiniteMDP.valuePolicy`, `FiniteMDP.valueSM`, `FiniteMDP.optValue`, `FiniteMDP.qValueSM`, `FiniteMDP.optQValue` |
| Theorem 2 & Appendix A | `3revision.tex:339–359`, `1582–1712` | `Papers.arxiv_2501_08800.FiniteMDP.optimal_policy_characterization`, `FiniteMDP.exists_optimal_smPolicy`, `FiniteMDP.valueSM_eq_optValue_of_isArgmaxSupported`, `FiniteMDP.qValueSM_le_optQValue`, `FiniteMDP.valueSM_bellman_identities`, `FiniteMDP.qValueSM_bellman_identities`, `FiniteMDP.qValueSM_eq_optQValue_of_isArgmaxSupported`, `FiniteMDP.optValue_eq_max_optQValue`, `FiniteMDP.optQValue_bellman` |
| Algorithm 1 & Theorem 3 (`\label{mrg}`, `\eqref{cqdev}`) & Section 5 | `3revision.tex:369–448`, `1043–1174` | `Papers.arxiv_2501_08800.FiniteMDP.ae_tendsto_qHat_of_generalAlgorithm`, `FiniteMDP.ae_tendsto_valueSM_of_generalAlgorithm`, `exists_generalAlgorithm_witness` |
| Proposition 4, Section 8 (`\label{counterex}`, `Dessin.pdf`), & Remark 13 | `3revision.tex:466–474`, `1327–1578` | `Papers.arxiv_2501_08800.exists_counterexample_generalAlgorithm_of_gt_half`, `det_orbit_invariant`, `det_orbit_visits_zones_frequently`, `counterexDenseSet` |
| Algorithm 2 & Theorem 5 & Section 6 | `3revision.tex:491–585`, `1176–1240` | `Papers.arxiv_2501_08800.FiniteMDP.ae_tendsto_fvQValue_of_firstVisit`, `FiniteMDP.ae_tendsto_valueSM_of_firstVisit`, `FiniteMDP.firstVisitLaw`, `FiniteMDP.ae_tendsto_fvQValue_firstVisitLaw`, `FiniteMDP.ae_tendsto_valueSM_firstVisitLaw` |
| Assumption 6 | `3revision.tex:604–610` | `Papers.arxiv_2501_08800.FiniteMDP.HasAbsorbingTerminal`, `FiniteMDP.maxTransMatrix`, `terminalHitTime` |
| Remark 7 & Section 7 | `3revision.tex:632–642`, `1241–1326` | `Papers.arxiv_2501_08800.FiniteMDP.valueSM_eq_of_eq_on_compl_terminal`, `FiniteMDP.map_stoppedPath_episodeLaw_eq_of_eq_on_compl_terminal`, `FiniteMDP.ae_terminalHitTime_lt_top`, `FiniteMDP.ae_terminalHitTime_lt_top_episodeLawFromInit` |
| Algorithm 3 & Remark 8 | `3revision.tex:647–734`, `1241–1326` | `Papers.arxiv_2501_08800.FiniteMDP.finiteEpisodeLaw`, `FiniteMDP.ae_truncFv_eq_fv_of_firstVisit`, `FiniteMDP.ae_tendsto_truncFv_of_firstVisit`, `FiniteMDP.map_stoppedPath_finiteEpisodeLaw_eq_firstVisitLaw`, `FiniteMDP.ae_tendsto_valueSM_finiteEpisodeLaw`, `FiniteMDP.ae_tendsto_truncFvQValue_finiteEpisodeLaw` |
| Lemma 9 & Section 3 | `3revision.tex:735–825` | `Papers.arxiv_2501_08800.greedyPolicy`, `epsGreedyPolicy`, `FiniteMDP.evalGreedyOp`, `FiniteMDP.norm_evalGreedyOp_sub_optQValue_le`, `FiniteMDP.isOneSidedAsyncContraction_evalGreedyAsyncOp` |
| Assumption 10 | `3revision.tex:833–846` | `Papers.arxiv_2501_08800.OneSidedAsyncContraction` (recalling `ProbabilityTheory.IsOneSidedAsyncContraction` in `PaperLib.Probability.StochasticApproximation.AsynchronousContractionExt`) |
| Proposition 11 | `3revision.tex:855–889`, `922–1040` | `Papers.arxiv_2501_08800.ae_tendsto_of_oneSidedAsyncContraction` (recalling `ProbabilityTheory.ae_tendsto_of_isOneSidedAsyncContraction_crossFiltration`) |
| Lemma 12 & Appendix A | `3revision.tex:910–920`, `1714–1744` | `Papers.arxiv_2501_08800.ae_tendsto_zero_of_random_robbinsMonro` (recalling `ProbabilityTheory.ae_tendsto_zero_of_random_robbinsMonro`) |

## Module Map

- `Papers/arxiv_2501_08800.lean` — Umbrella module re-exporting all paper modules.
- `Papers/arxiv_2501_08800/Model.lean` — Finite MDP carrier, policies, Ionescu–Tulcea episode laws, $L^2$ bounds, and value/Q-value definitions.
- `Papers/arxiv_2501_08800/OptimalPolicy.lean` — Bellman operators, Banach fixed-point proofs, and Theorem 2 / Appendix A.
- `Papers/arxiv_2501_08800/EpisodeStopping.lean` — First-visit stopping times, first-visit returns, strong Markov conditional expectations and variance bounds, and measurability of `episodeLawFromInit`.
- `Papers/arxiv_2501_08800/EpisodeFiltration.lean` — Multi-episode filtrations, `HasCondEpisodeLaw`, martingale-difference noise estimates, and `multiEpisodeLaw`.
- `Papers/arxiv_2501_08800/Absorbing.lean` — Maximum transition matrix $\bar P$, Assumption 6 (`HasAbsorbingTerminal`), and terminal hitting time $T_\Delta$.
- `Papers/arxiv_2501_08800/AbsorbingRemark.lean` — Remark 7 (invariance on $\Delta$ and almost-sure absorption) and truncated first-visit stopping times and returns.
- `Papers/arxiv_2501_08800/Contraction.lean` — Greedy/$\varepsilon$-greedy policies, Lemma 9 contraction estimate, bridge to `IsOneSidedAsyncContraction`, Step 1 value convergence, and Step 1 intermediate-identity counterexample.
- `Papers/arxiv_2501_08800/GeneralConvergence.lean` — Paper-namespace recalls of Assumption 10, Proposition 11, and Lemma 12.
- `Papers/arxiv_2501_08800/GeneralAlgorithm.lean` — Algorithm 1, Theorem 3, and non-vacuity witness.
- `Papers/arxiv_2501_08800/FirstVisit.lean` — Algorithm 2, Theorem 5, and canonical realization `firstVisitLaw`.
- `Papers/arxiv_2501_08800/FiniteEpisodes.lean` — Algorithm 3, Remark 8, stopped-path law equivalence, and finite-episode convergence.
- `Papers/arxiv_2501_08800/CounterexampleSetup.lean` — One-state two-action MDP, zones $Z_1, \dots, Z_4$, dense invariant set `counterexDenseSet` for all $\gamma \in (1/2, 1)$, and deterministic orbit.
- `Papers/arxiv_2501_08800/Counterexample.lean` — Proposition 4 and Remark 13 (almost-sure non-convergence of Algorithm 1 for every $\gamma \in (1/2, 1)$).
- `PaperLib/Probability/StochasticApproximation/AsynchronousContractionExt.lean` — Reusable paper-independent formalization of random-step Robbins–Monro convergence and one-sided asynchronous stochastic-approximation contractions, together with non-vacuity and sharpness witnesses.
