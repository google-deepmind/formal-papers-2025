# Lonely passenger problem: the more buses there are, the more lonely passengers there will be

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: Lonely passenger problem: the more buses there are, the more lonely passengers there will be
- **Author**: Imre Péter Tóth
- **Copyright**: Copyright © 2025 Imre Péter Tóth (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2501.05758 (`arXiv:2501.05758v1`, submitted `2025-01-10`; journal reference: `arXiv math.PR (2025)`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided without warranties as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2501_05758.lean`, `Papers/arxiv_2501_05758/*.lean`, and `Papers/arxiv_2501_05758/README.md`) is an AI-generated adaptation translating the mathematical definitions, lemmas, propositions, and theorems of `arXiv:2501.05758v1` into Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Overview & Scope

This formalization covers all definitions, lemmas, propositions, theorems, and appendix results of `arXiv:2501.05758v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Model & Conditioning Reduction (Sections 1–2)**: `n` passengers independently and uniformly choose among `k` buses (`busProb k n`), tracking occupied buses (`occupiedBuses`), nonempty bus counts $N^{(k)}_m$ (`nonemptyBusCount`), and lonely passengers $L^{(k)}_m$ (`lonelyCount`), including the prime-power non-coincidence lemma (`busProb_real_ne`), the conditioning symmetry reduction onto the no-empty-buses law $\mathbb{P}^{\mathrm{NE}}_{l,n}$ (`busProb_cond_nonemptyBusCount_eq_noEmptyProb`), and Remark 2.5 (`remark_cond_nonemptyBusCount_le_two_three`).
- **Markov Chain Couplings & Time Reversal (Section 3)**: Finite-horizon inhomogeneous Markov chains (`IsInhomMarkovChain`), pure birth and pure death chains (`IsPureBirthChain`, `IsPureDeathChain`), stochastic dominance for pure birth chains (`birth_process_dominance`, Lemma 3.1) and unconditioned nonempty bus counts (`nonempty_bus_dominance_1`, Lemma 3.2), preservation of the Markov property under terminal-value conditioning (`isInhomMarkovChain_cond_terminal`, Lemma 3.3), and time reversal (`revTrajectory`, Section 3.4).
- **Lonely-Passenger Stochastic Dominance (Section 4 & Main Theorem 1.1)**: Time-reversed pure-death law of $\tilde{N}^{(l,n)}_\bullet$ and dominance $\tilde{N}^{(l,n)}_\bullet \succeq \tilde{N}^{(l-1,n)}_\bullet$ (`nonempty_bus_dominance_2`, Lemma 4.2), monotonicity in $l$ of the probability that passenger $1$ is lonely under $\mathbb{P}^{\mathrm{NE}}_{l,n}$ (`first_passenger_lonely`, Lemma 4.3), monotone-difference coupling of $\tilde{N}^{(l,n)}_\bullet$ and $\tilde{N}^{(l-1,n)}_\bullet$ (`nonempty_bus_dominance_3`, Lemma 4.4), stochastic dominance $\tilde{L}^{(l,n)}_\bullet \succeq \tilde{L}^{(l-1,n)}_\bullet$ (`L_l_n_dominance`, Proposition 4.5), strict stochastic dominance $L^{(k+1)}_n \succ L^{(k)}_n$ and strict monotonicity $p_{n,k+1} > p_{n,k}$ for all $n > 1$ and $k \ge 1$ (`L_k_n_dominance`, Theorem 1.1), and the $n = 1$ boundary remark (`lonelyCount_one_eq_one`, `L_k_one_nonStrict`).
- **Appendix Connections (Appendix A.1 & A.2)**:
  - **Appendix A.1**: Conditional implication showing that László Márton Tóth's tree-regeneration dominance conjecture (`SimpleGraph.TreeRegenerationDominanceConjecture`) implies his event-probability conjecture (`SimpleGraph.TreeRegenerationEventConjecture`) (`treeRegenerationDominanceConjecture_implies_eventConjecture`), with both open conjectures stated explicitly as `Prop` hypotheses in `PaperLib.Probability.RandomWalk.TreeRegeneration.Conjecture`.
  - **Appendix A.2**: Both the probabilistic proof via Lemma 4.3 (`stirlingSecond_ratio_le_probabilistic`) and the combinatorial Touchard/Newton proof (`stirlingSecond_ratio_le_combinatorial`) of the log-concavity ratio inequality $S(n - 1, k - 1) / S(n, k) \le S(n - 1, k) / S(n, k + 1)$ for Stirling numbers of the second kind.

## Module & Section Map

| Source (`arXiv:2501.05758v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (`thm:L_k_n_dominance`) | `Papers/arxiv_2501_05758/LonelyDominance.lean` | `L_k_n_dominance`, `lonelyCount_stochDomRV`, `somePassengerLonelyProb_strictMono`, `lonelyCount_one_eq_one` |
| Section 2 (`lem:bus_prob_ne`, `lem:bus_prob_cond_nonempty`, `rem:cond_nonempty_le_2_3`) | `Papers/arxiv_2501_05758/Model.lean` | `BusConfig`, `busProb`, `nonemptyBusCount`, `lonelyCount`, `busProb_real_ne`, `noEmptyProb`, `busProb_cond_nonemptyBusCount_eq_noEmptyProb`, `remark_cond_nonemptyBusCount_le_two_three` |
| Section 3.1 (`lem:birth_process_dominance`) | `Papers/arxiv_2501_05758/MarkovCoupling.lean` | `IsInhomMarkovChain`, `IsPureBirthChain`, `IsPureDeathChain`, `birth_process_dominance`, `death_process_coalescing_dominance`, `exists_death_process_monotone_diff_coupling` |
| Sections 3.2–3.4 (`lem:nonempty_bus_dominance_1`, `lem:MC_conditioning`, `sec:time_reverse`) | `Papers/arxiv_2501_05758/TimeReversal.lean` | `nonempty_bus_dominance_1`, `isInhomMarkovChain_cond_terminal`, `revTrajectory`, `isPureDeathChain_map_revTrajectory`, `cond_terminal_map_revTrajectory_comm` |
| Section 4 (`lem:first_passenger_lonely`, `prop:L_l_n_dominance`) & Appendix A.2 | `Papers/arxiv_2501_05758/TrajectoryLaw.lean` | `firstPassengerLonelyEvent`, `firstLonelyFactor`, `noEmptyProb_real_firstPassengerLonely_eq_integral`, `condLonelyLaw`, `condLonelyCoupling`, `noEmptyProb_real_firstPassengerLonely_eq_stirlingSecond_div` |
| Section 4 (`lem:nonempty_bus_dominance_2`, `lem:nonempty_bus_dominance_3`, `prop:L_l_n_dominance`) & Appendix A.1–A.2 | `Papers/arxiv_2501_05758/LonelyDominance.lean` | `nonempty_bus_dominance_2`, `first_passenger_lonely`, `nonempty_bus_dominance_3`, `L_l_n_dominance`, `L_k_n_dominance`, `treeRegenerationDominanceConjecture_implies_eventConjecture`, `stirlingSecond_ratio_le_probabilistic`, `stirlingSecond_ratio_le_combinatorial` |
