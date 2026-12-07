# Formalization of `arXiv:2505.02765`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *An Almost Tight Lower Bound for Plurality Consensus with Undecided State Dynamics in the Population Protocol Model*
- **Author(s)**: Antoine El-Hayek, Robert Elsässer, Stefan Schmid
- **Copyright**: Copyright © 2025 the author(s) (Antoine El-Hayek, Robert Elsässer, Stefan Schmid)
- **Source**: https://arxiv.org/abs/2505.02765 (`arXiv:2505.02765v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all results of `arXiv:2505.02765` in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero megatheorem axioms. The formalization models the population protocol framework and the unconditional Undecided State Dynamics (USD) over a finite clique `V` with `k + 1` states (`Option (Fin k)`), proves both Appendix A probabilistic tools (the Oliveto–Witt negative drift theorem and Bernstein's inequality) unconditionally, establishes all four Section 3 lemmas, proves the main stabilization-time lower bound (Theorem 3.5) for both base-2 and natural logarithms, and provides an explicit non-vacuity witness with initial majority bias $\omega(\sqrt{n \log n})$.

## Module Organization

- `Papers/arxiv_2505_02765.lean`: Public umbrella module exporting the full formalization under `namespace Papers.arxiv_2505_02765`.
- `Papers/arxiv_2505_02765/Defs.lean`: Population protocol framework (`DistinctPair`, `PopulationProtocol`, `protocolChain`, `protocolProcess`), Markov suffix/prefix trajectory laws, USD transitions (`usdTransition`, `usdProtocol`, `usdChain`, `usdProcess`), opinion/undecided counters (`opinionCount`, `undecidedCount`, `opinionDiff`, `maxOpinionDiff`), stabilization and consensus predicates (`IsStableConfig`, `IsConsensusConfig`, `StabilizedBy`, `ConsensusBy`), absorbing-state invariance, and exact one-step drift and transition-probability identities.
- `Papers/arxiv_2505_02765/Appendix.lean`: Unconditional formalization of Theorem A.1 (`oliveto_witt_negative_drift`, `oliveto_witt_negative_drift_sharp`) along `Cslib.Probability.PMF.seqProcess`, and Theorem A.2 (`bernstein_inequality`) recalled from `TauCeti.Probability.Moments.Bernstein`.
- `Papers/arxiv_2505_02765/RandomWalk.lean`: Adaptive integer random-walk concentration bound (`adaptive_random_walk_upper_bound`) and Lemma 3.2 (`lemma_randomwalk`) via direct moment-generating-function monotonicity, Bennett's inequality, and Ville's maximal inequality (`Cslib.Probability.PMF.seqProcess_ville_le`).
- `Papers/arxiv_2505_02765/UndecidedBound.lean`: Equilibrium threshold `undecidedThreshold`, high-probability bound `undecidedUpperBound`, exact Cauchy–Schwarz negative drift (`undecided_expected_drift_le`), uniform-over-time bound (`undecided_count_upper_bound_all_steps`), and Lemma 3.1 (`lemma_stableu`).
- `Papers/arxiv_2505_02765/OpinionGrowth.lean`: Halted random-walk stopping machinery, Lemma 3.3 (`lemma_xone`), parameterized pairwise-difference phase bound (`deltas_phase_bound_given_goodU`), and Lemma 3.4 (`lemma_deltas`).
- `Papers/arxiv_2505_02765/MainTheorem.lean`: Finite-horizon doubling induction (`doubling_induction_bound`, `not_stabilizedBy_of_doubling_induction`), Theorem 3.5 (`main_theorem_lower_bound_logb2` and `main_theorem_lower_bound`), and concrete biased initial-configuration witness (`witnessK`, `witnessBias`, `witnessInitConfig`, `exists_biased_initial_config_lower_bound`).

## Formalized Results

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2505_02765.*`) | Summary |
| :--- | :--- | :--- |
| Section 1.1 (`main.tex:144-168`) | `PopulationProtocol`, `protocolChain`, `usdTransition`, `usdProtocol`, `usdChain`, `usdProcess`, `IsStableConfig`, `StabilizedBy` | Clique population protocol model and unconditional $(k+1)$-state Undecided State Dynamics |
| Lemma 3.1 (`\label{lem:stableu}`, `main.tex:373-375`) | `undecided_count_upper_bound_all_steps`, `lemma_stableu` | With probability $\ge 1 - n^{-4}$, $u(t) \le \frac{n}{2} - \frac{n}{4k} + \frac{10n}{(k-1)^2} + 2641\sqrt{n \log n}$ for all $t \le \tau \le n^4$ |
| Lemma 3.2 (`\label{thm:randomwalk}`, `main.tex:430-435`) | `adaptive_random_walk_upper_bound`, `lemma_randomwalk` | Adaptive integer random walk stays strictly below $T$ for all $t < \min\{T/(2q), n^2\}$ with probability $\ge 1 - n^{-2}$ |
| Lemma 3.3 (`\label{lem:xone}`, `main.tex:472-478`) | `lemma_xone` | Any fixed opinion starting at $x_i(t_0) \le 3n/(2k)$ ($t_0 \le n^2$) stays below $2n/k$ for $kn/25$ interactions with probability $\ge 1 - 2n^{-2}$ |
| Lemma 3.4 (`\label{lem:deltas}`, `main.tex:519-523`) | `deltas_phase_bound_given_goodU`, `lemma_deltas` | Pairwise opinion differences starting $\le \alpha/2$ stay below $\alpha$ for $kn/24$ interactions with probability $\ge 1 - 2k^2/n^2$ |
| Theorem 3.5 (`main.tex:576-577`) | `doubling_induction_bound`, `main_theorem_lower_bound_logb2`, `main_theorem_lower_bound` | For $k = \omega(1)$, $k = o(\sqrt{n}/\log n)$, and initial max gap $O((\sqrt{n}/(k\log n))^{1/4}\sqrt{n\log n})$, USD does not stabilize in $(kn/25)\log(\sqrt{n}/(k\log n))$ interactions with probability $\ge 1 - n^{-3}$ |
| Abstract witness (`main.tex:120-121`) | `witnessK`, `witnessBias`, `witnessInitConfig`, `exists_biased_initial_config_lower_bound` | Explicit family with $k(n) = \max(1, \lfloor n^{1/4}\rfloor)$ and initial bias $\omega(\sqrt{n\log n})$ witnessing Theorem 3.5 |
| Theorem A.1 (`\label{thm:driftlowbound}`, `main.tex:611-621`) | `oliveto_witt_negative_drift_sharp`, `oliveto_witt_negative_drift` | Oliveto–Witt negative drift theorem with explicit universal constant $40$ |
| Theorem A.2 (`\label{thm:bernstein}`, `main.tex:623-630`) | `bernstein_inequality` | Bernstein's inequality for independent bounded zero-mean random variables (via `TauCeti.Probability.Moments.Bernstein`) |

## Upstream Reuse

This formalization builds directly on canonical upstream libraries without duplicating them:

- `TauCeti.Probability.Moments.Bernstein`: `ProbabilityTheory.iIndepFun.measureReal_sum_ge_le_of_ae_le` (Theorem A.2).
- `CslibFrontier.Probability.MarkovChain.Basic`: `Cslib.Probability.MarkovChain` (Markov chain carrier for `protocolChain` and `usdChain`).
- `CslibFrontier.Probability.Azuma`: `Cslib.Probability.PMF.seqProcess` (sequential trajectory process).
- `CslibFrontier.Probability.Freedman`: `Cslib.Probability.PMF.seqProcess_ville_le` (Ville's maximal supermartingale inequality).
- `CslibFrontier.Probability.BennettStep`: `Real.exp_sub_one_sub_le_mul_sq`, `Cslib.Probability.bennett_laplace_exponent_eq`, `Cslib.Probability.exp_neg_klFun_le_exp_bernstein`.
- `CslibFrontier.Probability.PMF.{Event,EventBind,Expect,Map,ToReal,Uniform,Union}`: PMF outer-measure, union-bound, expectation, and uniform-distribution APIs.

## Proof and Modeling Notes

- **Symmetric USD interaction**: Consistent with the exact transition probabilities in `main.tex:380,489,534`, `usdTransition` updates both `(some i, none)` and `(none, some j)` symmetrically so that either ordering of a decided/undecided pair causes the undecided agent to adopt the opinion.
- **Direct MGF proof of Lemma 3.2**: Rather than constructing an auxiliary coupled walk with step probability $(p(t) - q)/2$ (which can be negative when $p(t) < q$, e.g. for halted processes), `adaptive_random_walk_upper_bound` proves the step-by-step exponential supermartingale directly via MGF monotonicity and Ville's inequality, establishing the exact Lemma 3.2 conclusion for all adaptive $0 \le p(t) \le p$ and $-p(t) \le q(t) \le q$.
- **Exact constant $k/25$ in Theorem 3.5**: `deltas_phase_bound_given_goodU` combines the deterministic count bound $x_i \le n/k + \alpha$ with a last-crossing decomposition at $\lfloor \alpha/2 \rfloor$ and parameter $c_q = 7/2$ ($\tau = \lfloor kn/14 \rfloor$) up to $\alpha \le n/(16k)$, yielding at least $\frac{3}{4}\log_2(\sqrt{n}/(k\log n))$ phases and proving the literal $\frac{k}{25}\log(\frac{\sqrt{n}}{k\log n})$ parallel-time lower bound for both base-2 and natural logarithms.
