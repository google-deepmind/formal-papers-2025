# A Direct Reduction from Stochastic Parity Games to Simple Stochastic Games

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Raphaël Berthon, Joost-Pieter Katoen, and Zihan Zhou, *"A Direct Reduction from Stochastic Parity Games to Simple Stochastic Games"* (`arXiv:2506.06223v1`). All definitions and theorems live in `namespace Papers.arxiv_2506_06223` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on `Mathlib`, `TauCeti`, and `Cslib`.

## Source & Attribution

- **Title**: *A Direct Reduction from Stochastic Parity Games to Simple Stochastic Games*
- **Author(s)**: Raphaël Berthon, Joost-Pieter Katoen, Zihan Zhou
- **Copyright**: Copyright (c) 2025 Raphaël Berthon, Joost-Pieter Katoen, Zihan Zhou (`\Copyright{Rapha\"el Berthon, Joost-Pieter Katoen, Zihan Zhou}`)
- **Source**: https://arxiv.org/abs/2506.06223v1 (`arXiv:2506.06223v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2506_06223.MarkovChain` | Discrete-time Markov chains (`Cslib.Probability.MarkovChain`), path measures (`TauCeti.Probability.markovChainLaw`), Theorem 1 (`th:reachability`), and Theorem 2 (`th:limitMarkov`). |
| `Papers.arxiv_2506_06223.LowerBound` | Lemma `lm:lower_bound_general`, worst-case Markov chain equality (`fig:worst-case-mc`), Lemma `lm:decreasing_reachability`, repaired Algorithm `DFV` (`dfv_reduce_frontier`), and counterexample for Remark `rm:all_can_reach`. |
| `Papers.arxiv_2506_06223.StochasticGame` | Stochastic arenas, general and pure memoryless strategies, reachability and parity objectives, play measures, game values, and saddle-point determinacy. |
| `Papers.arxiv_2506_06223.ReachabilityDeterminacy` | Pure memoryless determinacy for finite-state stochastic reachability games (SRGs / SSGs) via discounted Bellman contraction. |
| `Papers.arxiv_2506_06223.ParityMDP` | End-component limit behavior and pure memoryless best responses for finite-state stochastic parity MDPs and games. |
| `Papers.arxiv_2506_06223.Gadget` | Gadget SSG construction `G̃` (`GadgetVertex V`, size `2 |V| + 2`), pure memoryless strategy bijections, and Lemma `lm:formal-crosspath`. |
| `Papers.arxiv_2506_06223.GadgetBounds` | Lemma `lm:formal-wineven` (even and odd BSCC cases) and Lemma `lm:interval`. |
| `Papers.arxiv_2506_06223.Determinacy` | Corollaries `coro:actual-crosspath` and `coro:actual-wineven`, plus Theorem 4 (`th:determinacy`) and Corollary 5 (`corollary:pms`) for all finite-state SPGs. |
| `Papers.arxiv_2506_06223.Reduction` | Lemma `lm:epsilon`, Theorem `th:reduction`, Lemma `lm:ar-alpha`, priority compression, Theorem `th:size` (`O(n^5 log M)` binary size), and the 6-vertex running-example witness (`running_example_witness`). |

## Formalized Results

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Theorem 1 (`th:reachability`, `main.tex:534`) | `Papers.arxiv_2506_06223.reachability_unique_solution`, `reachability_eq_of_solution` |
| Theorem 2 (`th:limitMarkov`, `main.tex:552`) | `Papers.arxiv_2506_06223.limit_behavior_markov_chain`, `limit_behavior_markov_chain_real` |
| Definition 3 (`def:stochastic_games`, `main.tex:667`) | `Papers.arxiv_2506_06223.StochasticArena`, `reachObjective`, `parityObjective` |
| Theorem 4 (`th:determinacy`, `main.tex:693`) | `Papers.arxiv_2506_06223.srg_determinacy`, `spg_determinacy`, `srg_pure_memoryless_determinacy`, `spg_pure_memoryless_determinacy` |
| Corollary 5 (`corollary:pms`, `main.tex:706`) | `Papers.arxiv_2506_06223.srg_determinacy`, `spg_determinacy` |
| Gadget construction (`subsec:gadgets`, `main.tex:737`) | `Papers.arxiv_2506_06223.GadgetVertex`, `gadgetArena`, `card_gadgetVertex`, `liftPureEve`, `liftPureAdam`, `gadgetMC` |
| Lemma `lm:formal-crosspath` (`main.tex:896`) | `Papers.arxiv_2506_06223.formal_crosspath`, `formal_crosspath_of_le` |
| Lemma `lm:formal-wineven` (`main.tex:972`) | `Papers.arxiv_2506_06223.formal_wineven_even`, `formal_wineven_odd`, `formal_wineven_even_of_le`, `formal_wineven_odd_of_le` |
| Lemma `lm:interval` (`main.tex:994`) | `Papers.arxiv_2506_06223.interval_bounds` |
| Lemma `lm:epsilon` (`main.tex:1017`) | `Papers.arxiv_2506_06223.epsilon_lower_bound` |
| Theorem `th:reduction` (`main.tex:1075`) | `Papers.arxiv_2506_06223.direct_reduction_eve`, `direct_reduction_adam`, `direct_reduction_values` |
| Lemma `lm:ar-alpha` (`main.tex:1122`) | `Papers.arxiv_2506_06223.arrange_alpha_crosspath`, `arrange_alpha_wineven` |
| Theorem [From Theorem 1 in Andersson–Miltersen 2009] (`main.tex:1143`) | *(omitted — out-of-scope cited Turing-machine complexity theorem)* |
| Theorem `th:size` (`main.tex:1150`) | `Papers.arxiv_2506_06223.polynomial_size_reduction`, `priority_compression` |
| Lemma `lm:lower_bound_general` (`main.tex:1189`) | `Papers.arxiv_2506_06223.lower_bound_sink_reachability` |
| Remark `fig:worst-case-mc` (`main.tex:1268`) | `Papers.arxiv_2506_06223.worstCaseMC`, `worst_case_mc_equality` |
| Lemma `lm:decreasing_reachability` (`main.tex:1631`) | `Papers.arxiv_2506_06223.non_increasing_reachability` |
| Algorithm `DFV` (`main.tex:1564`) | `Papers.arxiv_2506_06223.dfv_reduce_frontier` |
| Corollary `coro:actual-crosspath` (`main.tex:1933`) | `Papers.arxiv_2506_06223.actual_crosspath`, `actual_crosspath_of_le`, `actual_crosspath_bound` |
| Corollary `coro:actual-wineven` (`main.tex:1986`) | `Papers.arxiv_2506_06223.actual_wineven_even`, `actual_wineven_odd`, `actual_wineven_bound` |
| Running example (Figures 2–3, `main.tex:566`) | `Papers.arxiv_2506_06223.runningExampleArena`, `running_example_witness` |

## Formalization Notes

- **Algorithm `DFV` pivot selection (`rm:all_can_reach`, `main.tex:1579`, `arXiv:2506.06223v1`)**: In Appendix A.2, Remark `rm:all_can_reach` states that Algorithm `DFV` can reduce the frontier set `V_F` to a singleton while selecting each redirection target `v_p` from `V_T \ V_F`. When every transient state already has a direct positive transition to `v_b`, we have `V_F = V_T` and hence `V_T \ V_F = ∅` while `|V_F| ≥ 2`. The public theorem `Papers.arxiv_2506_06223.remark_dfv_empty_nonfrontier_counterexample` (`Papers/arxiv_2506_06223/LowerBound.lean`) exhibits a 4-state Markov chain satisfying all standing hypotheses of Step 4 with `|V_F| = 2` and `V_T \ V_F = ∅`. Allowing the redirection target `v_p` to be chosen from `V_T \ {v_f}` (specifically, any distinct frontier vertex `v_p ∈ V_F \ {v_f}`, without requiring minimal `Pr(Reach(v_b))`, as proved in `Papers.arxiv_2506_06223.dfv_reduce_frontier`) repairs Algorithm `DFV` while preserving every invariant needed for Lemma `lm:formal-crosspath` and all downstream theorems.
- **Explicit polynomial base in Theorem `th:size` (`main.tex:1156`, `arXiv:2506.06223v1`)**: The existential statement of Theorem `th:size` (`polynomial_size_reduction`) holds verbatim as stated. In the proof (`main.tex:1156`), substituting `δ_min ≥ 1 / M` and `1 - δ_min ≥ 1 / 2` into Lemma `lm:ar-alpha` Part 2 yields `(1 / (2 M^n)) / (8 (n!)^2 M^(2n^2) + 1) = 1 / (16 (n!)^2 M^(2n^2 + n) + 2 M^n)`. Using `B = 16 (n!)^2 M^(2n^2 + n) + 2 M^n` (rather than `+ 1`) satisfies Lemma `lm:ar-alpha` directly for all `n ≥ 1` and `M ≥ 2` while retaining the exact `O(n^5 log M)` binary encoding bound (`≤ 120 n^5 log₂ M`).
- **Cited background theorems proved from scratch**: Theorems 1, 2, 4, and Corollary 5 (cited in the paper from Baier–Katoen, Martin, and Chatterjee–Majumdar–Henzinger) are proved unconditionally under standard Lean axioms in `MarkovChain.lean`, `ReachabilityDeterminacy.lean`, `ParityMDP.lean`, and `Determinacy.lean`, without introducing any external axioms.
- **Omitted cited complexity theorem (`main.tex:1143`)**: The unlabelled cited background complexity theorem *Theorem [From Theorem 1 in Andersson–Miltersen 2009]* (`main.tex:1143`), stating polynomial-time equivalence of solving SPGs and SSGs under unary or binary encoding, is intentionally omitted as out-of-scope Turing-machine complexity theory.
