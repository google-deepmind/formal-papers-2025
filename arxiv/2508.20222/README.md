# Formalization of *The Ordered Zeckendorf Game* (`arXiv:2508.20222v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The items below document minor proof and diagram discrepancies encountered when formalizing the compiled LaTeX source `3.0_version_post_submission_edits.tex` of Ivan Bortnovskyi, Michael Lucas, Steven J. Miller, Iana Vranesko, Ren Watson, and Cameron White, *The Ordered Zeckendorf Game* (`arXiv:2508.20222v2`). In every case, the main theorem statements of the paper remain valid and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Endgame State Transitions in Figure 1 and Proof of Lemma 1.9

- **Source location**: `3.0_version_post_submission_edits.tex` (`arXiv:2508.20222v2`), Section 1.2 (Figure 1) and Section 3 (proof of Lemma 1.9).
- **Note**: The proof of Lemma 1.9 assumes that at least two consecutive $F_2$ terms are present (`2 ≤ s.count 2`), under which the next non-normalization step splits $(F_2, F_2) \to (F_1, F_3)$ and the eight directed edges drawn in Figure 1 (`Fig1Adj`) capture every normalized macro-step transition. In the endgame of a Long Game Strategy play when fewer than two copies of $F_2$ remain (`s.count 2 < 2`), Priority 4 merges adjacent terms directly, producing two additional transitions out of `No Repetitions`:
  1. `No Repetitions → State 2` (repeated $F_4$), when $(F_2, F_3)$ merges into $F_4$ adjacent to an existing $F_4$;
  2. `No Repetitions → State 3` (repeated $F_j$ with $j \ge 5$), when $(F_{j-2}, F_{j-1})$ merges into $F_j$ adjacent to an existing $F_j$.
- **Lean counterexample & resolution**:
  - `Papers.arxiv_2508_20222.errata_fig1_noRepetitions_to_stateTwo` (`Papers/arxiv_2508_20222/Conjectures.lean`) verifies that the LGS play from `initialState 10` reaches the normalized state `[2, 3, 4]` (in `noRepetitions`) after 37 moves and steps via Priority-4 merge to `[4, 4]` (in `stateTwo`), where `¬ Fig1Adj .noRepetitions .stateTwo`.
  - `Papers.arxiv_2508_20222.errata_fig1_noRepetitions_to_stateThree` (`Papers/arxiv_2508_20222/Conjectures.lean`) verifies that the LGS play from `initialState 16` reaches the normalized state `[3, 4, 5]` (in `noRepetitions`) after 104 moves and steps via Priority-4 merge to `[5, 5]` (in `stateThree`), where `¬ Fig1Adj .noRepetitions .stateThree`.
  - `fig1Adj_of_lgsMacroStep_of_two_le_count` (`Papers/arxiv_2508_20222/HigherRepetitions.lean`) proves that Figure 1 (`Fig1Adj`) holds whenever `2 ≤ s.count 2`, `fullLGSHigherAdj_of_lgsMacroStep` proves that the completed transition relation `FullLGSHigherAdj` holds unconditionally for all normalized LGS macro-steps, and Lemma 1.9 (`higher_repetitions_invariant` and `higherTerms_atMostOneRepetition`) holds unconditionally for all $n$.

### 2. Swapped Odd/Even Parity Labels in Phase 1 of Theorem 1.10

- **Source location**: `3.0_version_post_submission_edits.tex` (`arXiv:2508.20222v2`), Section 3 (proof of Theorem 1.10).
- **Note**: The Phase 1 discussion writes that for $n$ odd, the initial phase sum $\sum_{j=0}^{\lfloor (n-2)/2 \rfloor} (n - 2j - 1)$ equals $n^2/4$ and terminates at $(F_1, F_2, F_2, \dots, F_2)$, whereas for $n$ even it equals $(n^2 - 1)/4$ and terminates at $(F_2, F_2, \dots, F_2)$. The parity labels are swapped:
  - For even $n = 2r$, the sum $(2r - 1) + (2r - 3) + \dots + 1$ equals $r^2 = n^2/4$ and terminates at $(F_2, \dots, F_2)$ with zero copies of $F_1$.
  - For odd $n = 2r + 1$, the sum $(2r) + (2r - 2) + \dots + 2$ equals $r(r + 1) = (n^2 - 1)/4$ and terminates at $(F_1, F_2, \dots, F_2)$ with one copy of $F_1$.
- **Lean counterexample & resolution**:
  - `Papers.arxiv_2508_20222.errata_phase1_parity_swap` (`Papers/arxiv_2508_20222/Conjectures.lean`) verifies both parities concretely: from `initialState 4` (even), Phase 1 takes `4 = 4 ^ 2 / 4` LGS steps to `[2, 2]` (`count 1 = 0`), and from `initialState 5` (odd), Phase 1 takes `6 = (5 ^ 2 - 1) / 4` LGS steps to `[1, 2, 2]` (`count 1 = 1`).
  - `lgsPlay_phaseOne` (`Papers/arxiv_2508_20222/LowerBound.lean`) proves the uniform formula $\lfloor n/2 \rfloor (n - \lfloor n/2 \rfloor)$ ending at `List.replicate (n % 2) 1 ++ List.replicate (n / 2) 2` for every $n \in \mathbb{N}$.

### 3. Minor Indexing Bound in Phase 2 of Theorem 1.10

- **Source location**: `3.0_version_post_submission_edits.tex` (`arXiv:2508.20222v2`), Section 3 (proof of Theorem 1.10, immediately following Equation (1)).
- **Note & resolution**: After bounding the number of higher-index terms by $c_n := \log_\phi(\sqrt{5}n + 1/2) - 1$, the proof states that a normalized $k$-tuple containing no copies of $F_1$ has at least $k - c_n - 1$ copies of $F_2$ (yielding $2k - 2c_n - 4$ moves per length-reduction round). Since there are no copies of $F_1$ and at most $c_n$ higher-index terms, there are in fact at least $k - c_n$ copies of $F_2$; our formalization (`lgs_reduce_length_step` and `lgsLength_ge_real_sub_log` in `Papers/arxiv_2508_20222/LowerBound.lean`) uses this direct bound to obtain $2k - 2c_n - 2$ moves per round and evaluates the resulting finite sum directly.

## Source & Attribution

- **Title**: *The Ordered Zeckendorf Game*
- **Author(s)**: Ivan Bortnovskyi, Michael Lucas, Steven J. Miller, Iana Vranesko, Ren Watson, Cameron White
- **Copyright**: Copyright © 2025–2026 Ivan Bortnovskyi, Michael Lucas, Steven J. Miller, Iana Vranesko, Ren Watson, Cameron White (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.20222v2 (`arXiv:2508.20222v2`); arXiv math.NT, math.CO (2025; v2, 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** Open conjectures are formalized as explicit `Prop` predicates (`LongestStrategyConjecture` and `LogGaussianConjecture`) rather than axioms.

## Overview & Mathematical Scope

This directory contains a Lean 4 formalization of the compiled definitions, propositions, lemmas, theorems, and corollaries of Ivan Bortnovskyi, Michael Lucas, Steven J. Miller, Iana Vranesko, Ren Watson, and Cameron White, *The Ordered Zeckendorf Game* (`arXiv:2508.20222v2`, `3.0_version_post_submission_edits.tex`), isolated inside `namespace Papers.arxiv_2508_20222`.

All proved theorems in `Papers.arxiv_2508_20222` are verified unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), including a self-contained proof of the $3n + 1$ upper bound on split and merge moves (`nonSwitchCount_le`) used in Theorem 1.11. The paper's two open conjectures—optimality of the Long Game Strategy (Conjecture 1.7) and log-Gaussian convergence / symmetric asymptotic win probability under uniform random play (Conjecture 3.2)—are formalized as explicit `Prop` predicates (`LongestStrategyConjecture` and `LogGaussianConjecture`) rather than axioms.

For empirical simulations reported in Sections 3–4 and the Appendix (10,000-trial random-play histograms for $n = 150$, numerical estimation of the second-order constant for $n \le 25$, and exhaustive game-tree search for $6 \le n \le 25$), we formalize exact uniform random-play probability distributions (`randomPlayLengthProb`, `randomPlayer1WinProb`), exact small-$n$ evaluations of `lgsLength` ($0 \le n \le 6$) and `maxGameLength` ($0 \le n \le 5$), and impartial game P/N-position winning-strategy certificates for $1 \le n \le 5$.

## Module Organization & Source Correspondence

| Module | Compiled Source (`3.0_version_post_submission_edits.tex`) | Key Lean Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2508_20222.lean` | Umbrella export | Exports all modules in `Papers.arxiv_2508_20222` |
| `Papers/arxiv_2508_20222/Game.lean` | Definition 1.2, Theorem 1.3, Theorem 1.5 (Sections 1.2 & 2) | `paperFib`, `IsValidState`, `initialState`, `orderedZeckendorf`, `zeckendorfCount`, `MoveKind`, `StepAt`, `Move`, `gameDigraph`, `isSink_iff_orderedZeckendorf`, `monovariant`, `monovariant_lt_of_move`, `gameWF`, `gameOutFinite`, `maxGameLength`, `termination_and_final_state`, `maxGameLength_le` |
| `Papers/arxiv_2508_20222/ShortestGame.lean` | Proposition 1.4 (Sections 1.2 & 3) | `minGameLength`, `length_eq_of_stepAt`, `sub_zeckendorfCount_le_of_play`, `IsMergeOnlyMove`, `MergeOnlyPlay`, `exists_shortest_mergeOnlyPlay`, `shortest_game_length` |
| `Papers/arxiv_2508_20222/ClassicalGame.lean` | Definition 1.1 (Section 1.1) and classical shortest-game equivalence remark (Section 3) | `IsValidClassicalState`, `classicalInitialState`, `classicalSumFib`, `ClassicalMoveKind`, `ClassicalStep`, `ClassicalMove`, `classicalGameDigraph`, `ClassicalPlay`, `classicalMinGameLength`, `classicalGameDigraph_isSink_iff`, `classical_shortest_game_length`, `classicalStep_witnesses` |
| `Papers/arxiv_2508_20222/UpperBound.lean` | Theorem 1.11 (Sections 1.2 & 3) | `HasStepCounts`, `splitMergePotential`, `nonSwitchCount_le`, `stonePotential`, `four_mul_switchCount_add_stonePotential_le`, `stonePotential_orderedZeckendorf_ge`, `maxGameLength_le_real_sub_one_eighth`, `refined_upper_bound_termination` |
| `Papers/arxiv_2508_20222/LGS.lean` | Definition 1.6 (Section 1.2) | `IsSplitAt`, `HasSwitch`, `HasMergeOnes`, `HasSplit`, `HasMerge`, `IsLGSStep`, `LGSPlay`, `IsMaximalLGSPlay`, `lgsNext`, `invCount`, `sortState`, `SwitchChain`, `lgsLength`, `length_eq_lgsLength_of_isMaximalLGSPlay`, `lgsLength_le_maxGameLength` |
| `Papers/arxiv_2508_20222/HigherRepetitions.lean` | Definition 1.8, Lemma 1.9, Figure 1 (Sections 1.2 & 3) | `lowerTerms`, `higherTerms`, `eq_lowerTerms_append_higherTerms`, `HigherRepState`, `HasHigherRepetition`, `IsNormalizedLGSState`, `NormStep`, `LGSMacroStep`, `Fig1Adj`, `FullLGSHigherAdj`, `higher_repetitions_invariant`, `higherTerms_atMostOneRepetition`, `fig1Adj_of_lgsMacroStep_of_two_le_count`, `fullLGSHigherAdj_of_lgsMacroStep` |
| `Papers/arxiv_2508_20222/LowerBound.lean` | Equation (1), Theorem 1.10, Corollary 1.12 (Sections 1.2 & 3) | `lgsHigherBound`, `higherTermMaxCount`, `length_higherTerms_le`, `lgsPlay_phaseOne`, `lgs_reduce_length_step`, `lgsLength_ge_phaseOne_add_sum`, `lower_bound_termination`, `maxGameLength_asymp`, `maxGameLength_sub_half_sq_isTheta` |
| `Papers/arxiv_2508_20222/Conjectures.lean` | Conjecture 1.7 (Section 1.2), Conjecture 3.2 (Section 3), Section 4, Formalization notes & non-vacuity witnesses | `LongestStrategyConjecture`, `lgsLength_eq_maxGameLength_of_le_five`, `lgsLength_refined_upper_bound_of_conjecture`, `stepAt_unique_of_eq`, `randomPlayLengthProb`, `sum_randomPlayLengthProb_Icc_eq_one`, `randomPlayer1WinProb`, `LogGaussianConjecture`, `isPPosition_initialState_one`, `isNPosition_initialState_two`–`five`, `errata_fig1_noRepetitions_to_stateTwo`, `errata_fig1_noRepetitions_to_stateThree`, `errata_phase1_parity_swap`, `fig1Adj_macroStep_witness` |
