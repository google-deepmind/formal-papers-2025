# On Robust Popular Matchings with Tie-Bounded Preferences and Stable Matchings with Two-Sided Ties

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Koustav De, *"On Robust Popular Matchings with Tie-Bounded Preferences and Stable Matchings with Two-Sided Ties"* (`arXiv:2510.25209v1`).

## Source & Attribution

- **Title**: *On Robust Popular Matchings with Tie-Bounded Preferences and Stable Matchings with Two-Sided Ties*
- **Author(s)**: Koustav De
- **Copyright**: Koustav De
- **Source**: https://arxiv.org/abs/2510.25209 (`arXiv:2510.25209v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes all sound definitions, structural theorems, hybrid-instance reductions, stability reductions, and polynomial-time complexity certificates (`Cslib.Complexity.P`) of `arXiv:2510.25209v1`, together with sharp repairs for three localized case-analysis / algorithm issues and public, `sorry`-free disproofs on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) for two key claims that do not hold as stated:

1. **Refuted Structural Characterization (Theorem 3, `main.tex:322-330`)**: Both directions of the claimed alternating-path/cycle characterization of popular matchings in the Two-Sided Model with One-Sided Ties are refuted via explicit small finite counterexamples (`twoSided_chrc_backward_false`, `twoSided_chrc_forward_cond1_false`, `twoSided_chrc_forward_cond2_false`, `twoSided_chrc_forward_cond3_false`, `twoSided_chrc_iff_false`). We prove the sound 3-level dual-witness characterization (`twoSided_popular_iff_exists_threeLevelWitness`) and build an exact $(2|B| + 1)$-round monotone Dulmage–Mendelsohn polynomial-time solver on top of it, so all Section 7 complexity results (Theorem 4 and Theorem 5) are proved unconditionally.
2. **Refuted Section 8 Unpopularity Factor Bound (Theorem 7, `main.tex:695-697`)**: Even with tie bound $k = 2$ and strict preferences on jobs, a stable matching returned by Algorithm 3 can have infinite unpopularity factor (`algo3_unpopularity_infinite_counterexample`) or arbitrarily large finite unpopularity factor exceeding $k$ even when the stable matching is unique (`algo3_unpopularity_unbounded`, `algo3_unpopularity_gt_k_unique_counterexample`). The intermediate lemmas and running-time claim strictly coupled to this refuted bound are omitted and listed below under **Formalization Notes**.

All proofs are unconditionally verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero extra axioms, and non-degenerate standing-hypothesis witnesses for each preference model.

## Formalization Notes

- **Section 4.1 Case (1b) (`main.tex:269`, `arXiv:2510.25209v1`)**: For a fixed popular matching $M$ in $I$ with $M(a_1) = f^I_{a_1}$ and $f^I_{a_1} \neq f^{I'}_{a_1}$, the text states as a sufficient condition that if $f^I_{a_1} = r^{I'}_{a_1}$ and there exists $a \in A$, $a \neq a_1$, with $M(a) = f^{I'}_{a_1} = f^I_a = f^{I'}_a$, then $M$ is also popular in $I'$ (and hence robust popular for $(I, I')$). However, because removing $f^I_{a_1}$ from the set of $f$-jobs can alter $r^{I'}_a$ for other applicants $a \neq a_1$, this condition is not sufficient for $M$ to remain popular in $I'$ without also constraining `fJobs` / `rJob` consistency for the remaining applicants. `Papers.arxiv_2510_25209.OneSidedInstance.case1b_counterexample` refutes this sufficient condition by exhibiting a popular matching $M$ in $I$ satisfying all hypotheses of Case (1b) that is not popular in $I'$. The sharp repaired characterization for $M$ is proved in `Papers.arxiv_2510_25209.OneSidedInstance.case1b_repaired`.
- **Section 4.1 Case (2a) & Algorithm 1 (`main.tex:275, 282-294`, `arXiv:2510.25209v1`)**: In Case (2a), when $f^I_{a_1} = f^{I'}_{a_1}$ and a popular matching $M$ in $I$ satisfies $M(a_1) = r^I_{a_1}$, the text states that $M$ remains popular in $I'$ if $r^I_{a_1} = r^{I'}_{a_1}$, and otherwise if $r^I_{a_1} \neq r^{I'}_{a_1}$ concludes that no robust popular matching exists for $(I, I')$ (and Algorithm 1 relies on this case analysis). However, even when $r^I_{a_1} \neq r^{I'}_{a_1}$ and $M(a_1) = r^I_{a_1}$, a robust popular matching can still exist by matching $a_1$ directly to $f^I_{a_1} = f^{I'}_{a_1}$, making the change from $r^I_{a_1}$ to $r^{I'}_{a_1}$ irrelevant for $a_1$. This is witnessed by `Papers.arxiv_2510_25209.OneSidedInstance.case2a_ne_counterexample`. The exact reduced-graph criterion `Papers.arxiv_2510_25209.OneSidedInstance.exists_robustPopular_oneSided_iff` (via Mendelsohn–Dulmage, `Papers.arxiv_2510_25209.exists_matching_saturating_both`) handles all cases uniformly and yields the verified polynomial-time certificate `Papers.arxiv_2510_25209.rpmOneSided_mem_P` for Theorem 2 (`main.tex:298`).
- **Section 6 Theorem 3 (`main.tex:322-330`, `arXiv:2510.25209v1`)**: The three alternating-path/cycle conditions on $(+1, 0)$ edges are neither necessary nor sufficient for popularity in the Two-Sided Model with One-Sided Ties (for instance, $(+1, +1)$ edges and length-2 alternating paths can create strict majorities even when no $(+1, 0)$ obstructions exist, and conversely popular matchings can contain $(+1, 0)$ paths/cycles whose votes are offset elsewhere). All five refutation theorems are proved on standard Lean axioms in `TwoSidedCharacterization.lean`: `Papers.arxiv_2510_25209.TwoSidedOneTieInstance.twoSided_chrc_backward_false`, `Papers.arxiv_2510_25209.TwoSidedOneTieInstance.twoSided_chrc_forward_cond1_false`, `Papers.arxiv_2510_25209.TwoSidedOneTieInstance.twoSided_chrc_forward_cond2_false`, `Papers.arxiv_2510_25209.TwoSidedOneTieInstance.twoSided_chrc_forward_cond3_false`, and `Papers.arxiv_2510_25209.TwoSidedOneTieInstance.twoSided_chrc_iff_false` (with non-vacuity witness `Papers.arxiv_2510_25209.TwoSidedOneTieInstance.twoSided_standing_nonvacuity`). No downstream claims depend on it: to supply the polynomial-time popular-matching oracle needed in Section 7, we prove the exact 3-level dual-witness characterization (`Papers.arxiv_2510_25209.TwoSidedOneTieInstance.twoSided_popular_iff_exists_threeLevelWitness`) and formalize an exact $(2|B| + 1)$-round monotone Dulmage–Mendelsohn solver (`TwoSidedSolver.lean`, `ComplexityTwoSided.lean`).
- **Section 7.3 Algorithm 2, lines 1–2 (`main.tex:498-515`, `arXiv:2510.25209v1`)**: Algorithm 2 first checks whether an arbitrary popular matching of $I$ leaves $a_0$ unmatched and returns it without verifying that no other popular matching is needed; conversely, checking only one arbitrary popular matching can miss an unmatched-at-$a_0$ popular matching, and an arbitrary popular matching of $I$ where $a_0$ is matched need not be robust. `Papers.arxiv_2510_25209.TwoSidedOneTieInstance.algo2_counterexample` witnesses a pair $(I, I')$ where $I$ admits a popular matching matching $a_0$ (which is not popular in $I'$) as well as a popular matching leaving $a_0$ unmatched (which is robust). Our polynomial-time solver instead queries the constrained mode `SolverMode.forbidA a₀` directly (`Papers.arxiv_2510_25209.TwoSidedOneTieInstance.solver_decide_oneAgent_iff`), proving both Theorem 4 (`Papers.arxiv_2510_25209.rpmTwoSided_oneAgent_mem_P`) and Theorem 5 (`Papers.arxiv_2510_25209.rpmTwoSided_multipleInstances_mem_P`) unconditionally.
- **Section 8 Unpopularity Factor Bound (Theorem 7, `main.tex:695-697`, `arXiv:2510.25209v1`)**: Although breaking ties arbitrarily on applicants and taking a stable matching in the extended graph $G_0$ always restricts to a stable matching $M$ in $G$ (`Papers.arxiv_2510_25209.TwoSidedWeakInstance.extended_stable_restrict_stable`) with no $(+1, +1)$ edges (`Papers.arxiv_2510_25209.TwoSidedWeakInstance.no_pos_pos_edge_of_stable`), stability does not bound $u(M)$ by the tie length $k$: when an applicant $a$ has a tie of length $2$ at the top of its list and arbitrary tie-breaking selects one job over another, alternating paths of $(+1, 0)$ edges can bypass the claimed rank-descent inequality in Claim 1 (`main.tex:654`). Our three refutation theorems in `TwoSidedTies.lean` — `Papers.arxiv_2510_25209.TwoSidedWeakInstance.algo3_unpopularity_infinite_counterexample`, `Papers.arxiv_2510_25209.TwoSidedWeakInstance.algo3_unpopularity_unbounded`, and `Papers.arxiv_2510_25209.TwoSidedWeakInstance.algo3_unpopularity_gt_k_unique_counterexample` (with non-vacuity witness `Papers.arxiv_2510_25209.TwoSidedWeakInstance.twoSidedTies_standing_nonvacuity`) — refute Theorem 7 (`main.tex:695-697`) even for $k = 2$ with strict job preferences and unique stable matchings. Downstream results not formalized (strictly coupled to refuted Theorem 7 at `main.tex:695`): Lemma 6 (`main.tex:635`), Claim 1 (`main.tex:654`), Lemma 7 (`main.tex:687`), and Theorem 8 (`main.tex:731`).

## Module Structure

| Module | Lines | Summary |
| --- | ---: | --- |
| `Papers/arxiv_2510_25209.lean` | 64 | Thin umbrella re-exporting all 9 submodules |
| `Papers/arxiv_2510_25209/Defs.lean` | 1,489 | Partner API, Mendelsohn–Dulmage, §3.1 DM properties, 3 preference models |
| `Papers/arxiv_2510_25209/OneSided.lean` | 1,170 | §4 Theorem 1, Case 1a/1b/2a/2b, reduced graph for Robust Popular Matching in One-Sided Model |
| `Papers/arxiv_2510_25209/TwoSidedCharacterization.lean` | 1,173 | §6 refutations of Theorem 3 + true 3-level characterization |
| `Papers/arxiv_2510_25209/HybridRobust.lean` | 836 | §7 hybrid & multi-hybrid reductions, Algorithm 2 note |
| `Papers/arxiv_2510_25209/TwoSidedSolver.lean` | 1,496 | Exact $(2\|B\| + 1)$-round monotone DM solver for Two-Sided Model with One-Sided Ties |
| `Papers/arxiv_2510_25209/TwoSidedTies.lean` | 871 | §8 stability reduction, no-`(+1, +1)` lemma, refutations of `u(M) ≤ k` |
| `Papers/arxiv_2510_25209/ComplexityOneSided.lean` | 1,299 | `PrefTable`, poly-time `maxMatchCard`, §4.2 `rpmOneSided_mem_P` |
| `Papers/arxiv_2510_25209/ComplexityTwoSided.lean` | 1,180 | Poly-time Turing machine bisimulation of monotone DM solver (`twoSided_popular_mem_P`) |
| `Papers/arxiv_2510_25209/ComplexityRobustTwoSided.lean` | 789 | §7.3 `rpmTwoSided_oneAgent_mem_P` & §7.4 `rpmTwoSided_multipleInstances_mem_P` |

## Paper-to-Lean Mapping

| Source Item (`main.tex`) | Status | Lean Declaration (`Papers.arxiv_2510_25209.*`) |
| --- | --- | --- |
| §3 Def. 1 Matching (L139) | Formalized (upstream) | `Cslib.Algorithms.Lean.MaxFlow.IsMatching` + partner API in `Defs.lean` |
| §3 Def. 2 Stability (L144) | Formalized | `TwoSidedWeakInstance.Blocks`, `TwoSidedWeakInstance.IsStable` |
| §3 Def. 3 Popularity (L153) | Formalized | `OneSidedInstance.IsPopular`, `TwoSidedOneTieInstance.IsPopular`, `TwoSidedWeakInstance.IsPopular` |
| §3 Def. 4 Unpopularity Factor (L164) | Formalized | `TwoSidedWeakInstance.unpopularityRatio`, `TwoSidedWeakInstance.unpopularityFactor` |
| §3.1 Def. 5 Even/Odd/Unreachable (L181) | Formalized | `dmEvenL`, `dmOddR`, `dmEvenR`, `dmOddL`, `dmUnreachL`, `dmUnreachR` |
| §3.1 Lemma 1 DM Properties (L189) | Formalized | `dulmageMendelsohn_properties` |
| §4.1 Theorem 1 (L249) | Formalized | `OneSidedInstance.oneSided_popular_iff` |
| §4.1 Case (1a) (L266) | Formalized | `OneSidedInstance.case1a_iff` |
| §4.1 Case (1b) (L269) | Counterexample + repair | `OneSidedInstance.case1b_counterexample`, `OneSidedInstance.case1b_repaired` |
| §4.1 Case (2a) (L275) & Alg. 1 (L282) | Counterexample + repair | `OneSidedInstance.case2a_eq_rJob`, `OneSidedInstance.case2a_ne_counterexample`, `OneSidedInstance.exists_robustPopular_oneSided_iff` |
| §4.1 Case (2b) (L277) | Formalized | `OneSidedInstance.case2b` |
| §4.2 Theorem 2 (One-Sided RPM ∈ P, L298) | Formalized | `decideRPMOneSided_eq_true_iff`, `rpmOneSided_mem_P` |
| §6 Theorem 3 (L322) | Refuted (Case 2) + true characterization | `TwoSidedOneTieInstance.twoSided_chrc_backward_false`, `twoSided_chrc_forward_cond1_false`, `twoSided_chrc_forward_cond2_false`, `twoSided_chrc_forward_cond3_false`, `twoSided_chrc_iff_false`, `twoSided_popular_iff_exists_threeLevelWitness` |
| §7.1 Hybrid Instance (L431) | Formalized | `TwoSidedOneTieInstance.IsHybridInstance`, `mkHybridInstance`, `mkHybridInstance_isHybrid` |
| §7.1 Lemma 2 (L449) | Formalized | `TwoSidedOneTieInstance.hybrid_popular_implies_robust` |
| §7.1 Lemma 3 (L463) | Formalized | `TwoSidedOneTieInstance.robust_implies_hybrid_popular` |
| §7.1 Corollary 1 (L476) | Formalized | `TwoSidedOneTieInstance.hybrid_edge_equivalence` |
| §7.2 Lemma 4 (L485) | Formalized | `TwoSidedOneTieInstance.unmatched_robust_iff` |
| §7.3 Alg. 2 (L498) | Counterexample (lines 1–2) + sound solver | `TwoSidedOneTieInstance.algo2_counterexample`, `TwoSidedOneTieInstance.solver_decide_oneAgent_iff` |
| §7.3 Theorem 4 (L517) | Formalized | `decideRPMTwoSidedOneAgent_eq_true_iff`, `rpmTwoSided_oneAgent_mem_P` |
| §7.4 Theorem 5 (L534) | Formalized | `TwoSidedOneTieInstance.exists_multiRobustPopular_iff`, `TwoSidedOneTieInstance.solver_decide_multi_iff`, `decideRPMTwoSidedMulti_eq_true_iff`, `rpmTwoSided_multipleInstances_mem_P` |
| §8.1 Alg. 3 Extended Graph (L550) | Formalized | `TwoSidedWeakInstance.IsTieBreakingA`, `extendedInstance`, `restrictExtendedMatching` |
| §8.3 Theorem 6 (L595) | Formalized | `TwoSidedWeakInstance.extended_stable_restrict_stable`, `TwoSidedWeakInstance.exists_isStable_weak` |
| §8.4 Def. 6 Edge Vote Labels (L618) | Formalized | `TwoSidedWeakInstance.voteA`, `TwoSidedWeakInstance.voteB` |
| §8.4 Lemma 5 No `(+1, +1)` Edge (L627) | Formalized | `TwoSidedWeakInstance.no_pos_pos_edge_of_stable` |
| §8.4 Theorem 7 `u(M) ≤ k` (L695) | Refuted (Case 2) | `TwoSidedWeakInstance.algo3_unpopularity_infinite_counterexample`, `algo3_unpopularity_unbounded`, `algo3_unpopularity_gt_k_unique_counterexample` |
| §8.4 Lemma 6 (L635), Claim 1 (L654), Lemma 7 (L687), §8.5 Theorem 8 (L731) | Omitted (depend on refuted Theorem 7 at L695) | See **Formalization Notes** above |

## Upstream Reuse

- **`Cslib` / `CslibFrontier` matching & flow**:
  - `CslibFrontier.Algorithms.Lean.MaxFlow.AugmentingPath` (`IsMatching`, `IsMaxMatching`, `matchedLeft`, `matchedRight`, `altLeft`, `altRight`, `exists_augmentingPath_iff_not_isMaxMatching`, `card_matchedLeft`, `card_matchedRight`)
  - `CslibFrontier.Algorithms.Lean.MaxFlow.Hungarian` (`exists_perm_assignment`)
  - `CslibFrontier.Algorithms.Lean.StableMatching.Incomplete.DeferredAcceptance` (`IncompleteInstance`, `IncompleteInstance.exists_isStable`)
- **`CslibFrontier` complexity & multi-tape Turing machines**:
  - `CslibFrontier.Computability.Complexity.Classes.P` (`Cslib.Complexity.P`)
  - `CslibFrontier.Computability.Complexity.Problems.BipartitePerfectMatching.Membership` (`maximumMatching`, `computableInPolyTime_maximumMatching`, `edgeSet`, `lt_of_mem_maximumMatching`)
  - `CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.*` (`ComputableInPolyTime`, `encUnary`, `encPair`, `encList`, `encBool`, `encBits`, `iterateWith`, `filterWithInput`, `mapWithInput`, `anyWithInput`, `findIdxWithInput`)
- **`Mathlib`**: `Finset`, `Fintype`, `List`, `ENNReal`, `Equiv`.
