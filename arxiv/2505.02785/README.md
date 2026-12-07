# Minimizing Energy Solves Relative Majority with a Cubic Number of States in Population Protocols

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Tom-Lukas Breitkopf, Julien Dallot, Antoine El-Hayek, and Stefan Schmid, *Brief Announcement: Minimizing Energy Solves Relative Majority with a Cubic Number of States in Population Protocols* (`arXiv:2505.02785`, PODC '25).

All definitions, lemmas, claims, and theorems in Sections 1–3 of `arXiv:2505.02785` are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms. Section 4 (*Extensions*) outlines planned future work without formal statements or proofs and is outside formalization scope.

## Source & Attribution

- **Title**: *Brief Announcement: Minimizing Energy Solves Relative Majority with a Cubic Number of States in Population Protocols*
- **Author(s)**: Tom-Lukas Breitkopf, Julien Dallot, Antoine El-Hayek, Stefan Schmid
- **Copyright**: Copyright © 2025 Tom-Lukas Breitkopf, Julien Dallot, Antoine El-Hayek, Stefan Schmid (PODC '25, DOI: `10.1145/3732772.3733512`)
- **Source**: https://arxiv.org/abs/2505.02785 (`arXiv:2505.02785v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations reside in `namespace Papers.arxiv_2505_02785` and are exported via `Papers/arxiv_2505_02785.lean`:

- `Papers/arxiv_2505_02785/Protocol.lean`: General population protocol model (`Interaction`, `Schedule` via `Cslib.ωSequence`, `PopulationProtocol`, `configuration`, `WeaklyFair`), modulo ranges (`modClosedRange`, `modOpenRange`), the `Circles` protocol (`Braket`, `CirclesState`, `braketWeight`, `circlesTransition`, `circlesProtocol`), its `k ^ 3` state complexity (`card_circlesState`), symmetry (`circlesTransition_symm`), and diagonal-output invariant (`diag_out_invariant`).
- `Papers/arxiv_2505_02785/GreedySets.lean`: Input color multiset (`inputColors`), unique relative majority (`IsUniqueMajority`), greedy independent set decomposition (`greedyIndependentSets`), Lemma 1 (`majority_color`), and circle bra-ket sets (`circleBraketSet`, `circleBraketUnion`).
- `Papers/arxiv_2505_02785/Stabilization.lean`: Lemma 2 (`global_braket_invariant`), the ordinal potential function `g(C)` over `Ordinal.omega0` (`sortedWeights`, `listOrdinalPotential`, `ordinalPotential`), strict potential decrease on ket exchanges (`ordinalPotential_strict_decrease`), and Theorem 1 (`stabilization`, `exists_stabilization_time`).
- `Papers/arxiv_2505_02785/Correctness.lean`: Residual subconfigurations (`residualBrakets`), Claim 1 (`claim_notininterval`) plus counterexample to the printed modulus `m` (`claim_notininterval_mod_m_counterexample`), Lemma 3 (`stabilized_brakets_eq_circle_union`), Theorem 2 (`circles_correctness`), and intended-domain non-vacuity witness (`circles_correctness_nonvacuous`).

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2505_02785`) |
| :--- | :--- |
| Definition: Configuration (`main.tex:149-152`) | `configuration`, `braketConfiguration` |
| Definition: Weakly Fair Scheduler (`main.tex:157-159`) | `WeaklyFair`, `OrderedWeaklyFair`, `weaklyFair_of_ordered` |
| Modulo ranges `[x, y]_p`, `(x, y)_p` (`main.tex:188-192`) | `modClosedRange`, `modOpenRange` |
| `Circles` protocol & state complexity `k^3` (`main.tex:165, 199-224`) | `Braket`, `CirclesState`, `braketWeight`, `circlesProtocol`, `card_circlesState` |
| Definition `def:greedy_independent_sets` (`main.tex:234-238`) | `greedyIndependentSets` |
| Lemma 1 `lemma:majority_color` (`main.tex:240-252`) | `majority_color` |
| Lemma 2 `lemma:global_braket_invariant` (`main.tex:254-264`) | `global_braket_invariant` |
| Theorem 1 `theorem:stabilization` (`main.tex:266-284`) | `ordinalPotential`, `stabilization`, `exists_stabilization_time` |
| Definition `def:braketsets` (`main.tex:288-290`) | `circleBraketSet`, `circleBraketUnion` |
| Claim 1 `claim:notininterval` (`main.tex:332-340`) | `claim_notininterval` (modulus `k`); `claim_notininterval_mod_m_counterexample` |
| Lemma 3 `lem:majowins` (`main.tex:292-369`) | `stabilized_brakets_eq_circle_union` |
| Theorem 2 `theorem:correctness` (`main.tex:371-381`) | `circles_correctness` |

## Formalization Notes

- **Modulus in Claim 1 (`claim:notininterval`, `main.tex:333`, `arXiv:2505.02785`):** The printed text of Claim 1 (`main.tex:333`, and within its proof at `main.tex:336, 339`) writes `i, j ∉ (g_l, g_{l+1})_m`, where `m = |G_{r+1}| - 1` is the top index of the sorted list `g_0 < g_1 < ... < g_m` of `G_{r+1}` (`main.tex:319`). Because colors range over `[0, k - 1]` and the subsequent weight comparisons (`main.tex:344, 354`) work modulo `k`, the intended modulus is `k` rather than `m`. For literal modulus `m`, the statement fails on a 1-step reachable `Circles` configuration with `k = 7` colors and `4` agents initialized with `{0, 2, 4, 6}` (`G_1 = {0, 2, 4, 6}`, `m = 3`, `l = 1`, `⟨g_1|g_2⟩ = ⟨2|4⟩ ∉ C[1]`, `⟨0|4⟩ ∈ C[1]`, where `i = 0 ∈ (2, 4)_3 = {0}`), verified by `Papers.arxiv_2505_02785.claim_notininterval_mod_m_counterexample`. Replacing the modulus by `k` yields the intended statement `Papers.arxiv_2505_02785.claim_notininterval`, from which Lemma 3 (`stabilized_brakets_eq_circle_union`) and Theorem 2 (`circles_correctness`) follow directly without modifying the protocol or any main theorem.
- **Unambiguity and symmetry of Step 2 (`main.tex:222`):** Step 2 sets both outputs to `i` if either interacting agent has bra-ket `⟨i|i⟩` after Step 1. We verify in `Papers.arxiv_2505_02785.stepOneBrakets_diag_eq` that after Step 1 it is impossible for both agents to hold distinct diagonal bra-kets `⟨i|i⟩` and `⟨j|j⟩` (`i ≠ j`), so Step 2 is completely unambiguous and the transition function is symmetric (`circlesTransition_symm`). Consequently, Theorem 2 holds under unordered weak fairness (`WeaklyFair`, where every pair of distinct agents meets infinitely often in either order), which is strictly implied by ordered weak fairness (`weaklyFair_of_ordered`).
- **Upstream carriers:** Infinite interaction schedules use `Cslib.ωSequence` (`Cslib.Foundations.Data.OmegaSequence.Defs`), configurations and color multisets use Mathlib's `Multiset`, and the termination potential uses Mathlib's `Ordinal` (`Ordinal.omega0`).
