# Fair metric distortion for matching with preferences (`arXiv:2510.05460`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **Fair metric distortion for matching with preferences** by Jabari Hastings and Prasanna Ramakrishnan (`arXiv:2510.05460`). Every theorem, proposition, corollary, claim, and remark in the compiled paper (`main.tex`) is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with all definitions and theorems in `namespace Papers.arxiv_2510_05460`.

## Source & Attribution

- **Title**: *Fair metric distortion for matching with preferences*
- **Author(s)**: Jabari Hastings, Prasanna Ramakrishnan
- **Copyright**: Copyright © 2025 Jabari Hastings, Prasanna Ramakrishnan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.05460 (`arXiv:2510.05460v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- `Papers/arxiv_2510_05460.lean` — Umbrella module re-exporting all submodules below.
- `Papers/arxiv_2510_05460/Defs.lean` — Bipartite pseudometric matching instances (`PseudoMetricSpace (Fin n ⊕ Fin n)`), ordinal preference profiles (`Cslib.GameTheory.RandomAssignment.Profile`), consistency (`IsConsistent`), top-`k` and norm costs, distortion, fairness ratio, and monotone symmetric norms (`IsMonotoneSymmetric`).
- `Papers/arxiv_2510_05460/Fairness.lean` — Preliminaries proposition (Goel–Hulett–Krishnaswamy Theorem 2.3) bounding norm distortion by the fairness ratio via weak majorization (`TauCeti.Analysis.Convex.Majorization`), plus the `ℓ^p` witness (`isMonotoneSymmetric_piLp`).
- `Papers/arxiv_2510_05460/MaxVsSum.lean` — Section 3 / Appendix A separations between max-distortion and sum-distortion (Propositions 3.1–3.2) and the general `n · min(distortion_1, distortion_n)` fairness-ratio bound (Proposition 3.3).
- `Papers/arxiv_2510_05460/RepMatch.lean` — Nondeterministic cluster-merging transition system modeling Algorithm 1 (`RepMatch`), termination/existence (`exists_repMatchOutput`), and a deterministic realization (`repMatchMechanism`).
- `Papers/arxiv_2510_05460/RepMatchUpper.lean` — Section 4.1 / Appendix B upper bounds for RepMatch (Theorem 4.1, Corollaries on fairness ratio and max-distortion, Theorem 1.1, Claim B.1, and the optimality remark).
- `Papers/arxiv_2510_05460/RepMatchLower.lean` — Section 4.2 lower bounds for RepMatch under worst-case tie-breaking (Theorem 4.4, Corollary 4.5, Claims 4.6–4.7).
- `Papers/arxiv_2510_05460/LowerBounds.lean` — Section 5 / Appendix C deterministic max-distortion lower bound of `7` for all `n ≥ 8` (Theorem 5.1), tight tree-instance upper bound of `7` (Proposition 5.2), exactness for `n = 8`, and the Section 6 open conjecture (`ConstantMaxDistortionConjecture`).
- `Papers/arxiv_2510_05460/OtherMechanisms.lean` — Appendix D exponential max-distortion lower bounds for Serial Dictatorship (Proposition D.1, reusing `Cslib.GameTheory.RandomAssignment.serialDictatorship`) and the Boston (Immediate Acceptance) mechanism (Proposition D.2).

## Upstream Reuse

- `CslibFrontier.GameTheory.RandomAssignment.Basic` — `Cslib.GameTheory.RandomAssignment.Profile` (re-exported via `Papers.arxiv_2510_05460.Profile`).
- `CslibFrontier.GameTheory.RandomAssignment.RandomSerialDictatorship` — `Cslib.GameTheory.RandomAssignment.serialDictatorship`, `serialDictatorship_comp`, `serialDictatorship_taken_before`.
- `TauCeti.Algebra.BigOperators.Finset.PartialSum` and `TauCeti.Analysis.Convex.Majorization` — `TauCeti.prefixSum`, `TauCeti.IsWeaklyMajorizedBy`, `TauCeti.IsWeaklyMajorizedBy.apply_le`, `Seminorm.IsSymmetricGauge`, `Seminorm.isSymmetricGauge_piLp`.
- `Mathlib` — `PseudoMetricSpace`, `Seminorm`, `PiLp`, `Tuple.sort` / `Tuple.sortDesc`, `SimpleGraph.edist`, `concaveOn_of_deriv2_nonpos`, and `ℝ≥0∞`.

## Paper-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2510_05460.*`) | Module |
| :--- | :--- | :--- |
| Theorem 1.1 (`thm:main`, L99–101) | `repMatch_main_theorem` (see Formalization Notes; witness `logb_two_three_gt_and_lt`) | `RepMatchUpper.lean` |
| Preliminaries Prop. (Goel et al. Thm. 2.3, L184–186) | `normDistortion_le_of_fairnessRatio_le`, `worstCaseNormDistortion_le_of_fairnessRatio_le`, `worstCaseNormDistortion_le_ofReal_of_fairnessRatio_le`, `isMonotoneSymmetric_piLp` | `Fairness.lean` |
| Proposition 3.1 (`prop:small-sum-large-max`, L191–196, App. A L527–581) | `exists_small_sum_large_max_of_param`, `exists_small_sum_large_max` | `MaxVsSum.lean` |
| Proposition 3.2 (`prop:small-max-large-sum`, L198–203, App. A L584–623) | `exists_small_max_large_sum_of_param`, `exists_small_max_large_sum` | `MaxVsSum.lean` |
| Proposition 3.3 (`prop:distortion-fairness-bounds`, L208–217, App. A L626–656) | `fairnessRatio_le_mul_min_distortion`, `worstCaseFairnessRatio_le_mul_min_distortion` | `MaxVsSum.lean` |
| Algorithm 1 (`alg:rep-match`, L233–241) | `RepCluster`, `IsClusterPartition`, `repMatchInit`, `RepMatchStep`, `IsRepMatchTerminal`, `RepMatchOutput`, `exists_repMatchOutput`, `repMatchMechanism`, `repMatchMechanism_spec` | `RepMatch.lean` |
| Theorem 4.1 (`thm:mod-rep-match-ub-topk`, L251–253) | `repMatch_topKDistortion_le` (see Formalization Notes; witness `repMatch_weight_bound_counterexample`) | `RepMatchUpper.lean` |
| Corollary 4.2 (fairness ratio `O(n^2)`, L256–258) | `repMatch_fairnessRatio_le`, `repMatch_normDistortion_le` | `RepMatchUpper.lean` |
| Corollary 4.3 (max-distortion `O(n^{\log_2 3})`, L260–262) | `repMatch_maxDistortion_le` | `RepMatchUpper.lean` |
| Theorem 4.4 (`thm:mod-rep-match-lb-topk`, L367–369) | `repMatch_topKDistortion_lower_bound` | `RepMatchLower.lean` |
| Corollary 4.5 (`cor:mod-rep-match-lb-max-sum`, L372–374) | `repMatch_max_and_sum_lower_bound` | `RepMatchLower.lean` |
| Claim 4.6 (`clm:mod-rep-match-lb-common-favorite`, L427–429) | `repMatchLB_common_favorite` | `RepMatchLower.lean` |
| Claim 4.7 (worst-case output any matching, L437–439) | `repMatchLB_can_return_any_matching` | `RepMatchLower.lean` |
| Theorem 5.1 (`thm:max-distortion-lower-bounds`, L455–457, App. C L688–792) | `lowerBoundProfile8_maxDistortion_ge_seven`, `deterministic_maxDistortion_lower_bound` (see Formalization Notes; witness `fig5_raw_inconsistent_with_fig4`) | `LowerBounds.lean` |
| Proposition 5.2 (`prop:ub-tree`, L471–474) | `treeInstance_maxDistortion_le_seven`, `treeInstance_worstCaseMaxDistortion_le_seven`, `lowerBoundProfile8_satisfiesTreeProps`, `lowerBoundProfile8_maxDistortion_eq_seven` | `LowerBounds.lean` |
| Conjecture (Section 6 Discussion, L507–509) | `ConstantMaxDistortionConjecture`, `constantMaxDistortionConjecture_ge_seven` | `LowerBounds.lean` |
| Claim B.1 (`clm:property-of-logartihms`, L660–662) | `logb_two_three_superadditive` | `RepMatchUpper.lean` |
| Remark (asymptotic optimality of `x^{\log_2 3}`, L683–685) | `pow_logb_two_three_asymptotically_optimal` | `RepMatchUpper.lean` |
| Proposition D.1 (`prop:serial-dictator-lb`, L799–801) | `serialDictatorship_maxDistortion_lower_bound` | `OtherMechanisms.lean` |
| Proposition D.2 (`prop:boston-mechanism-lb`, L823–825) | `bostonMechanism_maxDistortion_lower_bound` | `OtherMechanisms.lean` |

## Formalization Notes

1. **Exponent truncation in Theorem 1.1 (`main.tex:59, 99–101, 504, 850`, `arXiv:2510.05460`)**:
   The abstract, Theorem 1.1 (`thm:main`), Section 6 discussion, and Table 1 state RepMatch's max-distortion as $O(n^{1.58})$, truncating $\log_2 3 \approx 1.58496$ to two decimal places. Since $1.58 < \log_2 3 < 1.59$ (proved in `Papers.arxiv_2510_05460.logb_two_three_gt_and_lt`), $n^{\log_2 3}$ is strictly larger asymptotically than $n^{1.58}$. Both the exact bound $2 n^{\log_2 3}$ (from Corollary 4.3, `main.tex:260–262`) and the rounded upper bound $2 n^{1.59}$ are proved in `Papers.arxiv_2510_05460.repMatch_main_theorem`.

2. **Intermediate weight invariant in the proof of Theorem 4.1 (`main.tex:338, 351`, `arXiv:2510.05460`)**:
   In the induction proving Theorem 4.1 (`thm:mod-rep-match-ub-topk`), the preprint writes $w(S) \le k(|S|/k)^{\log_2 3}$ for $|S| > k$ and applies $|T| \le k(|T|/k)^{\log_2 3}$ when $|T| \le k$ (`main.tex:351`). Because $\log_2 3 > 1$, the latter inequality runs in the reverse direction for $0 < |T| < k$; specifically, merging clusters of sizes $|S_i| = 4$ (with $w(S_i) = 4$) and $|S_j| = 1$ (with $w(S_j) = 1$) at $k = 4$ produces $w(S_i \cup S_j) = 6 > 4 (5/4)^{\log_2 3} \approx 5.697$, as witnessed by `Papers.arxiv_2510_05460.repMatch_weight_bound_counterexample`. Scaling the $|S| > k$ branch of the invariant by a factor of $2$ (kept at $1$ when $k = 1$) closes the induction cleanly across all merge cases and yields the explicit constants $4 k^2 (n/k)^{\log_2 3}$ in `Papers.arxiv_2510_05460.repMatch_topKDistortion_le`, $4 n^2$ in `Papers.arxiv_2510_05460.repMatch_fairnessRatio_le`, and $2 n^{\log_2 3}$ in `Papers.arxiv_2510_05460.repMatch_maxDistortion_le`, leaving all asymptotic statements unchanged.

3. **Figure 5 edge omission in the proof of Theorem 5.1 (`main.tex:742–787`, `arXiv:2510.05460`)**:
   In the unedited 15-edge graph drawn in Figure 5 (`fig:lower-bound-hard`), vertex $a_8$ is adjacent to $b_8$ (distance $1$) while its shortest path to $b_5$ has length $3$ (`Papers.arxiv_2510_05460.fig5_raw_inconsistent_with_fig4`), reversing the preference $b_5 \succ_{a_8} b_8$ induced by Figure 4 (`main.tex:698–737`, where $d(a_8, b_5) = 13 < 14 = d(a_8, b_8)$) and Property (i) (`main.tex:467`). Including the unit-weight edge $(a_8, b_5)$ together with distance-$5$ cross-edges $(a_5, b_1)$, $(a_6, b_1)$, $(a_7, b_1)$ (which preserve the optimal matching cost $1$ and the distance-$7$ pair $(a_8, b_1)$ while resolving symmetric tie-breaking on $\{b_1, b_3\}$ across all eight rotations) yields eight genuine pseudometrics (`Papers.arxiv_2510_05460.hardMetric8`, `Papers.arxiv_2510_05460.isConsistent_hardMetric8`) consistent with a single tree profile `lowerBoundProfile8` satisfying Properties (i)–(ii) (`lowerBoundProfile8_satisfiesTreeProps`), establishing exact worst-case max-distortion $7$ for $n = 8$ (`lowerBoundProfile8_maxDistortion_eq_seven`) and the lower bound $\ge 7$ for all $n \ge 8$ (`deterministic_maxDistortion_lower_bound`).

4. **Modeling and proof-detail conventions**:
   - All distortion and fairness-ratio quantities are valued in `ℝ≥0∞` (`Defs.lean`) so ratios with zero optimal cost and suprema over consistent pseudometrics are exact without real-division totalization artifacts; Propositions 3.1–3.2 additionally certify strictly positive optimal costs and finite distortions.
   - In the proof of Proposition 5.2 (`main.tex:490`), the diameter bound $d(b'_1, b'_2) \le 6 \cdot \mathrm{cost}_1(M^*_1)$ for two items $b'_1, b'_2 \in B_r$ is proved by routing through $a_r$ ($d(b'_1, a_r) + d(a_r, b'_2) \le 3 + 3 = 6$ times $\mathrm{cost}_1(M^*_1)$) rather than through $M^*_1(a_r)$.
   - In Proposition D.2 (`main.tex:820–834`), each round of the Boston (Immediate Acceptance) mechanism (`bostonStep`, `bostonMechanism`) has unmatched agents propose to their favorite currently unmatched item, matching the standard immediate-acceptance school-choice semantics under which the domino construction achieves worst-case max-distortion at least $2^{k-1} \ge \frac{1}{2} \cdot 2^{\sqrt{n}}$ for every priority order $\tau$.
