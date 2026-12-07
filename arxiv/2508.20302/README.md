# Reducing Shortcut and Hopset Constructions to Shallow Graphs (`arXiv:2508.20302`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Reducing Shortcut and Hopset Constructions to Shallow Graphs* by Bernhard Haeupler, Yonggang Jiang, and Thatchaphol Saranurak (`arXiv:2508.20302`). All definitions, algorithms, probabilistic analyses, and theorems from the compiled LaTeX source (`main.tex`, including Appendices A and B) are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Reducing Shortcut and Hopset Constructions to Shallow Graphs*
- **Author(s)**: Bernhard Haeupler, Yonggang Jiang, Thatchaphol Saranurak
- **Copyright**: Copyright © 2025 Bernhard Haeupler, Yonggang Jiang, Thatchaphol Saranurak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.20302v1 (`arXiv:2508.20302v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2508_20302` and are exported through `Papers/arxiv_2508_20302.lean`:

- `Papers/arxiv_2508_20302/Defs.lean`: positive-integer weighted digraphs (`WeightedDigraph`), walks, edge scaling, union, restriction, star graphs, cuts, and parallel work/depth cost accounting (`ParCost`).
- `Papers/arxiv_2508_20302/Distances.lean`: reachability, strong connectivity, shortest-path and $h$-restricted distances, weak/strong diameter, `IsClusteredDAG` (Definition 3.3), `IsHopset`, `IsShortcut`, `HopsetOracle`, and `ShortcutOracle`.
- `Papers/arxiv_2508_20302/DAGReduction.lean`: Section 3.1 clustered-DAG hopset reduction (`dagReduction`, Lemma 3.4 `dagReduction_spec`, `dagReduction_of_clusteredDAG`) and counterexamples to literal grouping/log bounds.
- `Papers/arxiv_2508_20302/DAGShortcut.lean`: unweighted clustered-DAG shortcut reduction (`dagShortcutReduction`, `dagShortcutReduction_spec`) with zero additional work and depth beyond oracle calls.
- `Papers/arxiv_2508_20302/LDDBalancedSet.lean`: Appendix A Algorithm 2 (`FindBalancedSet`), truncated geometric sampling (`truncGeomPMF`), and cut-probability analysis (`findBalancedSetOutPMF_cut_prob_le`).
- `Papers/arxiv_2508_20302/LDDDefs.lean`: Appendix A Algorithm 1 (`LowDiameterDecomposition`) recursive `PMF` definition, light/heavy vertex marking concentration via Hoeffding's inequality, and deterministic validity invariants.
- `Papers/arxiv_2508_20302/LDD.lean`: Lemma 3.5 (`lddPMF_spec`) per-edge cut probability, topological block ordering (`IsTopologicalBlockOrder`), weak diameter, parallel work/depth bounds, and weighted-edge counterexample.
- `Papers/arxiv_2508_20302/PhaseHelpers.lean`: Lemma 3.7 (`scaled_walk_weight_bounds`) with counterexample to literal scaling, bidirected star augmentation (`blockStars`), Markov and i.i.d. amplification, and path-splitting (`walk_shortcut_with_cut_edges`).
- `Papers/arxiv_2508_20302/OnePhase.lean`: Section 3.2 single-phase weighted hopset construction (`onePhasePMF`, Lemma 3.6 `onePhasePMF_spec`).
- `Papers/arxiv_2508_20302/OnePhaseShortcut.lean`: unweighted one-epoch shortcut construction (`oneEpochShortcutPMF`, `oneEpochShortcutPMF_spec`).
- `Papers/arxiv_2508_20302/HopsetReduction.lean`: Section 3.2 multi-epoch general-graph hopset reduction (`hopsetReductionPMF`, Theorem 3.1 `hopsetReduction_spec`, subpolynomial prefactor `hopsetReduction_subpoly_prefactor`).
- `Papers/arxiv_2508_20302/ShortcutReduction.lean`: Corollary 3.2 (`shortcutReductionPMF`, `shortcutReduction_spec`) and Theorem 1.1 (`overview_shortcut_reduction`).
- `Papers/arxiv_2508_20302/AppendixB.lean`: Appendix B (`sec:simplification`) pivot-class path convexity (`pivotClass_walk_convex`, `pivotClass_reachabilityDiameter_le`, `pivotClass_hasApproxHopbound`), small-`a` recurrence witness, and concrete 9-vertex intended-domain joint non-vacuity witness (`joint_nonvacuity_witness`).

## Paper-to-Lean Mapping

| Paper item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Section 2 Preliminaries (`main.tex:357-372`) | `WeightedDigraph`, `WeightedDigraph.dist`, `WeightedDigraph.hopDist`, `WeightedDigraph.HasApproxHopbound`, `WeightedDigraph.HasWeakDiameter`, `WeightedDigraph.HasStrongDiameter`, `WeightedDigraph.HasReachabilityDiameter`, `WeightedDigraph.IsShortcut`, `WeightedDigraph.IsHopset` |
| Theorem 1.1 (`thm:overview`, `main.tex:303-305`) | `Papers.arxiv_2508_20302.WeightedDigraph.overview_shortcut_reduction` |
| Theorem 3.1 (`lem:hopsetreduction`, `main.tex:375-384`, `503-528`) | `Papers.arxiv_2508_20302.WeightedDigraph.hopsetReduction_spec`, `Papers.arxiv_2508_20302.WeightedDigraph.hopsetReduction_subpoly_prefactor` |
| Corollary 3.2 (`col:shortcutreduction`, `main.tex:388-398`) | `Papers.arxiv_2508_20302.WeightedDigraph.shortcutReduction_spec` |
| Definition 3.3 (`main.tex:402-404`) | `Papers.arxiv_2508_20302.WeightedDigraph.IsClusteredDAG` |
| Lemma 3.4 (`lem:hopsetreductionDAG`, `main.tex:406-438`) | `Papers.arxiv_2508_20302.WeightedDigraph.dagReduction_spec`, `Papers.arxiv_2508_20302.WeightedDigraph.dagReduction_of_clusteredDAG`, `Papers.arxiv_2508_20302.WeightedDigraph.dagShortcutReduction_spec` |
| Lemma 3.5 (`lem:LDD`, `main.tex:451-460`) | `Papers.arxiv_2508_20302.WeightedDigraph.lddPMF_spec` |
| Lemma 3.6 (`lem:onephase`, `main.tex:468-501`) | `Papers.arxiv_2508_20302.WeightedDigraph.onePhasePMF_spec`, `Papers.arxiv_2508_20302.WeightedDigraph.oneEpochShortcutPMF_spec` |
| Lemma 3.7 (`lem:apxellj`, `main.tex:474-482`) | `Papers.arxiv_2508_20302.WeightedDigraph.scaled_walk_weight_bounds` |
| Appendix A (`sec:ldd`, Algorithms 1 & 2, `main.tex:534-636`) | `Papers.arxiv_2508_20302.WeightedDigraph.findBalancedSetOutPMF`, `Papers.arxiv_2508_20302.WeightedDigraph.findBalancedSetOutPMF_cut_prob_le`, `Papers.arxiv_2508_20302.WeightedDigraph.lddPMF`, `Papers.arxiv_2508_20302.WeightedDigraph.lddPMF_spec` |
| Appendix B (`sec:simplification`, `main.tex:638-652`) | `Papers.arxiv_2508_20302.WeightedDigraph.pivotClass_walk_convex`, `Papers.arxiv_2508_20302.WeightedDigraph.pivotClass_dist_eq`, `Papers.arxiv_2508_20302.WeightedDigraph.pivotClass_reachabilityDiameter_le`, `Papers.arxiv_2508_20302.WeightedDigraph.pivotClass_hasApproxHopbound` |

## Upstream Dependencies

This formalization builds directly on `Mathlib`, `Cslib`, and `CslibFrontier` carriers and theorems, including:
- `Cslib.Graph.Digraph` (for unweighted directed graphs and `toDigraph` / `ofDigraph` correspondence).
- `Cslib.Probability.PMF.iid`, `Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul` (Hoeffding's inequality on i.i.d. `PMF` draws, used for Algorithm 1 vertex-marking concentration in `LDDDefs.lean`).
- `CslibFrontier.Probability.PMF.toOuterMeasure_bind_failure_toReal_le` and `CslibFrontier.Probability.PMF.toOuterMeasure_ne_top` (union-bound composition for monadic `PMF.bind` chains in `LDD.lean`, `HopsetReduction.lean`, and `ShortcutReduction.lean`).
- `Mathlib`'s `PMF`, `ENat`, `ENNReal`, `Real.log`, and `Finset` libraries.

## Formalization Notes

During formalization of `arXiv:2508.20302`, we verified six minor edge-case clarifications in the compiled source (`main.tex`)—proving explicit witnesses under standard Lean axioms and implementing the corresponding sharp repairs while preserving every asymptotic and structural conclusion of the paper—and document three modeling/bound clarifications relative to the preprint:

1. **Diameter and distance-preservation typos (`main.tex:367,505`)**:
   `main.tex:367` writes "minimum distance" where the standard maximum distance between every pair of nodes in $S$ (matching `main.tex:327,363`) is intended, and `main.tex:505` writes "stars does not increase the distance" where "does not decrease the distance" (matching the preceding sentence) is intended. The formalization uses the intended maximum-distance diameter definitions (`HasWeakDiameter`, `HasStrongDiameter`) and proves non-decreasing distances throughout (`blockStars_dist_preserve`, `hopsetReduction_spec`).

2. **Lemma 3.4 block-grouping factor and iteration count (`main.tex:407,423,431,433`)**:
   In `main.tex:423,431`, grouping $\lambda$ consecutive blocks of hopbound $h$ allows a walk crossing all $\lambda$ blocks to traverse $\lambda - 1$ inter-block edges in addition to $\lambda$ intra-block segments of hop length $h$, giving minimum hoplength $\lambda h + (\lambda - 1) > \lambda h$ (witnessed by `Papers.arxiv_2508_20302.WeightedDigraph.literal_lambda_grouping_exceeds_hopbound`). Moreover, at $\lambda = 9, n = 10$, $\lceil \cdot / 9 \rceil$ takes $3$ iterations, exceeding $2 \log_9 10 \approx 2.096$ (`Papers.arxiv_2508_20302.WeightedDigraph.literal_two_log_bound_exceeded`). Grouping `groupFactor lam h = ⌊(λ h + 1) / (h + 1)⌋` consecutive blocks keeps every merged block strictly within hopbound $\lambda h$ (`groupFactor_hop_bound`), yields $T_{\mathrm{DAG}} \le 4 \max(1, \log_\lambda n)$ iterations (`dagIters_groupFactor_le`), and preserves the exact $O(\log_\lambda n)$ asymptotics of Lemma 3.4 (`dagReduction_spec`, `dagShortcutReduction_spec`).

3. **Lemma 3.5 edge-length factor in weighted LDD cut probability (`main.tex:456,486`)**:
   While `main.tex:486` correctly invokes Lemma 3.5 with expected cut count $O(\frac{\log^2 n}{d})\cdot \ell(p)$, the statement of Lemma 3.5 at `main.tex:456` omits the factor $\ell(e)$ from $\Pr[e \in E^{\mathrm{rem}}]$. On a 2-vertex directed cycle with edge lengths $d + 1$, every valid LDD with weak diameter $\le d$ must remove at least one edge, so some edge has cut probability $\ge 1/2$, which can exceed $C \log^2 n / d$ for arbitrarily large $d$ (`Papers.arxiv_2508_20302.WeightedDigraph.literal_ldd_unweighted_cut_fails`). Our proof of Lemma 3.5 (`lddPMF_spec`) establishes the exact weighted bound $\Pr[e \in E^{\mathrm{rem}}] \le 200 (\mathrm{deg} + 3) \ell(e) (\log n)^2 / d$, matching both `main.tex:486` and unit-weight graphs ($\ell(e) = 1$).

4. **Lemma 3.7 edge-length scaling formula (`main.tex:446,475,478-481`)**:
   `main.tex:446` defines $\ell_j(e) := \lceil \ell(e) \min(1, 1/(\varepsilon 2^j)) \rceil$ while Lemma 3.7 (`main.tex:475`) compares $\ell_j(p)$ against $\ell(p)/\sigma$ with $\sigma := \lceil \varepsilon 2^j \rceil$. When $\varepsilon 2^j$ is non-integral (e.g., $\varepsilon = 1/100, j = 7$, where $\varepsilon 2^j = 1.28$ and $\sigma = 2$, and a single-edge path $p$ of length $\ell(p) = 128 \in [2^7, 2^8]$ has $\ell_j(p) = \lceil 128 / 1.28 \rceil = 100 > 65.28 = (1 + 2\varepsilon)\ell(p)/\sigma$), the literal formula of `main.tex:446` can exceed $(1 + 2\varepsilon)\ell(p)/\sigma$ (`Papers.arxiv_2508_20302.WeightedDigraph.literal_scaled_length_counterexample`). Defining $\ell_j(e) := \lceil \ell(e) / \sigma \rceil$ with $\sigma := \max(1, \lceil \varepsilon 2^j \rceil)$ (`scaleFactor`, `scaleDown`) makes Lemma 3.7 hold unconditionally (`scaled_walk_weight_bounds`) while preserving the exact scale-up distance lower bound `scaleUp_scaleDown_ge`.

5. **Small-`a` recurrence threshold and linear star overhead (`main.tex:381,510,523`)**:
   In `main.tex:510`, each epoch adds $P = J \cdot R = \widetilde{O}(1)$ invocations of Lemma 3.4, giving the multiplicative factor $(1 + O(P \cdot T_{\mathrm{DAG}} \cdot a))$ per epoch. Over $T_{\mathrm{ep}}$ epochs, keeping $(1 + O(P \cdot T_{\mathrm{DAG}} \cdot a))^{T_{\mathrm{ep}}} = O(1)$ requires $P \cdot T_{\mathrm{DAG}} \cdot T_{\mathrm{ep}} \cdot a = O(1)$ (including the polylogarithmic per-epoch sample count $P$ alongside $\log_\lambda^2 n$, witnessed by `Papers.arxiv_2508_20302.WeightedDigraph.small_a_recurrence_needs_phase_factor`). Furthermore, each bidirected star augmentation on non-trivial LDD components adds up to $2|V_{\mathrm{nonIso}}| \le 2n$ edges per sample (`edgeCount_blockStars_le`), giving small-`a` size $\widetilde{O}(a m + b + n)$ in `hopsetReduction_spec` and `shortcutReduction_spec` (which matches $\widetilde{O}(a m + b)$ whenever $b \ge n$, as in Theorem 1.1 and Appendix B).

6. **Final epoch hopbound reduction (`main.tex:503`)**:
   After $T_{\mathrm{ep}} = \lceil \log_{\lambda'} n \rceil + 1$ epochs, the geometric recurrence $h_{k+1} = h_k / \lambda' + h$ reduces the hopbound from $n$ to at most $2h + 1 \le \lambda h$ (`epochHopBound_final_le`), rather than directly to $h$. Adding one final call to the shallow-graph oracle on the resulting graph (conditioned on the shallow precondition holding so deterministic support bounds remain unconditional) brings the hopbound to exact $h$ with at most $1$ extra sequential oracle call (`hopsetReduction_spec`, `shortcutReduction_spec`).

7. **General-`a` size prefactor and subpolynomial regime (`main.tex:380,509,520`)**:
   In `hopsetReduction_spec` and `shortcutReduction_spec`, the general-`a` size bound carries the explicit prefactor $(10 \max(1, J \cdot R))^{T_{\mathrm{ep}}}$ (matching the $(\log N \log n)^{O(\log_{\lambda'} n)}$ bound at `main.tex:509`, with $J = 1$ for unweighted shortcuts). Because $T_{\mathrm{ep}} = \lceil \log_{\lambda'} n \rceil + 1$ and $J \cdot R = \widetilde{\Theta}(1)$, when $\lambda = \Theta(\log^3 n)$ we have $\lambda' = \Theta(1)$ and $(J \cdot R)^{T_{\mathrm{ep}}}$ does not automatically collapse to $n^{o(1)}$. The companion theorem `hopsetReduction_subpoly_prefactor` establishes the $n^\delta$ prefactor under the explicit condition $T_{\mathrm{ep}} \log(10 \max(1, J \cdot R)) \le \delta \log n$ (which holds whenever $\lambda'$ grows super-polylogarithmically relative to $\log(J \cdot R)$, as assumed at `main.tex:520`).

8. **Topological block order vs. SCC order in Lemma 3.5 (`main.tex:454`)**:
   Although `main.tex:454` refers to the output $V_1, \dots, V_\ell$ of Algorithm 1 (`LowDiameterDecomposition`) as "strongly connected components of $G - E^{\mathrm{rem}}$ following the topological ordering", Algorithm 1 produces a topologically ordered partition of $G - E^{\mathrm{rem}}$ into vertex blocks of weak diameter $\le d$ without decomposing internal SCCs. Accordingly, `lddPMF_spec` returns `IsTopologicalBlockOrder (G.deleteEdges out.cutEdges) out.blocks` rather than `IsTopologicalSCCOrder` (after which `oneSampleHopset` and `oneSampleShortcut` add bidirected stars on each block so that every block becomes a single SCC of strong diameter $\le 2d$, yielding `IsTopologicalSCCOrder` for `dagReduction`).

9. **Oracle-input edge count, additional work, and `ParCost` accounting (`main.tex:382-383`)**:
   In `hopsetReduction_spec` and `shortcutReduction_spec`, each oracle query operates on a subgraph of $G \cup E$ augmented with bidirected stars of size $\le 2n$ per sample, so `maxOracleEdges` is bounded by $2|E| + m + 2n$ (rather than $|E| + m$), and `addWork` is bounded by $\widetilde{O}(|E| + m + n)$ (specifically $T_{\mathrm{ep}} \cdot J \cdot R \cdot (\mathrm{lddLevels}(n) + 1) \cdot 4 \cdot \mathrm{lddSampleCount}(n, 1) \cdot (|E| + m + n)$). Parallel work, depth, sequential oracle calls, and maximum oracle-input edges are tracked via explicit structural `ParCost` annotations on the monadic algorithm.
