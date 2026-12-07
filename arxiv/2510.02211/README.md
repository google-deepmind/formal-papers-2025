# Formalization of *Bounds on the propagation radius in power domination* (`arXiv:2510.02211v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following four boundary/denominator adjustments were identified against the compiled LaTeX source of Imran Allie, Brandon du Preez, Dean Reagon, and Adriana Roux, *Bounds on the propagation radius in power domination* (`arXiv:2510.02211v2`, updated 2026-01-21; file `Bounds_on_the_propagation_radius_in_power_domination_v2.tex`). Each small-graph counterexample is accompanied by a compiling Lean theorem satisfying the source's assumptions and a sharp amended theorem proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Boundary case $n = 2$ in Proposition 3.2

- **Source location**: `Bounds_on_the_propagation_radius_in_power_domination_v2.tex`, lines 168–174 (`arXiv:2510.02211v2`).
- **Note**: Proposition 3.2 states that if $G = K_n - M$ where $M$ is a perfect matching, then $\mathrm{rad}_p(G) = n - \delta(G)$. Its proof picks $S = \{v\}$, observes $N[v] = V(G) \setminus \{u\}$ where $uv \in M$, and concludes that the unique unmonitored vertex $u$ is monitored in the next step. For $n = 2$, however, $G = K_2 - M \cong \overline{K_2}$ has two isolated vertices and no edges, so $N[v] = \{v\}$ does not propagate to $u$. Consequently $\gamma_p(G) = 2$, $\delta(G) = 0$, and $\mathrm{rad}_p(G) = 1 \neq 2 = n - \delta(G)$.
- **Lean counterexample**: `Papers.arxiv_2510_02211.erratum_prop_attainobsbound_fin2` in `Papers/arxiv_2510_02211/UpperBoundsGammaOne.lean`.
- **Formalized statement**: For every finite graph $G = K_n - M$ of order $n \ge 3$ (hence every even order $n \ge 4$) where $M$ is a perfect matching of $K_n$, $\delta(G) = n - 2$, $\gamma_p(G) = 1$, and $\mathrm{rad}_p(G) = 2 = n - \delta(G)$ (`Papers.arxiv_2510_02211.propagationRadius_sdiff_perfectMatching_eq_card_sub_minDegree`).

### 2. Case $k = 3$ in Case 1 of the proof of Theorem 3.5

- **Source location**: `Bounds_on_the_propagation_radius_in_power_domination_v2.tex`, lines 230–240 (`arXiv:2510.02211v2`).
- **Note**: In Case 1 ($\delta = 2$) of the proof of Theorem 3.5, the family $G(2, k)$ is defined for $k \ge 3$, and the proof asserts that none of $\{z\}$, $\{u_1\}$, $\{v_1\}$ is a power dominating set of $G(2, k)$, concluding $\mathrm{rad}_p(G(2, k)) = 2k$. At $k = 3$, however, $\{v_1\}$ is a power dominating set of $G(2, 3)$: $P^1(\{v_1\}) = \{v_1, x, y, v_2, u_2\}$, after which $v_2 \to v_3$, $v_3 \to u_3$, $u_2 \to u_1$, and $x \to z$ monitor the entire graph in $5$ steps. Thus $\mathrm{rad}_p(G(2, 3)) = 5 < 6 = 2 \cdot 3 = n - \delta - 1$.
- **Lean counterexample**: `Papers.arxiv_2510_02211.erratum_g2Graph_three_v1_isPowerDominatingSet`, `Papers.arxiv_2510_02211.erratum_g2Graph_three_v1_propagationRadiusOf`, and `Papers.arxiv_2510_02211.erratum_g2Graph_three_propagationRadius` in `Papers/arxiv_2510_02211/SharpnessGammaOne.lean`.
- **Formalized statement**: For all $k \ge 4$, $v_3$ has two unmonitored neighbors $v_4$ and $u_4$ at step 2, so $\{v_1\}$ stalls at step 2 and $\mathrm{rad}_p(G(2, k)) = 2k = n - \delta - 1$ holds as stated (`Papers.arxiv_2510_02211.propagationRadius_g2Graph_eq_card_sub_minDegree_sub_one`). Because this still yields infinitely many graphs for $\delta = 2$, the statement of Theorem 3.5 itself holds unmodified (`Papers.arxiv_2510_02211.infinite_sharp_graphs_of_two_le_minDegree`).

### 3. Exception $G \cong P_4$ in Theorem 6.4

- **Source location**: `Bounds_on_the_propagation_radius_in_power_domination_v2.tex`, lines 987–1022 (with standing assumptions at lines 941–942; `arXiv:2510.02211v2`).
- **Note**: Under Section 6's standing assumptions ($G = (C \sqcup I, E)$ is a connected split graph with nonempty $C$ and $I$ and maximum clique $G[C]$), Theorem 6.4 states $\mathrm{rad}_p(G) \le \frac{n - 3\gamma_p(G)}{2} + 1$. In lines 1001–1003, the proof reduces to the case where some vertex of $C$ has at least two neighbors in $I$ by observing that otherwise $\mathrm{rad}_p(G) \le 2$. That reduction misses the case where $\mathrm{rad}_p(G) = 2$ while $\frac{n - 3\gamma_p(G)}{2} + 1 < 2$: specifically, the 4-vertex path $P_4$ satisfies all standing assumptions of Section 6 with split partition $C = \{1, 2\}$ (a maximum clique of size $\omega(P_4) = 2$) and $I = \{0, 3\}$, and has $n = 4$, $\gamma_p(P_4) = 1$, and $\mathrm{rad}_p(P_4) = 2 > \frac{4 - 3 \cdot 1}{2} + 1 = \frac{3}{2}$.
- **Lean counterexample**: `Papers.arxiv_2510_02211.erratum_split_graph_pathGraph_four` in `Papers/arxiv_2510_02211/SplitGraphs.lean`.
- **Formalized statement**: Under Section 6's standing assumptions, $P_4$ is the unique exception: for every finite connected split graph $G = (C \sqcup I, E)$ with nonempty $C$ and $I$, $G[C]$ a maximum clique, and $G \not\cong P_4$ (`IsEmpty (G ≃g pathGraph 4)`), both $2(\mathrm{rad}_p(G) - 1) + 3\gamma_p(G) \le n$ and $\mathrm{rad}_p(G) \le \frac{n - 3\gamma_p(G)}{2} + 1$ hold (`Papers.arxiv_2510_02211.two_mul_rad_sub_one_add_three_mul_le_of_isSplitPartition`, `Papers.arxiv_2510_02211.rat_propagationRadius_le_of_isSplitPartition`). The bound also holds without excluding $P_4$ whenever some vertex of $C$ has at least two neighbors in $I$ (`two_mul_rad_sub_one_add_three_mul_le_of_exists_two_le`) or whenever $\mathrm{rad}_p(G) \ge 3$ (`two_mul_rad_sub_one_add_three_mul_le_of_isSplit`, `rat_propagationRadius_le_of_isSplit`).

### 4. Zero-denominator guard ($G = K_1$) in the fractional form of Corollary 7.2

- **Source location**: `Bounds_on_the_propagation_radius_in_power_domination_v2.tex`, lines 1091–1097 (`arXiv:2510.02211v2`).
- **Note**: Corollary 7.2 rearranges Theorem 7.1 ($\gamma_p(G) \ge \frac{n}{\mathrm{rad}_p(G)\cdot\Delta(G) + 1}$) as $\mathrm{rad}_p(G) \ge \frac{n - \gamma_p(G)}{\gamma_p(G)\cdot\Delta(G)}$ for connected graphs $G$. On the single-vertex connected graph $K_1$, $n = 1$, $\gamma_p(K_1) = 1$, $\mathrm{rad}_p(K_1) = 1$, and $\Delta(K_1) = 0$, so the denominator $\gamma_p(G) \cdot \Delta(G)$ vanishes and the quotient $\frac{0}{0}$ is undefined.
- **Lean certificate and unguarded equivalents**: `Papers.arxiv_2510_02211.k1_maxDegree_eq_zero` certifies $K_1$ has $\Delta(K_1) = 0$. The multiplicative form `card_sub_powerDominationNumber_le` and natural-number floor form `div_le_propagationRadius` require no degree or connectivity assumption; the rational quotient form `rat_div_le_propagationRadius` explicitly requires `[Nonempty V]` and `1 ≤ G.maxDegree` to guard against division by zero, and `rat_div_le_propagationRadius_of_connected` derives `1 ≤ G.maxDegree` automatically for all connected graphs with $|V(G)| \ge 2$ (`Papers/arxiv_2510_02211/LowerBounds.lean`).

## Source & Attribution

- **Title**: *Bounds on the propagation radius in power domination*
- **Author(s)**: Imran Allie, Brandon du Preez, Dean Reagon, Adriana Roux
- **Copyright**: Copyright © 2026 Imran Allie, Brandon du Preez, Dean Reagon, Adriana Roux (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.02211 (`arXiv:2510.02211v2`, submitted 2026-01-20, updated 2026-01-21); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization, proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), of every definition, remark, observation, lemma, proposition, theorem, corollary, and sharpness construction in *Bounds on the propagation radius in power domination* (`arXiv:2510.02211v2`).

All definitions and theorems are stated on canonical `SimpleGraph` carriers (`Mathlib.Combinatorics.SimpleGraph.*`, `TauCeti.Combinatorics.SimpleGraph.CycleGraph`, `PaperLib.Combinatorics.GrundyDomination.ZeroForcing`, `PaperLib.Combinatorics.StructuralDecomposition.Modular`, and `PaperLib.Combinatorics.StructuralDecomposition.Split`) inside `namespace Papers.arxiv_2510_02211`, organized into standalone concrete modules under `Papers/arxiv_2510_02211/`.

Four boundary/denominator adjustments in the source preprint (at $K_2 - M$ in Proposition 3.2, at $k = 3$ in Case 1 of the proof of Theorem 3.5, at $P_4$ in Theorem 6.4, and the $\Delta(G) \ge 1$ denominator guard for $K_1$ in the rational quotient form of Corollary 7.2) are documented with compiling Lean certificates and sharp amended statements in `## Formalization Notes`. Several results (Theorem 5.2, Theorem 7.1, and Corollary 7.2) are proved in slightly greater generality without requiring connectivity.

## Section-to-Module Mapping

| Paper section | Compiled TeX items | Lean module | Key declarations |
|:--- |:--- |:--- |:--- |
| Section 2 (Preliminaries) | Definitions 2.1–2.3 | `Papers/arxiv_2510_02211/Preliminaries.lean` | `powerDomSeq`, `powerDomClosure`, `IsPowerDominatingSet`, `powerDominationNumber`, `liveSet`, `ncard_liveSet_anti`, `propagationRadiusOf`, `propagationRadius`, `IsOptimalPowerDominatingSet`, `IsExternalPrivateNeighbor` |
| Section 2 & 3 (Reversals, Twin Lemma, Fig. 1) | Lemma 2.4, Figure 1, Lemma 3.4 | `Papers/arxiv_2510_02211/ForcingReversals.lean` | `IsCompleteForcingSeq`, `IsMaximalForcingChain`, `IsZeroForcingReversal`, `IsZeroForcingReversal.isZeroForcingSet`, `IsZeroForcingReversal.symm`, `IsPowerDominatingSet.setClosedNeighborSet_inter_pair_nonempty`, `figOneGraph` |
| Section 3 & 4 (Upper bounds for $\gamma_p = 1$ & regular sharpness) | Observation 3.1, Proposition 3.2, Theorem 3.3, Proposition 4.1, Figure 5 | `Papers/arxiv_2510_02211/UpperBoundsGammaOne.lean` | `IsMinimumPowerDominatingSet.propagationRadius_le_card_sub_ncard_add_one`, `propagationRadius_le_card_sub_minDegree`, `propagationRadius_top_eq_card_sub_minDegree`, `propagationRadius_sdiff_perfectMatching_eq_card_sub_minDegree`, `erratum_prop_attainobsbound_fin2`, `propagationRadius_le_card_sub_minDegree_sub_one`, `regularSharpGraph`, `exists_isRegularOfDegree_propagationRadius_eq` |
| Section 3 (Sharpness for $\delta = 2$) | Theorem 3.5 (Case 1), Figure 2 | `Papers/arxiv_2510_02211/SharpnessGammaOne.lean` | `g2Graph`, `minDegree_g2Graph`, `propagationRadius_g2Graph_eq_card_sub_minDegree_sub_one`, `erratum_g2Graph_three_propagationRadius` |
| Section 3 (Sharpness for $\delta \ge 3$ & main sharpness theorem) | Theorem 3.5 (Cases 2 & 4), Figures 3–4 | `Papers/arxiv_2510_02211/SharpnessGammaOneHigh.lean` | `g3Graph`, `gDeltaGraph`, `propagationRadius_g3Graph_eq_card_sub_minDegree_sub_one`, `propagationRadius_gDeltaGraph_eq_card_sub_minDegree_sub_one`, `infinite_sharp_graphs_of_two_le_minDegree` |
| Section 5 (Upper bounds for $\gamma_p > 1$) | Remark 5.1, Theorem 5.2, Figure 6 | `Papers/arxiv_2510_02211/UpperBoundsGammaGeTwo.lean` | `excess`, `IsOptimalPowerDominatingSet.propagationRadius_eq_card_sub_excess`, `isOptimalPowerDominatingSet_iff_forall_excess_le`, `propagationRadius_le_of_two_le_powerDominationNumber` |
| Section 5 (Sharpness for $\gamma_p > 1$ & join lemma) | $D(k)$, Lemma 5.3, $F(\delta)$, Figures 7–8 | `Papers/arxiv_2510_02211/SharpnessGammaGeTwo.lean` | `dGraph`, `propagationRadius_dGraph_eq_upperBound`, `powerDominationNumber_and_propagationRadius_join`, `fGraph`, `propagationRadius_fGraph_eq_upperBound` |
| Section 6 (Split graphs) | Remark 6.1, Lemma 6.2, Proposition 6.3, Theorem 6.4 | `Papers/arxiv_2510_02211/SplitGraphs.lean` | `closedNeighborSet_subset_of_isSplitPartition_of_mem_right_of_adj`, `exists_isOptimalPowerDominatingSet_subset_setNeighborSet`, `propagationRadius_le_cliqueNum_sub_add_one_of_isSplit`, `two_mul_rad_sub_one_add_three_mul_le_of_isSplitPartition`, `rat_propagationRadius_le_of_isSplitPartition`, `erratum_split_graph_pathGraph_four` |
| Section 6 (Split-graph sharpness) | $S(p, g)$, Figure 9 | `Papers/arxiv_2510_02211/SplitGraphSharpness.lean` | `splitSharpGraph`, `isSplitPartition_splitSharpGraph`, `cliqueNum_splitSharpGraph`, `powerDominationNumber_splitSharpGraph`, `propagationRadius_splitSharpGraph`, `splitSharpGraph_attains_split_bound` |
| Section 7 (Sharp lower bound) | Theorem 7.1, Corollary 7.2, $H(\Delta, \gamma_p, \mathrm{rad}_p)$, Figure 10 | `Papers/arxiv_2510_02211/LowerBounds.lean` | `card_le_powerDominationNumber_mul_rad_mul_maxDegree_add_one`, `rat_div_le_powerDominationNumber`, `card_sub_powerDominationNumber_le`, `rat_div_le_propagationRadius`, `rat_div_le_propagationRadius_of_connected`, `k1_maxDegree_eq_zero`, `lowerSharpGraph`, `lowerSharpGraph_attains_lower_bound` |

## Verification

Build and check the entire paper formalization via:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers
lake exe axioms --module Papers.arxiv_2510_02211.LowerBounds
```
