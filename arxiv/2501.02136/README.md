# Locally computing edge orientations (`arXiv:2501.02136`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package is a complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of all definitions,
algorithms, propositions, claims, and theorems in *Locally computing edge orientations*
(`arXiv:2501.02136`), proved strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *Locally computing edge orientations*
- **Author(s)**: Slobodan Mitrović, Ronitt Rubinfeld, Mihir Singhal
- **Copyright**: Copyright © 2025 Slobodan Mitrović, Ronitt Rubinfeld, Mihir Singhal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.02136 (`arXiv:2501.02136v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Reuse

All declarations live in `namespace Papers.arxiv_2501_02136` and are re-exported from
[Papers/arxiv_2501_02136.lean](Papers/arxiv_2501_02136/). The formalization builds on
canonical upstream carriers and theorems from:

- **Mathlib**: `SimpleGraph`, `SimpleGraph.IsAcyclic`, `SimpleGraph.Coloring`, `PMF`,
  `Real.concaveOn_rpow`, `ConcaveOn.le_map_sum`, and `Real.pow_div_factorial_le_exp`.
- **TauCeti**: `Graph.ofSimpleGraph`, `Graph.Orientation`, and `Graph.Orientation.outdegree_def`
  (used directly to define `outDegree` and `IsROrientation`).
- **CslibFrontier**: `Cslib.Probability.PMF.uniformOfFintype`, `Cslib.Probability.PMF.pi`,
  `Cslib.Probability.PMF.coin`, finite-PMF outer-measure identities (`toOuterMeasure_apply_toReal`,
  `toOuterMeasure_toReal_add_compl`, `toOuterMeasure_uniformOfFintype_toReal`),
  `Cslib.Probability.PMF.exists_errorProb_le` (for Yao's minimax principle), and
  multiplicative Chernoff / exponential tail lemmas (`pi_sum_ge_one_add_mul`,
  `pi_sum_ge_one_add_mul_of_le_one`, `pi_sum_le_one_sub_mul`,
  `Real.exp_neg_le_one_sub_add_sq_div_two`).

## Module Architecture

- [Defs.lean](Papers/arxiv_2501_02136/Defs.lean): arboricity `HasArboricityLe`, canonical `TauCeti`-backed `outDegree` and
  `IsROrientation`, adaptive oracle model (`GraphInput`, `GraphProbe`, `ProbeTree`, `DetLCA`,
  `RandLCA`), and Yao's minimax principle (`yao_minimax`).
- [Traversal.lean](Papers/arxiv_2501_02136/Traversal.lean): filtered subgraphs (`filteredGraph`), connected component
  vertex/edge sets (`compVerts`, `compEdges`), minimum-ID tree orientation (`orientByComponent`)
  and 2-coloring (`twoColorByComponent`), and adaptive adjacency-list DFS routines (`dfsBounded`,
  `dfsThreshold`) with exact probe-count and evaluation theorems.
- [PermFiber.lean](Papers/arxiv_2501_02136/PermFiber.lean): permutation-fiber counting (`PartialBlack`) for the
  black-vs-colored adjacency-list conditioning in the lower-bound hard distribution.
- [HardForest.lean](Papers/arxiv_2501_02136/HardForest.lean): explicit hard forest layout (`HardLayout`), random
  center / hidden-red-star / blue-matching configurations (`ColoredConfig`, `PermSpace`),
  acyclicity (`mkHardGraph_isAcyclic`), fixed degrees, and exact combinatorial discovery bounds.
- [LowerBound.lean](Papers/arxiv_2501_02136/LowerBound.lean): deterministic decision-tree failure analysis on the hard
  forest distribution and the `Ω(n^{1/2} / r)` randomized LCA lower bound (`prop_lower_bound`,
  `thm_lower_bound_arb`).
- [UnboundedMedium.lean](Papers/arxiv_2501_02136/UnboundedMedium.lean): large-`r` deterministic `O(1)` algorithm
  (`algLargeR`, `prop_ub_1`) and medium-`r` sampling LCA (`alg:medium-r` / `randMediumR`,
  `prop_ub_2`).
- [UnboundedAlgorithms.lean](Papers/arxiv_2501_02136/UnboundedAlgorithms.lean): small-`r` forest coloring-and-DFS LCA
  (`alg:large-r` / `randForestSmallR`, `prop_ub_3`) and combined unbounded-degree upper-bound
  theorem (`thm_upper_bound_arb`).
- [TreeChernoff.lean](Papers/arxiv_2501_02136/TreeChernoff.lean): Bernoulli edge percolation (`edgePercolationPMF`,
  `percolatedGraph`), MGF tree induction, rooted-tree component-size tail bound
  (`claim_rooted_tree_component_tail`), and forest component concentration (`prop_tree_chernoff_exp`,
  `prop_tree_chernoff`).
- [BoundedAlgorithms.lean](Papers/arxiv_2501_02136/BoundedAlgorithms.lean): bounded-degree forest orientation LCA
  (`alg:bdd` / `randBoundedOrient`, `thm_ub_bdd`, `thm_ub_bdd_reph`), bounded-degree forest
  `2^r`-coloring LCA (`alg:color` / `randBoundedColor`, `thm_color`), and sublinear `4`-coloring
  of constant-degree forests (`thm_four_coloring`).
- [Witnesses.lean](Papers/arxiv_2501_02136/Witnesses.lean): concrete non-degenerate intended-domain graphs
  (`starGraphInput`, `pathGraphInput`) and joint non-vacuity witnesses for all headline theorems.

## 1:1 Correspondence with `arXiv:2501.02136`

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2501_02136.*`) | Module |
| :--- | :--- | :--- |
| Section 1.1 (L206–209): `$r$-orientation` & arboricity `$\alpha$` | `HasArboricityLe`, `outDegree`, `IsROrientation` | `Defs.lean` |
| Section 2.1 (L300–308): LCA probe model (adj-list, adj-matrix, degree) | `GraphInput`, `GraphProbe`, `ProbeTree`, `DetLCA`, `RandLCA`, `DetLCA.UsesOnlyListAndDegree` | `Defs.lean` |
| Theorem 2.1 (`thm:yao`, L330–332): Yao's minimax principle | `yao_minimax` | `Defs.lean` |
| Theorem 3.1 (`prop:lower-bound`, L354–356): `$\Omega(n^{1/2}/r)$` lower bound for forests | `prop_lower_bound` | `LowerBound.lean` |
| Theorem 1.1 (`thm:lower-bound-arb`, L223–225): rephrasing of `prop:lower-bound` | `thm_lower_bound_arb` | `LowerBound.lean` |
| Proposition 3.2 (`prop:ub-1`, L423–425): `$O(1)$` LCA for `$(2\alpha n)^{1/2}$`-orientation | `algLargeR`, `prop_ub_1` | `UnboundedMedium.lean` |
| Algorithm 1 (`alg:medium-r`, L446–481) & Proposition 3.3 (`prop:ub-2`, L436–439): `$\tilde O(\alpha n/r^2)$` LCA | `detMediumR`, `randMediumR`, `prop_ub_2` | `UnboundedMedium.lean` |
| Algorithm 2 (`alg:large-r`, L510–533) & Proposition 3.4 (`prop:ub-3`, L502–504): `$\tilde O(n/r)$` forest LCA | `detForestSmallR`, `randForestSmallR`, `prop_ub_3` | `UnboundedAlgorithms.lean` |
| Theorem 1.2 (`thm:upper-bound-arb`, L230–233): combined unbounded-degree upper bounds | `thm_upper_bound_arb` | `UnboundedAlgorithms.lean` |
| Claim (Section 4.1, L604–610): rooted-tree component tail `$\Pr[X_T \ge n^{1+\log_\Delta p+\varepsilon}] < e^{-n^{\varepsilon/5}}$` | `claim_rooted_tree_component_tail` | `TreeChernoff.lean` |
| Proposition 4.2 (`prop:tree-chernoff`, L562–564): forest percolation component concentration | `prop_tree_chernoff_exp`, `prop_tree_chernoff` | `TreeChernoff.lean` |
| Algorithm 3 (`alg:bdd`, L572–588) & Theorem 4.1 (`thm:ub-bdd`, L556–558): bounded-degree forest orientation | `detBoundedOrient`, `randBoundedOrient`, `thm_ub_bdd` | `BoundedAlgorithms.lean` |
| Theorem 1.3 (`thm:ub-bdd-reph`, L238–240): rephrasing of `thm:ub-bdd` | `thm_ub_bdd_reph` | `BoundedAlgorithms.lean` |
| Algorithm 4 (`alg:color`, L668–688) & Theorem 4.3 (`thm:color`, L662–664): `$2^r$-coloring` bounded-degree forests | `detBoundedColor`, `randBoundedColor`, `thm_color` | `BoundedAlgorithms.lean` |
| Theorem 1.4 (L246–248): sublinear `$4$-coloring` of constant-degree forests | `thm_four_coloring` | `BoundedAlgorithms.lean` |

## Modeling Conventions

- **Asymptotic and high-probability bounds**: Every `O`/`Ω`/`Õ`/`o(1)` and w.h.p./v.h.p. statement
  is stated with explicit universal quantifiers and concrete constants (`1 - n^{-c}` for arbitrary
  confidence exponent `c`, and worst-case probe budgets enforced via `DetLCA.truncate` so every
  algorithm in `A.support` satisfies the stated worst-case probe bound deterministically).
- **Integer parameters in bounded-degree theorems**: In `thm_ub_bdd` and `thm_ub_bdd_reph`, `Δ`
  and `r` are positive integers with `2 ≤ Δ` and `1 ≤ r ≤ Δ` (matching Algorithm 3's uniform
  `r`-coloring and ensuring `log Δ > 0`), while `prop_ub_1`, `prop_ub_2`, `prop_ub_3`,
  `thm_upper_bound_arb`, `prop_lower_bound`, and `thm_lower_bound_arb` accept real `r`.
- **Rooted-tree MGF parameter**: In `claim_rooted_tree_component_tail`, the proof takes
  `t = 2 * n^{-1 - log_Δ p - 4ε/5}` so that Markov's inequality yields
  `Pr[X_T ≥ n^{1 + log_Δ p + ε}] ≤ (1 + f(n)) * exp(-2 n^{ε/5}) < exp(-n^{ε/5})` strictly without
  changing the statement of the claim.
