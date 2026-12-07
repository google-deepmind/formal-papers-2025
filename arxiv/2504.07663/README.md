# Multiplicative Assignment with Upgrades (`arXiv:2504.07663v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Alexander Armbruster, Lars Rohwedder, Stefan Weltge, Andreas Wiese, and
Ruilong Zhang**, *"Multiplicative assignment with upgrades"*, `arXiv:2504.07663v1` (2025).

## Scope

All definitions, lemmas, propositions, observations, corollaries, theorems, and explicit
sharpness/integrality-gap examples from Sections 2–5 and Appendices A–C of `arXiv:2504.07663v1` are
formalized in `namespace Papers.arxiv_2504_07663` and proved solely under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero external `megatheorem` axioms and zero
assumed conjecture hypotheses.

Algorithmic running-time remarks (polynomial-time complexity bounds for bipartite matching routines
and the informal survey in Section 5.2 of randomized pseudopolynomial-time reductions to exact
red/blue perfect matching) are captured through their underlying mathematical existence,
optimality, and finite-iteration termination guarantees (`≤ |I|` iterations in Sections 3.1 and 4);
Turing-machine / RAM bit-complexity models are not formalized. Five minor wording or sign
discrepancies in `arXiv:2504.07663v1` are documented with compiling counterexamples and sharp
repairs in [Formalization Notes](#formalization-notes).

## Module Map

- [`Papers/arxiv_2504_07663.lean`](Papers/arxiv_2504_07663/) — Top-level umbrella re-exporting all
  ten modules of the formalization.
- [`Defs.lean`](Papers/arxiv_2504_07663/Defs.lean) — Problem instances (`AssignmentInstance`), effective costs (`effCost`),
  rectangular and balanced assignment objectives (`rectAssignmentObj`, `rectCost`, `matchingObj`,
  `cost`), customer zero-padding (`padCustomers`), and sorting-based greedy assignment optimality
  (Lemma 2.1: `optMatching_of_sorted`, `exists_greedyAssignment_min`).
- [`LPRelaxation.lean`](Papers/arxiv_2504_07663/LPRelaxation.lean) — Complete red/blue bipartite multigraph LP relaxation
  `P` and `P(k)` (`matchingPolytope`, `lpPolytope`, `lpObj`, `IsOptimalLP`, `optLPVal`), integral
  characteristic vectors (`chiMatching`, `isIntegralVec`), existence of optimal extreme points
  (`exists_isOptimalLP_extremePoint`), and the Figure 2 coexistence witness (`sec2Instance`,
  `sec2FracVec`, `sec2IntVec`).
- [`OptimalPairs.lean`](Papers/arxiv_2504_07663/OptimalPairs.lean) — Convex-combination pair objective `f_{A, B}(k')`
  (`pairInterpCost`), optimal pairs (Definition 3.4, Lemma 3.5: `IsOptimalPair`,
  `isOptimalPair_of_vertex_edge_matchings`), simple sets and Lemma 3.6 (`IsSimpleSet`,
  `exists_simple_subset_eq_cost`, `simplify_pair`), and clean pairs (Definition 3.7, Lemma 3.8:
  `IsCleanPair`, `isCleanPair_of_isOptimalPair_of_isSimpleSet`).
- [`VertexDecomposition.lean`](Papers/arxiv_2504_07663/VertexDecomposition.lean) — Birkhoff–von Neumann convex-hull
  representation of `matchingPolytope` (`mem_convexHull_chiMatching_of_mem_matchingPolytope`),
  halfspace extreme-point decomposition (`exists_two_vertices_of_extremePoint_halfspace`), and
  Lemma 3.3 / Appendix C (`vertex_edge_matchings`).
- [`Redistribution.lean`](Papers/arxiv_2504_07663/Redistribution.lean) — Simultaneous monotone ordering of `A Δ B` for
  clean pairs (`exists_clean_symmDiff_equiv`), alternating redistribution (`IsRedistribution`,
  `redistributePair`), truncated instances `Π_t` (`truncInstance`), Lemma 3.9
  (`redistribution_card_and_cost`), Corollary 3.10 (`redistribution_clean_optimal_or_integral`),
  Lemma 3.11 (`one_iteration_clean_optimal`), and iterative convergence from an optimal pair
  (`exists_optimal_integral_of_isOptimalPair`).
- [`CycleContraction.lean`](Papers/arxiv_2504_07663/CycleContraction.lean) — Inductive bipartite cycle-contraction theorem
  (Lemma 3.15: `SatisfiesCycleContractionHyp`, `abs_card_inter_sameCycle_sub_le_one`,
  `abs_card_inter_cycle_sub_le_one`).
- [`AllIntegral.lean`](Papers/arxiv_2504_07663/AllIntegral.lean) — Figure 4 distinct-demand fractional optimal vertex
  (`fig4Inst`, `fig4FracVec`), Lemma 3.12 (`redistribution_cost_add_eq`), Lemma 3.13
  (`abs_card_straddling_sub_le_one`), Lemma 3.14 (`difference_of_one_per_cycle`), and Theorem 3.2
  (`allOptimalVertices_integral`).
- [`Combinatorial.lean`](Papers/arxiv_2504_07663/Combinatorial.lean) — Theorem 3.1 (`exists_optimal_integral_extremePoint`),
  fixed-cardinality value function `h(k')` (`cardOptCost`), Lemma 4.1 (`cardOptCost_convex_secant`,
  `convexOn_cardOptCostInterp`), Lagrangian relaxation `g_{A, B}` (`lagrangianCost`,
  Observation 4.2: `lagrangianCost_self_eq`, `IsExtremeSet`), Lemma 4.3
  (`isOptimalPair_of_not_exists_isExtremeSet`), Lemma 4.4 (`lagrangian_minimizer_via_matching`),
  Observation 4.5 (`cost_le_of_isMin_lagrangianCost_of_card_eq`), and combinatorial convergence
  (`combinatorial_opt_pair_or_integral`).
- [`Supermodularity.lean`](Papers/arxiv_2504_07663/Supermodularity.lean) — Appendix A greedy upgrade counterexample
  (`greedyCounterexampleInst`, `isGreedyUpgradeSet_greedyCounterexample_suboptimal`), Appendix B
  auxiliary marginal comparison (Lemma B.1: `cost_empty_sub_singleton_le`), and supermodularity of
  `cost` and `rectCost` (Lemma B.2: `isSupermodular_cost`, `isSupermodular_rectCost`).
- [`Applications.lean`](Papers/arxiv_2504_07663/Applications.lean) — Section 5.1 reduction from scheduling with upgrades on
  uniformly related machines (`SchedulingInstance`, `SchedulingInstance.scheduling_reduction_iff`)
  and Section 5.3 LP integrality-gap counterexamples for non-complete bipartite graphs
  (`nonComplete_no_integral_opt`), partition matroids (`partitionMatroid_no_integral_opt`), and
  simultaneous supplier-and-customer upgrades (`dualUpgrading_no_integral_opt`).

## Source & Attribution

- **Title**: *Multiplicative assignment with upgrades*
- **Author(s)**: Alexander Armbruster, Lars Rohwedder, Stefan Weltge, Andreas Wiese, Ruilong Zhang
- **Copyright**: Copyright © 2025 Alexander Armbruster, Lars Rohwedder, Stefan Weltge, Andreas Wiese, Ruilong Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.07663 (`arXiv:2504.07663v1`); arXiv cs.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This document records minor statement and proof-step discrepancies identified in the compiled TeX
source `main.tex` of Alexander Armbruster, Lars Rohwedder, Stefan
Weltge, Andreas Wiese, and Ruilong Zhang, *Multiplicative assignment with upgrades*
(`arXiv:2504.07663v1`), together with the corresponding Lean 4 counterexamples and repairs in
`namespace Papers.arxiv_2504_07663`.

1. **Implicit non-integrality and LP-optimality hypotheses in Lemma 3.3
   (`\label{lemVertexEdgeMatchings}`, `main.tex` lines 424–430).**
   The standalone lemma statement begins *"Given a vertex `(\bx, \by)` of `P(k)`, in polynomial
   time we can compute two sets `A, B ⊆ I` with `|A| < k < |B|`, their corresponding optimal
   perfect matchings `M_A` and `M_B`, and a value `λ ∈ (0, 1)` such that
   `(\bx, \by) = λ · χ(M_A) + (1 - λ) · χ(M_B)`."* In the surrounding narrative (`main.tex`
   lines 407–423), `(\bx, \by)` is assumed to be a non-integral LP-optimal vertex of `P(k)`. Both
   assumptions are needed for the standalone conclusion: an integral vertex has integer red weight
   and cannot be written with `|A| < k < |B|`, while a suboptimal fractional vertex of `P(k)` need
   not decompose into *optimal* matchings for `A` and `B`. In
   `Papers/arxiv_2504_07663/VertexDecomposition.lean`, `suboptVertexInst` (`I = J = Fin 2`,
   `b = ![0, 2]`, `c = ![1, 3]`, `d = ![2, 1]`, `k = 1`) and `suboptVertexVec` provide a
   non-integral extreme point of `P(1)` (`suboptVertexVec_mem_extremePoints`,
   `suboptVertexVec_not_isIntegralVec`) that admits no decomposition into optimal matchings `M_A`
   and `M_B` (`not_exists_opt_decomposition_suboptVertexVec`). The formalized lemma
   `vertex_edge_matchings` includes the non-integrality (`¬ isIntegralVec z`) and LP-optimality
   (`IsOptimalLP inst z`) hypotheses explicitly.

2. **Missing qualifier "upgraded" in the inline definition of simple sets
   (`main.tex` lines 469–470).**
   Lines 469–470 state *"Formally, we would like `A` and `B` to be simple, where we define a set
   `X ⊆ I` to be simple if in `M_X` no supplier is assigned to a customer with zero demand."*,
   omitting the word *upgraded* that appears in the surrounding motivation and proofs (`main.tex`
   lines 464, 537–541, and 874: no *upgraded* supplier `i ∈ X` is assigned to a zero-demand
   customer). Whenever any customer has zero demand (as arises after padding a rectangular instance
   `|J| < |I|` with dummy zero-demand customers at `main.tex` lines 114–115 and 310–312), every
   bijection `M : I ≃ J` assigns some supplier in `I` to that customer, so no subset `X ⊆ I`
   satisfies the unqualified sentence (`zeroDemandSimpleCounterexampleInst` and
   `not_exists_allSuppliersPosDemand_of_zeroDemand` in
   `Papers/arxiv_2504_07663/OptimalPairs.lean`). `IsSimpleSet` formalizes the intended condition
   `∀ i ∈ X, 0 < inst.d (inst.optMatching hcard X i)`, under which Lemma 3.6
   (`exists_simple_subset_eq_cost`, `simplify_pair`) and Lemma 3.8
   (`isCleanPair_of_isOptimalPair_of_isSimpleSet`) hold in full generality.

3. **Intermediate claim for arbitrary subsets `S ⊆ I` in the proof of Lemma 3.14
   (`\label{lem:DifferenceOfOnePerCycle}`, `main.tex` lines 874–875).**
   In showing that `A` and `B` are simple when all `(b_i), (c_i)` are pairwise distinct and all
   `(d_j)` are pairwise distinct, lines 874–875 assert *"Then an optimal assignment upgrading
   `S ⊆ I` assigns `\bar{j}` [with `d_{\bar{j}} = 0`] to an upgraded supplier only if all other
   suppliers are also upgraded. This implies `S = I`."* For an arbitrary proper subset `S ⊂ I`, an
   upgraded supplier `i ∈ S` can have `b_i > c_{i'}` for some unupgraded supplier `i' ∉ S`, so the
   unique optimal matching for `S` assigns `i ∈ S` to `\bar{j}`; this occurs on `Fin 2` with
   `b = ![2, 0]`, `c = ![3, 1]`, `d = ![1, 0]`, `k = 1`, and `S = {0} ≠ Finset.univ`
   (`zeroDemandNonUnivUpgradeInst` and `zeroDemandNonUnivUpgradeCounterexample` in
   `Papers/arxiv_2504_07663/AllIntegral.lean`). The paragraph's conclusion for optimal pairs
   `(A, B)` nevertheless holds unconditionally: since `|I \ A| ≥ 2` and at most one customer has
   zero demand, upgrading a suitable `i₀ ∉ A` yields `cost(B) < optLPVal < cost(A)`, so any proper
   simplification `A' ⊂ A` or `B' ⊂ B` would strictly reduce `f_{A, B}(k)`
   (`isSimpleSet_of_isOptimalPair_of_injective`).

4. **Sign of the red-edge cost adjustment preceding Lemma 4.4
   (`\label{lem4hg893hg9g}`, `main.tex` lines 1104–1105).**
   To minimize the auxiliary Lagrangian function
   `g_{A, B}(X) = cost(X) + ((cost(A) - cost(B)) / (|B| - |A|)) · |X|` defined at `main.tex`
   line 1050, lines 1104–1105 state to *"decrease the costs of each red edge by
   `(cost(A) - cost(B)) / (|B| - |A|)`"*. Because `g_{A, B}(X)` adds a positive penalty per upgraded
   supplier, minimizing `g_{A, B}(X)` requires *increasing* each red-edge cost by
   `(cost(A) - cost(B)) / (|B| - |A|)` (`penalizedEdgeWeight` and
   `lagrangian_minimizer_via_matching` in `Papers/arxiv_2504_07663/Combinatorial.lean`). Subtracting
   that term on the `2 × 2` instance `redDecreaseInst` (`b = ![0, 2]`, `c = ![4, 3]`,
   `d = ![1, 1]`, `k = 1`, `(A, B) = (∅, Finset.univ)`) selects `X = Finset.univ` with
   `g_{A, B}(Finset.univ) = 7 > 11 / 2 = g_{A, B}({0})`
   (`redDecreaseInst_not_lagrangianMin_of_decreasedRedCost`).

5. **Retained slot count `m` vs. `n` in Section 5.1
   (`\label{secSchedulingUpgrades}`, `main.tex` line 1188).**
   In reducing `n`-job, `m`-machine scheduling with upgrades (`m · n` machine-position slots) to
   multiplicative assignment, line 1188 states *"we remove all slots (i.e., customers) except the
   `m` slots with the lowest cost"*. Because all `n = |I|` jobs must be assigned to distinct
   machine slots, the reduction retains the **`n`** lowest-cost slots (`|I| = n` suppliers matched
   bijectively to `n` lowest-weight slots), whereas keeping `m` slots leaves `n - m` jobs
   unscheduled when `m < n` (and violates `|J| ≤ |I|` when `m > n`). On `m = 1` machine of speed
   `1` and `n = 2` unit jobs (`singleMachineTwoJobsSched` in
   `Papers/arxiv_2504_07663/Applications.lean`), keeping `m = 1` slot gives cost `1 / 2` while
   every valid 2-job schedule has average completion time `3 / 2`
   (`singleMachineTwoJobs_rectCost_ne_avgCompletionTime`); retaining the `n` lowest-cost slots
   yields the exact cost-preserving equivalence `SchedulingInstance.scheduling_reduction_iff`.
