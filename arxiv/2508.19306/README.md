# Goal-Driven Ruin and Recreate for 2D Variable-Sized Guillotine Bin Packing (`arXiv:2508.19306`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, geometric soundness properties,
equations, examples, and algorithmic invariants from Jeroen Gardeyn and Tony Wauters, *"A
goal-driven ruin and recreate heuristic for the 2D variable-sized bin packing problem with
guillotine constraints"* (`arXiv:2508.19306`, DOI `10.1016/j.ejor.2021.11.031`).

## Source & Attribution

- **Title**: *A goal-driven ruin and recreate heuristic for the 2D variable-sized bin packing problem with guillotine constraints*
- **Author(s)**: Jeroen Gardeyn, Tony Wauters
- **Copyright**: Copyright © 2025 Jeroen Gardeyn, Tony Wauters (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.19306 (`arXiv:2508.19306v1`); DOI: https://doi.org/10.1016/j.ejor.2021.11.031
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This package formalizes all mathematical and algorithmic content in `main.tex`
(`arXiv:2508.19306`):

- 2D rectangular packing geometry, the four guillotine bin-packing variants
  (`2BP|O|G`, `2BP|R|G`, `2VSBP|O|G`, `2VSBP|R|G`), measure-theoretic area conservation, guillotine
  cuttability, Figure 1 (non-guillotine 5-item pinwheel and guillotine layout), and Section 4.1
  area-limit non-monotonicity (`Papers/arxiv_2508_19306/Defs.lean`).
- Alternating V/H cutting-pattern trees, exact coordinate realization, `k`-stage guillotine
  soundness, solution state `S = {C, E}`, area balance, and Section 5.4 utilization bounds
  `0 ≤ γ ≤ 100` (`Papers/arxiv_2508_19306/Tree.lean`).
- Discrete uniform ruin-count distribution (`μ` expectation via `Cslib.Probability.PMF` and
  `CslibFrontier.Probability.PMF.UniformBridge`), tree node removal with adjacent leftover merging,
  and Algorithm 1 (`ruin`) loop termination, validity, and strict bin-area reduction below `A_lim`
  (`Papers/arxiv_2508_19306/Ruin.lean`).
- Geometric blink selection distribution (Equation 3) with normalization and expectation
  `(1 - β)⁻¹`, and footnote 1 linear-time argmin selection in `n - 1` comparisons
  (`Papers/arxiv_2508_19306/Blinks.lean`).
- Leftover valuation `value(n) = (width · height)^α` (Equation 2), insertion cost (Equation 1),
  strict superadditivity and unbalanced-split preference for `α > 1`, Figure 6 cost analysis, tree
  splicing, and Algorithm 2 (`recreate`) invariants (`Papers/arxiv_2508_19306/Recreate.lean`).
- Total preorder solution comparison (Equation 4) and scale invariance, Late-Acceptance
  Hill-Climbing (LAHC) acceptance and history monotonicity, Algorithm 3 (`GDRR`) loop invariants,
  strict goal-tightening, finiteness of achievable bin areas below any bound, Section 4.5
  multithreaded shared global-limit updates, Section 5.1 default parameter admissibility, and
  concrete non-degenerate `2VSBP|R|G` witnesses (`Papers/arxiv_2508_19306/Evaluation.lean`).

Sections 5.2–5.7 (`main.tex:642-1025`) report empirical CPU benchmark tables and runtime plots on
external datasets; those experimental measurements are outside the scope of deductive proofs.

## Upstream Libraries Used

- `Mathlib`: Lebesgue measure on `ℝ × ℝ` (`MeasureTheory.volume` for 2D packing area conservation),
  `Real.rpow` and `StrictConvexOn` (for leftover valuation superadditivity and unbalanced-split
  preference), `PMF` and geometric series (`hasSum_geometric_of_lt_one`,
  `tsum_coe_mul_geometric_of_norm_lt_one`), `WithTop ℝ`, `List.Perm`, `Finset`.
- `Cslib.Probability.PMF`: `Cslib.Probability.PMF.uniformOfFinset` (discrete uniform ruin-count
  distribution on `{1, ..., 2μ - 1}`).
- `CslibFrontier.Probability.PMF.UniformBridge`:
  `CslibFrontier.Probability.PMF.tsum_uniformOfFinset_toReal_mul` (expectation `= μ` of the
  uniform ruin-count distribution).

## Source-to-Lean Mapping

All declarations live in `namespace Papers.arxiv_2508_19306` and are re-exported by
`Papers/arxiv_2508_19306.lean`.

| Paper Section / Item | Source Location (`arXiv:2508.19306`) | Lean Declaration(s) |
| --- | --- | --- |
| 2BP / 2VSBP variants (`2BP\|O\|G`, `2BP\|R\|G`, `2VSBP\|O\|G`, `2VSBP\|R\|G`) | §1 (`main.tex:94-141`) | `PackingVariant`, `twoBP_O_G`, `twoBP_R_G`, `twoVSBP_O_G`, `twoVSBP_R_G`, `Instance` |
| 2D bin packing feasibility & area bound | §1 (`main.tex:95-96`) | `Rect`, `Placement`, `IsFeasibleBinPacking`, `IsFeasibleBinPacking.sum_area_le`, `IsFeasibleMultiBinPacking` |
| Guillotine cuttability & feasibility | §1 (`main.tex:98-102`) | `IsGuillotineCuttable`, `IsGuillotineCuttable.insideRegion`, `IsGuillotineCuttable.pairwise_disjoint`, `IsGuillotineCuttable.isFeasibleBinPacking` |
| Fig. 1(a) Non-guillotine pinwheel | §1 (`main.tex:105-112`) | `pinwheelBin`, `pinwheelPlacements`, `pinwheel_feasible`, `pinwheel_not_guillotine` |
| Fig. 1(b) Guillotine packing example | §1 (`main.tex:114-121`) | `guillotineExamplePlacements`, `guillotineExample_cuttable` |
| Hierarchical tree data structure & Fig. 2 | §3 (`main.tex:167-182`) | `PatternNode`, `PatternNode.Valid`, `PatternNode.realize`, `PatternNode.Valid.realize_guillotine`, `PatternNode.Valid.area_conservation`, `CuttingPattern` |
| `k`-stage guillotine representation | §3 (`main.tex:185-190`) | `PatternNode.structureDepth`, `PatternNode.IsKStageGuillotine`, `PatternNode.Valid.realize_kStage`, `PatternNode.Valid.realize_kStage_of_depth_le` |
| Solution state `S = {C, E}` & feasibility | §4 (`main.tex:208-231, 277`) | `Solution`, `Solution.IsFeasible`, `Solution.ValidFor`, `Solution.ValidFor.area_balance`, `Solution.ValidFor.item_area_conservation`, `Solution.ValidFor.realize_feasible` |
| Non-monotonicity of bin-area feasibility | §4.1 (`main.tex:233-239`) | `exists_smaller_area_feasible_larger_infeasible` |
| Ruin removal count `i ∈_R {1, ..., 2μ - 1}` (`𝔼[i] = μ`) | §4.2, Alg. 1 L3 (`main.tex:266-285`) | `ruinCountSupport`, `ruinCountSupport_zero`, `ruinCountPMF`, `ruinCountPMF_expectation` |
| Node removal, leftover merging & Fig. 5 | §4.2, Alg. 1 (`main.tex:248-296`) | `PatternNode.mergeAdjacentLeftovers`, `PatternNode.normalizeCut`, `PatternNode.removeAt`, `PatternNode.removeAt_valid`, `PatternNode.removeAt_items_perm`, `PatternNode.removeAt_removableCount_lt` |
| Algorithm 1 (`ruin`) loop & area reduction | §4.2, Alg. 1 (`main.tex:274-302`) | `Solution.ruinRemoveStep`, `Solution.RuinOracle`, `Solution.ruinLoop`, `Solution.ruinLoop_validFor`, `Solution.ruinLoop_allNonEmpty`, `Solution.ruinLoop_totalBinArea_lt`, `Solution.ruinLoop_strict_drop_when_ge` |
| Eq. (1)–(2): `cost(o)` and `value(n) = (w·h)^α` | §4.3.1 (`main.tex:389-400`) | `leftoverValue`, `insertionCost`, `leftoverValue_scale`, `leftoverValue_strict_superadditive`, `insertionCost_pos`, `unbalanced_split_higher_value`, `unbalanced_split_lower_cost` |
| Local insertion options (4 / 2) & tree splicing | §4.3.1 (`main.tex:368-388`) | `LocalInsertionOption`, `localInsertionOptions`, `localInsertionOptions_length_rotatable`, `localInsertionOptions_length_fixed`, `localInsertionOptions_complete`, `insertSubtree`, `insertSubtree_valid`, `PatternNode.insertAt`, `PatternNode.insertAt_valid`, `PatternNode.insertAt_leftoverValue_diff` |
| Fig. 6 four local insertion options (`α = 2`) | §4.3.1 (`main.tex:402-432`) | `fig6Leftover`, `fig6Item`, `figure6_costs`, `figure6_optionC_ne_74` |
| Eq. (3): Blinks distribution `p(r) = (1 - β)β^(r-1)` | §4.3.2 (`main.tex:438-450`) | `blinkProb`, `blinkPMF`, `blinkProb_step`, `blinkProb_strictAnti`, `blinkProb_hasSum_one`, `blinkProb_tsum_eq_one`, `blinkProb_expectation` |
| Footnote 1: `n - 1` comparisons for argmin | §4.3 (`main.tex:358`) | `argminByCount`, `argminComparisons`, `argminByCount_spec`, `argminComparisons_eq` |
| Algorithm 2 (`recreate`) loop & invariants | §4.3, Alg. 2 (`main.tex:318-352`) | `RecreateAction`, `recreateApply`, `RecreateOracle`, `recreateLoop`, `recreate`, `recreateLoop_steps_eq`, `recreate_invariants` |
| Eq. (4): `compare(S₁, S₂)` & scale invariance | §4.4.1 (`main.tex:456-488`) | `Solution.leftoverValueSum`, `compareSolutions`, `compareSolutions_antisymm`, `compareSolutions_lt_trans`, `compareSolutions_le_trans`, `compareSolutions_total`, `compareSolutions_feasible_beats_infeasible`, `compareSolutions_scale` |
| LAHC acceptance & history monotonicity | §4.4.2 (`main.tex:489-504`) | `LAHCState`, `LAHCState.Accepts`, `LAHCState.step`, `LAHCState.history_monotone`, `LAHCState.acceptedCount_step`, `LAHCState.scale_step`, `LAHCState.step_preserves_valid` |
| Algorithm 3 (`GDRR`) loop, goal tightening & finiteness | §4.4, Alg. 3 (`main.tex:505-542`) | `GDRRState`, `GDRRState.Invariant`, `GDRRState.iteration`, `GDRRState.iteration_preserves_invariant`, `GDRRState.iteration_strict_limit_drop`, `GDRRState.iteration_areaLimit_le`, `achievableBinAreas_finite`, `no_infinite_strictly_decreasing_binAreas` |
| Multithreading shared global bin-area limit | §4.5 (`main.tex:571-589`) | `MultiThreadState`, `multiThreadRecordFeasible`, `multiThreadRecordFeasible_spec` |
| Section 5.1 default parameter admissibility | §5.1 (`main.tex:608-639`) | `paperDefaultParameters_admissible` |
| Section 5.4 utilization `γ ∈ [0, 100]` | §5.4 (`main.tex:841-844`) | `Solution.utilization`, `Solution.ValidFor.utilization_bounds` |
| Concrete `2VSBP\|R\|G` joint non-vacuity witnesses | §§3–4 (`main.tex:167-542`) | `witnessInstance`, `witnessSolution1`, `witnessSolution2`, `witness_solutions_valid_and_improving`, `witnessStartState`, `witness_gdrr_goal_improvement` |

## Formalization Notes

1. **Figure 6(c) caption arithmetic (`main.tex:420`, `arXiv:2508.19306`)**:
   In Figure 6, a $2 \times 1$ item is inserted into a $4 \times 3$ leftover rectangle with
   $\alpha = 2$. Subfigure 6(c) prints the caption
   `$cost = 12^2 - (8^2 + 2^2) = 74$`, whereas $12^2 - (8^2 + 2^2) = 144 - 68 = 76 \ne 74$.
   Our formalization computes all four exact costs (`92`, `62`, `76`, `92`) in
   `Papers.arxiv_2508_19306.figure6_costs` and proves the arithmetic inequality in
   `Papers.arxiv_2508_19306.figure6_optionC_ne_74`. Option (b) (cost `62`) remains uniquely
   optimal, so no downstream claim is affected.
2. **Algorithm 3 line 17 invocation `ruin(S_best, A'_lim, 0)` (`main.tex:535`, `arXiv:2508.19306`)**:
   Algorithm 1 line 3 (`main.tex:285`) selects the number of removals $i$ uniformly from
   $\{1, \dots, 2\mu - 1\}$, which is empty when $\mu = 0$
   (`Papers.arxiv_2508_19306.ruinCountSupport_zero`). Algorithm 3 line 17 (`main.tex:535`) calls
   `ruin(S_best, A'_lim, 0)` to remove nodes solely until $\sum_{c \in C'} \mathcal{A}_c < \mathcal{A}'_{\lim}$
   without additional random removals. We separate the sampling distribution `ruinCountPMF`
   (defined for $\mu \ge 1$) from the loop `Solution.ruinLoop`, which accepts `removeBudget = 0`
   and guarantees strict total bin-area reduction whenever $\sum \mathcal{A}_c \ge \mathcal{A}_{\lim} > 0$
   (`Papers.arxiv_2508_19306.Solution.ruinLoop_strict_drop_when_ge`). In addition, the loop guard
   in `Solution.ruinLoop` halts cleanly if $C'$ becomes empty while `i > 0` (`main.tex:286`).

## Build & Verification

```bash
lake build
lake exe module-system Papers.arxiv_2508_19306
lake exe axioms --module Papers.arxiv_2508_19306
lake exe runLinter --no-build
```
