# Optimization under uncertainty: understanding orders and testing programs with specifications

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Patrik Jansson, Nicola Botta, and Tim Richter**, *"Optimization under
uncertainty: understanding orders and testing programs with specifications"* (`arXiv:2503.18561`,
2026-03-14), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
and zero custom or external axioms.

## Formalization Notes

Source inspected: `arXiv:2503.18561` (publication date 2026-03-14; exact `vN` revision number not
recorded in local `SOURCE_LICENSE.txt`).

### 1. Variable-length vs. fixed-length `sum_{[]}` under structural monotonicity `(M2)` (§3.2, `main.tex` line 2606)

- **Source location**: Section 3.2 (`\label{subsection:testing}`, `main.tex` lines
  2606–2607), following `testM2_{[]}` (`main.tex` lines 2542–2558).
- **Statement in source**:
  > *"By contrast, measures that satisfy (M2), such as `sum_{[]}`, `average_{[]}`, `head_{[]}`,
  > `best_{[]}` and `worst_{[]}`, allow `min_u` to satisfy eq. (3.1)."*
- **Note**: For `U = List` over non-empty outcome lists (`{xs : List ℝ | xs ≠ []}` or
  `{xs : List ℤ | xs ≠ []}`), universal strict dominance `ub₁ ≺_u ub₂`
  (`∀ x ∈ ub₁, ∀ y ∈ ub₂, x < y`) compares non-empty lists of arbitrary (possibly different)
  lengths. In `testM2_{[]}` (`main.tex` lines 2548–2557), the QuickCheck generator constructs
  `ub₂ = fmap (shift +) ub₁`, which always has the same length as `ub₁`. When two non-empty lists
  have different lengths, `List.sum` need not preserve `≺_u`, even when every outcome is strictly
  positive:
  - Taking `ub₁ = [2, 2]` and `ub₂ = [3]`, both lists are non-empty with strictly positive entries
    and satisfy `[2, 2] ≺_u [3]` (since `2 < 3`), yet `List.sum [2, 2] = 4 > 3 = List.sum [3]`.
    Consequently, for `f 0 = [2, 2]` and `f 1 = [3]` on `as = {0, 1}`, `min_u sum_{[]} f {0, 1}`
    selects `{[3]}`, which is strictly dominated by `f 0 = [2, 2]`, violating specification `(3.1)`.
  - Similarly, on negative outcomes, `[-2] ≺_u [-1, -1]` satisfies
    `List.sum [-2] = -2 = List.sum [-1, -1]`, also violating strict inequality in `(M2)`.
- **Lean counterexamples and amended theorems** (`Papers/arxiv_2503_18561/FunctorialUncertainty.lean`):
  - Counterexamples on non-empty lists: `not_strictlyMonotoneM2On_list_sum_pos`,
    `not_minUSpec31_list_sum_pos`, and `not_strictlyMonotoneM2On_list_sum_neg`.
  - Sharp amended statements: `List.sum` satisfies `(M2)` and `(3.1)` on non-empty lists of any
    fixed length `k ≥ 1` (`list_sum_lt_of_strictDom_of_sameShape`,
    `strictlyMonotoneM2On_list_sum_fixedLength`, and `strictlyMonotoneM2_piFin_sum` on
    `Fin (n + 1) → ℝ`), as well as whenever outcomes are non-negative and list length does not
    decrease (`list_sum_lt_of_strictDom_of_length_le_of_nonneg`). Meanwhile, `listAverage`,
    `listHead`, `listBest`, and `listWorst` satisfy `(M2)` and `(3.1)` across all non-empty lists of
    arbitrary lengths (`strictlyMonotoneM2On_listAverage`, `strictlyMonotoneM2On_listHead`,
    `strictlyMonotoneM2On_listBest`, `strictlyMonotoneM2On_listWorst`).

## Source & Attribution

- **Title**: *Optimization under uncertainty: understanding orders and testing programs with specifications*
- **Author(s)**: Patrik Jansson, Nicola Botta, Tim Richter
- **Copyright**: Copyright © 2026 Patrik Jansson, Nicola Botta, Tim Richter (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.18561 (`arXiv:2503.18561v4`, publication date 2026-03-14; exact `vN` revision number not recorded in local `SOURCE_LICENSE.txt`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Highlights

Every mathematical definition, specification property, algorithmic invariant, counterexample, and
analytical benchmark claim in the compiled manuscript (`main.tex`) is formalized in
`namespace Papers.arxiv_2503_18561` under standard Lean axioms (Section 4 is narrative related
work, and empirical Monte Carlo plots for specific pseudo-random generator seeds in Section 2.4 are
represented through exact analytic ground-truth proofs on `[-5, 5] × [-5, 5]` together with the
verified evolutionary Pareto-partition step):

1. **Totally Ordered Baseline & Abstract Pareto Optimality (`ParetoOptimality.lean`, §1 & §2.1)**:
   - Finite-set (`finMin`, `argmin`) and list (`listMin`, `listArgmin`) minimization over any
     linearly ordered codomain, proving specifications `(1.1)`–`(1.3)` and joint uniqueness of the
     minimum value and minimizer set (`eq_finMin_and_argmin_of_spec`).
   - Abstract dominance, tolerance/indifference (`Indiff`, `IsIndiffSet`, `IsIndiff`), lifted
     dominance (`SetDominatesElem`, `SetDominates`), and Pareto optimal subsets (`IsParetoOptOfSet`,
     `IsParetoOptOf`, `paretoOpt`), proving uniqueness as the minimal-element locus on arbitrary
     sets under irreflexive transitive dominance (`eq_minimalSet_of_isParetoOptOfSet`), incremental
     thinning via `bump` and `listParetoOpt` (`bump_subset_cons`, `bump_isIndiffList`,
     `bump_dominates`, `listParetoOpt_isParetoOptOfList`), divide-and-conquer `merge`,
     non-transitivity of indifference (`not_isTrans_indiff_int2`, `not_isTrans_indiff_real2`), and
     all dominance/front relations in Figure 1 (`figFront_isParetoOptOf_figAll`).
2. **Multi-Objective Optimization & Continuous Benchmarks (`MultiObjective.lean`, §2.2–§2.4)**:
   - Componentwise dominance `paretoDom`, generic multi-objective solvers `paretoMin` and
     `argparetoMin`, bridge to `Multiobjective.IsEfficient` (`mem_argparetoMin_iff_isEfficient`),
     and specifications `2.7`–`2.9`.
   - Single-objective reductions `2.10`–`2.11` (`paretoMin_coord1`, `argparetoMin_coord1`),
     coordinate minimum inclusion `2.12` (`finMin_mem_image_argparetoMin`), and refutations of
     candidate property `2.13` via `x ↦ ![0, x]` and `testfun3`.
   - Exact analytic verification of the two-objective benchmark `benchmarkF1` and `benchmarkF2` on
     `[-5, 5] × [-5, 5]` (unique global minimum `21/5` of `benchmarkF1` at `(π, π)`, four-quadrant
     zeros of `benchmarkF2` including `(3, 2)`, Pareto efficiency of `(π, π)` and `(3, 2)`, and
     safe vs. unsafe partitioning at `x₂ ≤ 0.15`), plus preservation of the evolutionary
     Pareto-partition invariant `(*)` (`IsParetoPartition`, `stepParetoPartition_preserves`).
3. **Functorial Uncertainty, `(M2) ↔ (3.1)`, & Generic Functors (`FunctorialUncertainty.lean`, §3.0–§3.2 & §3.5)**:
   - `UncertaintyFunctor`, `minU`, `argminU`, and unconditional soundness of specifications `(3.0)`,
     `(3.2)`, and `(3.3)`.
   - Pointwise monotonicity `(M1)` (`PointwiseMonotoneM1`) and structural monotonicity `(M2)`
     (`StrictlyMonotoneM2`, `StrictlyMonotoneM2On`), together with a complete proof of the
     paper's central conjecture (`main.tex` lines 2462–2463) that `(M2)` is both **necessary and
     sufficient** for `minU` to satisfy specification `(3.1)`
     (`strictlyMonotoneM2_iff_forall_minUSpec31`, `strictlyMonotoneM2On_iff_forall_minUSpec31_bool`).
   - Analysis of `List` uncertainty (`fList`, failure of `const` and `List.length`, `(M2)` for
     `listHead`, `listBest`, `listWorst`, `listAverage`, and fixed-length vs. variable-length
     `List.sum`; see `## Formalization Notes`), plus generic shape, membership, quantifier, and order operations
     for functors with `PresDecEq` and `ZippableFunctor`.
4. **Uncertainty Functor Examples & Combined Uncertainty (`UncertaintyExamples.lean`, §3.3 & §5)**:
   - Identity functor `IdVal` (proving singleton and reduction laws `3.4`–`3.6` for every measure
     satisfying `(M2)`), simple probability distributions `SimpleProb` (`expValSP`, `bestSP`,
     `worstSP`, `fSP`, and Ionescu's `mostLikelySP` example proving `(M2) ⇏ (M1)` via duplicate
     outcome probability coalescing), real intervals `Interval` (`sumInterval`, `averageInterval`,
     `bestInterval`, `worstInterval`, and failure of `widthInterval` on `fInterval`), and histogram
     approximations `HistogramPDF` (`expValPDF` and `mostLikelyPDF` satisfying both `(M1)` and
     `(M2)`).
   - Combined value-based and functorial optimization (`combinedObjective`,
     `multiFunctorialObjective`) and a stylized climate-policy witness demonstrating how best-case
     and worst-case risk measures (both satisfying `(M1)` and `(M2)`) yield distinct Pareto optimal
     policy sets on identical empirical damage intervals
     (`climate_optimal_policy_divergence_by_risk_attitude`).

## Section-to-Module Mapping

| Paper Section | Lean Module |
|:--- |:--- |
| §1 Introduction (`min`, `argmin`, specs 1.1–1.3) | `Papers/arxiv_2503_18561/ParetoOptimality.lean` |
| §2.1 Pareto optimality (`Indiff`, `paretoOpt`, `bump`, `merge`, Fig. 1) | `Papers/arxiv_2503_18561/ParetoOptimality.lean` |
| §2.2–§2.3 Multi-objective vs. single-objective optimization (specs 2.7–2.13) | `Papers/arxiv_2503_18561/MultiObjective.lean` |
| §2.4 Applications (continuous MOO benchmark, safety, evolutionary `(*)` invariant) | `Papers/arxiv_2503_18561/MultiObjective.lean` |
| §3.0–§3.2 Functorial uncertainty, `(M1)`/`(M2)`, `List` testing | `Papers/arxiv_2503_18561/FunctorialUncertainty.lean` |
| §3.3 Examples (`Id`, `SP`, `I`, `PDF`, `mostLikely` separation) | `Papers/arxiv_2503_18561/UncertaintyExamples.lean` |
| §3.5 Uncertainty functors in general (`PresDec≡`, `zip`) | `Papers/arxiv_2503_18561/FunctorialUncertainty.lean` |
| §5 Discussion and Conclusion (combined value + functorial uncertainty) | `Papers/arxiv_2503_18561/UncertaintyExamples.lean` |
