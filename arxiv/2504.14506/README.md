# On Solving the Set Covering Problem with Conflicts on Sets (`arXiv:2504.14506v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Roberto Montemanni and Derek H. Smith, *On Solving the Set Covering Problem with Conflicts on Sets* (`arXiv:2504.14506v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no custom axioms.

## Formalization Notes

**Paper**: Roberto Montemanni and Derek H. Smith, *On Solving the Set Covering Problem with Conflicts on Sets* ([arXiv:2504.14506v1](https://arxiv.org/abs/2504.14506v1), `IEEE-conference-template-062824_Derek.tex`).

All mathematical definitions, equations, and the compact mixed-integer linear programming formulation in Sections I–III and IV-A of `arXiv:2504.14506v1` hold without modification. Three minor tabular and summary-count discrepancies encountered in the experimental section (Section IV) during formalization are recorded below, together with machine-checked Lean counterexamples/witnesses and the corresponding valid statements.

---

### 1. Inverted `Best Known` Bounds (`LB > UB`) for `scpe2` and `scpe3` at $\kappa = 2$

1. **Location in paper**: `arXiv:2504.14506v1` (`IEEE-conference-template-062824_Derek.tex`, lines 436–437, Table IV: *Computational experiments, $\kappa = 2$*).
2. **Note**: Under the *Best Known* columns (`LB`, `UB`), line 436 prints `scpe2 & 25 & 23` (`LB = 25 > 23 = UB`) with CP-SAT percentage deviations `LB Dev = 0.0`, `UB Dev = 8.7` (`Tot = 29.3` s), and line 437 prints `scpe3 & 23 & 22` (`LB = 23 > 22 = UB`) with CP-SAT percentage deviations `LB Dev = 0.0`, `UB Dev = 4.5` (`Tot = 20.3` s). For any minimization instance of SCP-CS, a valid lower bound `LB` (bounding every feasible set cover from below) and a valid upper bound `UB` (attained or upper-bounding some feasible set cover) satisfy $\mathrm{LB} \le \mathrm{OPT} \le \mathrm{UB}$, so $\mathrm{LB} > \mathrm{UB}$ cannot hold simultaneously. Evaluating the upper-bound percentage deviation formula $100 \cdot \frac{\mathrm{UB}_M - \mathrm{UB}_{BK}}{\mathrm{UB}_{BK}}$ (line 206) at $\mathrm{UB}_{BK} = 23, \mathrm{UB}_M = 25$ gives $\frac{200}{23} \approx 8.70$, and at $\mathrm{UB}_{BK} = 22, \mathrm{UB}_M = 23$ gives $\frac{100}{22} \approx 4.55$, confirming that `23` and `22` were printed in the `UB` column where the proven optimal values are `25` and `23`.
3. **Lean counterexamples and reconciliation**:
   - `Papers.arxiv_2504_14506.not_validBounds_scpe2_kappa2` and `Papers.arxiv_2504_14506.not_validBounds_scpe3_kappa2` in `Papers/arxiv_2504_14506/Benchmarks.lean` prove that no `Papers.arxiv_2504_14506.ConflictSetCover U N` instance can satisfy `IsValidLowerBound 25 ∧ IsValidUpperBound 23` (resp. `IsValidLowerBound 23 ∧ IsValidUpperBound 22`).
   - `Papers.arxiv_2504_14506.ubPctDev_scpe2_kappa2` and `Papers.arxiv_2504_14506.ubPctDev_scpe3_kappa2` in `Papers/arxiv_2504_14506/Benchmarks.lean` verify `ubPctDev 23 25 = 200 / 23 ∈ (8.69, 8.70)` and `ubPctDev 22 23 = 100 / 22 ∈ (4.54, 4.55)`.
4. **Valid primal-dual bound inequality**:
   - `Papers.arxiv_2504_14506.ConflictSetCover.validLowerBound_le_validUpperBound` in `Papers/arxiv_2504_14506/Problem.lean` proves `lb ≤ ub` for every `ConflictSetCover U N` satisfying `IsValidLowerBound lb` and `IsValidUpperBound ub`.

---

### 2. Count of Improved Heuristic Upper Bounds (`8` in Table II vs. `9` in Prose)

1. **Location in paper**: `arXiv:2504.14506v1` (`IEEE-conference-template-062824_Derek.tex`), Abstract (line 39), Section IV-B (line 208), Table II (*Improved upper bounds*, lines 215–225), and Section V (line 233).
2. **Note**: Lines 39, 208, and 233 state that the proposed CP-SAT approach improved `9` best-known heuristic upper bounds, marked in bold in the computational tables and detailed in Table II. However, Table II (lines 220–223) lists `8` `(Instance, κ, Old, New)` pairs — `scp54 (1)`, `scpcyc08 (1)`, `scpcyc10 (1)`, `scpc1 (2)`, `scpcyc08 (2)`, `scpcyc09 (2)`, `scpcyc10 (2)`, and `scpcyc11 (2)` — matching the `8` bold entries (`-0.9`, `-0.1`, `-0.8`, `-4.1`, `-2.1`, `-3.6`, `-4.5`, `-8.0`) across the $\kappa = 1$ and $\kappa = 2$ CP-SAT columns. (A ninth negative percentage deviation `-2.5` in the tables appears on line 427 for `scpcyc09` at $\kappa = 2$ under the literature `BLP` column rather than `CP-SAT`.)
3. **Lean discrepancy witness**:
   - `Papers.arxiv_2504_14506.table2ImprovedBounds_length_ne_nine` in `Papers/arxiv_2504_14506/Benchmarks.lean`.
4. **Formalized statements**:
   - `Papers.arxiv_2504_14506.table2ImprovedBounds_length`, `Papers.arxiv_2504_14506.forall_table2ImprovedBounds_lt`, and `Papers.arxiv_2504_14506.forall_table2ImprovedBounds_ubPctDev_neg` in `Papers/arxiv_2504_14506/Benchmarks.lean` verify that the Table II list has length `8` and every `(Old, New)` entry satisfies `New < Old` and `ubPctDev Old New < 0`.

---

### 3. Summary Instance Dimension Ranges in Section IV-A vs. Table I

1. **Location in paper**: `arXiv:2504.14506v1` (`IEEE-conference-template-062824_Derek.tex`), Section IV-A (line 148) vs. Table I (*Characteristics of the benchmark instances*, lines 160–186).
2. **Note**: Line 148 summarizes the 80 instances in Table I by stating that $|U|$ ranges between `50` and `1000` and $|N|$ between `167` and `3334`. Those endpoints describe the 70 Beasley OR-Library instances (`scpe1`–`scpnrh5`), whereas the 10 Grossman-Wool instances (`scpclr10`–`scpclr13` and `scpcyc06`–`scpcyc11`, lines 173–182) included in the 80-instance benchmark suite have $|N|$ as small as `64` (`scpcyc06`) and $(|U|, |N|)$ up to `(28160, 3755)` (`scpcyc11`), so across all 80 instances in Table I one has $|U| \in [50, 28160]$ and $|N| \in [64, 3755]$.
3. **Lean witness**:
   - `Papers.arxiv_2504_14506.table1_grossman_wool_range_and_conflict_bounds` in `Papers/arxiv_2504_14506/Benchmarks.lean`.
4. **Formalized benchmark dimension and conflict-count identities**:
   - `Papers.arxiv_2504_14506.mergedCount_beasley_sizes`, `Papers.arxiv_2504_14506.ConflictSetCover.card_activeConflicts_le_choose_two`, and `Papers.arxiv_2504_14506.card_activeConflicts_carrabsInstance_anti` in `Papers/arxiv_2504_14506/Problem.lean` and `Papers/arxiv_2504_14506/Benchmarks.lean`.

## Source & Attribution

- **Title**: *On Solving the Set Covering Problem with Conflicts on Sets*
- **Author(s)**: Roberto Montemanni and Derek H. Smith
- **Source**: [https://arxiv.org/abs/2504.14506](https://arxiv.org/abs/2504.14506) (formalized version: [`arXiv:2504.14506v1`](https://arxiv.org/abs/2504.14506v1), 2025-04-20; source TeX: `IEEE-conference-template-062824_Derek.tex`)
- **Copyright**: Copyright © 2025 Roberto Montemanni and Derek H. Smith (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Formalization Code License**: The Lean 4 formalization code in this directory is licensed under the [Apache License 2.0 (Apache-2.0)](https://www.apache.org/licenses/LICENSE-2.0).
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 without warranties of any kind, subject to the disclaimer of warranties and limitation of liability in Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2504_14506.lean` and `Papers/arxiv_2504_14506/*.lean`) and accompanying `README.md` are an AI-generated formalization adapted from the source preprint: mathematical definitions, formulations, and properties were translated and formalized in Lean 4 with machine-checked proofs (and formalization notes recorded in `## Formalization Notes`). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Mathematical Scope

- **Formalized under standard Lean axioms**:
  - **Sections I & II (`Problem.lean`)**: Classical Set Covering (`ofSetCover`, `coverCost`, `optCoverCost`), Conflict-Free Set Covering (`conflictGraph`, `conflictPenalty_eq_zero_iff_isIndepSet`, high-penalty reduction `IsOptimalCover.isIndepSet_of_sum_cost_lt`), the Set Covering Problem with Conflicts on Sets (`ConflictSetCover`, active conflict set $D$, unordered and ordered pairwise conflict sums, total objective `totalCost`, optimal covers `IsOptimalCover` and `optTotalCost`), subset-collection correspondence $W \subseteq S$ and dominated/duplicate subset elimination (`exists_isOptimalCover_injOn_subset`), primal-dual bounding predicates (`IsValidLowerBound`, `IsValidUpperBound`, `validLowerBound_le_validUpperBound`), and the worked six-element Figure 1 instance (`fig1Instance`, unique optimal zero-conflict selection `{0, 4, 5}` of cost $3\alpha$ for $\alpha, \beta > 0$) alongside a concrete positive-penalty optimal witness (`positivePenaltyOptWitness`).
  - **Section III & Section IV-B Models (`MilpModel.lean`)**: Compact MILP formulation (Equations (1)–(5): `milpObj`, `SatisfiesCoverIneq`, `SatisfiesConflictIneq`, `IsMilpFeasible`, `IsMilpOptimal`), exact feasibility and optimal-value equivalence with combinatorial SCP-CS (`exists_isMilpFeasible_iff_hasCover`, `IsMilpOptimal.milpObj_eq_optTotalCost`, full optimal-solution bijection `isMilpOptimal_iff`), automatic Fortet conjunction linearization at every MILP optimum (`IsMilpOptimal.isConjLinearized`), exact equivalence with the bilinear/quadratic binary formulation (`quadObj`, `isQuadOptimal_iff_isMilpOptimal_pairProd`), continuous LP relaxation (`IsLPFeasible`, `lpOptVal`, compact rational polyhedron `isRationalPolyhedron_lpPolytope`, integer-hull identity `convexHull_milpFeasibleSet_eq_integerHull`, closed-form projection $y_{ij}^* = \max(x_i + x_j - 1, 0)$), and half-integral conflict-vanishing integrality gap (`lpOptVal_le_half_sum_cost_of_two_covered`, `trianglePenaltyInstance`).
  - **Section IV Benchmark Construction & Evaluation Metrics (`Benchmarks.lean`)**: Carrabs et al. three-consecutive subset merging (`mergedCount`, Beasley OR-Library merged sizes in Table I, `mergeTriplesSetCover`, coverage equivalence, and linear covering-cost lower bound), calibrated penalty multiplier $\gamma$ (`roundHalfUp`, `maxCostDensity`, `benchmarkGamma`, `one_le_benchmarkGamma`), overlap-threshold conflict penalty $d_{ij} = \gamma \max\{|S_i \cap S_j| - \kappa, 0\}$ (`overlapConflictCost`, `overlapConflictCost_intCast_eq_max`, `carrabsInstance`), active-conflict characterization and exact $|D(1)| - |D(2)|$ size-2 overlap identity (`card_activeConflicts_carrabsInstance_one_eq`), antitonicity of conflict counts and optimal values in $\kappa$ with a strict separation witness (`exists_carrabsInstance_strict_kappa_separation`), lower- and upper-bound percentage deviation formulas (`lbPctDev`, `ubPctDev`), and verification of Table II's improved upper bounds and Section IV tabular consistency checks.
- **Empirical runtime boundary**: Section IV-B reports empirical 3600-second solver runs of Google OR-Tools CP-SAT 9.12, Gurobi 9.5, and P-GRASP on 160 external OR-Library benchmark files; those external instance files and solver execution timings are empirical measurements outside formal scope.

## Section-to-Module Mapping

| Paper Section / Item (`IEEE-conference-template-062824_Derek.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §I Introduction (lines 46–57) | `Papers/arxiv_2504_14506/Problem.lean` | `Papers.arxiv_2504_14506.ConflictSetCover.ofSetCover`, `Papers.arxiv_2504_14506.ConflictSetCover.conflictGraph`, `Papers.arxiv_2504_14506.ConflictSetCover.conflictPenalty_eq_zero_iff_isIndepSet`, `Papers.arxiv_2504_14506.ConflictSetCover.IsOptimalCover.isIndepSet_of_sum_cost_lt` |
| §II Problem Description (lines 58–63) | `Papers/arxiv_2504_14506/Problem.lean` | `Papers.arxiv_2504_14506.ConflictSetCover`, `IsSetCover`, `HasCover`, `coverCost`, `activeConflicts`, `card_activeConflicts_le_choose_two`, `conflictPenalty`, `conflictPenalty_eq_sum_activeConflicts`, `conflictPenalty_eq_sum_lt`, `totalCost`, `IsOptimalCover`, `exists_isOptimalCover`, `optTotalCost`, `subsetCollection`, `selectedSubsets`, `exists_isOptimalCover_injOn_subset` |
| Figure 1 (lines 64–116) | `Papers/arxiv_2504_14506/Problem.lean` | `Papers.arxiv_2504_14506.fig1Subset`, `Papers.arxiv_2504_14506.fig1Instance`, `Papers.arxiv_2504_14506.fig1OptSelection`, `Papers.arxiv_2504_14506.not_isSetCover_fig1Instance_of_card_le_two`, `Papers.arxiv_2504_14506.optTotalCost_fig1Instance`, `Papers.arxiv_2504_14506.isOptimalCover_fig1Instance_iff`, `Papers.arxiv_2504_14506.positivePenaltyOptWitness`, `Papers.arxiv_2504_14506.conflictPenalty_pos_of_isSetCover_positivePenaltyOptWitness` |
| §III MILP Model (Equations (1)–(5), lines 118–131) | `Papers/arxiv_2504_14506/MilpModel.lean` | `Papers.arxiv_2504_14506.ConflictSetCover.milpObj`, `SatisfiesCoverIneq`, `SatisfiesConflictIneq`, `IsMilpFeasible`, `IsMilpOptimal`, `isSetCover_iff_isMilpFeasible_indicator`, `milpObj_indicator_eq_totalCost`, `exists_isMilpFeasible_iff_hasCover`, `IsMilpOptimal.milpObj_eq_optTotalCost`, `isMilpOptimal_iff`, `IsMilpOptimal.isConjLinearized`, `IsLPFeasible`, `lpOptVal`, `isRationalPolyhedron_lpPolytope`, `convexHull_milpFeasibleSet_eq_integerHull`, `lpOptVal_le_half_sum_cost_of_two_covered`, `Papers.arxiv_2504_14506.trianglePenaltyInstance` |
| §IV-A Benchmark Instances (Equations (6)–(7), Table I, lines 135–191) | `Papers/arxiv_2504_14506/Benchmarks.lean` | `Papers.arxiv_2504_14506.mergedCount`, `mergedCount_beasley_sizes`, `mergeTriplesSetCover`, `hasCover_mergeTriplesSetCover_iff`, `optCoverCost_le_optCoverCost_mergeTriplesSetCover`, `benchmarkGamma`, `one_le_benchmarkGamma`, `overlapConflictCost`, `overlapConflictCost_intCast_eq_max`, `carrabsInstance`, `beasleyBenchmarkInstance`, `card_activeConflicts_carrabsInstance_anti`, `card_activeConflicts_carrabsInstance_one_eq`, `optTotalCost_carrabsInstance_anti`, `exists_carrabsInstance_strict_kappa_separation` |
| §IV-B Experimental Results (Tables II–IV, lines 193–466) | `Papers/arxiv_2504_14506/MilpModel.lean`, `Papers/arxiv_2504_14506/Benchmarks.lean` | `Papers.arxiv_2504_14506.ConflictSetCover.quadObj`, `isQuadOptimal_iff_isMilpOptimal_pairProd`, `Papers.arxiv_2504_14506.ConflictSetCover.validLowerBound_le_validUpperBound`, `Papers.arxiv_2504_14506.lbPctDev`, `Papers.arxiv_2504_14506.ubPctDev`, `ubPctDev_neg_iff`, `table2ImprovedBounds`, `forall_table2ImprovedBounds_ubPctDev_neg`, `not_validBounds_scpe2_kappa2`, `not_validBounds_scpe3_kappa2`, `ubPctDev_scpe2_kappa2`, `ubPctDev_scpe3_kappa2` |
