# Formalization of *On the Strength of Linear Relaxations in Ordered Optimization*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below refer strictly to the compiled source of V. Blanco, D. Laborda, and M. Martínez-Antón, *On the Strength of Linear Relaxations in Ordered Optimization*, `arXiv:2510.09166v1` (`ExactLPRecovery_arxiv.tex` and `contents.tex`), under the paper's standing assumptions (`1 ≤ p < m`, distinct points `P ⊂ ℝ^n`, and non-increasing nonnegative weights `λ₁ ≥ ⋯ ≥ λ_m ≥ 0` with `λ₁ > 0`). Routine tacit bounds (`1 ≤ p < m`, nonempty center sets) are made explicit directly in the corresponding Lean signatures and are not listed here.

### 1. Nonnegativity and Summation Index in the Ogryczak–Tamir (`k`-Sum) Formulation (`p-DOMP^λ_OT(D)`, Lemma 3)

- **Compiled source location (`arXiv:2510.09166v1`)**: Section 3 (`contents.tex` lines 191, 193, and 199–201).
- **Note**: In the Ogryczak–Tamir formulation `p-DOMP^λ_OT(D)`, line 193 writes `q_{is} ∈ ℝ` without the nonnegativity constraint `q_{is} ≥ 0` from Ogryczak and Tamir (2003) / Marín, Ponce, and Puerto (2020) (and line 191 writes `∑_{i=1}^m d_{ij} z_{ij}` with shadowed dummy `i` and free index `j` in place of `∑_{j=1}^m d_{ij} z_{ij}`). Without `q_{is} ≥ 0`, one may send `t_s → +∞` with `q_{is} = d_i - t_s` on any rank `s` having `Δ_s > 0`, making the `k`-sum objective unbounded below (`-∞`) while the BEP LP relaxation has nonnegative optimal value. Thus the stated LP relaxation equivalence (Lemma 3, lines 199–201) fails under the printed constraints of `p-DOMP^λ_OT(D)`.
- **Lean counterexample**: [`unbounded_ot_without_q_nonneg`](Papers/arxiv_2510_09166/Formulations.lean) exhibits a 2-point injective Euclidean `1`-center (`Δ₁ = 1`, `Δ₂ = 0`) configuration where every BEP LP-feasible solution has `bepObj ≥ 0`, whereas `otObj` without `0 ≤ q i s` falls strictly below every real threshold `B`.
- **Amended formalization**: [`IsOtConstraints`](Papers/arxiv_2510_09166/Formulations.lean) includes `∀ i s, 0 ≤ q i s` alongside `∑ j, z i j * d i j - t s ≤ q i s`, under which [`exists_isBepLpOptimal_iff_exists_isOtLpOptimal`](Papers/arxiv_2510_09166/Formulations.lean) and [`exists_isBepIpOptimal_iff_exists_isOtIpOptimal`](Papers/arxiv_2510_09166/Formulations.lean) establish exact BEP–OT equivalence.

### 2. Tie-Permutation Invariance of Dual Optimality (Lemma 5)

- **Compiled source location (`arXiv:2510.09166v1`)**: Section 4.2, Lemma 5 (`contents.tex` lines 324–345).
- **Note**: Lemma 5 asserts that if `(ȳ, z̄)` is strongly sortable with dual-optimal `(α, β, ω, σ̄)` (`σ̄ ∈ S_m`) and `σ ∈ S_m` is *any* permutation sorting `d` in non-increasing order, then there exists `α' ∈ ℝ^m` such that `(α', β, ω, σ)` remains dual-optimal. The proof checks complementary slackness along the assigned edges `(i, i^\star)` after shifting `α'_i`, without checking dual feasibility `α'_i ≤ β_{ik} + λ_{σ⁻¹(i)} d_{ik}` at unassigned columns `k ≠ i^\star`. Changing the weights assigned to tied non-centers can tighten unassigned dual constraints and destroy dual optimality even when `(β', ω')` are also allowed to vary.
- **Lean counterexample**: [`not_lemma_perm_euclidean_counterexample`](Papers/arxiv_2510_09166/Sortability.lean) constructs 4 distinct collinear points `{(0,0), (-1,0), (1,0), (-4,0)}` in `ℝ²` (`p = 1`, weights `λ = (5, 5, 4, 4)`), where center `0` is strongly sortable (`dualObj = 29`) under sorting permutation `σ₀ = (3, 2, 1, 0)`, yet swapping the tied distance-`1` points gives a valid sorting permutation `σ₁ = (3, 1, 2, 0)` for which **no** `(α', β', ω')` makes `(α', β', ω', σ₁)` dual-optimal (column `1` bounds the dual objective by `27 < 29`).
- **Amended formalization**: Dual optimality passes cleanly to `σ` when `λ_{σ⁻¹(i)} = λ_{σ₀⁻¹(i)}` ([`exists_dualOptimal_of_isSortingPerm_of_lam_eq`](Papers/arxiv_2510_09166/Sortability.lean)), when `λ` is constant on ties of `d` ([`exists_dualOptimal_of_isSortingPerm_of_const_on_ties`](Papers/arxiv_2510_09166/Sortability.lean)), when `p = 1` and the distance matrix is free of equidistance ([`exists_dualOptimal_of_isSortingPerm_of_freeOfEquidistance_one`](Papers/arxiv_2510_09166/Sortability.lean)), or under the explicit unassigned-column shift inequality [`exists_dualOptimal_shift_of_isSortingPerm`](Papers/arxiv_2510_09166/Sortability.lean).

### 3. Strong Sortability under Free-of-Equidistance for `p ≥ 2` (Proposition 6)

- **Compiled source location (`arXiv:2510.09166v1`)**: Section 4.2, Proposition 6 (`contents.tex` lines 349–355).
- **Note**: Even when all strictly upper-triangular entries of a distance matrix `D` are pairwise distinct, every open center `j ∈ Q` has closest distance `d_j = 0`, producing `p` tied zero entries at ranks `{m - p + 1, ..., m}`. For `p ≥ 2` and `λ_{m-p+1} > λ_m`, a dual-optimal doubly-stochastic matrix `σ` can average non-integrally across those tied zero-distance ranks while no permutation matrix `σ' ∈ S_m` achieves dual optimality.
- **Lean counterexample**: [`not_prop_equidistance_p_two_euclidean_counterexample`](Papers/arxiv_2510_09166/Sortability.lean) constructs 6 distinct non-collinear points in `ℝ²` (`{(0,0), (16,12), (-35,12), (1000,0), (1032,24), (930,24)}`) whose distance matrix is free of equidistance, with `p = 2` and `5`-sum weights `λ = (1, 1, 1, 1, 1, 0)`. Opening centers `{0, 3}` recovers integrality via the BEP LP (`bepObj = 171`, certified by a half-integral doubly-stochastic `σ`), whereas every permutation matrix `π ∈ S_6` yields `dualObj < 171`, so no solution `(y', z', u', v')` is strongly sortable.
- **Amended formalization**: Free-of-equidistance guarantees strong sortability unconditionally when `p = 1` ([`isStronglySortable_of_isFreeOfEquidistance_one`](Papers/arxiv_2510_09166/Sortability.lean)) and for arbitrary `p` whenever the `p` smallest weights coincide ([`isStronglySortable_of_isFreeOfEquidistance_of_const_bottom`](Papers/arxiv_2510_09166/Sortability.lean)).

### 4. Additive Closure of Strong Sortability (Proposition 7)

- **Compiled source location (`arXiv:2510.09166v1`)**: Section 4.3, Proposition 7 (`contents.tex` lines 370–376).
- **Note**: The proof invokes Lemma 5 to align strongly sortable solutions for `λ` and `μ` on a single sorting permutation `σ ∈ S_m`. While BEP LP optimality (and hence LP integrality recovery) of `(ȳ, z̄)` closes unconditionally under `λ + μ` (`isBepLpOptimal_add_of_antitone`), strong sortability itself can fail for `λ + μ` when `λ` and `μ` require incompatible sorting permutations on tied distances.
- **Lean counterexample**: [`not_prop_weights_stronglySortable_euclidean_counterexample`](Papers/arxiv_2510_09166/Sortability.lean) exhibits 6 distinct collinear points `{(0,0), (-1,0), (1,0), (-2,0), (-3,0), (4,0)}` in `ℝ²` (`p = 1`) with `λ = (5, 3, 1, 1, 0, 0)` and `μ = (5, 4, 4, 4, 1, 1)`. Center `0` is strongly sortable for `λ` and for `μ` separately (and LP-optimal for `λ + μ`), yet no binary dual sorting matrix makes any solution `(y', z', u', v')` strongly sortable for `λ + μ`.
- **Amended formalization**: LP optimality closes unconditionally ([`isBepLpOptimal_add_of_antitone`](Papers/arxiv_2510_09166/Sortability.lean)), and strong sortability closes whenever `(y, z)` shares a common binary dual sorting matrix `σ` ([`isStronglySortable_add_of_common_binary_dual`](Papers/arxiv_2510_09166/Sortability.lean)), which holds automatically for `p = 1` on free-of-equidistance data ([`isStronglySortable_add_of_freeOfEquidistance_one`](Papers/arxiv_2510_09166/Sortability.lean)).

### 5. Cardinality Condition `m ≥ 3` in Special-Case Non-Recovery (Theorem 10, Parts (2) and (4))

- **Compiled source location (`arXiv:2510.09166v1`)**: Section 5, Theorem 10, parts (2) and (4) (`contents.tex` lines 457, 459, and 472–476).
- **Note**: Parts `(2)` and `(4)` omit the requirement `m ≥ 3` (`|P| ≥ 3`). When `m = 2` and `p = 1` (`1 ≤ p < m`), any two distinct points are free of equidistance and vacuously satisfy the no-three-collinear condition, and `1`-`2`-sum (`S_1^2`, `λ = (1, 1)`) satisfies `∑_{r=2}^m λ_r = λ_1 > 0`, yet `S_1^2` coincides with `M_1` and therefore recovers integrality. In the proof at line 476, the only index `t ≠ i₁` is the center `j` itself, so no third point distinct from `j` and `i₁` exists to contradict non-collinearity.
- **Lean counterexample**: [`isLpRecovered_two_points_median_sum_tail_eq`](Papers/arxiv_2510_09166/SpecialCases.lean) verifies on `{(0, 0), (1, 0)} ⊂ ℝ²` with `p = 1` and `λ = (1, 1)` that `Function.Injective`, `IsPointFreeOfEquidistance`, `NoThreeCollinear`, `0 < λ₁`, `∑_{r > 0} λ_r = λ₁`, and `IsLpRecovered` all hold simultaneously.
- **Amended formalization**: [`not_isLpRecovered_of_noThreeCollinear_of_sum_tail_eq`](Papers/arxiv_2510_09166/SpecialCases.lean) and [`not_isLpRecovered_twoSum`](Papers/arxiv_2510_09166/SpecialCases.lean) include `3 ≤ m` (alongside `1 ≤ p < m` and `0 < lam 0` in the general equality theorem). In addition, the proofs in `SpecialCases.lean` bypass Proposition 6 and Proposition 8 by working directly from doubly-stochastic OCF certificates and Birkhoff extremality, establishing all parts of Theorem 10 uniformly for every `1 ≤ p < m` despite item 3 above and item 6 below.

### 6. Arbitrary Sorting Permutations in Single-Center Decomposition (Proposition 8)

- **Compiled source location (`arXiv:2510.09166v1`)**: Section 4.4, Proposition 8 (`contents.tex` lines 391–397).
- **Note**: Proposition 8 asserts that if `(P, λ, p)` with `p > 1` admits a strongly sortable optimal solution, `Γ ⊆ [m]` is the cluster allocated to an open center `a_j`, and `σ ∈ S_m` is *any* permutation sorting the assigned distance vector `(d_i)_{i ∈ [m]}` in non-increasing order, then the single-center subproblem `(P|_Γ, λ_Γ, 1)` with `λ_Γ = (λ_r)_{σ(r) ∈ Γ}` also recovers integrality. The proof, however, takes `(α, β, ω, σ)` to be the dual-optimal sorting permutation witnessing strong sortability. When assigned distances tie at `0` across distinct open centers, an alternative sorting permutation `σ₁ ≠ σ₀` swapping tied zero-distance ranks across clusters can place a zero weight `λ_m = 0` inside `λ_Γ`, turning a `1`-median cluster subproblem into a non-collinear `1`-`2`-sum instance whose LP relaxation fails to recover integrality.
- **Lean counterexample**: [`not_prop_decomposition_universal_sigma_euclidean_counterexample`](Papers/arxiv_2510_09166/SingleCenter.lean) constructs a 6-point free-of-equidistance Euclidean plane configuration `{(0,0), (-10,0), (11,0), (1000,1), (1009,1), (1000,13)}` with `p = 2` and `5`-sum weights `λ = (1, 1, 1, 1, 1, 0)`, where opening centers `{0, 3}` is strongly sortable under sorting permutation `σ₀ = (5, 2, 1, 4, 3, 0)` (yielding LP recovery on cluster `Γ = {3, 4, 5}`), whereas the valid tie-swapped sorting permutation `σ₁ = (5, 2, 1, 4, 0, 3)` assigns subweights `(1, 1, 0)` on the non-collinear `3`–`4`–`5` triangle (`bepObj ≤ 18 < 21`), violating LP recovery for `(subDistMatrix d Γ, subWeights lam σ₁ Γ, 1)`.
- **Amended formalization**: [`isLpRecovered_subproblem_of_isDualOptimal_sortingPerm`](Papers/arxiv_2510_09166/SingleCenter.lean) and [`isLpRecovered_subproblem_of_isStronglySortable`](Papers/arxiv_2510_09166/SingleCenter.lean) prove cluster decomposition using the dual-optimal sorting permutation `σ` from strong sortability.

## Source & Attribution

- **Title**: *On the Strength of Linear Relaxations in Ordered Optimization*
- **Author(s)**: Víctor Blanco, Diego Laborda, Miguel Martínez-Antón
- **Copyright**: Copyright © 2025 Víctor Blanco, Diego Laborda, Miguel Martínez-Antón (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.09166 (`arXiv:2510.09166v1`); arXiv `math.OC` (2025-10-10)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized content (Sections 3–5 of `arXiv:2510.09166v1`)**:
  - All formal definitions, convexity characterizations, MILP/LP formulations (`3`-index Boland et al., Blanco–El-Haj Ben-Ali–Puerto, Espejo et al. closest-assignment constraints, and Ogryczak–Tamir `k`-sum equivalence), strong LP duality and primal–dual ordered contribution (`OCF`) certificates, strong sortability, free-of-equidistance conditions, conic/additive weight closure, single-center cluster decomposition and characterization, and all special-family recovery/non-recovery results (`M_1`, `S_p^2`, `C_p`, `D_p^\gamma`).
  - Concrete non-vacuity and separation witnesses on `EuclideanSpace ℝ (Fin 2)` verify that the geometric and weight hypotheses of the main theorems hold jointly on non-degenerate point configurations.
  - Six statement discrepancies discovered during formalization in `arXiv:2510.09166v1` are analyzed, disproved on Euclidean instances, and repaired in `## Formalization Notes`.
- **Excluded sections**: Section 1 (introductory narrative), Section 2 (related literature overview), Section 6 (empirical Gurobi benchmarks and Hartigan dip-test clusterability study on ORLIB `pmed1`–`pmed20`), and Section 7 (prose conclusions and open directions) contain no formal mathematical theorems and are not formalized.

## Module Structure & Source Correspondence

All declarations live under `namespace Papers.arxiv_2510_09166` and are re-exported by [`Papers/arxiv_2510_09166/Umbrella.lean`](Papers/arxiv_2510_09166/Umbrella.lean).

| Module | Source section / results (`contents.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2510_09166/OrderedMedian.lean`](Papers/arxiv_2510_09166/OrderedMedian.lean) | Section 3 (Definition 1, `p`-DOMP, Lemma 1, variational formula), Section 4.3 basis cone/hull, Section 5 (Table 1) | `IsSortingPerm`, `sortedDescVec`, `orderedMedianVec`, `thetaSum`, `deltaWeight`, `orderedMedianVec_convexOn_iff_antitone`, `orderedMedianVec_eq_sup'_perm`, `permWeight_eq_of_forall_perm_maximizer`, `closestDist`, `orderedMedian`, `IsDompOptimal`, `lambdaBasis`, `medianWeights`, `centerWeights`, `kSumWeights`, `centdianWeights` |
| [`Papers/arxiv_2510_09166/Formulations.lean`](Papers/arxiv_2510_09166/Formulations.lean) | Section 3 (BEP MILP, Lemma 2, Remark 1 closest-assignment, OT `k`-sum MILP, Lemma 3, BEP LP relaxation) | `IsNaturalDompFeasible`, `IsNaturalDompOptimal`, `IsBepIpFeasible`, `IsBepLpFeasible`, `IsBepIpOptimal`, `IsBepLpOptimal`, `bepDualU`, `bepDualV`, `IsClosestAssignment`, `IsEspejoClosestValid`, `IsOtIpFeasible`, `IsOtLpFeasible`, `exists_isBepLpOptimal_iff_exists_isOtLpOptimal`, `unbounded_ot_without_q_nonneg` |
| [`Papers/arxiv_2510_09166/PrimalDual.lean`](Papers/arxiv_2510_09166/PrimalDual.lean) | Section 4.1 (Definition 2, dual LP, Definition 3 ordered contribution function, Theorem 4, Remark 2 single center) | `IsLpRecovered`, `dualObj`, `IsDualFeasible`, `IsDualOptimal`, `exists_isDualOptimal_of_isBepLpOptimal`, `orderedContribution`, `IsOcfCertificate`, `IsStrictOcfCertificate`, `bepLpOptimal_imp_exists_doublyStochastic_ocf`, `ocf_converse_dual_and_bepLpOptimal`, `eq_of_isSortingPerm_of_strict_ocf`, `IsSingleCenterOcfCertificate` |
| [`Papers/arxiv_2510_09166/Sortability.lean`](Papers/arxiv_2510_09166/Sortability.lean) | Sections 4.2–4.3 (Definition 4, Lemma 5, Proposition 6, Definition 5, Proposition 7) | `IsStronglySortable`, `IsFreeOfEquidistance`, `exists_dualOptimal_of_isSortingPerm_of_lam_eq`, `exists_dualOptimal_shift_of_isSortingPerm`, `not_lemma_perm_euclidean_counterexample`, `isStronglySortable_of_isFreeOfEquidistance_one`, `isStronglySortable_of_isFreeOfEquidistance_of_const_bottom`, `not_prop_equidistance_p_two_euclidean_counterexample`, `isBepLpOptimal_add_of_antitone`, `isStronglySortable_add_of_common_binary_dual`, `not_prop_weights_stronglySortable_euclidean_counterexample` |
| [`Papers/arxiv_2510_09166/SingleCenter.lean`](Papers/arxiv_2510_09166/SingleCenter.lean) | Section 4.4 (Proposition 8, Theorem 9) | `subDistMatrix`, `subRankEmb`, `subWeights`, `singleCenterAssign`, `isLpRecovered_subproblem_of_isDualOptimal_sortingPerm`, `isLpRecovered_subproblem_of_isStronglySortable`, `not_prop_decomposition_universal_sigma_euclidean_counterexample`, `exists_isSingleCenterOcfCertificate_iff_sum_le`, `singleCenter_lpRecovered_iff_sum_le` |
| [`Papers/arxiv_2510_09166/SpecialCases.lean`](Papers/arxiv_2510_09166/SpecialCases.lean) | Section 5 (Theorem 10 parts `(1)`–`(6)`, Table 1) & Euclidean witnesses | `IsPointFreeOfEquidistance`, `NoThreeCollinear`, `not_isLpRecovered_of_sum_tail_lt`, `not_isLpRecovered_of_noThreeCollinear_of_sum_tail_eq`, `isLpRecovered_medianWeights_one`, `not_isLpRecovered_twoSum`, `not_isLpRecovered_centerWeights`, `not_isLpRecovered_centdianWeights`, `not_isLpRecovered_centdianWeights_of_le`, `isLpRecovered_two_points_median_sum_tail_eq`, `exists_intendedDomain_witness_fin4_euclidean` |
| [`Papers/arxiv_2510_09166/Umbrella.lean`](Papers/arxiv_2510_09166/Umbrella.lean) | Umbrella re-export & predicate bridge | Re-exports all six modules and `isPointFreeOfEquidistance_iff_isFreeOfEquidistance_pointDistMatrix` |

## Build & Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2510_09166
lake exe axioms --module Papers.arxiv_2510_09166
```
