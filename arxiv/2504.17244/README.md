# Formalization of arXiv:2504.17244v2

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hoang Ly and Emina Soljanin, *Service Rate Regions of MDS Codes & Fractional Matchings in Quasi-uniform Hypergraphs* (`arXiv:2504.17244v2`), built inside `namespace Papers.arxiv_2504_17244` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Formalization Notes

All entries below apply to the compiled source `SRR_of_MDS_T-IT_revision1.tex` (`arXiv:2504.17244v2`). Each entry cites the exact active source location, states the mathematical discrepancy, points to a compiling Lean counterexample constructed on genuine systematic MDS recovery hypergraphs satisfying all hypotheses of the paper, and identifies the sharp amended result formalized in Lean.

---

### 1. Section 6.1, Eq. (17) (L1017–1025) and Theorem 3 (L1028–1030)

- **Source (`arXiv:2504.17244v2`)**: Immediately before Eq. (17) (L1010–1015), the capacity bound from Lemma 1 reads

  $$\left(i_A + \sum_{j = i_A + 1}^i \lambda_j\right) + k \left(\sum_{j = 1}^{i_A} (\lambda_j - 1) + \sum_{j = i + 1}^k \lambda_j\right) \le n.$$

  Expanding this display yields the right-hand side `n + i_A (k - 1)` (as used later in the Section 6.2 polytope derivation at L1275). However, Eq. (17) (L1017–1025) writes `n + k - i_A`, and Theorem 3 (L1028–1030) refers to the bound written in Eq. (17).
- **Note**: When `i_A ≠ 1` and `k ≥ 2`, `n + k - i_A` disagrees with `n + i_A (k - 1)`:
  - For `i_A ≥ 2`, `n + k - i_A < n + i_A (k - 1)`, so valid achievable points in `S_i(n, k)` violate the literal bound in Eq. (17) (necessity fails).
  - For `i_A = 0`, `n + k - 0 = n + k > n`, so infeasible points satisfy the literal bound in Eq. (17) even when `n - i ≥ k` (sufficiency fails).
- **Lean Counterexamples (`Papers/arxiv_2504_17244/Errata.lean`)**:
  - `erratum1_necessity_counterexample`: for `(k, i, n) = (3, 2, 5)` over `ZMod 11` (`q = 11 ≥ k + n + 1 = 9`), the demand vector `λ = (3/2, 3/2, 0)` belongs to `S_2(5, 3)` (`i_A = 2`), satisfies `k * ∑_{j ∈ A} λ_j + ∑_{j ∈ B} λ_j + k * ∑_{j ∈ C} λ_j = 9 ≤ 5 + 2 · 2 = 9`, and violates `9 ≤ 5 + 3 - 2 = 6`.
  - `erratum1_sufficiency_counterexample`: for `(k, i, n) = (2, 1, 3)` over `ZMod 7` (`q = 7 ≥ k + n + 1 = 6`), the demand vector `λ = (1/2, 9/4)` satisfies `i_A = 0` and the literal bound `2 · (9/4) + 1/2 = 5 ≤ 3 + 2 - 0 = 5` (with `n - i = 2 ≥ k`), yet `λ ∉ S_1(3, 2)` (violating both the amended bound `5 ≤ 3` and the maximal-matching bound `λ_0 + λ_1 = 11/4 > 2`).
- **Formalization**:
  - `sharp_capacity_bound_mdsInterpMatrix` (`Errata.lean`): proves `k * ∑_{j ∈ A} λ_j + ∑_{j ∈ [i] \ A} λ_j + k * ∑_{j ≥ i} λ_j ≤ n + |A| * (k - 1)` for every `λ ∈ S_i(n, k)` and every subset `A ⊆ Fin i`.
  - `subgraphSlicing_achievable` (`SubgraphSlicing.lean`): proves exact achievability of the amended bound whenever `n - i ≥ k`.

---

### 2. Section 4, Theorem 1 (L769–777)

- **Source (`arXiv:2504.17244v2`)**: Theorem 1 states that for every `k ≥ 2` and `n ≥ k`,

  $$\mathcal{S}_0 \subsetneq \mathcal{S}_1 \subsetneq \mathcal{S}_2 \subsetneq \dots \subsetneq \mathcal{S}_{k-1} \subsetneq \mathcal{S}_k.$$

- **Note**: In the proof (L804–813), the strictness step compares the axis intercepts `1 + (n - 1)/k` and `n/k` of `e_{i+1}` (from Proposition 3). When `n = k`, however, `1 + (k - 1)/k = 1 = k/k`, so at `i = 0` both `S_0(k, k)` and `S_1(k, k)` coincide with the standard simplex `{λ ≥ 0 | ∑_{j=1}^k λ_j ≤ 1}`. Thus `S_0(k, k) = S_1(k, k)`, and strict inclusion `S_0 ⊊ S_1` does not hold at `n = k` (while `S_i ⊊ S_{i+1}` still holds for `i ≥ 1` even when `n = k`, and for all `0 ≤ i < k` whenever `n > k`).
- **Lean Counterexample (`Papers/arxiv_2504_17244/Errata.lean`)**:
  - `srr_zero_eq_srr_one_of_eq`: for every field `F`, `k ≥ 1`, and systematic MDS matrix `M : Matrix (Fin k) (Fin (k + k)) F`, `S_0(k, k) = S_1(k, k) = {d : Fin k → ℝ | (∀ j, 0 ≤ d j) ∧ ∑ j, d j ≤ 1}`.
  - `erratum2_zmod5_counterexample`: exhibits an explicit systematic `[4, 2]` MDS matrix over `ZMod 5` (`k = n = 2`) with `S_0(2, 2) = S_1(2, 2)`, hence `¬ (S_0(2, 2) ⊂ S_1(2, 2))`.
- **Formalization**:
  - `mdsInterpMatrix_serviceRateRegion_subset_succ` (`Errata.lean`) and `serviceRateRegion_subset_of_le` (`InclusionAndGreedy.lean`): prove non-strict monotonicity `S_i(n, k) ⊆ S_{i+1}(n, k)` for all `i + 1 ≤ k ≤ n`.
  - `mdsInterpMatrix_serviceRateRegion_ssubset_succ_iff` (`Errata.lean`) and `serviceRateRegion_ssubset_iff_of_lt` (`InclusionAndGreedy.lean`): for `2 ≤ k ≤ n` and `i + 1 ≤ k`, prove the sharp equivalence `S_i(n, k) ⊂ S_{i+1}(n, k) ↔ k < n ∨ 1 ≤ i`.

---

### 3. Section 6.4, Case 2 Proof of Theorem 6 (L1596–1615)

- **Source (`arXiv:2504.17244v2`)**: Theorem 6 itself (characterizing `S_i(k + i - 1, k)` at L1405–1414) holds as stated. However, in Case 2 of its proof (L1596–1615), for a vector `λ` satisfying all constraints of Theorem 6 together with equality in the node-capacity constraint at `A = {j ∈ [i] | λ_j ≥ 1}` (`|A| = a ≤ i - 1`) and `∑_{j=1}^k λ_j < i`, the proof claims that `λ` can be expressed as a convex combination of two servable vectors `λ_A` (satisfying equality in the node-capacity constraint and `∑ λ_{A,j} = (k + i - 1 - a)/k + a`, forcing `λ_{A,j} = 0` for all `j ∈ B := [i] \ A`) and `λ_B` (satisfying equality in the same node-capacity constraint and `∑ λ_{B,j} = i`).
- **Note**: In general, no such servable pair `(λ_A, λ_B)` exists with `λ` in their segment. Whenever `λ_A` vanishes on `B`, writing `λ = (1 - t) λ_A + t λ_B` with `0 < t ≤ 1` forces `λ_B b = λ b / t` for every `b ∈ B`. For vectors with `∑_{j=1}^k λ_j` close to `(k + i - 1 - a)/k + a` and `∑_{b ∈ B} λ_b` sufficiently small relative to individual components `λ_b`, `t` is bounded away from `0` closely enough that `λ_B b > 1` for some `b ∈ B`, causing `λ_B` to violate the capacity bound for `A ∪ {b}` (so `λ_B ∉ S_i(k + i - 1, k)`).
- **Lean Counterexample (`Papers/arxiv_2504_17244/Errata.lean`)**:
  - `erratum3_zmod13_counterexample` (via `erratum3_mem_serviceRateRegion`, `erratum3_sharp_capacity_obstruction`, `erratum3_not_exists_convex_comb`): for `(k, i, n) = (4, 4, 7)` over `ZMod 13` (`q = 13 ≥ 12`), the vector `λ = (9/4, 9/10, 1/20, 1/20)` satisfies all hypotheses of Theorem 6 Case 2 (`A = {0}`, `a = 1`, tight `{0}` capacity bound `4(9/4 - 1) + 1 = 6 = k + i - 1 - 1`, `∑ λ_j = 13/4 < 4`) and belongs to `S_4(7, 4)` via an explicit 10-edge fractional matching. Yet for any `(t, λ_A, λ_B)` satisfying L1599–1600, L1606–1607, and `λ = (1 - t) λ_A + t λ_B`, solving the sum equation forces `t = 1/2`, `λ_B 1 = 9/5 > 1`, and violation of the `{0, 1}` capacity bound `4(λ_{B,0} + λ_{B,1}) + λ_{B,2} + λ_{B,3} ≤ 13`.
- **Formalization**:
  - `erratum3_repaired_two_point_necessary_cond` (`Errata.lean`): proves the exact necessary condition `(|B| - 1) λ_b ≤ ∑_{m ∈ B} λ_m` required for such a two-point decomposition with `λ_B` servable.
  - `serviceRateRegion_iff_of_add_one_eq` (`TightBoundaryPolytopes.lean`): proves Theorem 6 in full generality without the two-point Case-2 reduction by constructing an explicit fractional matching combining Lemma 4 (Successive Tiling) with a hypersimplex convex decomposition on `Fin (k + i - 1)` subsets of size `k`.

---

### 4. Section 6.2, Constraint-Elimination Remark for `i = k` (L1320)

- **Source (`arXiv:2504.17244v2`)**: Immediately following Theorem 4 (L1298–1317), the text at L1320 states for `i = k` (`n ≥ 2k`):

  > *"In the special case `i = k`, the second and last constraints in [Theorem 4] become linearly dependent. Thus, only the tighter one—the last constraint—remains effective, resulting in `2^k + k - 1` distinct constraints."*

  Here the "second" constraint of Theorem 4 (L1303, `A = [k]`) is `k ∑_{j=1}^k λ_j ≤ n + k(k - 1)`, and the "last" constraint (L1312–1314, `A = ∅`) is `∑_{j=1}^k λ_j ≤ n`.
- **Note**: When `2 ≤ k < n` (in particular whenever `n ≥ 2k` and `k ≥ 2`), `(n + k(k - 1))/k < n` because `k n - (n + k(k - 1)) = (k - 1)(n - k) > 0`. Therefore the **second** constraint (`A = [k]`) is strictly tighter than the **last** constraint (`A = ∅`), rather than the other way around: retaining the last constraint (`A = ∅`) while dropping the second constraint (`A = [k]`) allows strictly infeasible vectors into the polytope. (The total distinct constraint count `2^k + k - 1` remains correct.)
- **Lean Counterexamples (`Papers/arxiv_2504_17244/ErrataExtra.lean`)**:
  - `erratum4_uniform_nonuniv_valid` & `erratum4_uniform_not_mem`: for every `2 ≤ k < n` and every systematic MDS matrix `M`, the uniform vector `d_j = (n + (k - 1)^2) / (k + (k - 1)^2)` is nonnegative and satisfies **all** `2^k - 1` proper-subset inequalities `A ≠ Finset.univ` of Theorem 4 (including `A = ∅`), yet violates `A = Finset.univ` and lies outside `S_k(n, k)`.
  - `erratum4_zmod7_counterexample`: on `G_2(4, 2)` over `ZMod 7`, `d = (5/3, 5/3)` satisfies nonnegativity, `A = {0}`, `A = {1}`, and `A = ∅` (`10/3 ≤ 4`), yet fails `A = {0, 1}` (`20/3 > 6`) and lies outside `S_2(4, 2)`; likewise `(4, 0)` satisfies nonnegativity and `A = ∅` yet lies outside `S_2(4, 2)`.
- **Formalization**:
  - `serviceRateRegion_systematic_eq_nonempty_subsets` & `systematic_constraint_count_and_redundancy` (`SubgraphSlicing.lean`): retain `A = Finset.univ` (and all `2^k - 1` nonempty subsets `A ⊆ Fin k`), eliminate the redundant `A = ∅` ("last") inequality, confirm the exact constraint count `2^k + k - 1`, and witness non-redundancy of `A = Finset.univ` via `Pi.single 0 n`.

---

### 5. Appendix A.3, Dual Polyhedron Boundedness Claim (L1919)

- **Source (`arXiv:2504.17244v2`)**: In Appendix A.3 (Strong Duality, L1919), the text states:

  > *"The constraints for both the Primal and Dual problems define non-empty, bounded polytopes (since all weights are non-negative and bounded by the number of vertices or edges)."*

- **Note**: While the Primal fractional matching set `{w ∈ ℝ^{|E|} | w ≥ 0, A w ≤ 1}` is nonempty and compact (every coordinate satisfies `0 ≤ w_e ≤ 1` when every edge is nonempty), the Dual fractional vertex cover polyhedron `{y ∈ ℝ^{|V|} | y ≥ 0, A^T y ≥ 1}` is **unbounded** whenever `V ≠ ∅` (and in particular for every MDS recovery hypergraph `Γ_G` and auxiliary recovery hypergraph `Γ_i(n, k)` with `1 ≤ k ≤ n`): any constant vector `y_t(v) = 1 + t` with `t ≥ 0` satisfies `y_t ≥ 0` and `∑_{v ∈ e} y_t(v) ≥ 1 + t ≥ 1` on every nonempty edge `e`, so the dual feasible region contains an infinite ray `t ↦ (1 + t) · 1`.
- **Lean Counterexamples (`Papers/arxiv_2504_17244/ErrataExtra.lean`)**:
  - `erratum5_fracVertexCover_unbounded`: for every finite multi-hypergraph `H` with `H.verts.Nonempty` and nonempty edges, `{y | H.IsFracVertexCover y}` contains `fun _ ↦ 1 + t` for all `t ≥ 0` and satisfies `¬ Bornology.IsBounded {y | H.IsFracVertexCover y}`.
  - `erratum5_mdsRecoveryHypergraph_dual_unbounded` & `erratum5_zmod7_dual_unbounded`: specialize the dual unboundedness disproof to `TauCeti.recoveryHypergraph G` and `auxRecoveryHypergraph G i hi hk` for general MDS matrices and concretely on `Γ_2(4, 2)` over `ZMod 7`.
- **Formalization**:
  - `erratum5_primal_compact_and_dual_clamp_repair` (`ErrataExtra.lean`) & `recovery_matrixLP_strong_duality`, `auxRecovery_matrixLP_strong_duality` (`MatrixLP.lean`): prove primal compactness (`{w | H.IsFracMatching w}` closed inside `[0, 1]^E`), show that pointwise clamping `y ↦ (fun v ↦ min (y v) 1)` restricts dual feasible points to the compact box `[0, 1]^V` without increasing `vertexCoverSize`, and deduce strong LP duality `ν*(Γ) = τ*(Γ)` directly from primal and dual feasibility via `LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible`.

## Source & Attribution

- **Title**: *Service Rate Regions of MDS Codes & Fractional Matchings in Quasi-uniform Hypergraphs*
- **Author(s)**: Hoang Ly, Emina Soljanin
- **Copyright**: Copyright © 2025 Hoang Ly, Emina Soljanin (retained under CC BY 4.0).
- **Source**: `https://arxiv.org/abs/2504.17244` (`arXiv:2504.17244v2`, submitted `2025-12-10`, updated `2025-12-12`), `arXiv cs.IT (2025)` (`SRR_of_MDS_T-IT_revision1.tex`).
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — `https://creativecommons.org/licenses/by/4.0/` (legal code: `https://creativecommons.org/licenses/by/4.0/legalcode`).
- **Disclaimer (CC BY 4.0 Section 5)**: The original work and this adapted formalization are provided "as-is", without warranties or representations of any kind.
- **Adaptation Notice**: AI-generated Lean 4 formalization translating and formalizing the mathematical definitions, statements, and proofs of the original work; no endorsement by the original authors is implied.

## Scope

- **Scope**: Formalizes all compiled mathematical definitions, propositions, lemmas, theorems, remarks, and illustrative numerical examples across Sections 2–6 and Appendix A of `arXiv:2504.17244v2`. All five compiled-source mathematical discrepancies encountered during formalization are proved with explicit counterexamples on genuine MDS recovery hypergraphs and sharp amended theorems in `Errata.lean` and `ErrataExtra.lean`, documented in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section / Result | Compiled Source References | Lean Module | Key Declarations |
|---|---|---|---|
| Sec. 2.1–2.3: MDS generator matrices, `G_i(n, k)`, recovery-set dichotomy, `(k, 2)`-quasi-uniform `Γ_i(n, k)`; Sec. 6.1 hypergraph capacity bound | Eqs. (1)–(3), Remark 1, Def. 1, Fig. 1 (L180–290); Lemma 1 (L976) | [Defs.lean](Papers/arxiv_2504_17244/Defs.lean) | `IsSystematicMDSMatrix`, `exists_systematicMDSMatrix_of_le_card`, `mdsInterpMatrix`, `isMDS_generatedBy_mdsInterpMatrix`, `isMinimalRecoverySet_mdsInterpMatrix_iff`, `IsQuasiUniform`, `auxRecoveryHypergraph`, `auxRecoveryHypergraph_isQuasiUniform`, `sum_mul_card_inc_le_card_verts` |
| Sec. 2.4: Fractional matchings on `Γ_i` and sum-rate upper bound `∑ λ_j ≤ ν* = τ*` | Example 1, Fig. 2, Def. 2, Prop. 1, Prop. 2, Eq. (5) (L317–447) | [Defs.lean](Papers/arxiv_2504_17244/Defs.lean) | `auxRecoveryHypergraph_isFracMatching_iff`, `mem_serviceRateRegion_iff_exists_isFracMatching_aux`, `auxRecoveryHypergraph_matchingNumber_eq`, `auxRecoveryHypergraph_vertexCoverNumber_eq`, `zmodSevenSysMDSMatrix`, `exampleOne_fracMatchings` |
| Sec. 2.4 matrix LP reformulation (`A w ≤ 1, w S = d`, `|E| - rank(S) ≥ |E| - k`), Prop. 2 dot-product proof, App. A LP duality | Remark 2, Eq. (4), Eq. (6) (L385–447); Appendix A (L1875–1923) | [MatrixLP.lean](Papers/arxiv_2504_17244/MatrixLP.lean) | `recoveryIncidenceMatrix`, `auxRecoveryIncidenceMatrix`, `recoveryLabelMatrix`, `mem_serviceRateRegion_iff_matrixLP`, `finrank_ker_recoveryLabelMatrix_transpose`, `exampleOneLabelMatrix_rank_and_ker`, `sum_serviceRateVec_eq_dotProduct_ones`, `recovery_matrixLP_weak_duality`, `recovery_matrixLP_strong_duality`, `auxRecovery_matrixLP_strong_duality` |
| Sec. 2.4: Induced subhypergraph bound, Example 2 (`τ* = 3`), uniform matching helpers | Example 2, Remark 3, Remark 4 (L448–478) | [InducedCover.lean](Papers/arxiv_2504_17244/InducedCover.lean) | `auxInducedRecoveryHypergraph`, `auxInducedRecoveryHypergraph_vertexCoverNumber_eq`, `sum_subset_le_auxInducedVertexCoverNumber_of_mem_serviceRateRegion`, `exampleTwo_vertexCover_bound`, `uniform_j_matching_rate` |
| Sec. 3.1: Maximal matching simplex (`ν*(Γ_i) = τ*(Γ_i)`) and tightness | Eqs. (7)–(11) (L506–623) | [MaximalMatchingSimplex.lean](Papers/arxiv_2504_17244/MaximalMatchingSimplex.lean) | `maximalMatchingBound`, `maximalMatchingSimplex`, `auxRecoveryHypergraph_matchingNumber_eq_maximalMatchingBound`, `serviceRateRegion_subset_maximalMatchingSimplex`, `maximalMatchingBound_le_of_serviceRateRegion_subset` |
| Sec. 3.2: Axis intercepts, maximal achievable simplex, factor-`k` `S_k(k, k)` gap, `S_0(n, k)` | Prop. 3, Example 3, Fig. 3 (L624–765) | [BoundingSimplices.lean](Papers/arxiv_2504_17244/BoundingSimplices.lean) | `coordMaxDemand_mdsInterpMatrix`, `axisIntercept_mdsInterpMatrix`, `maximalAchievableSimplex`, `maximalAchievableSimplex_subset_serviceRateRegion`, `serviceRateRegion_zero_iff`, `serviceRateRegion_kk_eq_unitCube`, `boundingSimplices_kk`, `exampleThree_srr_bounds` |
| Sec. 4: Polytope inclusion (`S_i ⊆ S_{i+1}` and strictness) & `S_i(12, 3)` | Theorem 1, Fig. 4 (L767–830) | [InclusionAndGreedy.lean](Papers/arxiv_2504_17244/InclusionAndGreedy.lean) | `serviceRateRegion_subset_of_le`, `serviceRateRegion_ssubset_of_lt_of_lt`, `serviceRateRegion_ssubset_iff_of_lt`, `figureThree_polytopeInclusion_chain` |
| Sec. 5: Greedy matching and `8 → 3` reduction | Def. 3, Theorem 2, Remark 5, Fig. 5 (L835–945) | [InclusionAndGreedy.lean](Papers/arxiv_2504_17244/InclusionAndGreedy.lean) | `sysRecoveryEdge`, `IsGreedyMatching`, `IsGreedyMatching.sum_nonSys_eq`, `exists_isGreedyMatching_of_mem_serviceRateRegion`, `figureFour_greedy_reduction` |
| Sec. 6.1–6.2: Subgraph Slicing, perfect matchings, and `n ≥ k + i` polytopes (`2^k + k - 1` constraints for `i = k`) | Sec. 6.1: Eq. (17), Theorem 3, Remark 6, Figs. 6–7 (L948–1240); Sec. 6.2: Theorem 4, Remark 7 (L1241–1323) | [SubgraphSlicing.lean](Papers/arxiv_2504_17244/SubgraphSlicing.lean) | `exists_kSubset_weight_eq_capacities`, `subgraphSlicing_achievable`, `subgraphSlicing_perfect_of_eq`, `remarkSix_generalBound_iff`, `figureSix_slicing_witness`, `example_six_three_srr_simplex`, `serviceRateRegion_iff_of_add_le`, `serviceRateRegion_iff_of_two_mul_le`, `serviceRateRegion_systematic_eq_nonempty_subsets`, `systematic_constraint_count_and_redundancy` |
| Sec. 6.3: `S_k(k + 1, k)` and `G_3(4, 3)` 5-vertex convex hull | Lemma 2, Theorem 5 (L1324–1383); Fig. 9 left (L1651–1785) | [SpecialRegimes.lean](Papers/arxiv_2504_17244/SpecialRegimes.lean) | `sum_pair_le_two_of_mem_serviceRateRegion_add_one`, `serviceRateRegion_systematic_add_one_iff`, `serviceRateRegion_systematic_add_one_iff_pairwise`, `figureEight_left_G343` |
| Sec. 6.4: `S_i(k + i - 1, k)`, successive tiling, hypersimplex convex hull, and `G_3(5, 3)` | Lemma 3, Theorem 6, Lemma 4, Fig. 8, Fig. 9 right (L1384–1785) | [TightBoundaryPolytopes.lean](Papers/arxiv_2504_17244/TightBoundaryPolytopes.lean) | `sum_le_of_mem_serviceRateRegion_sub_one`, `successiveTiling_mem_serviceRateRegion`, `mem_convexHull_powersetCard_indicator`, `serviceRateRegion_iff_of_add_one_eq`, `figureSeven_successive_tiling`, `figureEight_right_G353` |
| Sec. 6.5: Unique greedy regime `k ≤ n ≤ k + i - 2` | Theorem 7 (L1787–1861) | [SpecialRegimes.lean](Papers/arxiv_2504_17244/SpecialRegimes.lean) | `greedyOptimalDemand`, `greedyOptimalDemand_mem_serviceRateRegion`, `eq_greedyOptimalMatching_of_sum_eq_of_le_add_sub_two`, `serviceRateRegion_unique_of_sum_eq_of_le_add_sub_two` |
| Formalization notes 1–3 (Sec. 6.1 Eq. (17) / Theorem 3, Sec. 4 Theorem 1 at `n = k`, Sec. 6.4 Theorem 6 Case 2 convex decomposition) | `arXiv:2504.17244v2` (L769–777, L1017–1030, L1596–1615) | [Errata.lean](Papers/arxiv_2504_17244/Errata.lean) | `sharp_capacity_bound_mdsInterpMatrix`, `erratum1_necessity_counterexample`, `erratum1_sufficiency_counterexample`, `srr_zero_eq_srr_one_of_eq`, `erratum2_zmod5_counterexample`, `mdsInterpMatrix_serviceRateRegion_ssubset_succ_iff`, `erratum3_zmod13_counterexample`, `erratum3_repaired_two_point_necessary_cond` |
| Formalization notes 4–5 (Sec. 6.2 `i = k` constraint drop at L1320; App. A.3 dual unboundedness at L1919) | `arXiv:2504.17244v2` (L1320, L1919) | [ErrataExtra.lean](Papers/arxiv_2504_17244/ErrataExtra.lean) | `erratum4_uniform_nonuniv_valid`, `erratum4_uniform_not_mem`, `erratum4_zmod7_counterexample`, `erratum5_fracVertexCover_unbounded`, `erratum5_mdsRecoveryHypergraph_dual_unbounded`, `erratum5_zmod7_dual_unbounded`, `erratum5_primal_compact_and_dual_clamp_repair` |
| Root aggregator module | — | [../arxiv_2504_17244.lean](Papers/arxiv_2504_17244/) | Exports all submodules above |
