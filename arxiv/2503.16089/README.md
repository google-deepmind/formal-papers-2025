# Formalization of arXiv:2503.16089 — *Query-Efficient Fixpoints of $\ell_p$-Contractions*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Sebastian Haslebacher, Jonas Lill, Patrick Schnider, and Simon Weber, *Query-Efficient Fixpoints of $\ell_p$-Contractions* ([arXiv:2503.16089](https://arxiv.org/abs/2503.16089), TheoretiCS, Volume 5 (2026), Article 17, 1–36, DOI [`10.46298/theoretics.26.17`](https://doi.org/10.46298/theoretics.26.17))
- **Source**: `paper.tex` (`arXiv:2503.16089v2`)
- **Root module**: `Papers/arxiv_2503_16089.lean` (`Papers.arxiv_2503_16089`)
- **Scope**: Complete formalization of all compiled definitions, observations, lemmas, theorems, and corollaries in `paper.tex` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero custom axioms, and zero megatheorems.

## Source & Attribution

- **Title**: *Query-Efficient Fixpoints of $\ell_p$-Contractions*
- **Author(s)**: Sebastian Haslebacher, Jonas Lill, Patrick Schnider, Simon Weber
- **Copyright**: Copyright © 2026 Sebastian Haslebacher, Jonas Lill, Patrick Schnider, Simon Weber (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.16089 (`arXiv:2503.16089`); DOI: https://doi.org/10.46298/theoretics.26.17; TheoretiCS, Volume 5 (2026), Article 17, 1-36
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Reusable Library Foundations

- **Upstream `CslibFrontier`, `TauCeti`, and `Mathlib` reuse**:
  - `CslibFrontier.Languages.Probabilistic.{Basic,Iteration,QueryCount}` (`Cslib.OracleComp`, `Cslib.OracleComp.iterate`, `Cslib.OracleComp.IsCostBounded`, `Cslib.OracleComp.IsQueryBounded`) for black-box oracle algorithms and query budgets.
  - `CslibFrontier.Computability.DecisionTree.{Basic,Cost,Composition}` (`Cslib.DecisionTree`, `.eval`, `.depth`, `.cost`, `.queries`, `.bind`, `.seqFin`, `.substitute`) for deterministic decision-tree verifiers and solvers.
  - `TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint` (`TauCeti.brouwerFixedPoint_compactConvex_continuousOn`), `TauCeti.Analysis.Convex.{Subdifferential,Differentiability,L1Ball}`.
  - `Mathlib` (`EuclideanSpace`, `PiLp`, `MeasureTheory.Measure.toSphere`, Carathéodory's theorem, Banach's fixpoint theorem, Lebesgue measure and dominated convergence).
- **New `PaperLib` textbook leaf modules**:
  - `PaperLib.Computability.QueryComplexity.DeterministicOracle`: deterministic evaluation `PaperLib.QueryComplexity.evalDet` and executed path query counting `PaperLib.QueryComplexity.queryCount` over `Cslib.OracleComp`, together with composition, `Cslib.OracleComp.iterate`, and `IsQueryBounded` bridge lemmas.
  - `PaperLib.Computability.QueryComplexity.TotalSearch`: non-adaptive batch query trees (`PaperLib.QueryComplexity.queryVec`), polylogarithmic depth-composition bounds, and black-box total search complexity classes (`PaperLib.QueryComplexity.SearchProblem`, `IsTotal`, `TFNPdt`, `FPdt`, `fpdt_subset_tfnpdt`, and unconditional separation results on `ℕ`).

## Mathematical Overview & Highlights

1. **Foundations, $\ell_p$-Norms, Contractions, and Limit Halfspaces (`Defs.lean`)**:
   - Models $\mathbb{R}^d$ on `EuclideanSpace ℝ (Fin d)` bridged to `PiLp p (fun _ : Fin d ↦ ℝ)` via `toPiLp` and `toPiLpCLE`, establishing closed forms for $p \in [1, \infty]$, norm antitonicity `lpNorm_antitone`, `interior_lpClosedBall`, unit-cube Lebesgue measure `volume_unitCube = 1`, dyadic grid cardinality $(2^b + 1)^d$ and `convexHull_dyadicGrid`, Banach's fixpoint theorem, Lemma 2.9 (`exists_gridLpApproxFixpoint_of_logb_le`), bisector and limit $\ell_p$-halfspaces, Observations 3.3–3.4, and mass distributions (`IsMassDistribution`).
2. **Limit $\ell_p$-Halfspace Geometry, Subgradients, and Angle Cones (`HalfspaceGeometry.lean`)**:
   - Proves axis-aligned Euclidean agreement for $1 \le p < \infty$ (Lemma 3.5) and strict $\ell_\infty$ inclusion, ray-cone invariance and strict-convexity line-union frontier characterization for $1 < p < \infty$ (Lemma 3.6), Hahn–Banach subgradient characterization on `TauCeti.subdifferential` (Lemma 4.5), explicit subdifferentials for $p \in (1, \infty)$, $p = \infty$, and $p = 1$ (Observations A.1, A.2, 4.6), subgradient angle bound $\measuredangle(u, z) \le \pi/2 - \sqrt{1/d}$ (Lemma A.3), inner/outer angle cones (Lemma 3.7), and unit-cube containment/exclusion at $\|x\|_2 > 2d$ (Corollary 3.8).
3. **Orthant Monotonicity, Null Boundary, and Halfspace Mass Continuity (`HalfspaceMeasure.lean`)**:
   - Formalizes Lemma A.4 unconditionally for $1 \le p < \infty$ and with the sharp $v_i = 0 \implies z'_i = z_i$ condition for $p = \infty$ (alongside compiling counterexamples for the unconstrained $p = \infty$ statement), proves `volume (frontier (limitHalfspace p x v)) = 0` for all $1 \le p \le \infty$ (Corollary A.5), translation continuity of $\mu(\mathcal{H}^p_{x, v})$ via dominated convergence (Lemma 3.10), and openness of low-mass unit-sphere direction sets via reverse Fatou (Lemma 3.11).
4. **Generalized $\ell_p$-Centerpoint Theorems, Bounding Box, Rounding & Tightness (`Centerpoint.lean`, `CenterpointTightness.lean`)**:
   - Proves continuity of the spherical push vector field (Lemma 3.15), open-ray / ball-interior covering for convex hulls of unit vectors (Lemma 3.16), Carathéodory non-containment $0 \notin \mathrm{conv}(V_x)$ (Corollary 3.17), the continuous $\ell_p$-centerpoint theorem for all $1 \le p \le \infty$ via Brouwer's fixpoint theorem `exists_fixedPoint_of_compactConvex` recalling `TauCeti.brouwerFixedPoint_compactConvex_continuousOn` (Theorems 3.12–3.13), and the discrete $\ell_p$-centerpoint theorem via shrinking disjoint ball approximations and compactness (Theorem 3.18).
   - Separately proves axis-aligned bounding-box containment for $1 \le p < \infty$ (Lemma 3.19, with empty-support/zero-measure counterexamples), $\ell_1$ dyadic-grid centerpoint rounding (Lemma 4.4), and discrete and continuous tightness of the $1 / (d + 1)$ fraction for $1 < p < \infty$, $d > 0$ (Section 3.4 Tightness Lemma, with the $d = 0$ counterexample).
5. **Black-Box Continuous & Discrete Contraction Algorithms (`ContractionStep.lean`, `ContinuousFixpoint.lean`, `GridFixpoint.lean`)**:
   - Proves fixpoint-ball invariance $B^p(x^\star, r_{\epsilon, \lambda}) \cap H^p_{x, f(x)} = \emptyset$ (Lemma 4.1), $\ell_p$-ball volume lower bounds $\mathrm{vol}(B^p(x, r)) \ge \frac{2^d}{d!} r^d$, black-box finite-$p$ reduction from $p = \infty$, coordinatewise dyadic rounding, and continuous/rounded Picard iteration in $\mathcal{O}(d \log d)$ steps when $d$ dominates.
   - Constructs black-box `Cslib.OracleComp` algorithms `continuousFixpointAlg d p eps lam` and `gridFixpointAlg d b eps lam` (depending solely on problem parameters, never on $f$) achieving $\mathcal{O}(d^2 \max(1, \log \frac{1}{\epsilon} + \log \frac{1}{1 - \lambda}))$ queries for all $p \in [1, \infty]$ on $[0, 1]^d$ (Theorem 4.2) and for $p = 1$ on $G^d_b$ (Theorem 4.3), backed by coupled non-constant intended-domain witnesses.
6. **Total Search Version in $\mathsf{FP}^{\mathrm{dt}}$ (`TotalSearch.lean`)**:
   - Formalizes `TotalL1ContractionInst`, bitstring table encoding/decoding over $G^d_b \to G^d_{b'}$, `totalL1ContractionSearch` (Definition 4.7), explicit polylogarithmic-depth `Cslib.DecisionTree` verifiers and $K$-step $\ell_1$-centerpoint solvers, and proves `totalL1ContractionSearch C_b e_b ∈ FPdt TotalL1ContractionInst` (Corollary 4.8), promise-completeness on $\ell_1$-contraction grid-maps, and intended-domain `(S)` and `(V)` bitstring witnesses.

## Source-to-Lean Correspondence

| Paper Item (`paper.tex`) | Lean Module(s) | Key Declarations (`Papers.arxiv_2503_16089.*`) |
| :--- | :--- | :--- |
| Sec. 2, Defs. 2.1–2.8, Thm. 2.2, Lemma 2.9 `\label{lemma:lower_bound_b}` (lines 156–216) | `Defs.lean` | `IsContractionMapWith`, `existsUnique_fixedPoint_of_isContractionMap`, `lpNorm`, `lpClosedBall`, `unitCube`, `dyadicGrid`, `IsCubeLpContraction`, `cubeFixedPoint`, `IsGridLpContraction`, `exists_gridLpApproxFixpoint_of_logb_le` |
| Sec. 3.1, Defs. 3.1–3.2, Obs. 3.3 `\label{obs:characterization_containment}`, Obs. 3.4 `\label{obs:bisectorSubsetLimit}`, Def. 3.9 (lines 222–259, 315–318) | `Defs.lean` | `bisectorHalfspace`, `limitHalfspace`, `mem_limitHalfspace_two_iff`, `mem_limitHalfspace_iff_openRayFrom_inter_interior_eq_empty`, `limitHalfspace_eq_iInter_bisectorHalfspace`, `IsMassDistribution` |
| Sec. 3.2, 4.2 & App. A.1, Lemmas 3.5 `\label{lemma:axis_aligned_halfspace}`, 3.6 `\label{lem:structureoflimithalfspace}`, 3.7 `\label{lem:anglesonlimithalfspaces}`, Cor. 3.8 `\label{lemma:pull_towards_zero}`, Lemma 4.5 `\label{lemma:subgradients_and_containment}`, Obs. 4.6 `\label{obs:l_1_subdifferential}`, Obs. A.1 `\label{obs:differentiable_cases}`, Obs. A.2 `\label{obs:l_infty_subdifferential}`, Lemma A.3 `\label{lemma:bound_angle_subgradients}` | `HalfspaceGeometry.lean` | `limitHalfspace_single_eq_two`, `limitHalfspace_eq_iUnion_ray`, `frontier_limitHalfspace_mem_line`, `mem_limitHalfspace_iff_exists_mem_lpNormSubdiff`, `hasGradientAt_lpNorm`, `lpNormSubdiff_top_eq_convexHull`, `mem_lpNormSubdiff_one_iff`, `angle_le_of_mem_lpNormSubdiff`, `angle_le_of_mem_limitHalfspace`, `mem_limitHalfspace_of_angle_le`, `unitCube_subset_limitHalfspace_neg` |
| Sec. 3.2 & App. A.2, Lemma A.4 `\label{lemma:inside_outside_orthant}`, Cor. A.5 `\label{corollary:boundary_measure_zero}`, Lemmas 3.10 `\label{lemma:continuity_halfspace_mass}`, 3.11 `\label{lemma:pulling_directions_positive_measure}` | `HalfspaceMeasure.lean` | `not_orthant_monotone_top_unconstrained`, `mem_limitHalfspace_of_orthant_shift_of_ne_top`, `mem_limitHalfspace_of_orthant_shift`, `volume_frontier_limitHalfspace`, `continuous_measureReal_limitHalfspace`, `isOpen_setOf_measureReal_limitHalfspace_lt` |
| Sec. 3.3 & App. B, Thm. 3.12 `\label{theorem:classical_centerpoint}`, Thm. 3.13 `\label{theorem:p-centerpoint}`, Thm. 3.14 (Brouwer's Fixpoint Thm., lines 353–355), Lemmas 3.15 `\label{lemma:continuity_of_f}`, 3.16 `\label{lemma:convex_combinations}`, Cor. 3.17 `\label{corollary:convexhull}`, Thm. 3.18 `\label{theorem:discrete_p-centerpoint}` | `Centerpoint.lean` | `IsMassCenterpoint`, `IsDiscreteCenterpoint`, `exists_fixedPoint_of_compactConvex`, `continuous_centerpointPushFun`, `exists_mem_limitHalfspace_neg_of_zero_mem_convexHull`, `zero_notMem_convexHull_pullingDirections`, `exists_isMassCenterpoint`, `exists_isMassCenterpoint_two`, `exists_isDiscreteCenterpoint` |
| Sec. 3.4 & Sec. 4.2, Lemma 3.19 `\label{obs:centerpoint_in_bounding_box}`, Lemma 3.20 (Tightness Lemma, lines 457–463), Lemma 4.4 `\label{lemma:1-norm_rounding}` | `CenterpointTightness.lean` | `axisBox`, `mem_axisBox_of_isMassCenterpoint`, `mem_axisBox_of_isDiscreteCenterpoint`, `exists_mem_unitCube_isMassCenterpoint`, `exists_mem_dyadicGrid_isDiscreteCenterpoint_one`, `exists_finset_subset_unitCube_centerpoint_tight`, `exists_massDistribution_centerpoint_tight` |
| Sec. 4.1–4.2, Lemma 4.1 `\label{lem:ballaroundfixpointstays}`, Thm. 4.2 `\label{thm:mainContinuous}`, Thm. 4.3 `\label{thm:mainGridtogrid}` | `ContractionStep.lean`, `ContinuousFixpoint.lean`, `GridFixpoint.lean` | `lpClosedBall_fixedPoint_disjoint_bisectorHalfspace`, `volume_lpClosedBall_ge`, `continuousFixpointAlg`, `exists_continuousFixpointAlg_query_bound`, `exists_continuousFixpointAlg_query_bound_of_small`, `gridFixpointAlg`, `exists_gridFixpointAlg_query_bound`, `exists_gridFixpointAlg_query_bound_of_small` |
| Sec. 4.3, Def. 4.7 `\label{def:total_search_problem}`, Cor. 4.8 | `TotalSearch.lean` | `TotalL1ContractionInst`, `totalL1ContractionSearch`, `totalL1Verifier`, `totalL1Solver`, `totalL1ContractionSearch_inFPdt`, `totalL1ContractionSearch_mem_fpdt`, `exists_fixpoint_eval_solver_of_isGridLpContraction` |

## Formalization Notes

During formalization of `arXiv:2503.16089`, two genuine edge-case hypotheses in the compiled source `paper.tex` were identified and clarified with compiling counterexample theorems and sharp repaired statements under standard Lean axioms (plus one minor typographical subscript in Definition 4.7; standard nondegeneracy hypotheses such as $d > 0$, $P \neq \emptyset$, and $\mu(\mathbb{R}^d) > 0$ are included quietly in Lemma 3.19 and Lemma 3.20):

1. **Lemma A.4 (`\label{lemma:inside_outside_orthant}`, `paper.tex:804–813`) — unconstrained $p = \infty$ orthant monotonicity when $v_i = 0$**:
   - The compiled statement omits a condition on coordinates where $v_i = 0$ for all $p \in [1, \infty]$. While unconditional for all finite $p \in [1, \infty)$ (`Papers.arxiv_2503_16089.mem_limitHalfspace_of_orthant_shift_of_ne_top`, `Papers.arxiv_2503_16089.notMem_limitHalfspace_of_orthant_shift_of_ne_top`), at $p = \infty$ shifting a coordinate with $v_i = 0$ can change which coordinate attains $\max_j |x_j - z_j|$ and invert membership.
   - Disproved in the unconstrained $p = \infty$ form by `Papers.arxiv_2503_16089.not_orthant_monotone_top_unconstrained` and `Papers.arxiv_2503_16089.not_orthant_antitone_compl_top_unconstrained` (concrete witness in $\mathbb{R}^2$ with $v = (1, 0)$).
   - Repaired across all $p \in [1, \infty]$ by adding `v.ofLp i = 0 → z'.ofLp i = z.ofLp i` (`Papers.arxiv_2503_16089.mem_limitHalfspace_of_orthant_shift`, `Papers.arxiv_2503_16089.notMem_limitHalfspace_of_orthant_shift`), which suffices for Corollary A.5 (`volume_frontier_limitHalfspace`).

2. **Theorems 4.2 and 4.3 (`\label{thm:mainContinuous}` and `\label{thm:mainGridtogrid}`, `paper.tex:521–588`) — $\epsilon > 1$ / $\max(1, \cdot)$ query-bound regime and boundary cube-ball intersection volume**:
   - In Theorem 4.2, the proof compares $\mathrm{vol}(M)$ against $\mathrm{vol}(B^p(0, r_{\epsilon, \lambda}))$, whereas $x^\star$ may lie on the boundary of $[0, 1]^d$, where only $[0, 1]^d \cap B^p(x^\star, r_{\epsilon, \lambda})$ is guaranteed to remain in $M$. Shifting a corner subcube of side length $\min(1, r_{\epsilon, \lambda} / d)$ inside $[0, 1]^d \cap B^p(x^\star, r_{\epsilon, \lambda})$ supplies the rigorous volume lower bound `Papers.arxiv_2503_16089.volume_real_unitCube_inter_lpClosedBall_ge` without changing the $\mathcal{O}(d^2 (\log \frac{1}{\epsilon} + \log \frac{1}{1-\lambda}))$ asymptotics.
   - Furthermore, under the paper's stated parameter range $\epsilon > 0, \lambda \in [0, 1)$ (`paper.tex:183`), when $\epsilon > 1$ we have $\log(1/\epsilon) < 0$, which can make $\log(1/\epsilon) + \log(1/(1-\lambda)) \le 0$ even when $1$ query is required. This boundary regime is witnessed by `Papers.arxiv_2503_16089.not_exists_continuousFixpointAlg_query_bound_of_small_without_eps_le_one` and `Papers.arxiv_2503_16089.not_exists_gridFixpointAlg_query_bound_of_small_unrestricted`. Both theorems hold unconditionally with $\max(1, \log(1/\epsilon) + \log(1/(1-\lambda)))$ (`Papers.arxiv_2503_16089.exists_continuousFixpointAlg_query_bound`, `Papers.arxiv_2503_16089.exists_gridFixpointAlg_query_bound`) and in exact unclipped form when $\epsilon \le 1$ and ($\epsilon \le 1/2$ or $\lambda \ge 1/2$) (`Papers.arxiv_2503_16089.exists_continuousFixpointAlg_query_bound_of_small`, `Papers.arxiv_2503_16089.exists_gridFixpointAlg_query_bound_of_small`).
   - Additionally, Definition 4.7 item `(S)` (`paper.tex:648`) writes `$\norm{f(x)-x}_p\leq\epsilon$` where $\ell_1$ is intended for `\totalContraction{1}`; `TotalSearch.lean` uses $\ell_1$ throughout.

## Module Breakdown

| Module | Lines |
| :--- | ---: |
| `PaperLib/Computability/QueryComplexity/DeterministicOracle.lean` | 248 |
| `PaperLib/Computability/QueryComplexity/TotalSearch.lean` | 479 |
| `Papers/arxiv_2503_16089/Defs.lean` | 1,007 |
| `Papers/arxiv_2503_16089/HalfspaceGeometry.lean` | 1,417 |
| `Papers/arxiv_2503_16089/HalfspaceMeasure.lean` | 1,014 |
| `Papers/arxiv_2503_16089/ContractionStep.lean` | 888 |
| `Papers/arxiv_2503_16089/Centerpoint.lean` | 1,047 |
| `Papers/arxiv_2503_16089/CenterpointTightness.lean` | 575 |
| `Papers/arxiv_2503_16089/ContinuousFixpoint.lean` | 1,137 |
| `Papers/arxiv_2503_16089/GridFixpoint.lean` | 868 |
| `Papers/arxiv_2503_16089/TotalSearch.lean` | 1,226 |
| `Papers/arxiv_2503_16089.lean` | 120 |
| **Total (`Papers/arxiv-2503.16089*`)** | **9,299** |
| **Total including new `PaperLib` leaf modules** | **10,026** |
