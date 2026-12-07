# A Radius of Robust Feasibility Approach to Directional Sensors in Uncertain Terrain

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record three mathematical discrepancies identified in the compiled text of Vanshika Datta and C. Nahak, *A Radius of Robust Feasibility Approach to Directional Sensors in Uncertain Terrain* (`arXiv:2510.19407v2`, `main.tex`), together with compiling Lean counterexamples on concrete configurations satisfying all standing assumptions of the preprint and the amended theorems proved in the formalization.

---

### 1. Infimum vs. Supremum and Unbound Perturbation Radius in the Exact DSN RRF Formula

- **Source location**: `main.tex`, Section 3, Theorem 3.1 (lines 315–328).
- **Note**: Theorem 3.1 states that for a feasible nominal system, the radius of robust feasibility (RRF) of the $i$-th sensor $s_i$ is
  $$\rho_i = \inf_{x \in \mathcal{F}^\alpha} \min_i \frac{b_i^o - {a_i^o}^T x}{\xi_{\mathbf{Z}_i}(x, -1)},$$
  where $\alpha$ is left unbound in $\mathcal{F}^\alpha$, the inner minimum is indexed by $i$ rather than $j \neq i$, and an infimum over $x$ is taken instead of a supremum over the nominal Voronoi cell $\mathcal{F}_i^0 = VC(s_i^o)$. (In addition, Eq. (3.4) defines $\delta_b(\alpha) = 2\alpha(\|s_j^o\| + \|s_i^o\|)$, so the linearized perturbation body $\mathbf{Z}_{ij}$ depends on both $i$ and $j$, and line 323 writes $\rho \cdot \xi_{\mathbf{Z}_i}(x, -1) \leq {a_i^o}^T x - b_i^o$ with reversed sign before inverting the difference in line 325.)
  Because $b_{ij}^o - \langle a_{ij}^o, x \rangle = 0$ along every perpendicular bisector boundary of the nominal Voronoi cell $\mathcal{F}_i^0$ while $\xi_{\mathbf{Z}_{ij}}(x, -1) = 4\|x\| + 2(\|s_j^o\| + \|s_i^o\|) > 0$ for distinct sensors, taking the infimum over $x \in \mathcal{F}_i^0$ yields $0$ whenever $\mathcal{F}_i^0$ has a boundary point, and taking the infimum over $x \in \mathcal{F}_i^\alpha$ for any $\alpha \in [0, \rho_i)$ yields $\alpha < \rho_i$ (while $\mathcal{F}_i^\alpha = \emptyset$ for $\alpha > \rho_i$).
- **Compiling Lean counterexample**: `Papers.arxiv_2510_19407.theorem_main_literal_inf_counterexample` in [RobustVoronoiRRF.lean](Papers/arxiv_2510_19407/RobustVoronoiRRF.lean). For the two-sensor configuration $s_0^o = (0, 0)$ and $s_1^o = (2, 0)$ in $\mathbb{R}^2$, the true linearized RRF is $\rho_0 = 1$, whereas for every $\alpha \in [0, 1)$,
  $$\inf_{x \in \mathcal{F}_0^\alpha} \frac{b_{01}^o - \langle a_{01}^o, x \rangle}{\xi_{\mathbf{Z}_{01}}(x, -1)} = \alpha < 1 = \rho_0$$
  (and in particular equals $0 < 1$ on the nominal Voronoi cell $\mathcal{F}_0^0$).
- **Formalized statement**: `Papers.arxiv_2510_19407.dsnRRF_eq_sSup_dsnMinMargin` in [RobustVoronoiRRF.lean](Papers/arxiv_2510_19407/RobustVoronoiRRF.lean) proves that for any deployment of $m > 1$ distinct sensors in $\mathbb{R}^2$,
  $$\rho_i = \sup_{x \in VC(s_i^o)} \min_{j \neq i} \frac{b_{ij}^o - \langle a_{ij}^o, x \rangle}{\xi_{\mathbf{Z}_{ij}}(x, -1)},$$
  and `Papers.arxiv_2510_19407.dsnMinMargin_le_half_dist` establishes the universal upper bound $\rho_i \leq \frac{1}{2}\|s_i^o - s_j^o\|$ for every $j \neq i$.

---

### 2. Farthest Vertex vs. Area-Maximizing Orientation and Boundedness of Voronoi Cells

- **Source location**: `main.tex`, Section 3, Theorem 3.2 (lines 331–342).
- **Note**: Theorem 3.2 states that the working direction of a directional sensor that maximizes coverage within its Voronoi cell is oriented toward a vertex of that Voronoi cell, while its proof argues that in a bounded convex polygonal Voronoi cell, the point maximizing Euclidean distance from the sensor must be a vertex. Two qualifications are needed:
  1. Unbounded Voronoi cells in $\mathbb{R}^2$ (such as half-planes for $m = 2$ sensors, which have zero vertices, or cells on the convex hull boundary of $S$) need not be bounded polygons or possess a farthest point unless intersected with a bounded convex region $R$.
  2. Even when the Voronoi cell $VC(s_0)$ is a bounded rectangle containing $s_0$, the orientation angle $o$ maximizing the covered sector area $\operatorname{Area}(\mathrm{Sector}(s_0, o, r_s, \theta_s) \cap VC(s_0))$ need not point toward any vertex of $VC(s_0)$.
- **Compiling Lean counterexample**: `Papers.arxiv_2510_19407.theorem_t4_area_counterexample` in [RobustVoronoiRRF.lean](Papers/arxiv_2510_19407/RobustVoronoiRRF.lean). For the five-sensor configuration $s_0 = (0, 0)$, $s_1 = (2, 0)$, $s_2 = (-2, 0)$, $s_3 = (0, 4)$, $s_4 = (0, -4)$ with sensing radius $r_s = 2$ and viewing angle $\theta_s = \pi / 3$, the Voronoi cell $VC(s_0) = [-1, 1] \times [-2, 2]$ is a bounded convex polygon with four vertices $(\pm 1, \pm 2)$. Orienting vertically at $o = \pi / 2$ keeps the entire sensing sector inside $VC(s_0)$ with covered area $2\pi / 3$, whereas orienting toward any of the four vertices $(\pm 1, \pm 2)$ causes a non-null portion of the sector to exit $VC(s_0)$, yielding strictly smaller covered area $< 2\pi / 3$.
- **Formalized statement**: `Papers.arxiv_2510_19407.isMaxOn_dist_mem_extremePoints`, `Papers.arxiv_2510_19407.exists_extremePoint_isMaxOn_dist`, and `Papers.arxiv_2510_19407.voronoi_polytope_farthest_point_is_vertex` in [RobustVoronoiRRF.lean](Papers/arxiv_2510_19407/RobustVoronoiRRF.lean) prove the exact geometric theorem established by the proof: on any compact convex polygon $P \subset \mathbb{R}^2$ (such as a bounded Voronoi cell $VC(s_i) \cap R$), Euclidean distance from $s_i$ attains its maximum at a vertex of $P$ and every maximizer is an extreme point of $P$.

---

### 3. Quadrant Restriction for the Cartesian Bounding-Box Equation of the Sector Arc

- **Source location**: `main.tex`, Section 5.1, Case 3, Eq. (5.6) (lines 533–539).
- **Note**: Eq. (5.6) characterizes a point $p = (a_0, b_0)$ on the outer circular arc of radius $r_i$ centered at $s_i^w = (x_i^w, y_i^w)$ with orientation $o_i$ and viewing angle $\theta_s$ by $d(s_i^w, p) = r_i$ together with the Cartesian coordinate intervals
  $$a_0 \in \left[r_i \cos\left(o_i + \frac{\theta_s}{2}\right) + x_i^w,\; r_i \cos\left(o_i - \frac{\theta_s}{2}\right) + x_i^w\right],$$
  $$b_0 \in \left[r_i \sin\left(o_i - \frac{\theta_s}{2}\right) + y_i^w,\; r_i \sin\left(o_i + \frac{\theta_s}{2}\right) + y_i^w\right].$$
  Because $\cos$ is antitone and $\sin$ is monotone simultaneously on $[0, \pi / 2]$ (up to $2\pi$-periodicity), these endpoint bounds characterize the arc when $[o_i - \theta_s / 2, o_i + \theta_s / 2] \subseteq [0, \pi / 2]$, whereas outside the first quadrant they can omit interior arc points (for instance when the arc crosses the horizontal or vertical axes) or invert interval endpoints.
- **Compiling Lean counterexample**: `Papers.arxiv_2510_19407.exists_mem_sectorArc_not_coords_bounds` and `Papers.arxiv_2510_19407.unitDir_pi_mem_sectorArc_not_coords_bounds` in [SensingGeometry.lean](Papers/arxiv_2510_19407/SensingGeometry.lean).
- **Formalized statement**: `Papers.arxiv_2510_19407.mem_sectorArc_iff_polar` (valid for all $o_i \in \mathbb{R}$ and $\theta_s \in [0, 2\pi]$) and `Papers.arxiv_2510_19407.mem_sectorArc_iff_coords_of_first_quadrant` (exact equivalence with Eq. (5.6) when $0 \leq o_i - \theta_s / 2$ and $o_i + \theta_s / 2 \leq \pi / 2$) in [SensingGeometry.lean](Papers/arxiv_2510_19407/SensingGeometry.lean).

---

### Additional Routine Formalization Notes

- In Section 2, Theorem 2.1 (line 243), the perturbation generator is printed as $Z \subset \mathbb{R}^n$ rather than $Z \subset \mathbb{R}^{n+1}$ (as in line 131); in [Preliminaries.lean](Papers/arxiv_2510_19407/Preliminaries.lean), `chuongJeyakumar_exact_rrf` types $Z \subseteq \mathbb{R}^n \times \mathbb{R}$ so that $\phi_Z(a, b)$ is well-typed on $H(\bar{a}, \bar{b}) \subseteq \mathbb{R}^n \times \mathbb{R}$.
- In Section 4.1 (line 348), the unclipped effective coverage area is written $A_s = \theta_s \cdot r_s^2$, whereas Section 5.1 Case 1 (line 507) uses the exact circular sector area $A_i = \frac{\theta_s}{2} r_s^2$; `sectorCellArea_eq_full_of_subset` in [SensingGeometry.lean](Papers/arxiv_2510_19407/SensingGeometry.lean) proves the exact Lebesgue measure $\frac{\theta_s}{2} r_s^2$.
- In Section 5.2.1 (line 578) and Algorithm 2 Step 3 (lines 647–655), the overlap distance check is written $d_{ij} < \rho_i + \rho_j + 2r_s$ for homogeneous radius $r_s$ while line 578 notes applicability to heterogeneous radii $r_i + r_j$; `IsActivePairConflict` in [OrientationOptimization.lean](Papers/arxiv_2510_19407/OrientationOptimization.lean) formalizes the strict inequality $d(s_i^o, s_j^o) < \rho_i + \rho_j + r_i + r_j$ with deterministic pair sweeps (`ivrooPairs`) and minimal-overlap / initial-preferred exhaustion fallback (`minOverlapRank`).

## Source & Attribution

- **Title**: *A Radius of Robust Feasibility Approach to Directional Sensors in Uncertain Terrain*
- **Author(s)**: Vanshika Datta, C. Nahak
- **Copyright**: Copyright © 2025 Vanshika Datta, C. Nahak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.19407 (`arXiv:2510.19407v2`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers the analytical, geometric, and algorithmic theory of Vanshika Datta and C. Nahak's preprint *A Radius of Robust Feasibility Approach to Directional Sensors in Uncertain Terrain* (`arXiv:2510.19407v2`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`) inside `namespace Papers.arxiv_2510_19407`.

All theoretical results in Sections 2–5 and the performance metric and deployment configurations of Section 6 are formalized in Lean 4, including amended statements and compiling counterexamples for three statement discrepancies documented in `## Formalization Notes`. The empirical Python simulation tables and plots in Section 6 (which evaluate randomized 500-trial numerical runs in Spyder) are not re-executed in Lean; instead, Section 6's normalized performance metric, boundary constraints, and concrete `[0, 1000] × [0, 1000]` multi-sensor deployments are proved analytically.

## Section-to-Module Mapping

| Preprint Section | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Section 2 (Preliminaries, Defs. 2.1–2.4, Lemma 2.1, Thm. 2.1) | [Preliminaries.lean](Papers/arxiv_2510_19407/Preliminaries.lean) | Reference cone `referenceCone` and dual feasibility criterion `consistent_iff_neg_unit_notMem_referenceCone`; Minkowski gauge sublinearity, continuity, closure unit-ball, and norm theorems; Chuong–Jeyakumar RRF theorems `chuongJeyakumar_exact_rrf` and `chuongJeyakumar_exact_rrf_euclideanBall`; planar Voronoi cell partition, convexity, and half-space representation (`voronoiCellOf`); directional sensing sector model (`DirectionalSensor`, `sensingSector`, `mem_sensingSector_iff_angle`). |
| Section 3 (RRF for DSNs, Def. 3.1, Thms. 3.1–3.2) | [RobustVoronoiRRF.lean](Papers/arxiv_2510_19407/RobustVoronoiRRF.lean) | Voronoi half-space coefficients (`voronoiCoeffA`, `voronoiCoeffB`), exact ball-uncertainty Voronoi cell `exactRobustVoronoiCell`, first-order Taylor expansion (`linVoronoiB`, `voronoiCoeffB_add_eq_linVoronoiB_of_norm_eq`, `abs_voronoiCoeffB_sub_le`), linearized box-ball perturbation set `dsnUncertaintyUnit` and support function `dsnSupportFun`, repaired exact DSN RRF formula `dsnRRF_eq_sSup_dsnMinMargin` with counterexample `theorem_main_literal_inf_counterexample`, and bounded-cell farthest-vertex theorem `voronoi_polytope_farthest_point_is_vertex` with sector-area counterexample `theorem_t4_area_counterexample`. |
| Sections 4.1 & 5.1 (Sensing Model & Area Decomposition, Ex. 4.1, Eqs. 5.1–5.6) | [SensingGeometry.lean](Papers/arxiv_2510_19407/SensingGeometry.lean) | Robust shifted sensor locations (`robustSensorPosToward`, `robustSensorPosAngle`), Cartesian coverage condition `mem_sensingSector_coord_iff`, worst-case range guarantee `worstCaseRangeCoverage_guarantee` (`100 - 5 = 95`), complete-sector area `sectorCellArea_eq_full_of_subset`, Heron's formula `heronArea` and triangle-fan Lebesgue measure `triangleHull_measureReal_eq_heronArea` / `triangleFan_measureReal_eq_sum_heronArea`, and segment, sideline, and first-quadrant circular arc equations (`mem_segment_iff_dist_add_dist`, `mem_sectorSidelines_iff_rays`, `mem_sectorArc_iff_coords_of_first_quadrant`). |
| Sections 4.2, 5.2–5.4 & 6 (LV-ROO, IV-ROO, Ex. 4.2, Performance & Deployment) | [OrientationOptimization.lean](Papers/arxiv_2510_19407/OrientationOptimization.lean) | RRF clamping (`clampRRF`), incremental coverage gain (`incrementalCoverageGain`), boundary-distance filtering (`filterBoundaryVertices`, `rectBoundaryDist`), LV-ROO candidate maximizer (`lvrooSelectVertex`, `lvrooOptimalOrientation`), two-sensor disjointness bounds (`disjoint_sensingSector_of_dist_gt`, `disjoint_sensingSector_of_nominal_dist_gt`), deterministic finite-state IV-ROO transition system with proved termination (`IVROOState`, `minOverlapRank`, `IsActivePairConflict`, `HasResolvableConflict`, `ivrooStep`, `ivrooRun`, `ivrooRun_terminates_without_resolvableConflict`), `oraclePerformanceRatio`, and end-to-end 4-sensor `[0, 1000] × [0, 1000]` conflict-resolution and exhaustion-fallback witnesses (`ivrooRun_intendedConflict_resolves`, `ivrooRun_exhaustion_fallback_resolves`). |
