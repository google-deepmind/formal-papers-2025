# Computation of Stresses in Jammed Packings Modeled with Tresca Friction

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Frédéric Marazzato and Shankar Venkataramani**, *"Computation of stresses in jammed packings modeled with Tresca friction"* (`arXiv:2510.13021`).

## Source & Attribution

- **Title**: *Computation of stresses in jammed packings modeled with Tresca friction*
- **Author(s)**: Frédéric Marazzato, Shankar Venkataramani
- **Copyright**: Copyright © 2026 Frédéric Marazzato, Shankar Venkataramani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.13021 (`arXiv:2510.13021v2`, 2026-02-03 revision); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, theorems, benchmarks, and counterexamples in `Papers.arxiv_2510_13021` are formalized **in Lean with standard axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero external megatheorems, and zero conditional open-conjecture hypotheses.

Every mathematical section of the compiled manuscript (`arxiv.tex`) is covered on genuine geometric, measure-theoretic, optimization, and mixed finite element carriers:
- Planar Euclidean continuum kinematics, Cauchy stress tractions, unilateral contact complementarity, Tresca friction subdifferential and variational-inequality characterizations, and 1-dimensional Hausdorff boundary dissipation (`∂μHE[1]`).
- Conforming decompositions `PolygonalPackingMesh` of bounded open planar domains $\Omega \subset \mathbb{R}^2$ into strictly positively convex polygons, Voronoi central-normal moment cancellation versus frictional torque imbalance, Maxwell static indeterminacy (Table 1) and rank-nullity lower bounds on states of self-stress, and explicit $2$-cell and $4$-cell square packing meshes on $\Omega = (0, 1)^2$.
- Discrete primal Tresca minimization, extended real convex indicator formulation, convex conjugate and Lagrangian/linear-programming duality (via Farkas' lemma), complementary slackness, and reconstructed interface normal tractions $\boldsymbol{\lambda}_{e,c}$ with action-reaction opposition.
- Local fan triangulations $\mathcal{M}_c$, exact affine barycenter quadrature, distributional $H(\mathrm{div}; c)^2$ conformity of $\mathbb{RT}_0(\mathcal{M}_c)^2$ via simplicial Gauss–Green integration by parts, edge-flux linear isomorphisms ($\dim \mathfrak{V} = 4n$, $\dim \mathfrak{V}_0 = 2n$), mixed least-squares divergence / weak-symmetry stress reconstruction, unconditional kernel coercivity and stress uniqueness on all convex $n$-gons, sharp inf-sup well-posedness criteria, and unconditional existence and uniqueness on all odd-sided convex polygons, all convex quadrilaterals ($n = 4$), and Figure 4's asymmetric hexagon.
- End-to-end primal-dual-to-$\mathbb{RT}_0$ stress reconstruction pipeline, Section 4.3 constant symmetric stress verification benchmarks, Section 4.5 / Section 5 homogeneous compression and sparse force-chain equilibria, and Section 4.4 / Section 5 brick-wall shear torque-asymmetry analysis.
- Note on Section 4.2: software implementation details (`pyvoro`/`Voro++`, `cvxopt`, `Firedrake`) are non-mathematical prose; the underlying Section 4.1 primal-dual linear program solved by `cvxopt` and the Section 3.2 mixed finite element system solved by `Firedrake` are formalized in full.

Where three compiled statements in `arXiv:2510.13021` require hypothesis or formulation adjustments (global vs zero-mean primal coercivity in Proposition 2, convex-conjugate vs constrained Lagrangian/LP weak duality in Proposition 4, and the alternating-multiplier kernel mode on centrally symmetric even-sided cells such as the regular hexagon Voronoi cell in Proposition 8), both compiling counterexamples on genuine carriers and sharp repaired theorems are provided; see [Formalization Notes](#formalization-notes).

## Section-to-Module Mapping

| Paper Section | Lean Module | Highlights |
| :--- | :--- | :--- |
| Section 1.1, Sections 2.1–2.3, Table 1 | [`PolygonalPacking.lean`](Papers/arxiv_2510_13021/PolygonalPacking.lean) | `IsKinematicContact`, `SatisfiesTrescaCriterion`, `trescaDissipation`, `PolygonalPackingMesh`, `sum_planarTorque_normal_eq_zero`, `hyperstaticityIndex`, `internalEquilibriumMap`, `twoCellSquareMesh`, `fourCellSquareMesh` |
| Sections 2.4–2.5 (Primal & Prop. 2) | [`PrimalEnergy.lean`](Papers/arxiv_2510_13021/PrimalEnergy.lean) | `edgeAvgLoad`, `pairEnergy`, `primalEnergy`, `IsPrimalFeasible`, `exists_strict_isPrimalFeasible`, `extendedPrimalEnergy`, `not_tendsto_primalEnergy_cobounded_atTop`, `exists_isPrimalMinimizer_of_tendsto_feasible`, `tendsto_primalEnergy_fourCell_homogeneousCompression` |
| Sections 2.5 & 4.1 (Dual & LP) | [`PrimalDual.lean`](Papers/arxiv_2510_13021/PrimalDual.lean) | `convexConjugateEnergy`, `fenchel_young_extendedPrimalEnergy`, `counterexample_literal_weak_duality_twoCell`, `interfaceNormalStress`, `isPrimalMinimizer_iff_isLPPrimalOptimal`, `IsLagrangianDualFeasible`, `bddBelow_primalEnergy_iff_exists_isLagrangianDualFeasible`, `exists_distinct_dual_fourCell_homogeneousCompression` |
| Section 3.1 (Fan Triangulation) | [`CellTriangulation.lean`](Papers/arxiv_2510_13021/CellTriangulation.lean) | `fanCellTriangle`, `hull_eq_iUnion_fanCellTriangle`, `setIntegral_hull_eq_sum_fanCellTriangle`, `setIntegral_closedInterior_affineMap_eq_mul_centroid` |
| Section 3.1 ($H(\mathrm{div}; c)^2$ & $\mathbb{RT}_0$) | [`StressReconstruction.lean`](Papers/arxiv_2510_13021/StressReconstruction.lean) | `HasWeakRowDivOnCell`, `MemHDivCell`, `hDivCellNorm`, `CellRT0Space`, `hasWeakRowDivOnCell_of_mem_cellRT0Space`, `CellRT0ZeroSpace`, `cellRT0DirichletSet` |
| Section 3.1 (Edge-Flux Basis) | [`StressReconstructionFluxes.lean`](Papers/arxiv_2510_13021/StressReconstructionFluxes.lean) | `fanTriangleRT0OfFluxes`, `cellRT0EdgeFluxEquiv`, `finrank_cellRT0Space`, `cellRT0ZeroFluxEquiv`, `finrank_cellRT0ZeroSpace`, `cellRT0DirichletSet_nonempty` |
| Section 3.2 (Mixed System & Inf-Sup) | [`StressReconstructionWellPosedness.lean`](Papers/arxiv_2510_13021/StressReconstructionWellPosedness.lean) | `reconFormA`, `reconFormB`, `IsReconstructionSolution`, `exists_kernel_coercivity_reconFormA`, `reconstructionSolution_stress_unique`, `IsInfSupNondegenerate`, `existsUnique_isReconstructionSolution_iff`, `existsUnique_isReconstructionSolution_of_odd_or_four` |
| Section 3.2 (Hexagon Analysis & Fig. 4) | [`HexagonReconstruction.lean`](Papers/arxiv_2510_13021/HexagonReconstruction.lean) | `regHexagon`, `altHexMultiplier`, `not_isInfSupNondegenerate_regHexagon`, `regHexagon_homogeneousCompression_infinite_solutions`, `regHexagon_balancedTresca_no_solution`, `fig4Hexagon`, `existsUnique_isReconstructionSolution_fig4Hexagon` |
| Sections 4.3–4.5 & Section 5 | [`Benchmarks.lean`](Papers/arxiv_2510_13021/Benchmarks.lean) | `exists_packing_stress_reconstruction_pipeline`, `exists_packing_stress_reconstruction_of_odd_or_four`, `verification_test_twoCellSquareMesh`, `verification_test_fourCellSquareMesh`, `fourCell_homogeneousCompression_nonunique_reconstructed_stress`, `shear_test_twoCell_obstruction_and_asymmetry`, `shear_test_fourCell_obstruction_and_asymmetry` |
| Umbrella Export | [`../arxiv_2510_13021.lean`](Papers/arxiv_2510_13021/) | Re-exports all nine modules under `namespace Papers.arxiv_2510_13021` |

## Verification

Build and lint the complete paper formalization and check its axiom footprint from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2510_13021
lake exe axioms --module Papers.arxiv_2510_13021
```

## Formalization Notes

This section records three mathematical statement discrepancies identified while formalizing the compiled manuscript of Frédéric Marazzato and Shankar Venkataramani, *"Computation of stresses in jammed packings modeled with Tresca friction"*, `arXiv:2510.13021` (2026-02-03 revision, `arxiv.tex`). For each item, the repository includes both a compiling Lean counterexample on genuine domain carriers satisfying the paper's standing assumptions and the sharp repaired statement proved in Lean with standard axioms.

---

### 1. Proposition 2 (`arxiv.tex` lines 410–428): Global Coercivity on $V$ vs. Coercivity on the Zero-Mean Feasible Cone

### Compiled Statement and Proof Step
In Section 2.5 (`arxiv.tex` lines 408–414), after omitting the zero-mean constraint $\sum_{i=1}^N \mathbf{u}_i = \mathbf{0}$ from Eq. (10) in defining $\mathtt{E}(\mathbf{u}) = E(\mathbf{u}) + \sum_{e \in \mathcal{E}^i} I([\mathbf{u}]_e \cdot \mathbf{n}_e)$, Proposition 2 assumes global coercivity
$$E(\mathbf{u}) \to +\infty \quad \text{as } \|\mathbf{u}\|_V \to +\infty$$
on the unconstrained displacement space $V$, and its proof (`arxiv.tex` lines 424–425) states that $\mathcal{V} := \{ \mathbf{v} \in V \mid \forall e \in \mathcal{E}^i,\, [\mathbf{v}]_e \cdot \mathbf{n}_e \ge 0 \}$ is a closed vector subspace of $V$.

### Mathematical Mechanism and Lean Counterexamples
1. **Translational non-coercivity on $V$**: For any uniform rigid translation $\mathbf{u}_c \equiv \mathbf{w} \in \mathbb{R}^2$ on a nonempty packing mesh $\mathcal{M}$, all internal jumps $[\mathbf{u}]_e = \mathbf{0}$ vanish, so $E(\mathbf{u}) = -\langle \mathbf{F}_{\mathrm{tot}}, \mathbf{w}\rangle$ is linear in $\mathbf{w}$ (where $\mathbf{F}_{\mathrm{tot}} = \sum_{e \in \mathcal{E}^\partial} |e|\mathbf{g}_e$). As $\|\mathbf{w}\| \to +\infty$, $E(\mathbf{u})$ either stays identically $0$ (when $\mathbf{F}_{\mathrm{tot}} = \mathbf{0}$) or tends to $-\infty$ along $\mathbf{w} = t\mathbf{F}_{\mathrm{tot}}$ (when $\mathbf{F}_{\mathrm{tot}} \neq \mathbf{0}$). Thus the global coercivity hypothesis on $V$ cannot hold for any nonempty mesh $\mathcal{M}$, friction threshold $s_T$, or boundary load $\mathbf{g}$ (`PolygonalPackingMesh.not_tendsto_primalEnergy_cobounded_atTop` in [`PrimalEnergy.lean`](Papers/arxiv_2510_13021/PrimalEnergy.lean)).
2. **Cone vs. subspace**: Using the radial cell-center field $\mathbf{u}_c = \mathbf{x}_c$, strict convexity of the cells implies $[\mathbf{u}]_e \cdot \mathbf{n}_e > 0$ simultaneously on every internal edge $e \in \mathcal{E}^i$, so whenever $\mathcal{E}^i \neq \emptyset$, $-\mathbf{u} \notin \mathcal{V}$ and $\mathcal{V}$ is a closed convex cone rather than a vector subspace (`PolygonalPackingMesh.not_subspace_isNonInterpenetrating` in [`PrimalEnergy.lean`](Papers/arxiv_2510_13021/PrimalEnergy.lean)).

### Sharp Repaired Statement
In [`PrimalEnergy.lean`](Papers/arxiv_2510_13021/PrimalEnergy.lean):
- `PolygonalPackingMesh.exists_isPrimalMinimizer_of_tendsto_feasible`: coercivity of $E$ restricted to the primal-feasible set $\{ \mathbf{u} \in V \mid \mathrm{IsPrimalFeasible}\;\mathcal{M}\;\mathbf{u} \}$ (including $\sum_c \mathbf{u}_c = \mathbf{0}$) yields a global primal minimizer $\mathbf{u}^*$ of Eq. (10).
- `PolygonalPackingMesh.IsPrimalMinimizer.minimizes_extendedPrimalEnergy_of_netLoad_zero` and `PolygonalPackingMesh.extendedPrimalEnergy_unboundedBelow_of_netLoad_ne_zero`: when $\sum_{e \in \mathcal{E}^\partial} |e|\mathbf{g}_e = \mathbf{0}$, $\mathbf{u}^*$ also globally minimizes the unconstrained functional $\mathtt{E}$ over all of $V$; when $\sum_{e \in \mathcal{E}^\partial} |e|\mathbf{g}_e \neq \mathbf{0}$, $\mathtt{E}$ is unbounded below on $V$.
- `PolygonalPackingMesh.tendsto_primalEnergy_twoCell_homogeneousCompression` and `PolygonalPackingMesh.tendsto_primalEnergy_fourCell_homogeneousCompression`: for every $s_T > 0$, homogeneous compression $\mathbf{g} = -\mathbf{n}$ satisfies all hypotheses of the repaired existence theorem on both `twoCellSquareMesh` and `fourCellSquareMesh`.

---

### 2. Proposition 4 (`arxiv.tex` lines 432–448): Convex Conjugate $\mathtt{E}^*(\mathbf{f})$ vs. Constrained Lagrangian / LP Duality

### Compiled Statement
Section 2.5 (`arxiv.tex` lines 432–440) defines the convex conjugate $\mathtt{E}^*(\mathbf{f}) = \sup_{\mathbf{u} \in V} \{ \langle \mathbf{f}, \mathbf{u} \rangle - \mathtt{E}(\mathbf{u}) \}$ for $\mathbf{f} \in W^2$, states the dual problem Eq. (13) as $\max_{\mathbf{f} \in W^2} \mathtt{E}^*(\mathbf{f})$, and states in Proposition 4 (lines 444–448) that if $\mathbf{u} \in V$ is feasible for Eq. (10) and $\mathbf{f}$ is feasible for Eq. (13), then $\mathtt{E}(\mathbf{u}) \ge \mathtt{E}^*(\mathbf{f})$.

### Mathematical Mechanism and Lean Counterexample
Because $\mathtt{E}(\mathbf{0}) = 0$ and $\mathtt{E}$ is positively $1$-homogeneous on the cone $\mathcal{V}$, its Fenchel conjugate $\mathtt{E}^*(\mathbf{f})$ takes values exclusively in $\{0, +\infty\}$ (`PolygonalPackingMesh.convexConjugateEnergy_eq_zero_or_top` in [`PrimalDual.lean`](Papers/arxiv_2510_13021/PrimalDual.lean)). By Fenchel–Young, $\mathtt{E}(\mathbf{u}) + \mathtt{E}^*(\mathbf{f}) \ge \langle \mathbf{f}, \mathbf{u} \rangle$, which reduces to $\mathtt{E}(\mathbf{u}) \ge -\mathtt{E}^*(\mathbf{0})$ at $\mathbf{f} = \mathbf{0}$, whereas for $\mathbf{f} \neq \mathbf{0}$ in the effective domain $\{ \mathtt{E}^* = 0 \}$ the inner product $\langle \mathbf{f}, \mathbf{u} \rangle$ can be strictly negative when $\mathbf{f}$ does not balance the external boundary tractions $\mathbf{g}$.

Specifically, on `twoCellSquareMesh` with $s_T = 1$ and tensile boundary traction $\mathbf{g} = +\mathbf{n}$ (`unitSquareOutwardNormal`), the compressive edge force $\mathbf{f}_{e_0} = (-1, 0)$ satisfies $\mathtt{E}^*(\mathbf{f}) = 0 < +\infty$ (and $f_{e_0}^n \le 0$, $|f_{e_0}^t| \le s_T |e_0|$), while the primal-feasible displacement $\mathbf{u} = ((-1, 0), (1, 0))$ satisfies $[\mathbf{u}]_{e_0} \cdot \mathbf{n}_{e_0} = 2 \ge 0$, $\mathbf{u}_0 + \mathbf{u}_1 = \mathbf{0}$, and
$$\mathtt{E}(\mathbf{u}) = -2 < 0 = \mathtt{E}^*(\mathbf{f})$$
(`PolygonalPackingMesh.counterexample_literal_weak_duality_twoCell` in [`PrimalDual.lean`](Papers/arxiv_2510_13021/PrimalDual.lean)).

### Sharp Repaired Statement
Consistent with the dual linear program solved in Section 4.1–4.2 (`arxiv.tex` lines 675–689) and the interface traction formula Eq. (14) (`arxiv.tex` line 465), [`PrimalDual.lean`](Papers/arxiv_2510_13021/PrimalDual.lean) establishes:
- `PolygonalPackingMesh.fenchel_young_extendedPrimalEnergy`: $\langle \mathbf{f}, \mathbf{u} \rangle \le \mathtt{E}(\mathbf{u}) + \mathtt{E}^*(\mathbf{f})$ for all $\mathbf{u}, \mathbf{f}$, and $-\mathtt{E}^*(\mathbf{0}) \le \mathtt{E}(\mathbf{u})$.
- `PolygonalPackingMesh.weak_duality_primalEnergy` and `PolygonalPackingMesh.weak_duality_lpPrimalObj`: for any Lagrangian/LP dual-feasible $(\mathbf{f}, \boldsymbol{\mu})$ (`IsLagrangianDualFeasible`: $f_e^n \le 0$, $|f_e^t| \le s_T |e|$, and cellwise force equilibrium $\mathrm{internalEquilibriumMap}\;\mathcal{M}\;\mathbf{f}\;c + \mathbf{F}_{\partial, c} + \boldsymbol{\mu} = \mathbf{0}$, where $\boldsymbol{\mu} = \mathbf{0}$ automatically whenever $\sum_{e \in \mathcal{E}^\partial} |e|\mathbf{g}_e = \mathbf{0}$), every primal-feasible $\mathbf{u}$ satisfies $0 \le E(\mathbf{u})$.
- `PolygonalPackingMesh.bddBelow_primalEnergy_iff_exists_isLagrangianDualFeasible` and `PolygonalPackingMesh.primalEnergy_eq_zero_iff_complementarity`: for $s_T \ge 0$, $E$ is bounded below on the primal-feasible set if and only if a Lagrangian dual-feasible pair $(\mathbf{f}, \boldsymbol{\mu})$ exists, with complementary slackness recovering unilateral contact and Tresca friction on every internal edge.

---

### 3. Proposition 8 (`arxiv.tex` lines 570–573 and 639–659): Inf-Sup Condition on Even-Sided Symmetric Cells vs. General Well-Posedness

### Compiled Statement and Proof Step
Proposition 8 (`arxiv.tex` lines 570–573) states without geometric restriction on the convex cell $c \in \mathcal{M}$ and center $\mathbf{x}_c \in \mathrm{int}(c)$ that the local mixed problem Eq. (15) on $\mathfrak{V}_D \times Q = \mathbb{RT}_0(\mathcal{M}_c)^2 \times \mathbb{P}^0(\mathcal{M}_c)$ admits a unique solution $(\sigma, p)$. In the proof (`arxiv.tex` lines 639–647), surjectivity of the piecewise-constant skew-part map $\tau \in \mathfrak{V}_0 \mapsto (\mathrm{skew}(\tau(\mathbf{x}_T)))_{T \in \mathcal{M}_c} \in Q$ is argued from the dimension count $6n - (2n + 2n + n) = n \ge 0$ (noting also on lines 603–624 that $\ker(b|_{\mathfrak{V}_0})$ imposes triangle-wise zero mean skew part rather than pointwise row-wise $\mathrm{curl}(\sigma) = \mathbf{0}$).

### Mathematical Mechanism and Lean Counterexamples on the Regular Hexagon Voronoi Cell
While $\dim \mathfrak{V}_0 = 2n \ge n = \dim Q$ holds for every convex $n$-gon (`finrank_cellRT0ZeroSpace` in [`StressReconstructionFluxes.lean`](Papers/arxiv_2510_13021/StressReconstructionFluxes.lean)) and $a(\sigma, \tau) = \int_c \mathrm{div}(\sigma)\cdot\mathrm{div}(\tau)$ is unconditionally coercive on the discrete kernel $\ker(b|_{\mathfrak{V}_0})$ for **every** convex $n$-gon (`exists_kernel_coercivity_reconFormA` and `reconstructionSolution_stress_unique` in [`StressReconstructionWellPosedness.lean`](Papers/arxiv_2510_13021/StressReconstructionWellPosedness.lean)), a dimension surplus $2n \ge n$ guarantees surjectivity of $B : \mathfrak{V}_0 \to Q^*$ only when $\ker(B^T) = \{0\}$.

In radial-flux coordinates $\Phi \in (\mathbb{R}^2)^n \simeq \mathfrak{V}_0$, $b(\tau(\Phi), q) = \frac{1}{6} \sum_{i=0}^{n-1} \omega(\Phi_i, V_i(q))$ where
$$V_i(q) = (q_{i-1} - q_i)(\mathbf{p}_i - \mathbf{x}_c) + 2\big(q_i(\mathbf{p}_{i+1} - \mathbf{x}_c) - q_{i-1}(\mathbf{p}_{i-1} - \mathbf{x}_c)\big)$$
(`reconFormB_zeroFlux_eq` in [`StressReconstructionWellPosedness.lean`](Papers/arxiv_2510_13021/StressReconstructionWellPosedness.lean)). On the standard Euclidean regular hexagon Voronoi cell `regHexagon := Polygon.regular 6 0 1 0` centered at $\mathbf{x}_c = \mathbf{0}$ (whose vertices satisfy $\mathbf{p}_{i+1} + \mathbf{p}_{i-1} = \mathbf{p}_i$ and whose edge midpoints lie on the perpendicular bisectors $\mathbf{x}_{e_i} = \frac{\sqrt{3}}{2}\mathbf{n}_{c,i}$), the nonzero alternating multiplier $q_{\mathrm{alt}}(i) = (-1)^i \in Q$ satisfies $V_i(q_{\mathrm{alt}}) = \mathbf{0}$ for all $i \in \mathrm{Fin}\,6$, so the $6$ skew constraints have rank $5$ (`finrank_range_cellZeroSkewConstraintMap_regHexagon` in [`HexagonReconstruction.lean`](Papers/arxiv_2510_13021/HexagonReconstruction.lean)):
1. **Failure of uniqueness**: Under homogeneous compression $\mathbf{h}_i = -\mathbf{n}_{c,i}$, the pair $(-I_2, c\,q_{\mathrm{alt}})$ solves Eq. (15) for every $c \in \mathbb{R}$ (`regHexagon_homogeneousCompression_infinite_solutions` in [`HexagonReconstruction.lean`](Papers/arxiv_2510_13021/HexagonReconstruction.lean)).
2. **Failure of existence**: Under the alternating shear-compression traction $\mathbf{h}_i = -\mathbf{n}_{c,i} + \varepsilon (-1)^i \mathbf{t}_{c,i}$ ($0 < |\varepsilon| \le s_T$), which is strictly compressive ($\mathbf{h}_i \cdot \mathbf{n}_{c,i} = -1 < 0$), Tresca-admissible ($|\mathbf{h}_i \cdot \mathbf{t}_{c,i}| = |\varepsilon| \le s_T$), force-balanced ($\sum_i |e_i|\mathbf{h}_i = \mathbf{0}$), and torque-balanced around $\mathbf{0}$ ($\sum_i \omega(\mathbf{x}_{e_i}, |e_i|\mathbf{h}_i) = 0$), any lift $\sigma_D \in \mathfrak{V}_D$ has $b(\sigma_D, q_{\mathrm{alt}}) = -\sqrt{3}\,\varepsilon \neq 0$, so Eq. (15) admits **no solution** $(\sigma, p) \in \mathfrak{V}_D \times Q$ (`regHexagon_balancedTresca_no_solution` in [`HexagonReconstruction.lean`](Papers/arxiv_2510_13021/HexagonReconstruction.lean)).

### Sharp Repaired Statements
In [`StressReconstructionWellPosedness.lean`](Papers/arxiv_2510_13021/StressReconstructionWellPosedness.lean) and [`HexagonReconstruction.lean`](Papers/arxiv_2510_13021/HexagonReconstruction.lean):
- **Unconditional stress uniqueness**: `reconstructionSolution_stress_unique` proves that on *every* strictly positively convex $n$-gon ($n \ge 3$) — including the regular hexagon — the stress field $\sigma \in \mathfrak{V}_D$ is uniquely determined whenever a solution $(\sigma, p)$ exists.
- **Exact inf-sup characterization**: `existsUnique_isReconstructionSolution_iff` and `isInfSupNondegenerate_iff_exists_pos_infSup` prove that Eq. (15) admits a unique solution $(\sigma, p)$ for every boundary traction datum if and only if `IsInfSupNondegenerate` holds ($\ker(B^T) = \{0\}$, equivalently positive discrete LBB constant $\beta > 0$).
- **Unconditional well-posedness for odd $n$, quadrilaterals ($n = 4$), and generic hexagons (Figure 4)**: `existsUnique_isReconstructionSolution_of_odd_or_four` proves unique solvability for **every** strictly positively convex polygon with `Odd n ∨ n = 4` and **every** interior center $\mathbf{x}_c \in \mathrm{int}(c)$ (covering all triangular, quadrilateral, pentagonal, heptagonal, etc. cells, and in particular `twoCellSquareMesh` and `fourCellSquareMesh`), and `existsUnique_isReconstructionSolution_fig4Hexagon` proves unique solvability on Figure 4's asymmetric hexagon `fig4Hexagon`.
