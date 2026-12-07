# `arxiv-2503.20938`: *ConicCurv: A curvature estimation algorithm for planar polygons*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of R. Díaz Fuentes, J. Estrada Sarlabous, and V. Hernández Mederos, *ConicCurv: A curvature estimation algorithm for planar polygons* (`arXiv:2503.20938v1`, submitted 2025-03-26).

## Source & Attribution

- **Title**: *ConicCurv: A curvature estimation algorithm for planar polygons*
- **Author(s)**: R. Díaz Fuentes, J. Estrada Sarlabous, V. Hernández Mederos
- **Copyright**: Copyright © 2025 R. Díaz Fuentes, J. Estrada Sarlabous, V. Hernández Mederos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.20938 (`arXiv:2503.20938v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all formalizable mathematical definitions, constructions, intermediate lemmas, propositions, theorems, and algorithmic invariance/convergence properties in **Sections 2–4 and 6–7** of `main.tex` (`arXiv:2503.20938v1`), proved with zero `sorry`s strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2503_20938`.

- **Empirical experiments (Section 5, `sec:num_ex`)**: Section 5 presents numerical comparisons, condition-number plots, and error tables evaluated on benchmark curves using MATLAB/floating-point experiments, containing no mathematical theorems or proofs; those empirical plots and tables lie outside the formalization scope.
- **Statement discrepancies & counterexamples**: Four statement/algorithm discrepancies identified during formalization (Pascal's theorem `theo:Pascal2`, Algorithm 3 line 458, Section 4 Eq. (4.1) and Theorem 4.1 regularity/nonvanishing-curvature/7-point-symmetry hypotheses, and Algorithm 4 `alg:AlgEnergy` loop indexing) are documented with repaired theorems and compiling Lean counterexamples in [Formalization Notes](#formalization-notes).

## Canonical Carriers & Module Overview

All statements are formulated on shared `Mathlib` and `PaperLib` carriers rather than bespoke local types:
- Planar curves and differential geometry (`EuclideanSpace ℝ (Fin 2)`, `EuclideanGeometry.planarRot`, `EuclideanGeometry.rot90`, `EuclideanGeometry.planarCross`, `EuclideanGeometry.planarUnitTangent`, `EuclideanGeometry.planarUnitNormal`, `EuclideanGeometry.planarSignedCurvature`, `EuclideanGeometry.planarCurvature` from `PaperLib.Geometry.Euclidean.PlanarCurve`).
- Projective conics and Pascal's theorem (`EuclideanGeometry.IsOnConic`, `EuclideanGeometry.IsTangentToConic`, `EuclideanGeometry.affineToProj`, `EuclideanGeometry.veronese`, `EuclideanGeometry.pascal_theorem` from `PaperLib.Geometry.Euclidean.ProjectiveConic`).
- Polygons and least squares (`Polygon`, `Polygon.signedArea`, `Polygon.orientedTriangleArea`, `Polygon.hull` from `PaperLib.Geometry.Polygon`, and `Matrix.tikhonovObjective` / `Matrix.tikhonovMatrix` from `PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares`).
- Taylor remainders and interval integrals (`Mathlib.Analysis.Calculus.Taylor`, `Mathlib.MeasureTheory.Integral.IntervalIntegral`).

### Modules (`Papers.arxiv_2503_20938`)

| Module | Paper sections | Key declarations |
| :--- | :--- | :--- |
| [`Basic.lean`](Papers/arxiv_2503_20938/Basic.lean) | Sections 2.1 & 3 | `signedAreaCW` ($SA(2)$/$SE(2)$ invariance), `projLine`, `dehomog`, `NoThreeCollinear`, `InGeneralPosition`, `pascal2_source_counterexample`, `pascal2_repaired`, `pascal2_remark_projective`, `abfhTangentLine`, `abfhTangentLine_isTangentToConic_of_isOnConic`, closed/open polygon tangents |
| [`ConvexSplit.lean`](Papers/arxiv_2503_20938/ConvexSplit.lean) | Section 2.2 | `turnIndicator`, `turnSign`, `NoConsecCollinear`, `HasConstantTurnSign`, `inflectionMidpoint`, `acuteBisectorDir`, `maximalSameTurnPrefix`, `splitConvexSubpolygons`, edge coverage, inflection-edge sharing, `SE(2)` equivariance, `sCurveSixPts` |
| [`BezierConic.lean`](Papers/arxiv_2503_20938/BezierConic.lean) | Section 3 | `baryU`, `baryV`, `baryW`, `rationalBezierConic`, `lemma3_1_implicit_conic`, `isOnConic_iff_bezierImplicitEq`, `lemma3_1_curvature_formula`, `conicCurvPointFormula`, `projLineMeet`, `conicCurv`, `conicCurv_planarRot`, `conicCurv_eq_planarSignedCurvature_of_isOnConic`, `conicCurvRightLiteral_eq_neg`, `conicCurvLiteral_unitCircle_counterexample`, `conicCurv_unitCircle_witness` |
| [`OsculatingConic.lean`](Papers/arxiv_2503_20938/OsculatingConic.lean) | Section 4 (setup) | `frenetConicMatrix`, `frenetConicArc`, `frenetLocalCurve`, `frenetOsculatingCurve`, fourth-order contact (`frenetLocalCurve_sub_frenetOsculatingCurve_isBigO_pow_five`) and fifth-order normal expansion (`frenetLocalCurve_sub_frenetOsculatingCurve_coords_isBigO_pow_six`) |
| [`TangentOrder.lean`](Papers/arxiv_2503_20938/TangentOrder.lean) | Section 4, Eq. (4.1) | `parabolicScale`, `abfhTangentLine_parabolicScale`, `abfhTangentLine_parabola`, `projLineUnitTangent`, `abfh_unitTangent_normal_expansion_isBigO`, `abfh_unitTangent_sub_planarUnitTangent_isBigO_pow_four` |
| [`RescaledConicCurv.lean`](Papers/arxiv_2503_20938/RescaledConicCurv.lean) | Section 4 (rescaling) | `rescaledConicCurv`, `conicCurv_parabolicScale_eq_rescaledConicCurv`, `reflectX`, `reverseReflect`, `rescaledConicCurv_reverseReflect`, `rescaledConicCurvDomain`, `contDiffAt_rescaledConicCurv`, `parabolaSample_mem_rescaledConicCurvDomain`, `rescaledConicCurv_parabolaSample` |
| [`ApproximationOrder.lean`](Papers/arxiv_2503_20938/ApproximationOrder.lean) | Section 4, Thm. 4.1 | `fderiv_rescaledConicCurv_odd_eq_zero`, `rescaledConicCurv_frenetOsculatingCurve_eq`, `planarSignedCurvature_sub_conicCurv_isBigO_pow_three` (+ unsigned), `planarSignedCurvature_sub_conicCurv_isBigO_pow_four_of_symm` / `_of_uniformStep` / `_of_uniformArcLength` (+ unsigned) |
| [`ApproximationCounterexamples.lean`](Papers/arxiv_2503_20938/ApproximationCounterexamples.lean) | Section 4 (counterexamples) | `flatQuarticCurve`, `conicCurv_flatQuartic_counterexample`, `quarticPhaseCurve`, `conicCurv_threePointUniformArcLength_counterexample`, `conicCurv_nonConic_uniformArcLength_order_four_witness` |
| [`Applications.lean`](Papers/arxiv_2503_20938/Applications.lean) | Sections 6 & 7 | `tikhonovGenObjective`, `tikhonovObjective`, `existsUnique_tikhonovMinimizer`, `logLogLCurvePoint`, `sampleConicCurv`, `sampleCornerIndex`, `lCurveCornerSample_witness`, `subdivideStep`, `subdivideIter`, `subdivisionStretchEnergy`, `subdivisionBendingEnergy`, `subdivisionElasticaEnergy`, `algEnergy_literal_oob_witness`, `algEnergyBendingRepaired_eq_subdivisionBendingEnergy` |
| [`../arxiv_2503_20938.lean`](Papers/arxiv_2503_20938/) | Umbrella re-export | Re-exports all nine modules above under `Papers.arxiv_2503_20938` |

## Formalization Notes

Statement discrepancies and algorithmic index adjustments observed while formalizing R. Díaz Fuentes, J. Estrada Sarlabous, and V. Hernández Mederos, *ConicCurv: A curvature estimation algorithm for planar polygons* (`arXiv:2503.20938v1`, `main.tex`), together with repaired Lean theorems and compiling counterexamples verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Section 2.1 — Pascal's Theorem Statement (`theo:Pascal2`, `main.tex:189–199`)

- **Statement discrepancy**: `theo:Pascal2` requires only that the six distinct points $P_{i-2}, P_{i-1}, P_i, P_{i+1}, P_{i+2}, P_{i+3}$ lie in general position (no three collinear), omitting the hypothesis that they lie on a conic section; in addition, the display formula pairs opposite sides as
  $$a_i = L_{P_{i-2},P_{i-1}} \wedge L_{P_i,P_{i+1}}, \quad b_i = L_{P_{i-1},P_i} \wedge L_{P_{i+1},P_{i+2}}, \quad c_i = L_{P_i,P_{i+1}} \wedge L_{P_{i-2},P_{i+2}},$$
  which uses only five points and omits $P_{i+3}$ (compared with the hexagon pairings in Fig. 1 (`fig:pascal`, `main.tex:153–164`) and the 5-point ABFH degenerate case in Fig. 2).
- **Counterexample (`Basic.lean`)**: `pascal2_source_counterexample` exhibits the six points $P_k = (x_k, x_k^2)$ with $x = (-2, -1, 0, 1, 2, 3)$ on the parabola $y = x^2$. Even with conic incidence satisfied and `InGeneralPosition P`, the literal pairing yields $\det [a_i, b_i, c_i] \neq 0$.
- **Repaired formalization (`Basic.lean`)**: `pascal2_repaired` and `pascal2_repaired_collinear` add conic incidence on a nonsingular symmetric conic $M$ and pair opposite sides of the hexagon $(P_{i-2}, P_{i-1}, P_i, P_{i+1}, P_{i+2}, P_{i+3})$ as $a_i = L_{P_0,P_1} \wedge L_{P_3,P_4}$, $b_i = L_{P_1,P_2} \wedge L_{P_4,P_5}$, and $c_i = L_{P_2,P_3} \wedge L_{P_5,P_0}$, proved via `EuclideanGeometry.pascal_theorem`; `pascal2_remark_projective` and `pascal2_remark_dehomog` recover $c_i = L_{P_5,P_0} \wedge L_{a_i,b_i}$.

### 2. Section 3 — Right Interpolating Conic Orientation in Algorithm 3 (`alg:AlgCurvature`, `main.tex:458`)

- **Statement discrepancy**: In Algorithm 3 (`alg:AlgCurvature`), line 454 computes the left interpolating conic curvature using $A[P_{j-1} Q_{j-1} P_j]$, whereas line 458 writes
  $$\kappa_r(P_j) = 4 \frac{A[P_j P_{j+1} Q_j]\, A[P_{j-1} P_{j+1} Q_j]\, A[P_{j-1} P_j Q_j]}{A[P_{j-1} P_j P_{j+1}]^2 \,\lVert Q_j - P_j\rVert^3},$$
  reversing the last two vertices in $A[P_{j-1} P_j Q_j]$ relative to Lemma 3.1 (`ecuacion2`, `main.tex:382`) instantiated at $(P_i, P_j, P_k) = (P_j, P_{j-1}, P_{j+1})$ with $A[P_{j-1} Q_j P_j]$. Because $A[P_{j-1} P_j Q_j] = -A[P_{j-1} Q_j P_j]$, the printed formula negates $\kappa_r(P_j)$, causing $\kappa_l(P_j)$ and $\kappa_r(P_j)$ to cancel on circular arcs. (In the surrounding prose at `main.tex:433`, the corresponding factor for $\mathbf{c}_{i-1,r}$ is also written $A[P_{i+1} Q_i P_i]$, which matches Lemma 3.1 when taking $P_k = P_{i-1}, P_j = P_{i+1}$, whereas line 458 uses $P_j = P_{j-1}, P_k = P_{j+1}$ with reversed $A[P_{j-1} P_j Q_j]$.)
- **Counterexample (`BezierConic.lean`)**: `conicCurvRightLiteral_eq_neg` proves `conicCurvRightLiteral = -conicCurvRightGivenTangents`, and `conicCurvLiteral_unitCircle_counterexample` proves that on seven rational points of the unit circle (`unitCircleSample`, where exact signed curvature is $1$), the literal Algorithm 3 formula evaluates to $0$.
- **Repaired formalization (`BezierConic.lean`)**: `conicCurvRightGivenTangents` and `conicCurv` use $A[P_{j-1} Q_j P_j]$; `conicCurv_eq_planarSignedCurvature_of_isOnConic` establishes exact curvature reproduction on arbitrary nonsingular symmetric conics, instantiated on `unitCircleSample` in `conicCurv_unitCircle_witness` (`= 1`).

### 3. Section 4 — Regularity, Nonvanishing Curvature, and 7-Point Symmetry in Eq. (4.1) and Theorem 4.1 (`sec:apporder`, `main.tex:542–655`)

- **Statement discrepancies**:
  1. **Differentiability order ($C^3$ vs. $C^5$/$C^6$)**: Theorem 4.1 (`main.tex:553–562`) assumes only $C^3$-differentiability near $P_i$, while Eq. (4.1) (`main.tex:546–552`) states an $O(h^4)$ ABFH tangent error and the proof compares fifth-point osculating conics. Matching derivatives through order $4$ between the curve and its osculating conic requires $C^5$ regularity (yielding $O(h^4)$ ABFH tangent error and $O(h^3)$ curvature error), and identifying the leading $O(h^3)$ error term in the `ConicCurv` estimator requires $C^6$ regularity.
  2. **Nonvanishing curvature ($\kappa(P_i) \neq 0$)**: Neither Eq. (4.1) nor Theorem 4.1 excludes inflection/flat points where $\kappa(P_i) = 0$. At a flat point, the quadratic parabola scaling breaks down and $O(h^3)$ convergence can fail even for $C^\infty$ strictly convex regular curves.
  3. **Quasi-uniform separation and 7-point vs. 3-point uniform arc-length symmetry**: Both Eq. (4.1) and Theorem 4.1 implicitly require quasi-uniform separation of consecutive sample parameters across the 5-point/7-point window ($c_{\min} h \le s_j - s_i$ and $\lvert s_k - s_i \rvert \le C_{\max} h$). Moreover, Theorem 4.1 (`main.tex:558–561, 651–654`) states that uniform arc-length distribution of only the three middle points $(P_{i-1}, P_i, P_{i+1})$ improves the convergence order to $O(h^4)$. Because `ConicCurv` computes the three ABFH tangents $r_{i-1}, r_i, r_{i+1}$ from the outer seven points $(P_{i-3}, \dots, P_{i+3})$, asymmetry in $(P_{i-3}, P_{i-2}, P_{i+2}, P_{i+3})$ leaves an asymmetric $O(h^4)$ perturbation on the ABFH tangents and therefore an $O(h^3)$ bias in $\widetilde{\kappa}(P_i)$. (In the proof text at `main.tex:625–626`, $2 s_i O(h^4)$ and $s_i^2 O(h^4)$ also have index $s_i$ instead of $s_{i-1}$ since line 573 sets $s_i = 0$.)
- **Counterexamples (`ApproximationCounterexamples.lean`)**:
  - `conicCurv_flatQuartic_counterexample`: on the $C^\infty$ regular curve $\gamma(s) = (s, s^4)$ (`flatQuarticCurve`) with $\gamma'(0) = (1, 0)$ and $\kappa(0) = 0$, every uniform 7-point sample $s_k = (k - 3)h$ ($h > 0$) satisfies `NoThreeCollinear` and `HasConstantTurnSign`, yet `conicCurv` evaluates to $(380 / 273) h^2$, so neither signed nor unsigned curvature error is $O(h^3)$.
  - `conicCurv_threePointUniformArcLength_counterexample`: on the $C^\infty$ unit-speed curve `quarticPhaseCurve` ($\gamma'(s) = (\cos(s + s^4), \sin(s + s^4))$, $\lVert \gamma'(s)\rVert = 1$, $\kappa(0) = 1 > 0$) sampled at the quasi-uniform stencil $s_k = \tau_k h$ with $\tau = (-3, -2, -1, 0, 1, 3, 5)$—where the middle three points $P_{i-1} = \gamma(-h), P_i = \gamma(0), P_{i+1} = \gamma(h)$ have exact equal arc lengths $h$—the curvature error satisfies $(\kappa(0) - \widetilde{\kappa}(P_i)) / h^3 \to -6/5 \neq 0$ as $h \to 0^+$, so $O(h^4)$ fails for both signed and unsigned curvature.
- **Repaired formalization (`TangentOrder.lean`, `ApproximationOrder.lean`, `ApproximationCounterexamples.lean`)**:
  - `abfh_unitTangent_normal_expansion_isBigO` and `abfh_unitTangent_sub_planarUnitTangent_isBigO_pow_four` prove Eq. (4.1) under `ContDiffAt ℝ 5 γ s₀`, `deriv γ s₀ ≠ 0`, `planarSignedCurvature γ s₀ ≠ 0`, and quasi-uniform 5-point separation.
  - `planarSignedCurvature_sub_conicCurv_isBigO_pow_three` and `planarCurvature_sub_abs_conicCurv_isBigO_pow_three` prove $O(h^3)$ convergence under `ContDiffAt ℝ 5 γ s₀`, `deriv γ s₀ ≠ 0`, `planarSignedCurvature γ s₀ ≠ 0`, and quasi-uniform 7-point separation.
  - `planarSignedCurvature_sub_conicCurv_isBigO_pow_four_of_symm`, `..._of_uniformStep`, and `..._of_uniformArcLength` (with unsigned counterparts) prove $O(h^4)$ convergence under `ContDiffAt ℝ 6 γ s₀`, `deriv γ s₀ ≠ 0`, `planarSignedCurvature γ s₀ ≠ 0`, and asymptotic 7-point symmetry—in particular for monotone 7-point uniform arc-length sampling—while `conicCurv_nonConic_uniformArcLength_order_four_witness` confirms that `quarticPhaseCurve` does not lie locally on any nonsingular symmetric conic near $0$ yet attains $O(h^4)$ convergence under symmetric uniform arc-length sampling.

### 4. Section 7 — Loop Indexing in Algorithm 4 (`alg:AlgEnergy`, `main.tex:2005–2008`)

- **Statement discrepancy**: After refining $\{P_{i-1}, P_i, P_{i+1}\}$ to level $j^* = j + 2$, `alg:AlgEnergy` (lines 2005–2008) sums over $h = 1, \dots, 2^{j^*-1} - 1$ and sets
  $$\delta_h^{j^*-2} = \sum_{r=4(h-1)}^{4h-1} \Delta_{2^{j^*}(i-1)+2r}^{j^*}, \qquad m = 2^{j^*}(i-1) + 2h,$$
  applying Algorithm 3 (`alg:AlgCurvature`) to $(P^{j^*}_{m-3}, \dots, P^{j^*}_{m+3})$. Compared with the text definition $\widetilde{E}_j$ at `main.tex:1979–1986` (where $m = 2^{j+2}(i-1) + 8r + 4$ for $r = 0, \dots, 2^{j-1}-1$):
  1. When $h = 1$ ($j^* \ge 2$), $m - 3 = 2^{j^*}(i-1) - 1$ underflows below the refined arc start index $2^{j^*}(i-1)$.
  2. When $h = 2^{j^*-1} - 1$ ($j^* \ge 3$), the upper subchord endpoint $2^{j^*}(i-1) + 2(4h - 1) + 2 = 2^{j^*}(i+1) + 2^{j^*} \cdot 2 - 8$ overflows past the refined arc end index $2^{j^*}(i+1)$ (and $h$ runs over $2^{j+1} - 1$ terms instead of $2^{j-1}$).
- **Counterexample (`Applications.lean`)**: `algEnergy_literal_oob_witness` verifies the out-of-bounds indices for any `j^* ≥ 3` (`m - 3 < 2^{j^*}(i-1)` at `h = 1`, and the subchord upper index exceeds the length of `subdivideIter F j^* [P₀, P₁, P₂]` at `h = 2^{j^*-1} - 1`).
- **Repaired formalization (`Applications.lean`)**: `algEnergyBendingRepaired` indexes by $r = 0, \dots, 2^{j-1} - 1$ at $j^* = j + 2$ with center $m = 8r + 4$ and dyadic chord $\lVert P^{j+2}_{8r+8} - P^{j+2}_{8r}\rVert$; `subdivisionStencil_bounds`, `subdivisionStencil_arc_lt`, and `algEnergyBendingRepaired_eq_subdivisionBendingEnergy` prove all accesses stay in bounds and match `subdivisionBendingEnergy` ($\widetilde{E}_j$) identically.
