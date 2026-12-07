# Artefact Analysis of Multistatic Three-Dimensional SAR Imaging with Two Linear Trajectories

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2503.11323v1`, verified under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero additional axioms or open-conjecture hypotheses.

## Formalization Notes

The notes below record statement-level discrepancies and typographical notes encountered while
formalizing `JMIV.tex` (`arXiv:2503.11323v1`).

### 1. Non-Perpendicular Bistatic Ellipsoid Centre (`JMIV.tex`, Section 4, line 760)

- **Source (`arXiv:2503.11323v1`, `JMIV.tex`, Section 4, lines 757–760)**: For the bistatic
  ellipsoid `\label{Eq2.4}`,
  $$\sqrt{(x_1 - 2 s \cot \beta)^2 + (x_2 - 2 s)^2 + x_3^2} + \sqrt{(x_1 - 2 r)^2 + x_2^2 + x_3^2} = t,$$
  with foci $\gamma_T(s) = (2 s \cot \beta, 2 s, 0)$ and $\gamma_R(r) = (2 r, 0, 0)$, the inline
  prose on line 760 writes:
  > *"The centre of this ellipsoid is $(s\cos \beta + r, s, 0)$."*
- **Context in source**: Immediately in the next sentence (line 760) and in the coordinate
  translation on lines 767–768 (`x_1 - r - s \cot \beta`), the authors use the true focal midpoint
  $(s \cot \beta + r, s, 0)$, so $(s \cos \beta + r, s, 0)$ is an isolated typographical slip for
  $(s \cot \beta + r, s, 0)$ (the two expressions coincide only when $\cos \beta = 0$ or $s = 0$, or
  trivially when $\sin \beta = 1$).
- **Formalization & counterexample**:
  - `Papers.arxiv_2503_11323.nonPerp_midpoint_foci` and
    `Papers.arxiv_2503_11323.nonPerpEllipsoid_centralSymm_iff_eq_midpoint` prove that any
    non-degenerate ellipsoid `\label{Eq2.4}` (`dist (txTrajectory (Real.cot β) s) (rxTrajectory r) < t`)
    is centrally symmetric about $m$ if and only if $m = (s \cot \beta + r, s, 0)$.
  - `Papers.arxiv_2503_11323.nonPerpEllipsoid_cos_center_counterexample` exhibits a concrete
    instance satisfying all Section 4 assumptions ($\beta = \pi / 4$ with $\cot \beta = 1 > 0$,
    $s = 1$, $r = 0$, $t = 4 > 2\sqrt{2}$, and $x = (2, 0, 0)$ on the ellipsoid) for which central
    inversion $2 m_{\cos} - x$ about $m_{\cos} = (s \cos \beta + r, s, 0) = (\sqrt{2}/2, 1, 0)$
    leaves the ellipsoid.

### 2. Minor Typographical & Sign-Domain Notes (Non-Blocking)

- **Intermediate cross-multiplied display `\label{Eq3.17A}` (`JMIV.tex`, Section 4, lines 833–835,
  `arXiv:2503.11323v1`)**: In the unexpanded intermediate step `\label{Eq3.17A}`, the penultimate
  term on line 833 writes $\cos \theta$ in place of $\cos \theta'$, and line 835 appends a trailing
  `= 0` to an equality of left- and right-hand sides. Both cancel cleanly into the stated simplified
  equation `\label{Eq2.23}` on line 879, which holds verbatim and is proved directly in
  `Papers.arxiv_2503_11323.nonPerp_eq_2_23`.
- **Uniformity over $\delta = \cot \beta \in \mathbb{R}$ (`JMIV.tex`, Section 4, line 747,
  `arXiv:2503.11323v1`)**: Line 747 assumes $\cot \beta > 0$ initially and remarks that adjustments
  are needed when $\cot \beta < 0$ (such as the $\beta = 120^\circ$ simulation in Section 5). Using
  polar coordinates of $(r - s \delta, s)$ (`nonPerp_exists_polar_angle`) and $|\delta|$ in the
  triangle-inequality lower bound (`nonPerpDetDelta_ge_exp`, `nonPerpDetDelta_pos_of_log_le`), all
  Section 4 determinant and mirror-uniqueness theorems hold without modification for every
  $\delta \in \mathbb{R}$ ($\delta > 0$, $\delta = 0$, and $\delta < 0$).

## Source & Attribution

- **Title**: *Artefact Analysis of Multistatic Three-Dimensional SAR Imaging with Two Linear Trajectories*
- **Author(s)**: Daniel Andre, Venky P. Krishnan, Clifford Nolan
- **Copyright**: Copyright © 2025 Daniel Andre, Venky P. Krishnan, Clifford Nolan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.11323 (`arXiv:2503.11323v1`); arXiv math.AP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2503.11323v1`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in this formalization reside inside `namespace Papers.arxiv_2503_11323` and are
proved from first principles under standard Lean axioms on shared `Mathlib`, `TauCeti`, and
`PaperLib` carriers (`EuclideanSpace ℝ (Fin 3)`, `TauCeti.CotangentBundle`,
`Manifold.IsImmersion`, `IsProperMap`, and the prolate spheroidal coordinate theory in
`PaperLib.Geometry.Euclidean.ProlateSpheroidal`):

1. **Acquisition Geometry, Collinear Ring Symmetry, and Oscillatory-Integral Forward Model (§1–§2)**:
   - Squared-slowness reflectivity `reflectivity` ($V(x) = c_0^{-2} - c(x)^{-2}$), horizontal linear
     transmitter and receiver trajectories $\gamma_1(s) = (2 s \delta, 2 s, h)$ and
     $\gamma_2(r) = (2 r, 0, h)$, and explicit proof that collinear trajectories generate a
     continuum circular ring of bistatically indistinguishable scatterers even strictly within the
     open lower half-space (`collinearRing_bistatic_invariance`,
     `collinearRing_distinct_lower_halfSpace`).
   - Open smooth acquisition manifold `acquisitionManifold`, high-frequency Born phase `bornPhase`, oscillatory-integral forward operator `forwardModel`,
     backprojection formal $L^2$ adjoint `adjointModel`, Fubini $L^2$-duality
     (`integral_forwardModel_mul_conj_eq`), and exact Fréchet derivatives with Hörmander phase
     non-degeneracy (`hasDerivAt_bornPhase_omega`, `fderiv_bornPhase_data`,
     `neg_fderiv_bornPhase_space`, `bornPhase_nondegenerate`).
2. **Cotangent Canonical Relations, Bölker Condition, and Kinematic Doppler Surfaces (§2, §4)**:
   - Canonical relation `canonicalRelationOnROI` / `canonicalRelation` on
     `TauCeti.CotangentBundle`, global $(s, r, x, \nu)$ parameterization bijection
     `canonicalParamEquiv`, left and right projections `projLeft` and
     `projRight`, smooth manifold Bölker condition `IsBolkerProjection` (`Manifold.IsImmersion` +
     `Function.Injective` + `IsProperMap`, implying `Topology.IsClosedEmbedding`), diagonal
     reduction `relComp_transpose_self_eq_diag_of_injective_projLeft`, and the exact equivalence
     between $C_U^t \circ C_U$ / $\pi_L$-fibres and the three kinematic and slow-time Doppler
     surface equations `KinematicEquations` (`mem_relComp_canonicalRelationOnROI_iff`,
     `projLeft_canonicalRelationOnROI_eq_iff`). The qualitative citation to Duistermaat–Hörmander
     Fourier Integral Operator composition theory in §2 is modeled directly at this exact cotangent
     canonical-relation and Bölker-projection level.
3. **Perpendicular Trajectories Analysis & Walkaway Small-$\rho$ Sharpness (§3)**:
   - Planar rigid alignment `perpCoordChange` mapping $(\gamma_2(r), \gamma_1(s))$
     to $(\pm D, 0, 0)$ with $D = \sqrt{r^2 + s^2}$, prolate spheroidal reduction to the $3 \times 3$
     homogeneous linear system (`\label{Eq23}`–`\label{Eq35}`, `perpSystemMatrix_mulVec_eq_zero`),
     determinant lower bound `(exp (4*ρ) - 4 * exp (3*ρ) - 1) / (4 * exp (2*ρ))`
     (`perpDetDelta_ge_exp_div`) and strict positivity for $\rho > \ln 6$
     (`perpDetDelta_pos_of_log_six_lt`), mirror-uniqueness theorem
     `perpKinematicEqs_iff_eq_or_reflectZ`, lower-half-space $\pi_L$-injectivity
     `perp_projLeft_injective_on_lowerHalfSpace`, and an explicit lower-half-space walkaway artefact
     construction at $\rho = \ln 2 < \ln 6$ (`perp_walkaway_small_rho_artefact_exists`) demonstrating
     that large-$\rho$ gating is mathematically necessary.
4. **Non-Perpendicular Trajectories, Time Gating, and ROI Aperture Design (§1, §4)**:
   - Analysis for arbitrary non-collinear intersection angle $\beta$ ($\sin \beta \ne 0$,
     $\delta = \cot \beta \in \mathbb{R}$), true ellipsoid midpoint characterization
     `nonPerpEllipsoid_centralSymm_iff_eq_midpoint` together with a counterexample
     `nonPerpEllipsoid_cos_center_counterexample` to the inline prose slip $(s \cos \beta + r, s, 0)$
     on `JMIV.tex:760` (documented in `## Formalization Notes`), prolate spheroidal $3 \times 3$ system
     (`nonPerpSystemMatrix_mulVec_eq_zero`), exact determinant `det_nonPerpSystemMatrix_eq`, uniform
     positivity for $\rho \ge \ln(5 + 8|\delta|)$ over all $\delta \in \mathbb{R}$
     (`nonPerpDetDelta_pos_of_log_le`), coordinate and point mirror uniqueness
     (`nonPerp_coords_eq_of_transformed`, `nonPerpKinematicEqs_iff_eq_or_reflectZ`,
     `nonPerp_kinematicEquationsAt_iff_eq_or_reflectHorizontalPlane`), time-gated $\pi_L$-injectivity
     (`nonPerp_projLeft_injective_on_lowerHalfSpace`), converse ROI aperture and temporal-window
     design (`nonPerp_roi_aperture_design_artefact_free`), and joint non-vacuity across all four
     benchmark angles $\beta \in \{30^\circ, 60^\circ, 90^\circ, 120^\circ\}$
     (`nonPerp_four_angles_joint_nonvacuity`).
5. **Stepped-Frequency Phase History & Bistatic Equivalent Monostatic (BEM) Aperture (§5)**:
   - Multi-scatterer stepped-frequency phase history `phaseHistory`, exact invariance under
     reflection across the transceiver plane $\{x_3 = h\}$ (`phaseHistory_reflectHorizontalPlane`),
     BEM virtual transceiver position `bemPosition` satisfying two-way monostatic-bistatic range and
     phase equality (`two_mul_dist_bemPosition_eq_bistaticRangeAt`,
     `monostaticPhase_bemPosition_eq_phaseHistoryTerm`), strict 3D vertical elevation for scenes
     below the transceiver plane (`bemPosition_two_gt_of_lt`), collapse of vertical aperture extent
     on the transceiver plane (`bemPosition_two_eq_height_on_plane`), and verification of the
     Cranfield simulation geometry (`cranfield_simulation_geometry_properties`). Empirical VNA
     voxel-intensity plots in Figures 3–4 of §5 are numerical illustrations outside deductive scope.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2503_11323/ForwardModel.lean` | §1–§2 trajectories, collinear ring artefacts, Born phase, forward/adjoint oscillatory integrals, Fréchet derivatives, and phase non-degeneracy |
| `Papers/arxiv_2503_11323/CanonicalRelation.lean` | §2 & §4 cotangent canonical relation, global parameterization, `IsBolkerProjection`, and equivalence with `KinematicEquations` |
| `Papers/arxiv_2503_11323/Perpendicular.lean` | §3 perpendicular trajectories, $\rho > \ln 6$ determinant bound, mirror uniqueness, $\pi_L$-injectivity, and small-$\rho$ walkaway artefact witness |
| `Papers/arxiv_2503_11323/NonPerpendicular.lean` | §4 non-perpendicular kinematic equations, midpoint vs. `JMIV.tex:760` formalization note counterexample, planar rigid alignment, and $3 \times 3$ system |
| `Papers/arxiv_2503_11323/TimeGating.lean` | §4 & §1 determinant $\Delta$, uniform $\rho \ge \ln(5 + 8\lvert\delta\rvert)$ positivity, mirror uniqueness, time gating, ROI aperture design, and four-angle non-vacuity |
| `Papers/arxiv_2503_11323/PhaseHistory.lean` | §5 stepped-frequency phase history, transceiver-plane mirror invariance, BEM virtual aperture geometry, and Cranfield simulation parameters |
| `Papers/arxiv_2503_11323.lean` | Top-level umbrella re-exporting all modules for `arXiv:2503.11323v1` |
