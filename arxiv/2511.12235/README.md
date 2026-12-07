# Computation of a Consistent System Matrix for Cone-beam Computed Tomography

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Josef Simbrunner, Clemens Krenn, Martin Zach, and Andreas Habring,
*Computation of a Consistent System Matrix for Cone-beam Computed Tomography* (`arXiv:2511.12235v1`).

All declarations live strictly inside `namespace Papers.arxiv_2511_12235` and are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Computation of a Consistent System Matrix for Cone-beam Computed Tomography*
- **Author(s)**: Josef Simbrunner, Clemens Krenn, Martin Zach, Andreas Habring
- **Copyright**: Copyright © 2025 Josef Simbrunner, Clemens Krenn, Martin Zach, Andreas Habring (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.12235 (`arXiv:2511.12235v1`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers every analytical definition, geometric identity, measure-theoretic area
and volume formula, 2D forward-projection algorithm, and variational reconstruction theorem
compiled in `tmi.tex` (`arXiv:2511.12235v1`):

- **Section I (Introduction)**: 2D planar line parameterization and X-ray transform (Eq. (1),
  bridged to `TauCeti.parallelXRayProj`), Beer–Lambert ODE solution, finite-width strip detector
  model (Eq. (2)) and Fubini equivalence to 2D Lebesgue integration, piecewise-constant voxel
  discretization (Eqs. (3)–(4)), exact system-matrix consistency (`IsConsistentSystemMatrix`),
  exact beam-volume consistency, and inconsistency of line-based integration on finite-width strips.
- **Section III.A & Appendix A.1 (Notation, Setup, and Fundamental Relations)**: 3D/2D gantry
  rotation around the `z`-axis (Eq. (5)), point source and flat-panel detector coordinates,
  parametric rays, detector angles `β_{m_y}` and horizontal lengths `L_m`, all trajectory
  coordinate relations (Appendix A.1), orthorhombic voxels (Eqs. (6)–(13)) with exact Lebesgue
  volumes, and vertex-angle trigonometric identities (Appendix A.1).
- **Section III.B & Algorithm 1 (Two-Dimensional Case)**: Quarter-turn WLOG reduction to
  `max(γ₁, γ₂) ≤ min(γ₃, γ₄)`, relevant detector index bounds (Eq. (14)), triangle intersection
  points (Eqs. (15)–(16)) and relative area `A₃` (Eq. (17)), trapezoid relative area `A₄`
  (Eqs. (18)–(19)), exact 2D Lebesgue measure equality for triangle and trapezoid sectors, sorted
  vertex angles `Γ₁ ≤ Γ₂ ≤ Γ₃ ≤ Γ₄`, three-zone partition of unity, matrix sweep (Eq. (20)), and
  exact consistency of Algorithm 1 with 2D cone-beam area projections.
- **Section III.C & Appendices A.2–A.3 (Three-Dimensional Case)**: Detector-row `m_z` bounds
  (Eqs. (21)–(22)), slanted detector-row planes, dimensionless height factors `g`, `f`, `g_g`, `h`
  (Eqs. (28), (30)–(31), Appendix A.3), tetrahedron points (Eqs. (23)–(25)) and exact 3D Lebesgue
  volume (Eqs. (26)–(27), (29)), difference of tetrahedra (Eq. (32)), prismatoid volume derivation
  (Eq. (33), Appendix A.2), chopped-prism volume derivation (Appendix A.3), unified 16-case
  trapezoid (Eq. (34)) and 8-case triangle (Section III.C) relative volume formulas proved equal to
  exact 3D Lebesgue measure via double Fundamental Theorem of Calculus, vertical slab subtraction
  (`volResTrapezoid3D`, `volResTriangle3D`), vertical upper/lower/middle decomposition in Section
  III.C, rigorous `φ → 0` singularity limits (`Filter.Tendsto`), and concrete non-degenerate
  orthorhombic (`a = 2, b = 3, c = 5`) witnesses. As noted in Section III.C of the preprint itself,
  the manuscript restricts its 3D analytical derivations to these representative sub-voxel families
  and defers the remaining enumeration cases to external code.
- **Section IV (Numerical Experiments — Variational Framework)**: Tikhonov-regularized CT
  least-squares objective (Section IV), exact matrix-transpose adjointness (zero adjoint mismatch),
  existence and uniqueness of the global minimizer, spectral-norm scaling, Nesterov accelerated
  gradient (`NAG`) convergence (bridged to `TauCeti.fistaX` / `TauCeti.nesterovWeight`),
  finite-step termination under the `‖∇F(u_k)‖² < 10⁻⁹` criterion, and a concrete non-vacuity
  witness. The empirical checkerboard/walnut reconstructions, runtime plots, and external CUDA
  implementation in Section IV are experimental evaluations and software artifacts rather than
  mathematical theorems.

Four minor repairable source discrepancies in compiled equations of `arXiv:2511.12235v1` (with
compiling Lean counterexamples and sharp repairs), together with two clarifying formalization
notes for Appendix A.1 and Section III.C, are documented in
[Formalization Notes](#formalization-notes).

## Module Map

| Module | Paper Section | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv_2511_12235.lean` | Umbrella | Re-exports all 8 submodules of `Papers.arxiv_2511_12235`. |
| `Papers/arxiv_2511_12235/XRayConsistency.lean` | Section I | `xrayTransform`, `xrayTransform_eq_parallelXRayProj`, `neg_log_div_eq_xrayTransform`, `stripDetectorModel_eq_setIntegral_add`, `IsConsistentSystemMatrix`, `beamVolumeProj_voxelField_eq_mulVec_iff`, `not_consistent_lineBased_strip2D`. |
| `Papers/arxiv_2511_12235/RayGeometry.lean` | Section III.A, Appendix A.1 | `rotZ3D`, `detectorRay3D`, `detectorAngle`, `trajectoryPoint3D`, `trajectoryPoint3D_z_eq_plane`, `voxel3D`, `voxel2D`, `pointTopAngle`, `vertexAngle`, `cos_mul_sub_nx_succ_eq_vertexAngle`. |
| `Papers/arxiv_2511_12235/AreaFactors2D.lean` | Section III.B | `exists_quarterTurn_wlog_vertexAngles`, `detectorCorner_strict_range_iff`, `detectorElement_overlap_iff`, `areaRelTriangle2D`, `areaRelTriangle2D_eq_edge_formula`, `areaRelTrapezoid2D`, `areaRelTrapezoid2D_eq_segment_avg`, `errata_relevantDetectors2D_boundary_counterexample`, `errata_trapezoid_tildeN_counterexample`. |
| `Papers/arxiv_2511_12235/AreaFactors2DMeasure.lean` | Section III.B, Algorithm 1 | `sortedVertexAngles`, `voxelSectorAreaRel2D`, `volume_real_voxel2D_inter_sector_eq_areaRelTriangle2D`, `volume_real_voxel2D_inter_trap_eq_areaRelTrapezoid2D`, `partition_of_unity_2D`, `procedure2DWeights_eq_sector_area`, `algoForwardProj2D`, `beamVolumeProj_eq_algoForwardProj2D`. |
| `Papers/arxiv_2511_12235/TopViewTrapezoid3D.lean` | Section III.C, Appendix A.2 | `tanAlpha`, `planeZ`, `gFactor`, `fFactor`, `gFactor_sub_fFactor`, `detectorRowRelBounds`, `detectorRowRelBounds_frontEdge`, `pyramidP`, `pyramidQ`, `pyramidV`, `volume_real_tetrahedronTop3D`, `diffTetrahedra_vol_eq`, `prismatoid_vol_eq`. |
| `Papers/arxiv_2511_12235/TopViewTrapezoid3DVolume.lean` | Section III.C | `volRelTrapezoid3D`, `volume_real_trapSubvoxelUpper_div`, `volume_real_trapSubvoxelLower_div_of_pos`, `volume_real_trapSubvoxelLower_div_of_neg`, `volResTrapezoid3D`, `volume_real_trapSubvoxelSlab_div`, `fig4_vertical_decomposition_rel`, `tendsto_volRelTrapezoid3D_zero`, `orthorhombic_trapezoid3D_witness`. |
| `Papers/arxiv_2511_12235/TopViewTriangle3D.lean` | Section III.C, Appendix A.3 | `gVertexFactor`, `hFactor`, `gFactor_hFactor_linear_comb`, `choppedPrismVol_eq`, `choppedPrismVol_eq_volume_real`, `volRelTriangle3D`, `volume_real_triSubvoxelUpper_div`, `volume_real_triSubvoxelSlab_div`, `tendsto_volRelTriangle3D_zero`, `orthorhombic_triangle3D_witness`, `errata_hFactor_ny_a_counterexample`, `errata_choppedPrism_missing_sixth_counterexample`. |
| `Papers/arxiv_2511_12235/TikhonovReconstruction.lean` | Section IV | `tikhonovCTLinearOp`, `adjoint_tikhonovCTLinearOp`, `tikhonovCTObj`, `existsUnique_isMin_tikhonovCTObj`, `spectralNormalizeMatrix`, `nagIterates`, `tikhonovCTObj_nagIterates_sub_le`, `exists_nagIterates_stopping_one_e_neg_nine`, `exists_nontrivial_tikhonovCT_nag_witness`. |

## Formalization Notes

This section records four minor mathematical discrepancies found in compiled equations of
Josef Simbrunner, Clemens Krenn, Martin Zach, and Andreas Habring, *Computation of a Consistent
System Matrix for Cone-beam Computed Tomography* (`arXiv:2511.12235v1`, `tmi.tex`), together with
two clarifying notes on Appendix A.1 and Section III.C. Each discrepancy is locally repairable
without affecting the validity of the paper's main geometric or consistency results; for each
discrepancy we provide a verified counterexample and the corresponding sharp repaired theorem in
Lean 4 under standard Lean axioms.

---

### 1. Boundary Offset in the 2D Relevant-Detector Range (Section III.B, Eq. (14))

- **Source location**: Section III.B, Eq. (14) (`arXiv:2511.12235v1`).
- **Printed statement**: The index $\mathbf{m}$ of any detector element intersecting the cone
  spanned by the source and the voxel satisfies
  $$
    \tan\!\bigl(\min(\gamma_{\mathbf{n},1,\varphi}, \gamma_{\mathbf{n},2,\varphi})\bigr)\frac{s+d}{d_y}
    < \mathbf{m}
    < \tan\!\bigl(\max(\gamma_{\mathbf{n},3,\varphi}, \gamma_{\mathbf{n},4,\varphi})\bigr)\frac{s+d}{d_y}.
  $$
- **Discrepancy**: Detector element $\mathbf{m}$ spans the angular sector
  $[\beta_{\mathbf{m}}, \beta_{\mathbf{m}+1})$. The printed strict inequalities characterize
  interior detector *corners* $\beta_{\mathbf{m}}$ strictly inside
  $(\min(\gamma_{\mathbf{n},1,\varphi}, \gamma_{\mathbf{n},2,\varphi}),
  \max(\gamma_{\mathbf{n},3,\varphi}, \gamma_{\mathbf{n},4,\varphi}))$, rather than all
  intersecting detector *elements*. The leftmost intersecting detector element has
  $\beta_{\mathbf{m}} \le \min(\gamma_{\mathbf{n},1,\varphi}, \gamma_{\mathbf{n},2,\varphi}) < \beta_{\mathbf{m}+1}$
  (as in the paper's own example $\mathbf{m} = -4$ in Section III.B, Eq. (20)) and therefore
  violates the printed lower bound.
- **Formalized counterexample**:
  `Papers.arxiv_2511_12235.errata_relevantDetectors2D_boundary_counterexample` in
  `Papers/arxiv_2511_12235/AreaFactors2D.lean` (with $s = 4$, $d = 3$, $d_y = 1$, $a = b = 1$,
  $\varphi = 0$, pixel $\mathbf{n} = (0, 1)$, and detector element $\mathbf{m} = 1$: the voxel
  lies in the source half-plane and satisfies the WLOG angle ordering, the intersection has
  strictly positive 2D Lebesgue measure, yet
  $\tan(\min(\gamma_1, \gamma_2))(s+d)/d_y = 7/4 > 1 = \mathbf{m}$).
- **Repaired theorem**:
  `Papers.arxiv_2511_12235.detectorElement_overlap_iff` shifts the lower bound by $-1$
  ($\tan(\min(\gamma_1, \gamma_2))(s+d)/d_y - 1 < \mathbf{m} < \tan(\max(\gamma_3, \gamma_4))(s+d)/d_y$),
  while `Papers.arxiv_2511_12235.detectorCorner_strict_range_iff` formalizes the printed strict
  bounds as the exact characterization of interior detector corners.

---

### 2. Neighbor Index $\tilde{\mathbf{n}}$ in the 2D Trapezoid Area Formula (Section III.B, Eq. (18))

- **Source location**: Section III.B (`Trapezoid`), Eq. (18) (`arXiv:2511.12235v1`).
- **Printed statement**: The intersection points of the two rays with the opposite vertical voxel
  sides are denoted $P_{\mathbf{m},\mathbf{n},\varphi,x}$, $P_{\mathbf{m}+1,\mathbf{n},\varphi,x}$,
  $P_{\mathbf{m},\tilde{\mathbf{n}},\varphi,x}$, and $P_{\mathbf{m}+1,\tilde{\mathbf{n}},\varphi,x}$
  with $\tilde{\mathbf{n}} = \mathbf{n} + (0, 1)$, and the trapezoid area is written as
  $\frac{a}{2}(|P_{\mathbf{m},\mathbf{n},\varphi,x} P_{\mathbf{m}+1,\mathbf{n},\varphi,x}| +
  |P_{\mathbf{m},\tilde{\mathbf{n}},\varphi,x} P_{\mathbf{m}+1,\tilde{\mathbf{n}},\varphi,x}|)$.
- **Discrepancy**: Because $P_{\mathbf{m},\mathbf{n},\varphi,x}$ (Eq. (15)) depends only
  on $\mathbf{n}_x$ through the vertical line $x = (\mathbf{n}_x + 1)a$, shifting by $(0, 1)$
  leaves $\mathbf{n}_x$ unchanged, so
  $P_{\mathbf{m},\tilde{\mathbf{n}},\varphi,x} = P_{\mathbf{m},\mathbf{n},\varphi,x}$. The
  resulting formula evaluates to $a |P_{\mathbf{m},\mathbf{n},\varphi,x} P_{\mathbf{m}+1,\mathbf{n},\varphi,x}|$
  instead of matching the relative trapezoid area $A_4(\varphi, \mathbf{n}_x, \beta_{\mathbf{m}}, \beta_{\mathbf{m}+1})$
  in Eq. (19). The opposing vertical side $x = \mathbf{n}_x a$ requires
  $\tilde{\mathbf{n}} = \mathbf{n} - (1, 0)$.
- **Formalized counterexample**:
  `Papers.arxiv_2511_12235.errata_trapezoid_tildeN_counterexample` in
  `Papers/arxiv_2511_12235/AreaFactors2D.lean` (with $s = 4$, $d = 4$, $d_y = 1$, $a = b = 1$,
  $\varphi = 0$, pixel $\mathbf{n} = (0, 0)$, $\beta_1 = \beta_0 = 0$, $\beta_2 = \beta_1 = \arctan(1/8)$:
  both rays cross the vertical sides inside $[0, 1]$, the printed $\tilde{\mathbf{n}} = \mathbf{n} + (0, 1)$
  yields $3/8 \neq 7/16 = A_4$, whereas $\tilde{\mathbf{n}} = \mathbf{n} - (1, 0)$ yields $7/16$).
- **Repaired theorem**:
  `Papers.arxiv_2511_12235.areaRelTrapezoid2D_eq_segment_avg` (and the 2D Lebesgue measure
  proof `Papers.arxiv_2511_12235.volume_real_voxel2D_inter_trap_eq_areaRelTrapezoid2D`).

---

### 3. Voxel Side Length Typo in $h_{\mathbf{m}_y}$ (Appendix A.3)

- **Source location**: Appendix A.3 (`arXiv:2511.12235v1`).
- **Printed statement**: The first line of the definition of $h_{\mathbf{m}_y}$ reads
  $$
    h_{\mathbf{m}_y} = \frac{c}{a}\frac{\mathbf{n}_z + 1}{\tan\alpha_{\mathbf{m}_z}}
      - \frac{\cos\beta_{\mathbf{m}_y}}{\sin(\varphi - \beta_{\mathbf{m}_y})}
        \frac{s\sin\varphi - \mathbf{n}_y a}{a}.
  $$
- **Discrepancy**: The numerator writes $\mathbf{n}_y a$ instead of $\mathbf{n}_y b$ (the
  $y$-coordinate of the voxel face $y = \mathbf{n}_y b$). Whenever $a \neq b$ and
  $\mathbf{n}_y \neq 0$, this expression disagrees with the vertex-angle formula on the second
  line and violates the linear combination relation relating $g_{\mathbf{m}_y}$, $h_{\mathbf{m}_y}$,
  and $g_g$ in Appendix A.3.
- **Formalized counterexample**:
  `Papers.arxiv_2511_12235.errata_hFactor_ny_a_counterexample` in
  `Papers/arxiv_2511_12235/TopViewTriangle3D.lean` (on the orthorhombic voxel
  $a = 2$, $b = 3$, $c = 5$, $\mathbf{n} = (0, 1, 0)$, $s = 10$, $d = 5$, $d_z = 3$,
  $\varphi = \pi/4$, $\beta = 0$, $\mathbf{m}_z = 3$).
- **Repaired theorem**:
  `Papers.arxiv_2511_12235.hFactor` (using $\mathbf{n}_y b$), with
  `Papers.arxiv_2511_12235.hFactor_eq_vertexAngle` and
  `Papers.arxiv_2511_12235.gFactor_hFactor_linear_comb`.

---

### 4. Missing Factor $\tfrac{1}{6}$ in the Final Chopped-Prism Volume Formula (Appendix A.3)

- **Source location**: Appendix A.3 (`arXiv:2511.12235v1`).
- **Printed statement**: The concluding equation of Appendix A.3 writes
  $$
    \mathcal{V} = a^3 \left|\frac{\tan\alpha_{\mathbf{m}_z}}{\sin\varphi}\left[
      \frac{\cos(\varphi - \beta_{\mathbf{m}_y})}{\cos\beta_{\mathbf{m}_y}} g_{\mathbf{m}_y}^3
      + \tan\varphi \frac{\sin(\varphi - \beta_{\mathbf{m}_y})}{\cos\beta_{\mathbf{m}_y}} h_{\mathbf{m}_y}^3
      - \frac{1}{\cos\varphi} g_g^3
    \right]\right|.
  $$
- **Discrepancy**: The leading factor $\tfrac{1}{6}$ is omitted, producing $6\times$ the true
  chopped-prism volume from the starting formula in Appendix A.3 and disagreeing by a factor of
  $6$ with the unified top-view triangle relative volume formula in Section III.C (which retains
  $\tfrac{1}{6}$).
- **Formalized counterexample**:
  `Papers.arxiv_2511_12235.errata_choppedPrism_missing_sixth_counterexample` in
  `Papers/arxiv_2511_12235/TopViewTriangle3D.lean` (on the orthorhombic voxel
  $a = 2$, $b = 3$, $c = 5$, $\mathbf{n} = (0, 0, 0)$, $s = 10$, $d = 5$, $d_z = 3$,
  $\varphi = \pi/4$, $\beta = 0$, $\mathbf{m}_z = 2$, showing `choppedPrismVol` equals the exact
  positive 3D Lebesgue volume while `choppedPrismVolPrinted = 6 * choppedPrismVol ≠ choppedPrismVol`).
- **Repaired theorem**:
  `Papers.arxiv_2511_12235.choppedPrismVol_eq` and
  `Papers.arxiv_2511_12235.choppedPrismVol_eq_volume_real` (retaining $\tfrac{1}{6}$).

---

### 5. Clerical Subscript Typo in Vertex-Angle Identity (Appendix A.1)

- **Source location**: Appendix A.1 (`arXiv:2511.12235v1`).
- **Note**: In the trigonometric vertex-angle relations of Appendix A.1, one printed expression
  contains the clerical subscript typo $\gamma_{\mathbf{n},s,\varphi}$ in place of
  $\gamma_{\mathbf{n},2,\varphi}$. The formalization in
  `Papers/arxiv_2511_12235/RayGeometry.lean` (`Papers.arxiv_2511_12235.cos_mul_sub_nx_succ_eq_vertexAngle`
  and companion identities) uses the intended vertex index $2$ and makes the standing source
  half-plane positivity hypotheses explicit.

---

### 6. Upper Half-Space Hypothesis in the General 3D Detector-Row Bounds (Section III.C, Eq. (21))

- **Source location**: Section III.C, Eq. (21) (`arXiv:2511.12235v1`).
- **Note**: In `Papers/arxiv_2511_12235/TopViewTrapezoid3D.lean`, the general 3D detector-row
  bound `Papers.arxiv_2511_12235.detectorRowRelBounds` requires the upper half-space restriction
  $0 \le z_{\min}$ so that the lower bound on $\mathbf{m}_z$ holds without reversing the
  inequality when scaling by $z_{\min}$. By contrast, the front-edge bound
  `Papers.arxiv_2511_12235.detectorRowRelBounds_frontEdge` (Section III.C, Eq. (22)) requires no
  sign assumption on $z$.
