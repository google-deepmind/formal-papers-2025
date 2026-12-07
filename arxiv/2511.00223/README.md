# How Periodic Surfaces Bend Without Stretching (`arXiv:2511.00223v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Hussein Nassar** and **Andrew Weber**, *"How periodic surfaces bend
without stretching"*, `arXiv:2511.00223v1`, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *How periodic surfaces bend without stretching*
- **Authors**: Hussein Nassar and Andrew Weber (Department of Mechanical and Aerospace Engineering,
  University of Missouri, Columbia, MO, USA)
- **Copyright**: *Copyright © 2024 by Hussein NASSAR and Andrew WEBER. Published in the Proceedings
  of the IASS Annual Symposium 2024 with permission.* (Retained verbatim from the supplied LaTeX
  source under the license below.)
- **Source**: https://arxiv.org/abs/2511.00223 (`arXiv:2511.00223v1`, posted 2025-10-31); published
  in *Proceedings of the IASS 2024 Symposium: Redefining the Art of Structural Design* (August
  26–30, 2024, Zurich, Switzerland; Philippe Block, Giulia Boller, Catherine DeWolf, Jacqueline
  Pauli, and Walter Kaufmann, eds.), DOI: `10.3929/ethz-b-000728788`
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/; full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is licensed "as-is" and provided without
  warranties of any kind, as set forth in Section 5 of CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 source files (`Papers/arxiv_2511_00223/*.lean`)
  and companion documentation (`README.md`) are an AI-generated formalization adapted from the
  preprint above, translating its mathematical definitions, theorems, and examples into Lean 4 and
  supplying complete machine-checked proofs (including full $C^2$ and piecewise-$C^2$ proofs of
  Theorem 1, whose proof was left to `[2]` in the symposium paper). No endorsement by, or
  affiliation with, the original authors, ETH Zurich, or the IASS 2024 Symposium is implied.

## Mathematical Scope

All declarations in `Papers.arxiv_2511_00223` are proved in **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with **zero** external `megatheorem` axioms and
**zero** open-conjecture hypotheses:

- **Globally $C^2$ and piecewise-$C^2$ periodic graph surfaces (Sections 1–3)**: Every formal
  definition, theorem, differential-geometric identity, and use case in Sections 1–3 of
  `arXiv:2511.00223v1` is formalized on genuine Euclidean graph immersions
  `TauCeti.graphImmersion f : ℝ² → ℝ³` and 3D displacement fields `dx : ℝ² → ℝ³`. Whereas
  `main.tex` states its main duality result (Theorem 1) without proof (*"Admitted. See [2]"*)
  and sketches a smooth motivation in Section 2, `LinearizedGauss.lean` and `MainTheorem.lean`
  prove Theorem 1 in full for globally $C^2$ doubly periodic height functions and $C^2$
  displacement fields via Darboux rotation potentials and unit-cell integration by parts, and
  `PiecewiseTiling.lean`–`PiecewiseDuality.lean` extend Theorem 1 in full to continuous,
  piecewise-$C^2$ doubly periodic surfaces and deflections over curvilinear periodic tilings
  (`PeriodicTiling`), covering curved-crease shells and piecewise-linear origami tessellations via
  tile-by-tile integration by parts and cancellation along shared periodic creases.
- **Polyhedral Miura-ori tessellations (Sections 2–3, Example 4)**: `MiuraOri.lean`,
  `MiuraOriModes.lean`, `ExplicitModes.lean`, and `UseCases.lean` model the 3D
  four-parallelogram-panel Miura-ori unit cell in `ℝ³` (`rigidStrain12_eq_zero`,
  `inPlanePoissonRatio_eq`, `inPlanePoissonRatio_neg`), realize it as a continuous,
  piecewise-$C^2$ doubly periodic graph surface `miuraOriSurf` over `miuraOriTiling`, construct its
  rigid-folding membrane mode `miuraOriMembraneDisp` and explicit continuous piecewise-$C^2$
  twisting flexure mode `miuraOriTwistingDisp` (`χ₁₁ = 0, χ₂₂ = 0, χ₁₂ = 1`), and derive both
  Miura-ori shearlessness (`rigidStrain12_eq_zero_of_theorem1`) and strictly anticlastic bending +
  out-of-plane Poisson's ratio (`miuraOri_anticlastic_curvature_of_theorem1`) directly from the
  piecewise-$C^2$ Theorem 1 without assuming the duality equation as a hypothesis.
- **Section 4 (*Extensions and limitations*)**: Qualitative prose surveying finite isometric
  deformations, cutouts, and intermediate bending scales in external references, containing no
  formal theorem statements.
- **Statement discrepancies**: Three minor statement discrepancies in `arXiv:2511.00223v1`
  (unit-cell length normalization of effective strains when $L_1 \neq L_2$, the denominator
  exponent in the recalled graph Gaussian curvature formula, and missing horizontal displacement
  components in the doubly corrugated twisting ansatz) are documented with smooth doubly periodic
  counterexamples and sharp repaired statements under `## Formalization Notes` below.

## Formalization Notes

Three minor statement discrepancies encountered while formalizing `main.tex` (`arXiv:2511.00223v1`) are recorded below, together with compiling counterexamples on smooth doubly periodic graph surfaces satisfying all standing assumptions of the paper and the corresponding repaired theorems in Lean 4.

### 1. Unit-Cell Length Normalization of Effective Strains on Non-Square Cells (`L₁ ≠ L₂`)

- **Compiled source location**: `arXiv:2511.00223v1`, `main.tex:118` (Section 1, Definition 3,
  lines 118–130) and `main.tex:141` (Theorem 1, lines 141–145).
- **Description**: For a periodic graph surface $\mathbf{x}(x, y) = (x, y, f(x, y))$ over a
  rectangular unit cell $[0, L_1] \times [0, L_2]$, Definition 3 writes the effective strains as
  the unnormalized inner products
  $$E_{11} \equiv \langle \mathbf{p}_1, \dot{\mathbf{p}}_1 \rangle, \qquad
    E_{22} \equiv \langle \mathbf{p}_2, \dot{\mathbf{p}}_2 \rangle, \qquad
    E_{12} \equiv \frac{\langle \mathbf{p}_1, \dot{\mathbf{p}}_2 \rangle +
      \langle \mathbf{p}_2, \dot{\mathbf{p}}_1 \rangle}{2},$$
  where $\mathbf{p}_1 = \mathbf{x}(L_1, 0) - \mathbf{x}(0, 0) = (L_1, 0, 0)$ and
  $\mathbf{p}_2 = \mathbf{x}(0, L_2) - \mathbf{x}(0, 0) = (0, L_2, 0)$. Because $\|\mathbf{p}_1\|
  = L_1$ and $\|\mathbf{p}_2\| = L_2$, these unnormalized inner products scale as
  $E^{\mathrm{raw}}_{11} = L_1^2 \bar{E}_{11}$, $E^{\mathrm{raw}}_{22} = L_2^2 \bar{E}_{22}$, and
  $E^{\mathrm{raw}}_{12} = L_1 L_2 \bar{E}_{12}$ relative to the dimensionless unit-cell strains
  $$\bar{E}_{11} = \frac{\langle \mathbf{p}_1, \dot{\mathbf{p}}_1 \rangle}{\|\mathbf{p}_1\|^2},
    \qquad
    \bar{E}_{22} = \frac{\langle \mathbf{p}_2, \dot{\mathbf{p}}_2 \rangle}{\|\mathbf{p}_2\|^2},
    \qquad
    \bar{E}_{12} = \frac{\langle \mathbf{p}_1, \dot{\mathbf{p}}_2 \rangle +
      \langle \mathbf{p}_2, \dot{\mathbf{p}}_1 \rangle}{2\,\|\mathbf{p}_1\|\,\|\mathbf{p}_2\|}.$$
  On square unit cells ($L_1 = L_2 = L > 0$), both definitions differ by the common factor $L^2$
  and satisfy $E_{11}\chi_{22} - 2E_{12}\chi_{12} + E_{22}\chi_{11} = 0$. On non-square unit cells
  ($L_1 \neq L_2$), however, the anisotropic factors $(L_1^2, L_2^2, L_1 L_2)$ cause the
  unnormalized sum $E^{\mathrm{raw}}_{11}\chi_{22} - 2E^{\mathrm{raw}}_{12}\chi_{12} +
  E^{\mathrm{raw}}_{22}\chi_{11}$ to be nonzero in general.
- **Lean counterexample**:
  `Papers.arxiv_2511_00223.counterexample_rawEffective_strain_curvature_unequal_periods` in
  `Papers/arxiv_2511_00223/ExplicitModes.lean`. On the smooth $(2\pi, 4\pi)$-periodic surface
  $f(x, y) = \cos(x + y)$ (`obliqueSurf`), `obliqueMembraneDisp` is a smooth effective membrane
  mode and `obliqueFlexureDisp` is a smooth effective flexure mode with curvatures
  $(\chi_{11}, \chi_{22}, \chi_{12}) = (1, 1, 1)$, yet
  $$E^{\mathrm{raw}}_{11}\chi_{22} - 2E^{\mathrm{raw}}_{12}\chi_{12} +
    E^{\mathrm{raw}}_{22}\chi_{11} = (-2\pi^2)(1) - 2(-4\pi^2)(1) + (-8\pi^2)(1) = -2\pi^2 \neq 0.$$
- **Repaired Lean statements**: `Defs.lean` provides both `effectiveStrain{11,22,12}` and
  `rawEffectiveStrain{11,22,12}` (showing their nonvanishing conditions are equivalent for
  $L_1, L_2 > 0$ in `isEffectiveMembraneMode_iff_raw`), and `MainTheorem.lean` proves:
  1. `Papers.arxiv_2511_00223.effective_strain_curvature_orthogonality` (exact orthogonality for
     the normalized dimensionless strains on any cell $L_1, L_2 > 0$),
  2. `Papers.arxiv_2511_00223.rawEffective_strain_curvature_weighted_orthogonality` (the
     period-weighted identity $(E^{\mathrm{raw}}_{11}/L_1^2)\chi_{22} -
     2(E^{\mathrm{raw}}_{12}/(L_1 L_2))\chi_{12} + (E^{\mathrm{raw}}_{22}/L_2^2)\chi_{11} = 0$ for
     all $L_1, L_2 > 0$), and
  3. `Papers.arxiv_2511_00223.rawEffective_strain_curvature_orthogonality_of_eq_periods` (the
     literal unnormalized equation when $L_1 = L_2 = L > 0$).

### 2. Area-Element Exponent in the Gaussian Curvature Formula for Smooth Graphs

- **Compiled source location**: `arXiv:2511.00223v1`, `main.tex:168` (Section 2, line 168).
- **Description**: In motivating the linearized compatibility PDE (`main.tex` lines 171–173),
  line 168 recalls the Gaussian curvature of the graph of a smooth function $f$ as
  $$K_f = \frac{\partial_{xx}f\,\partial_{yy}f - (\partial_{xy}f)^2}
    {\sqrt{1 + (\partial_x f)^2 + (\partial_y f)^2}},$$
  missing the fourth power on the area element $\sqrt{1 + (\partial_x f)^2 + (\partial_y f)^2}$.
  The true Gaussian curvature of $(x, y) \mapsto (x, y, f(x, y))$ has denominator
  $(1 + (\partial_x f)^2 + (\partial_y f)^2)^2$. Because $(1 + |\nabla f|^2)^2 > 0$ everywhere,
  this typographic exponent in the denominator does not affect the linearized vanishing condition
  $\partial_{yy}f\,\partial_{xx}w - 2\partial_{xy}f\,\partial_{xy}w + \partial_{xx}f\,\partial_{yy}w
  = 0$ in line 172.
- **Lean counterexample**: `Papers.arxiv_2511_00223.gaussCurvature_cosCosSurf_ne_sqrt_denom` in
  `Papers/arxiv_2511_00223/ExplicitModes.lean`. For the smooth $(2\pi, 2\pi)$-periodic surface
  $f(x, y) = \cos x + \cos y$ (`cosCosSurf`) at $p = (\pi/4, \pi/4)$, the extrinsic Gaussian
  curvature `ParametricSurface.gaussCurvature (TauCeti.graphImmersion cosCosSurf) p` equals $1/8$,
  whereas the square-root-denominator expression evaluates to $\sqrt{2}/4 \neq 1/8$.
- **Repaired Lean statements**: `MinimalSurface.gaussCurvature_graphImmersion_eq_partials` gives
  the exact $(1 + |\nabla f|^2)^2$ denominator, while
  `Papers.arxiv_2511_00223.hessianCofactorPairing_eq_zero`,
  `Papers.arxiv_2511_00223.hasDerivAt_gaussCurvature_deflection_eq`, and
  `Papers.arxiv_2511_00223.hasDerivAt_gaussCurvature_deflection` in `LinearizedGauss.lean` prove
  both the pointwise cofactor PDE and the vanishing first variation of
  Gaussian curvature along $(x, y, f) + t(u, v, w)$.

### 3. Horizontal Displacement Components in the Doubly Corrugated Twisting Mode

- **Compiled source location**: `arXiv:2511.00223v1`, `main.tex:195` (Section 3, Example 3, line 195).
- **Description**: Example 3 states that any doubly corrugated translation surface
  $(x, y) \mapsto (x, y, f_1(x) + f_2(y))$ *"admits the effective flexure mode
  $(x, y) \mapsto (0, 0, xy)$ with effective curvature $\chi_{12} = 1$."* Here $(0, 0, xy)$ records
  the out-of-plane deflection $w(x, y) = xy$ while leaving the horizontal components $(u, v)$ as
  zero. Under Definition 2 (`main.tex:97`, lines 97–103), setting $u = v = 0$ with $w(x, y) = xy$ gives
  infinitesimal strains $\varepsilon_{11}(x, y) = y f_1'(x)$ and $\varepsilon_{22}(x, y) = x f_2'(y)$,
  which vanish only when $f_1$ and $f_2$ are constant. Pairing $w(x, y) = xy$ with the unique
  compatible horizontal displacements (normalized at the origin) restores exact infinitesimal
  isometry for arbitrary $C^1$ profiles $f_1, f_2$ and preserves the conclusion $E_{12} = 0$.
- **Lean counterexample**:
  `Papers.arxiv_2511_00223.not_isIsometricDeflection_vertical_xy_cosCosSurf` (and
  `Papers.arxiv_2511_00223.infStrain11_vertical_xy_cosCosSurf`) in
  `Papers/arxiv_2511_00223/ExplicitModes.lean`, showing that on the smooth $(2\pi, 2\pi)$-periodic
  doubly corrugated surface $f(x, y) = \cos x + \cos y$, the purely vertical field $(0, 0, xy)$ has
  $\varepsilon_{11}(\pi/2, 1) = -1 \neq 0$ and is therefore not an isometric deflection.
- **Repaired Lean statements**: `Papers.arxiv_2511_00223.twistingFlexureDisp` and
  `Papers.arxiv_2511_00223.isEffectiveFlexureMode_twistingFlexureDisp` in `ExplicitModes.lean`
  construct the full 3D displacement field
  $$u(x, y) = -y f_1(x) + 2\int_0^y f_2(t)\,\mathrm{d}t - y f_2(y), \qquad
    v(x, y) = -x f_2(y) + 2\int_0^x f_1(t)\,\mathrm{d}t - x f_1(x), \qquad
    w(x, y) = xy,$$
  proving it is an exact effective flexure mode with $(\chi_{11}, \chi_{22}, \chi_{12}) = (0, 0, 1)$,
  and `Papers.arxiv_2511_00223.translationGraphFun_effectiveStrain12_eq_zero` in `UseCases.lean`
  deduces $E_{12} = 0$ for every $C^2$ effective membrane mode.

## Section-to-Module Mapping

| Source section (`arXiv:2511.00223v1`) | Lean module | Key declarations (`Papers.arxiv_2511_00223.*`) |
| :--- | :--- | :--- |
| Section 1, Definitions 1–4 (`main.tex` lines 91–137) | `Papers/arxiv_2511_00223/Defs.lean` | `IsDoublyPeriodic`, `infStrainMatrix`, `hasDerivAt_firstFundForm_deflection`, `IsIsometricDeflection`, `effectiveStrain{11,22,12}`, `rawEffectiveStrain{11,22,12}`, `IsEffectiveMembraneMode`, `HasEffectiveCurvature`, `IsEffectiveFlexureMode` |
| Section 1, Theorem 1 (`main.tex` lines 94, 141–149, smooth & piecewise-$C^2$) | `Papers/arxiv_2511_00223/MainTheorem.lean`, `PiecewiseTiling.lean`, `PiecewiseShift.lean`, `PiecewiseMembrane.lean`, `PiecewiseEdges.lean`, `PiecewiseDuality.lean` | `strainCurvatureForm_eq_zero_of_isometric`, `effective_strain_curvature_orthogonality`, `PeriodicTiling`, `IsPiecewiseC2Surface`, `IsPiecewiseC2Isometric`, `IsPiecewiseC2FlexureMode`, `piecewise_strainCurvatureForm_eq_zero_of_isometric`, `piecewise_effective_strain_curvature_orthogonality`, `piecewise_strainCurvatureForm_effectiveStrainMatrix_eq_zero`, `piecewise_rawEffective_strain_curvature_weighted_orthogonality`, `piecewise_rawEffective_strain_curvature_orthogonality_of_eq_periods` |
| Section 2, Poisson's ratios & linearized Gauss curvature (`main.tex` lines 152–175) | `Papers/arxiv_2511_00223/PrincipalAxes.lean`, `Defs.lean`, `LinearizedGauss.lean`, `PiecewiseDuality.lean`, `MainTheorem.lean` | `inPlanePoissonRatio`, `outOfPlanePoissonRatio`, `poissonRatio_duality_of_shearless`, `surface_poissonRatio_duality_of_shearless`, `piecewise_surface_poissonRatio_duality_of_shearless`, `darbouxRot`, `hessianCofactorPairing_eq_zero`, `hasDerivAt_gaussCurvature_deflection`, `isIsometricDeflection_swap` |
| Section 2 & Section 3, Example 4: Miura-ori tessellation (`main.tex` lines 164, 202–204) | `Papers/arxiv_2511_00223/MiuraOri.lean`, `MiuraOriModes.lean`, `ExplicitModes.lean`, `UseCases.lean` | `MiuraOri.periodVec1`, `MiuraOri.periodVec2`, `MiuraOri.miuraOriTiling`, `MiuraOri.miuraOriSurf`, `MiuraOri.miuraOriTwistingDisp`, `MiuraOri.miuraOriMembraneDisp`, `MiuraOri.rigidStrain12_eq_zero_of_theorem1`, `MiuraOri.miuraOri_anticlastic_curvature_of_theorem1`, `MiuraOri.rigidStrain12_eq_zero`, `MiuraOri.inPlanePoissonRatio_eq`, `MiuraOri.inPlanePoissonRatio_neg`, `MiuraOri.miuraOri_anticlastic_curvature_of_duality`, `MiuraOri.witness_miuraOri_twisting_theorem1`, `effectiveStrain12_eq_zero_of_pure_twisting_flexure` |
| Section 3, Examples 1–3: Flat, simply corrugated, and doubly corrugated surfaces (`main.tex` lines 178–200) | `Papers/arxiv_2511_00223/ExplicitModes.lean`, `UseCases.lean` | `flatPlaneSurf_no_effectiveMembraneMode`, `corrugatedFlexureDisp`, `corrugatedMembraneDisp`, `corrugatedSurf_effectiveStrain22_eq_zero`, `corrugatedSurf_effectiveCurvature22_eq_zero`, `twistingFlexureDisp`, `isEffectiveFlexureMode_twistingFlexureDisp`, `translationGraphFun_effectiveStrain12_eq_zero` |
| Section 3, Example 5: Principal-axis rotation, auxetic & anauxetic shells (`main.tex` lines 206–212) | `Papers/arxiv_2511_00223/PrincipalAxes.lean`, `MainTheorem.lean`, `ExplicitModes.lean`, `UseCases.lean` | `strainCurvatureForm_conj_of_orth`, `exists_rotMat_diag`, `principal_strain_duality`, `surface_principal_strain_duality`, `auxetic_det_curvature_neg`, `surface_auxetic_det_curvature_neg`, `anauxetic_principal_curvatures_pos`, `surface_anauxetic_principal_curvatures_pos`, `witness_obliqueSurf_nonzero_shear_duality`, `cosCosMembraneDisp`, `witness_cosCosSurf_anauxetic_duality` |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2511_00223'
```
