# Constant Curvature Curves in Dual Affine and Dual Lorentz-Minkowski Planes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All locations below refer to the compiled LaTeX source
`dualcurves.tex` (`arXiv:2512.01593`, dated 2025-12-01). Entry 1
records a sign typo in a Section 2 definition; Entries 2–7 each identify a discrepancy in a
compiled statement or proof, link to compiled Lean 4 counterexamples on smooth curves satisfying
all standing hypotheses of the paper, and reference the repaired or reconciled theorem proved in
this formalization.

### 1. Section 2 (line 123): Sign typo in the definition of timelike vectors

- **Source location**: `dualcurves.tex`, Section 2, line 123.
- **Note**: The text prints "timelike if $\langle \vec{u}, \vec{u} \rangle > 0$",
  repeating the inequality used for spacelike vectors immediately before it. Throughout Section 2
  (lines 138–151) and Section 4, the standard Lorentzian convention
  $\langle \vec{u}, \vec{u} \rangle < 0$ is used (matching unit-speed timelike curves with
  $\langle T_\alpha, T_\alpha \rangle = -1$).
- **Formalization**: `IsTimelikeVec` in `LorentzPlanePrelim.lean` uses
  `lorentzInner u u < 0`, matching `TauCeti.Manifold.IsTimelikeVector` and Section 4.

### 2. Section 3, Theorem 3.8 (lines 303–358) and Abstract/Introduction (lines 60, 99): Nonzero dual curvature and omitted homogeneous mode for $r_\alpha \neq 0$

- **Source location**: `dualcurves.tex`, Section 3, Theorem 3.8 (lines 303–324) and
  proof steps (b)–(c) (lines 339–357); also echoed in the Introduction (line 99).
- **Note**: In step (b) ($r_\alpha > 0$), the proof writes
  $$(x' + y'')\cos(\sqrt{r_\alpha}s) + \Big(\sqrt{r_\alpha} y' - \frac{1}{\sqrt{r_\alpha}} x''\Big)\sin(\sqrt{r_\alpha}s) = 0$$
  and invokes the linear independence of $\cos(\sqrt{r_\alpha}s)$ and $\sin(\sqrt{r_\alpha}s)$ to
  set both non-constant function coefficients to zero (equation (8)), concluding that
  necessarily $m = 0$ and obtaining a two-parameter $(c_0, c_1)$ family for $\beta$ (plus $\beta_0$).
  Because those coefficients depend on $s$, they need not vanish separately. Using Theorem 3.6's
  exact ODE system $y''' + 4 r_\alpha y' = 2m$ instead shows that:
  1. **Arbitrary $m \in \mathbb{R}$ occurs** for both $r_\alpha > 0$ and $r_\alpha < 0$, adding a
     secular particular solution proportional to $m$ to $\beta(s)$.
  2. **Even when $m = 0$, a third integration constant $c_2 \in \mathbb{R}$ appears** in the
     homogeneous solution ($y(s) = c_2 - c_0\cos(2\sqrt{r_\alpha}s) - c_1\sin(2\sqrt{r_\alpha}s)$
     for $r_\alpha > 0$, and analogously with $\cosh, \sinh$ for $r_\alpha < 0$), contributing
     $c_2 \alpha'(s)$ to $\beta(s)$. This third mode cannot be eliminated by a real equiaffine map
     preserving $\alpha$.
- **Verified counterexamples** (`DualAffineConstantCurvature.lean`):
  - `erratum_eqcurva01_pos_nonzero_dual`: smooth equiaffine arc-length dual curve on $\mathbb{R}$
    with constant curvature $\kappa_\gamma = 1 + \varepsilon$ ($r_\alpha = 1 > 0, m = 1 \neq 0$).
  - `erratum_eqcurva01_neg_nonzero_dual`: smooth equiaffine arc-length dual curve on $\mathbb{R}$
    with everywhere non-degenerate dual part (`det2 β' β'' < 0`) and constant curvature
    $\kappa_\gamma = -1 + \varepsilon$ ($r_\alpha = -1 < 0, m = 1 \neq 0$).
  - `erratum_eqcurva01_pos_missing_hom_mode`: smooth curve $\gamma(s) = (\sin s, -\cos s) +
    \varepsilon (\cos s, \sin s)$ (`dualConstCurvBetaPos 1 0 0 0 1 0`, which is in fact the
    paper's own Example 3.4, equation (2)!) has $\kappa_\gamma = 1$ and positive dual affine
    Wronskian $+1$, whereas every curve in the printed $(c_0, c_1)$-family has dual affine
    Wronskian $-(c_0^2 + c_1^2) \le 0$; hence no real equiaffine map carries $\gamma$ into the
    printed family.
  - `erratum_eqcurva01_neg_missing_hom_mode`: smooth curve with $r_\alpha = -1$, $m = 0$,
    $(c_0, c_1, c_2) = (1, 0, 2)$ ($\beta(s) = (3\cosh s, \sinh s)$) cannot be carried into the
    printed $(c_0, c_1)$-family by any real equiaffine map.
- **Amended statements**: `thm_eqcurva01_case_b_repaired`, `thm_eqcurva01_case_c_repaired`, and
  `thm_eqcurva01_repaired` in `DualAffineConstantCurvature.lean` give the full exact if-and-only-if
  classification with arbitrary $m \in \mathbb{R}$ and all three integration constants
  $(c_0, c_1, c_2)$ plus $\beta_0$.

### 3. Section 3 (line 373): Sign in the hyperbolic equiaffine determinant condition

- **Source location**: `dualcurves.tex`, Section 3, line 373.
- **Note**: For the hyperbolic matrix $A$ in lines 375–378 (the $c_2 = 0$ subfamily with
  $r_\alpha < 0$), $\det(A) = -r_\alpha (c_0^2 - c_1^2)$. Line 373 prints
  $r_\alpha (c_0^2 - c_1^2) = 1$ with $|c_0| > |c_1|$, which is negative when $r_\alpha < 0$.
- **Verified statement**: `erratum_line373_sign` and `det_dualHomMatrixNeg` in
  `DualAffineConstantCurvature.lean` establish that $r_\alpha (c_0^2 - c_1^2) < 0$ whenever
  $r_\alpha < 0$ and $|c_1| < |c_0|$, whereas $-r_\alpha (c_0^2 - c_1^2) = 1$ yields $\det(A) = 1$.

### 4. Section 3, Corollary 3.9 (lines 384–390): Pure-real/pure-dual claim and quadratic equation form

- **Source location**: `dualcurves.tex`, Section 3, Corollary 3.9 (lines 384–390).
- **Note**: Inheriting the issues from Theorem 3.8:
  1. A curve with non-degenerate dual part and nonzero constant curvature need not have pure real
     or pure dual curvature.
  2. Even when $\kappa_\gamma = r_\alpha \neq 0$ is purely real and the dual part $\beta$ is
     non-degenerate, $\beta = A\alpha + \beta_0$ with $\det(A) \neq 0$ is indeed a non-degenerate
     quadratic curve (an affine image of the real conic $r_\alpha x^2 + r_\alpha^2 y^2 = 1$),
     but it need not satisfy the specific axis-aligned equation
     $(x - x_0)^2/a^2 + r_\alpha (y - y_0)^2/a^2 = 1$ simultaneously with $\alpha$ satisfying
     $r_\alpha x^2 + r_\alpha^2 y^2 = 1$ after a single real equiaffine transformation:
     - for $r_\alpha = 1$, $(c_0, c_1, c_2) = (1, 0, 2)$ gives a non-circular ellipse
       $\beta(s) = (3\cos s, \sin s)$ while $\alpha(s) = (\sin s, -\cos s)$ is the unit circle;
     - for $r_\alpha = -1$, even within the $c_2 = 0$ subfamily, $(c_0, c_1) = (0, 1)$ gives
       $x^2 - y^2 = -1$ rather than $+a^2 > 0$.
- **Verified counterexamples** (`DualAffineConstantCurvature.lean`):
  - `erratum_eqcurva02_mixed_constant_curvature`
  - `erratum_eqcurva02_pos_noncircular_ellipse`
  - `erratum_eqcurva02_neg_sign_obstruction`
- **Amended statements**: `cor_eqcurva02_paper_subfamily` verifies the explicit quadratic identity
  on the $m = 0, c_2 = 0$ subfamily, and `cor_eqcurva02_repaired_quadratic` proves the complete
  characterization for pure-real constant curvature $\kappa_\gamma = r_\alpha \neq 0$ with
  non-degenerate dual part: there exist a real equiaffine map $T$, an invertible matrix
  $A \in GL(2, \mathbb{R})$, and $\beta_0 \in \mathbb{R}^2$ such that $T(\alpha)$ satisfies
  $r_\alpha x^2 + r_\alpha^2 y^2 = 1$ and $A^{-1}(T_{\mathrm{lin}}(\beta) - \beta_0)$ satisfies
  the same non-degenerate conic equation.

### 5. Section 4, Proposition 4.1 (lines 408–410): Non-lightlike hypothesis required for Lorentzian arc-length reparametrization

- **Source location**: `dualcurves.tex`, Section 4, Proposition 4.1 (lines 408–410).
- **Note**: The proposition states that $\gamma(t) = \alpha(t) + \varepsilon\beta(t)$ admits
  an arc-length reparametrization if and only if $\alpha \subset \mathbb{L}^2$ is regular
  ($\alpha'(t) \neq 0$) and $\langle \alpha', \beta' \rangle = 0$. However, in $\mathbb{L}^2$ a
  regular curve can be lightlike ($\langle \alpha', \alpha' \rangle = 0$), in which case
  $\langle (\alpha \circ \phi)', (\alpha \circ \phi)' \rangle = (\phi')^2 \langle \alpha', \alpha' \rangle = 0 \neq \pm 1$
  for every $C^1$ reparametrization $\phi$, so no arc-length reparametrization exists.
- **Verified counterexample** (`DualLorentzCurves.lean`): `erratum_larc_lightlike_counterexample`
  exhibits the smooth lightlike curve $\gamma(t) = (t, t)$ ($\alpha'(t) = (1, 1) \neq 0$,
  $\beta = 0$, $\langle \alpha', \beta' \rangle = 0$) and proves that no $C^1$ reparametrization
  $\gamma \circ \phi$ is arc-length parametrized for either $\delta = 1$ or $\delta = -1$.
- **Amended statements**: `prop_larc_repaired` (requiring $\alpha$ to be non-lightlike, i.e.
  $\langle \alpha'(t), \alpha'(t) \rangle \neq 0$ on open convex $I$, equivalently spacelike or
  timelike) and `prop_larc_timelike` in `DualLorentzCurves.lean`.

### 6. Section 4, proof of Corollary 4.7 (lines 504, 515–518): Sign of $m$ under the principal hyperbolic angle $\theta' = \kappa_\alpha > 0$

- **Source location**: `dualcurves.tex`, Section 4, proof of Corollary 4.7 (lines 504,
  515–518).
- **Note**: The **statement** of Corollary 4.7 (lines 486–499) does not constrain
  the sign of $\theta'$, and holds verbatim with $m > 0$ when $\theta$ is taken to be a signed
  hyperbolic angle ($|\theta'| = \kappa_\alpha > 0$, up to Lorentzian isometries including the
  reflections $\mathrm{diag}(1, -1)$ / $\mathrm{diag}(-1, 1)$ that negate both $\theta$ and $m$).
  However, the **proof** simultaneously fixes the principal hyperbolic angle
  $\theta'(s) = \kappa_\alpha(s) > 0$ (line 504, combining $\kappa_\alpha = \theta'$ with
  Definition 4.4's nonnegative curvature) and restricts the integration constant of
  $y'' = \theta' \tanh(\theta) y'$ to $m > 0$ (lines 515–518), whereas the general nonzero
  solution has $m \in \mathbb{R} \setminus \{0\}$. Under $\theta' = \kappa_\alpha > 0$, the
  constant $m = -\delta \langle \beta', N_\alpha \rangle$ is invariant under all Lorentzian
  isometries $L \in O(1, 1) \ltimes \mathbb{R}^2$, so a curve with $m < 0$ cannot be brought to
  $m > 0$ while maintaining $\theta' > 0$.
- **Verified proof-step counterexample** (`DualLorentzConstantCurvature.lean`):
  `erratum_k_eq_k_negative_m` takes the smooth spacelike arc-length curve
  $\gamma(s) = (\sinh s, \cosh s) + \varepsilon(-\cosh s, -\sinh s)$, verifies $\beta' \neq 0$,
  $\kappa_\gamma = \kappa_\alpha = 1$, and proves that no Lorentzian isometry $L$, $C^1$ angle
  $\theta$ with $\theta' > 0$, and positive constant $m > 0$ realize the principal-angle form.
- **Formalized statements** (`DualLorentzConstantCurvature.lean`):
  - Exact statement of Corollary 4.7 with $m > 0$ and signed angle $|\theta'| = \kappa_\alpha > 0$:
    `cor_k_eq_k_spacelike_integral`, `cor_k_eq_k_timelike_integral` (explicit `intervalIntegral`
    parametrizations) and `cor_k_eq_k_spacelike_signed`, `cor_k_eq_k_timelike_signed`.
  - Principal-angle ($\theta' = \kappa_\alpha > 0$) characterization with $m \neq 0$:
    `cor_k_eq_k_spacelike` and `cor_k_eq_k_timelike`.

### 7. Section 4, Theorem 4.8 (lines 527–557) and Timelike Remark (lines 559–570): Positivity of $r_\alpha$ and reciprocal curvature parameter

- **Source location**: `dualcurves.tex`, Section 4, Theorem 4.8 (lines 527–557) and
  the concluding Remark 4.9 (lines 559–570).
- **Note**: Two issues occur in both the spacelike theorem and the timelike remark:
  1. **Sign of $r_\alpha$**: By Definition 4.4 (line 444),
     $\kappa_\gamma = \sqrt{|\langle \gamma'', \gamma'' \rangle|}$, whose real part is
     $\kappa_\alpha = \sqrt{|\langle \alpha'', \alpha'' \rangle|} \ge 0$ (strictly positive when
     $\alpha'' \neq 0$). Thus a constant dual curvature $r_\alpha + \varepsilon m$ with
     $r_\alpha \neq 0$ necessarily satisfies $r_\alpha > 0$; no curve has $r_\alpha < 0$.
  2. **Reciprocal parameter $r_\alpha$ vs. $r_\alpha^{-1}$**: Differentiating the printed spacelike
     real part $\alpha(s) = r_\alpha(\sinh(s/r_\alpha), \cosh(s/r_\alpha))$ yields
     $\alpha''(s) = r_\alpha^{-1}(\sinh(s/r_\alpha), \cosh(s/r_\alpha))$, whose curvature is
     $r_\alpha^{-1}$ rather than $r_\alpha$ (confusing radius of curvature $R = r_\alpha^{-1}$ with
     curvature $r_\alpha$). Likewise, the printed dual part $\beta(s)$ corresponds to curvature
     $r_\alpha^{-1} + \varepsilon m$ instead of $r_\alpha + \varepsilon m$; the same reciprocal
     swap occurs in the timelike remark.
- **Verified counterexamples** (`DualLorentzConstantCurvature.lean`):
  - `erratum_lclass_nonneg_real_curvature`: proves $0 \le (\kappa_\gamma(s))_{\mathrm{real}}$ for
    every curve and hence $\kappa_\gamma(s) \neq (r_\alpha, m)$ whenever $r_\alpha < 0$.
  - `erratum_lclass_spacelike_reciprocal_curvature`: evaluates the printed spacelike formula at
    $r_\alpha = 2, m = 1, n = 0, \beta_0 = 0$ and proves it is a smooth spacelike arc-length curve
    on $\mathbb{R}$ with constant curvature $(1/2, 1) \neq (2, 1)$.
  - `erratum_lclass_timelike_reciprocal_curvature`: evaluates the printed timelike remark formula
    at $r_\alpha = 2, m = 1, n = 0, \beta_0 = 0$ and proves it is a smooth timelike arc-length
    curve on $\mathbb{R}$ with constant curvature $(1/2, 1) \neq (2, 1)$.
- **Amended statements**: `thm_lclass_repaired` and `remark_lclass_timelike_repaired` in
  `DualLorentzConstantCurvature.lean` establish the exact classifications for $r_\alpha > 0$ using
  $r_\alpha^{-1}$ and argument $r_\alpha s$ (`spacelikeConstModelAlpha`,
  `spacelikeConstModelBeta`, `timelikeConstModelAlpha`, `timelikeConstModelBeta`).

## Source & Attribution

- **Title**: *Constant curvature curves in dual affine and dual Lorentz-Minkowski planes*
- **Author(s)**: Muhittin Evren Aydın, Nursemin Çavdar, Mahmut Ergüt
- **Copyright**: Copyright © 2025 Muhittin Evren Aydın, Nursemin Çavdar, Mahmut Ergüt (retained
  under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.01593 (`arXiv:2512.01593v1`, dated 2025-12-01,
  `dualcurves.tex`); arXiv math.DG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.
- **Lean entrypoint**: [`Papers/arxiv_2512_01593.lean`](Papers/arxiv_2512_01593/)
- **Namespace**: `Papers.arxiv_2512_01593`
- **Axioms**: standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`)

## Scope

This formalization covers every compiled definition, lemma, proposition, theorem, corollary,
example, and remark in `dualcurves.tex` (`arXiv:2512.01593`,
Sections 2–4), built on canonical upstream carriers:

- Dual numbers and $SL(2, \mathbb{D})$: `DualNumber ℝ` (`Mathlib.Algebra.DualNumber`,
  `Mathlib.Analysis.Normed.Algebra.DualNumber`, `PaperLib.Algebra.DualNumber.Basic`) and
  `Matrix.SpecialLinearGroup (Fin 2) (DualNumber ℝ)` (`PaperLib.Algebra.DualNumber.Matrix`).
- Signed cube roots: `Real.signedCbrt` (`PaperLib.Analysis.Real.CardanoCubic`).
- Classical equiaffine plane curve theory and Blaschke conic classification:
  `Affine.planarDetForm`, `Affine.affineWronskian`, `Affine.IsNonInflectionalAt`,
  `Affine.IsEquiaffineArcLengthOn`, `Affine.equiaffineCurvature`, and
  `Affine.isEquiaffineArcLengthOn_and_curvature_eq_{zero,sq,neg_sq}_iff`
  (`PaperLib.Geometry.AffineDifferentialGeometry.{PlaneCurve,EquiaffineFrenet}`).
- Lorentz-Minkowski plane: `LinearMap.BilinForm.minkowskiFinTwoBilin`
  (`PaperLib.LinearAlgebra.BilinearForm.HyperbolicSignature`), bridged to
  `TauCeti.minkowskiNormSq` (`TauCeti.Geometry.Hyperbolic.Hyperboloid.Basic`) and
  `TauCeti.Manifold.minkowskiMetric2` (`PaperLib.Geometry.Lorentzian.Basic`).

Where a printed statement or proof step in `arXiv:2512.01593` requires a mathematical repair (in
Section 2 line 123, Section 3 Theorem 3.8, line 373, Corollary 3.9,
and Section 4 Proposition 4.1, the proof of Corollary 4.7, Theorem
4.8, and the concluding timelike remark), the formalization commits verified
counterexamples on smooth curves alongside the sharp amended statements; see
`## Formalization Notes`.

## Section-to-Module Mapping

| Source Section (`dualcurves.tex`) | Module | Main Declarations |
|---|---|---|
| §1–§4 Dual-plane algebra & calculus bridges | [`DualPlaneCalculus.lean`](Papers/arxiv_2512_01593/DualPlaneCalculus.lean) | `dualVecReal`, `dualVecDual`, `dualVecMk`, `finTwoToEuclid`, `det2`, `dualDet`, `dualDet_specialLinearGroup_mulVec`, `cramer_real_expansion`, `cramer_dual_expansion`, `dualCbrt`, `dualSqrt`, `dualInv`, `dualMinkowski`, `eq_of_hasDerivAt_zero_on_open_convex`, `exists_antideriv_on_open_convex` |
| §2 Equiaffine maps; §3 Dual affine curves, Prop 3.2, Ex 3.4 (eq. (2)), Curvature (eq. (3)), Thm 3.6 | [`DualAffineCurves.lean`](Papers/arxiv_2512_01593/DualAffineCurves.lean) | `IsEquiaffineMap`, `dualEquiaffineAction`, `dualEquiaffineOfReal`, `IsDualEquiaffineNondegenerate`, `IsDualEquiaffineArcLengthOn`, `dualDet_deriv_comp`, `dualEquiaffineCurvature`, `dualEquiaffineCurvature_eq`, `deriv3_eq_neg_dualEquiaffineCurvature_smul_deriv`, `dualEquiaffineArcParam`, `prop_eqarc`, `exampleCurvePre`, `exampleCurve`, `isDualEquiaffineArcLengthOn_and_curvature_eq_pair_iff`, `dualEquiaffineCurvature_eq_inl_real_iff` |
| §2 Blaschke conic normal forms; §3 Remark 3.3 after Prop 3.2 & 3rd-order ODEs | [`DualAffineConicModels.lean`](Papers/arxiv_2512_01593/DualAffineConicModels.lean) | `parabolaModel`, `ellipseModel`, `hyperbolaModel`, `parabolaModel_quad`, `ellipseModel_quad`, `hyperbolaModel_quad`, `exists_equiaffineMap_{parabola,ellipse,hyperbola}Model_iff`, `remark_eqarc_nondegenerate_not_sufficient`, `ode_third_deriv_{eq_const,add_four_mul,sub_four_mul}_iff` |
| §3 Vanishing & constant dual equiaffine curvature: Cor 3.7, Thm 3.8, matrices $A$, Cor 3.9 | [`DualAffineConstantCurvature.lean`](Papers/arxiv_2512_01593/DualAffineConstantCurvature.lean) | `dualParabolaBeta`, `det2_dualParabolaBeta`, `dualParabolaBeta_straightLine_or_parabola`, `cor_eqcurva0`, `dualConstCurvBeta{Zero,Pos,Neg}`, `thm_eqcurva01_case_a`, `thm_eqcurva01_case_{b,c}_repaired`, `thm_eqcurva01_repaired`, `dualHomMatrix{Pos,Neg}`, `det_dualHomMatrix{Pos,Neg}`, `cor_eqcurva02_paper_subfamily`, `cor_eqcurva02_repaired_quadratic`, `erratum_*` |
| §2 Lorentz-Minkowski plane $\mathbb{L}^2$ preliminaries, isometries, Frenet frame, hyperbolic angle integration | [`LorentzPlanePrelim.lean`](Papers/arxiv_2512_01593/LorentzPlanePrelim.lean) | `lorentzInner`, `IsSpacelikeVec`, `IsTimelikeVec`, `IsLightlikeVec`, `IsLorentzLinearIso`, `lorentzBoost`, `isLorentzLinearIso_four_types`, `LorentzIso`, `IsLorentzUnitSpeedOn`, `lorentzPrincipalCurv`, `lorentzPrincipalNormal`, `lorentz_frenet_hasDerivAt`, `lorentz_principal_frenet_hasDerivAt`, `{spacelike,timelike}_unitSpeed_integration{_signed}`, `{spacelike,timelike}_unitSpeed_integral_param`, `{spacelike,timelike}_const_curvature_model{_of_signed}` |
| §4 Dual Lorentzian curves in $\mathbb{D}_1^2$: lightlike curves, Prop 4.1, Prop 4.2, Def 4.4, Rem 4.5, Frenet formulas, Prop 4.6 | [`DualLorentzCurves.lean`](Papers/arxiv_2512_01593/DualLorentzCurves.lean) | `dualLorentzIso`, `IsDualLorentzRegularOn`, `IsDualSpacelikeOn`, `IsDualTimelikeOn`, `IsDualLightlikeOn`, `IsDualLorentzArcLengthOn`, `lightlike_curve_structure`, `lightlike_curve_reparam`, `prop_larc_repaired`, `prop_larc_timelike`, `erratum_larc_lightlike_counterexample`, `dual_causal_swap_of_arcLength`, `prop_stra`, `remark_stra_converse_iff`, `remark_stra_counterexample`, `dualTangent`, `dualLorentzCurvature`, `dualLorentzNormal`, `remark_lrcurv_no_dual_sqrt`, `prop_ltnk`, `dual_beta_normal_coeff_of_arcLength`, `dual_lorentz_frenet`, `dualLorentzCurvature_pure_real_iff` |
| §4 Purely real curvature & constant dual curvature in $\mathbb{D}_1^2$: Cor 4.7, non-isometry remark, Thm 4.8, Remark 4.9 (Timelike) | [`DualLorentzConstantCurvature.lean`](Papers/arxiv_2512_01593/DualLorentzConstantCurvature.lean) | `dualLorentzCurvature_pure_real_ne_zero_iff`, `cor_k_eq_k_{spacelike,timelike}_integral`, `cor_k_eq_k_{spacelike,timelike}{,_signed}`, `erratum_k_eq_k_negative_m`, `no_lorentzIso_real_to_dual_of_arcLength`, `{spacelike,timelike}ConstModel{Alpha,Beta}`, `thm_lclass_repaired`, `remark_lclass_timelike_repaired`, `erratum_lclass_{nonneg_real_curvature,spacelike_reciprocal_curvature,timelike_reciprocal_curvature}` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2512_01593
```
