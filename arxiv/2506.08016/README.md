# Stratified Equatorial Flows in Cylindrical Coordinates with Surface Tension

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2506.08016v1` (*Stratified equatorial flows in cylindrical coordinates
with surface tension* by Cristina Gheorghe and Andrei Stan).

## Formalization Notes

The notes below record mathematical statement discrepancies identified in the compiled LaTeX source
`formatul_revistei.tex` of Cristina Gheorghe and Andrei Stan,
*Stratified equatorial flows in cylindrical coordinates with surface tension* (`arXiv:2506.08016v1`,
DOI: `10.1007/s00605-024-02007-4`). Each item below cites the exact compiled location, references a
compiling Lean 4 counterexample constructed on canonical carriers under all standing hypotheses of
the paper, and identifies the sharp amended statement proved in `namespace Papers.arxiv_2506_08016`.

### 1. Free-Surface Cylindrical Mean-Curvature Numerator (Eq. (3.31), Section 3.1, line 342)

- **Compiled statement**: In computing $\nabla \cdot \vec{n}$ for the outward unit normal to
  $r = R + h(\theta)$, line 339 obtains $-\frac{1}{r} \frac{r^2 h_{\theta\theta}}{(r^2 + h_\theta^2)^{3/2}}$
  and line 340 cancels $r$ to reach
  $\frac{r^2 + 2 h_\theta^2}{(r^2 + h_\theta^2)^{3/2}} - \frac{r h_{\theta\theta}}{(r^2 + h_\theta^2)^{3/2}}$.
  When substituting $r = R + h(\theta)$ in Eq. (3.31) (line 342), the second numerator is
  printed with a squared factor $h_{\theta\theta}(R + h(\theta))^2$ rather than
  $(R + h(\theta)) h_{\theta\theta}$, and this squared factor is carried into Eqs. (3.32), (3.34),
  and (3.36) (lines 352, 359, and 380).
- **Lean counterexample**: `Papers.arxiv_2506_08016.not_cylindricalDiv_surfaceUnitNormal_eq_sq_numerator`
  (`Kinematics.lean`) evaluates both expressions on $R = 2$, $h(\theta) = \theta^2 / 2$ at
  $\theta = 0$, $z = 0$, where the cylindrical divergence of the outward unit normal equals $1 / 4$
  whereas the squared-factor expression in Eq. (3.31) evaluates to $0$.
- **Amended statements**: `Papers.arxiv_2506_08016.cylindricalDiv_surfaceUnitNormal_azimuthal` and
  `Papers.arxiv_2506_08016.cylindricalDiv_surfaceUnitNormal_freeSurface` (`Kinematics.lean`).

### 2. Non-Dimensional Pressure Factor (Eqs. (3.34)–(3.36), lines 356–360, 378–380) and Linearized Capillary Coefficient (Eq. (3.41), lines 446–450)

- **Compiled statements**:
  1. Dividing the dimensional Bernoulli pressure balance Eq. (3.32) by $P_{\mathrm{atm}}$ under
     $\mathcal{P} = P / P_{\mathrm{atm}}$ and $h = R \mathcal{H}$ multiplies the azimuthal integral
     $\int_{a \cos\theta}^{(1 + \mathcal{H}(\theta)) R \cos\theta} [\frac{F(y)}{y} + H(y, \theta)]\,dy$
     by $1 / P_{\mathrm{atm}}$. This factor is included in Eq. (3.38) (line 395) and
     Eq. (3.39) (line 415), but omitted in Eq. (3.34) (line 357) and Eq. (3.36)
     (line 379); without it, the undisturbed equilibrium identity $\mathcal{F}(0, \mathcal{P}_0) = 0$
     (Eq. (3.37), line 391) does not hold when $P_{\mathrm{atm}} \ne 1$.
  2. In Eq. (3.36) and line 403, the non-dimensional capillary curvature operator carries
     prefactor $-\sigma / (R P_{\mathrm{atm}})$. Combining this prefactor with the directional limit
     $-(\mathcal{H}_{\theta\theta} + \mathcal{H})$ from Eq. (3.40) (line 444) yields the
     linearized capillary term $\frac{\sigma}{R P_{\mathrm{atm}}}(\mathcal{H}_{\theta\theta} + \mathcal{H})$,
     so the leading coefficient in Eq. (3.41) and line 450 is $d = \sigma / (R P_{\mathrm{atm}})$
     rather than $\sigma / P_{\mathrm{atm}}$.
- **Lean counterexamples**:
  - `Papers.arxiv_2506_08016.not_unrepaired_functional_zero_at_undisturbedPressure`
    (`FreeSurfaceFunctional.lean`) shows on concrete parameters with $P_{\mathrm{atm}} = 2$ and
    $R = 2 > a = 1$ that omitting $1 / P_{\mathrm{atm}}$ makes the undisturbed residual equal to
    $1 / 2 \ne 0$ at $(\mathcal{H}, \mathcal{P}) = (0, \mathcal{P}_0)$.
  - `Papers.arxiv_2506_08016.not_hasDerivAt_capillaryTerm_without_radius`
    (`FreeSurfaceFunctional.lean`) shows on $[0, 1 / 2]$ for $R = 2, P_{\mathrm{atm}} = 1, \sigma = 1$
    and $\mathcal{H}(\theta) = \theta^2 \in X$ at $\theta = 0$ that the directional derivative of
    the capillary term is $1$, whereas $(\sigma / P_{\mathrm{atm}})(\mathcal{H}_{\theta\theta}(0) + \mathcal{H}(0))$
    evaluates to $2$.
- **Amended statements**: `Papers.arxiv_2506_08016.satisfiesBernoulliRelation_dim_iff_nondim`,
  `Papers.arxiv_2506_08016.freeSurfaceFunctional_zero_undisturbedPressure`, and
  `Papers.arxiv_2506_08016.dFreeSurfaceFunctional_zero_eq_secondOrderLinearCLM`
  (`FreeSurfaceFunctional.lean`).

### 3. First-Order Matrix Reduction in Proof 1 (Eq. (3.44), Section 3.2, lines 486–513)

- **Compiled statement**: In the first proof of the linearized isomorphism
  (Theorem 3.1), lines 486–510 rewrite the scalar initial-value problem
  $u'' + (\gamma / d) u = \varphi / d$, $u(0) = u'(0) = 0$ in terms of $Y = (u', u)^T$ as
  $Y' + A Y = B_\varphi$ with diagonal matrix $A = \mathrm{diag}(-1, \gamma / d)$ and
  $B_\varphi = (0, \varphi / d)^T$, and assert that $A(\theta)$ commutes with
  $\int_0^\theta A(s)\,ds$ for general continuous $\gamma$. For $Y = (u', u)^T$, that diagonal
  choice produces the overdetermined decoupled equations $u'' - u' = 0$ and
  $u' + (\gamma / d) u = \varphi / d$; furthermore, the true companion matrix
  $A_{\mathrm{true}}(\theta) = \begin{pmatrix} 0 & \gamma(\theta) / d \\ -1 & 0 \end{pmatrix}$
  commutes with $\int_0^\theta A_{\mathrm{true}}(s)\,ds$ if and only if
  $\theta \gamma(\theta) = \int_0^\theta \gamma(s)\,ds$.
- **Lean counterexamples**:
  - `Papers.arxiv_2506_08016.not_exists_solution_printed_diagonal_system`
    (`FreeSurfaceExistence.lean`) proves that for $\varepsilon = 1, d = 1, \gamma = 0, \varphi = 1$,
    the diagonal system has no solution with $u(0) = u'(0) = 0$ on $[0, 1]$, whereas $u(\theta) = \theta^2 / 2$
    solves $u'' = 1$, $u(0) = u'(0) = 0$.
  - `Papers.arxiv_2506_08016.commute_companionFirstOrderMatrix_integral_iff` and
    `Papers.arxiv_2506_08016.not_commute_companionFirstOrderMatrix_of_linear`
    (`FreeSurfaceExistence.lean`) prove the exact commutation criterion and refute integral
    commutation for $q(\theta) = \theta$ on $[0, 1]$.
- **Amended statements**: `Papers.arxiv_2506_08016.existsUnique_const_potential_via_commutingSystem`
  validates the commuting-matrix exponential route for constant potential $\gamma(\theta) = \gamma_0$,
  while Proof 2 (`Papers.arxiv_2506_08016.dFreeSurfaceZeroJetCLM_wronskian_representation`) and
  `Papers.arxiv_2506_08016.dFreeSurfaceZeroJetCLE` (`FreeSurfaceExistence.lean`) establish the
  Banach linear homeomorphism unconditionally for arbitrary continuous $\gamma \in C([0, \varepsilon], \mathbb{R})$.

### 4. Single-Point Differentiability in the Appendix Implicit Function Theorem (Theorem 3.3, lines 580–586)

- **Compiled statement**: The appendix formulation of the Banach implicit function theorem assumes
  continuity of $f : U \to Z$ together with existence and linear-homeomorphic invertibility of the
  partial Fréchet derivative $f_y$ only at the single point $(x_0, y_0)$, concluding local existence
  and uniqueness of a continuous zero branch $g : U_1 \to Y$.
- **Lean counterexample**: `Papers.arxiv_2506_08016.not_unique_implicit_of_single_point_fderiv`
  (`CommutingSystem.lean`) shows that $f(x, y) = y - 2\sqrt{\lvert x\rvert\,\lvert y\rvert}$ on
  $\mathbb{R} \times \mathbb{R}$ is continuous everywhere, satisfies $f(0, 0) = 0$, and has partial
  Fréchet derivative $\mathrm{id}_{\mathbb{R}}$ at $(0, 0)$, yet admits two continuous solution
  branches $g_1(x) = 0$ and $g_2(x) = 4\lvert x\rvert$ disagreeing on every open neighborhood of $0$.
- **Amended statements**: `Papers.arxiv_2506_08016.existsUnique_implicit_function_banach`,
  `Papers.arxiv_2506_08016.existsUnique_implicit_function_continuousMap`, and
  `Papers.arxiv_2506_08016.existsUnique_implicit_function_banach_of_bijective`
  (`CommutingSystem.lean`), assuming continuous partial Fréchet differentiability $D_2 f$ on $U$.

### 5. Fundamental Matrix and Exponential Integral in the Appendix Commuting ODE Theorem (Theorem 3.4, lines 588–605)

- **Compiled statement**: For $X'(t) = A(t) X(t) + B(t)$, $X(0) = 0$ on $[0, T]$ under
  $[A(t), \int_0^t A(s)\,ds] = 0$, lines 593–604 type $B$ as matrix-valued rather than
  $\mathbb{R}^n$-valued, define the fundamental matrix on lines 600–602 without exponentiation as
  $\Phi(t) := \int_0^t A(s)\,ds$, and write the inhomogeneous solution on lines 603–604 as
  $\int_0^t \exp(\int_s^t A(\xi)\,d\xi) B(s)\,ds$. Without pairwise commutativity $[A(t), A(s)] = 0$,
  $\int_0^t A$ and $\int_0^s A$ need not commute, so $\exp(\int_0^t A)\exp(-\int_0^s A)$ need not
  equal $\exp(\int_s^t A)$.
- **Lean counterexamples**:
  - `Papers.arxiv_2506_08016.not_fundamentalMatrix_integral_matrix` (`CommutingSystem.lean`)
    refutes $\Phi(t) = \int_0^t A(s)\,ds$ on $n = 1, A = 1, T = 1$.
  - `Papers.arxiv_2506_08016.not_solution_integral_exp_of_commute_integral`
    (`CommutingSystem.lean`) constructs an explicit continuous $3 \times 3$ strictly
    upper-triangular family $A(t)$ on $[0, 2]$ satisfying $[A(t), \int_0^t A(s)\,ds] = 0$ for all
    $t \in [0, 2]$ whose single-exponential integral fails $X'(t) = A(t) X(t) + B(t)$ at $t = 3 / 2$.
- **Amended statements**: `Papers.arxiv_2506_08016.existsUnique_commute_integral_ode_system`
  (proving $\Phi(t) = \exp(\int_0^t A(s)\,ds)$ and the factored formula
  $X(t) = \Phi(t) \int_0^t \exp(-\int_0^s A(\xi)\,d\xi) B(s)\,ds$ under
  $[A(t), \int_0^t A(s)\,ds] = 0$) and
  `Papers.arxiv_2506_08016.existsUnique_pairwise_commute_ode_system` (proving the
  single-exponential formula under pairwise commutativity $A(t) A(s) = A(s) A(t)$).

### 6. Basis Dimension and Leading-Coefficient Normalization in Appendix Variation of Parameters (Theorem 3.5, lines 606–618, and lines 533, 550, 553)

- **Compiled statement**: For a nondegenerate $p$-th order linear differential equation
  $L(u) = \sum_{i=0}^p a_i u^{(i)} = b$ ($a_p(x) \ne 0$), the appendix variation-of-parameters
  theorem indexes $p + 1$ linearly independent homogeneous solutions $\{\phi_i\}_{0 \le i \le p}$
  rather than $p$, mixes summation index $i$ with column index $k$, and omits division by $a_p(t)$
  in the Wronskian Green's integrand $W_k(t) b(t) / (a_p(t) W(t))$ (propagating to an omitted factor
  $d = \sigma / (R P_{\mathrm{atm}})$ in the denominator of lines 533, 550, and 553).
- **Lean counterexamples**:
  - `Papers.arxiv_2506_08016.not_linearIndependent_succ_homSolutions` (`VariationParameters.lean`)
    shows under $p = 1$, $a_1(x) = 1 \ne 0$ that no $2$ solutions of $u' = 0$ on $[0, 1]$ can be
    linearly independent.
  - `Papers.arxiv_2506_08016.not_particular_solution_without_leading_coeff_div`
    (`VariationParameters.lean`) shows on $2 u' = 2$ ($p = 1$, $a_1(x) = 2 \ne 0$) that omitting
    $1 / a_p(t)$ yields $L(u_{\mathrm{raw}}) = 4 \ne 2$.
- **Amended statements**: `Papers.arxiv_2506_08016.coddington_variation_of_parameters` and
  `Papers.arxiv_2506_08016.coddington_secondOrder_zeroJet_representation`
  (`VariationParameters.lean`), making the standard order-$p$ nondegeneracy condition $a_p(x) \ne 0$
  explicit (with sharpness noted in `not_exists_solution_when_leading_coeff_zero`).

## Source & Attribution

- **Title**: *Stratified equatorial flows in cylindrical coordinates with surface tension*
- **Author(s)**: Cristina Gheorghe, Andrei Stan
- **Copyright**: Copyright © 2025 Cristina Gheorghe, Andrei Stan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.08016 (`arXiv:2506.08016`, `arXiv:2506.08016v1`); DOI: https://doi.org/10.1007/s00605-024-02007-4; Springer Mathematics Journals
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, intermediate identity, main theorem, regularity statement, and
appendix prerequisite in `formatul_revistei.tex` (`arXiv:2506.08016v1`)
is formalized inside `namespace Papers.arxiv_2506_08016`. Statement discrepancies in the source
manuscript are documented with compiling counterexamples and amended theorems in
`## Formalization Notes`.

## Module Map

### Shared Banach Jet Foundation
- `PaperLib/Analysis/Calculus/IntervalJetSpace.lean`: Banach space `ContDiff.ContDiffIccMap n a b F`
  of $C^n([a, b], F)$ maps under the finite-jet supremum norm, closed zero-initial-jet subspace
  `ContDiffIccMap.zeroJetSubspace a b`, second-order linear differential operator isomorphism
  `ContDiffIccMap.secondOrderZeroJetCLE`, and fiberwise Nemytskii Fréchet calculus on $C(K, E)$.

### Paper Formalization (`Papers/arxiv_2506_08016/`)
- `Kinematics.lean` (Section 2, Section 3, and Section 3.1): rotating cylindrical Euler equations
  (`SatisfiesBodyForceEuler`, `SatisfiesUnsteadyEuler`), Coriolis and centripetal cross-product
  identities, mass conservation, bed and surface kinematic boundary conditions, capillary dynamic
  boundary condition (`SatisfiesDynamicBC`), steady purely azimuthal reduction
  (`SatisfiesAzimuthalEuler`, `SatisfiesModifiedAzimuthalEuler`), vorticity-flux transport PDE
  (`vorticityFlux_transport_pde`), and free-surface outward unit normal and cylindrical mean
  curvature (`cylindricalDiv_surfaceUnitNormal_freeSurface`).
- `Characteristics.lean` (Section 3): hyperbolic characteristic trajectories (`charTime`, `charR`,
  `charTheta`, `charRGen`), invariant $r(s)\cos\theta(s) = r\cos\theta$, exact steady azimuthal
  velocity `azimuthalVelocity`, auxiliary stratification integral `stratifiedH`, polar integration
  function `pressureConst`, exact pressure `azimuthalPressure`, and partial-derivative identities.
- `FlowPressure.lean` (Section 3): characteristic ODE integration of `vorticityFlux`, forward
  verification and converse uniqueness of `(azimuthalVelocity, azimuthalPressure)` for
  `SatisfiesAzimuthalEuler`, lifting to the full 3D rotating boundary-value problem
  (`satisfiesUnsteadyEuler_azimuthalVelocity_azimuthalPressure`), and concrete stratified flow
  instantiation (`exists_stratified_azimuthalEuler_solution`).
- `CommutingSystem.lean` (Appendix): repaired Banach implicit function theorem
  (`existsUnique_implicit_function_banach`, `existsUnique_implicit_function_continuousMap`) and
  commuting linear ODE representations (`existsUnique_commute_integral_ode_system`,
  `existsUnique_pairwise_commute_ode_system`), paired with counterexamples for single-point
  differentiability and non-pairwise-commuting matrix integrals.
- `VariationParameters.lean` (Appendix and Section 3.2): interval $p$-th order linear differential
  operator `nthOrderLinearOpOn`, Wronskian determinants (`wronskian`, `wronskianReplaced`),
  Coddington's variation-of-parameters theorem (`coddington_variation_of_parameters`), second-order
  zero-jet Green's representation (`coddington_secondOrder_zeroJet_representation`), and appendix
  discrepancy counterexamples.
- `FreeSurfaceFunctional.lean` (Sections 3.1 and 3.2): Bernoulli dynamic boundary relation
  (`SatisfiesBernoulliRelation`), non-dimensionalization (`satisfiesBernoulliRelation_dim_iff_nondim`),
  open admissible surface neighborhood `admissibleSurfaceSet`, Banach-space functional
  `freeSurfaceFunctional`, equilibrium pressure `undisturbedPressure` satisfying
  `freeSurfaceFunctional_zero_undisturbedPressure`, directional Gateaux limits, and continuous
  partial Fréchet derivative `dFreeSurfaceFunctional` with linearization
  `dFreeSurfaceFunctional_zero_eq_secondOrderLinearCLM`.
- `FreeSurfaceExistence.lean` (Abstract and Section 3.2): Banach linear homeomorphism
  `dFreeSurfaceZeroJetCLE`, local existence, uniqueness, and nontriviality of $C^2[0, \varepsilon]$
  capillary free-surface profiles near $\mathcal{P}_0$
  (`existsUnique_freeSurface_near_undisturbedPressure`, `exists_pos_ball_freeSurface_solution`,
  `exists_nontrivial_freeSurface_solution`), full 3D dimensional capillary-gravity Euler synthesis
  (`exists_dimensional_capillary_stratified_flow_near_undisturbed`), higher-order $C^{k + 2}[0, \varepsilon]$
  and $C^\infty[0, \varepsilon]$ bootstrap regularity
  (`contDiffOn_add_two_of_freeSurfaceFunctional_eq_zero`,
  `contDiffOn_infty_of_freeSurfaceFunctional_eq_zero`), and intended-domain
  stratified flow witness (`exists_stratified_capillary_freeSurface_solution`).
