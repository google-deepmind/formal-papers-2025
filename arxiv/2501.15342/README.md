# Quasisteady Patterns in Interfaces: Folding and Faceting (`arXiv:2501.15342v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in *Quasisteady Patterns in Interfaces: Folding
and Faceting* (`arXiv:2501.15342v1`) by Vinh Nguyen, Keith Promislow, and Brian Wetton.

## Source & Attribution

- **Title**: *Quasisteady patterns in interfaces: Folding and Faceting*
- **Author(s)**: Vinh Nguyen, Keith Promislow, Brian Wetton
- **Copyright**: Copyright © 2025 Vinh Nguyen, Keith Promislow, Brian Wetton (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.15342 (`arXiv:2501.15342v1`); arXiv math.AP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All formalized definitions, lemmas, propositions, theorems, and counterexamples are proved under
standard Lean axioms inside `namespace Papers.arxiv_2501_15342`.

- **Covered**: Every mathematical definition, variational calculation, lemma, proposition, remark,
  and analytical construction in Sections 2, 3, 4.1, 5.1–5.3, and Appendix Sections 6.2–6.3 of
  `arXiv:2501.15342v1` (`IA.tex`), including curve evolution, closure invariance (Lemma 1), the
  rigid-motion kernel of $\mathcal{M}$ (Lemma 2), constant-speed reparameterization and tangential
  domain variations (Lemma 4), constraint variations, Lagrange multipliers, and the tangent-space
  characterization of $\mathcal{A}'(U)$ (Proposition 3), second-order and first-order local
  intrinsic energy variations, $L^2(\mathbb{S})$ gradient flows and reparameterization first
  integrals (Lemma 5), the faceting energy, phase-plane first integrals, and $2N$-front spliced
  heteroclinic quasi-equilibria, bounded two-point interaction energies, Canham–Helfrich adhesion–
  repulsion energy, Lennard–Jones kernel analysis, turning-radius bounds, Gaussian-moment
  equilibrium separation $\bar{\ell}_*$, and two-point coarea curve invariants on Hausdorff
  level sets $E_r$ together with Implicit Function Theorem level-set parameterizations (Lemma 6 and
  Remark 2).
- **Out of scope**: Numerical simulation figures, parameter sweeps, and Backward-Euler/Newton
  finite-difference convergence tables in Sections 4.2, 5.4, and Appendix Section 6.1, as well as
  heuristic slow-manifold spectral-dichotomy discussion in Section 4.1 (`IA.tex:873-884`).
- **Mathematical carriers**: Planar curves in `EuclideanSpace ℝ (Fin 2)` with Frenet operators
  from `EuclideanGeometry` (`planarCurveSpeed`, `planarCurveTangent`, `planarCurveNormal`,
  `planarCurveCurv`, `planarOutward90`), non-self-intersecting closed curves via
  `Calculus.IsRegularSimpleClosedCurve`, circle Sobolev spaces `TauCeti.CircleSobolev` over
  `UnitAddCircle`, and one-dimensional Hausdorff measure `MeasureTheory.Measure.hausdorffMeasure 1`
  with the real coarea formula.

Sign, coefficient, and Sobolev-index discrepancies identified in `arXiv:2501.15342v1` are
documented in [Formalization Notes](#formalization-notes) alongside explicit closed-curve counterexamples and repaired
theorems.

## Section-to-Module Mapping

| Paper Section (`arXiv:2501.15342v1`) | Lean Module | Highlights |
| --- | --- | --- |
| §2 (`\eqref{e:metric-def}`–`\eqref{e:D_def}`) | `Papers/arxiv_2501_15342/Defs.lean` | Planar frame `angleTangent`/`angleNormal`, surface operators `surfaceGrad`, `surfaceLaplacian`, `surfaceAntideriv`, `surfaceAntiderivAdj`, closure map `closureConstraint`, Sobolev space `MemCircleSobolevPos`, `AdmissibleClosedPair`, `surfaceHelmholtz`, `extrinsicToIntrinsic`, `extrinsicToIntrinsicAdj`, `unitPerimeterCircle` |
| §2 (Lemmas 1–2), §2.1, Appendix §6.2 (Lemma 4) | `Papers/arxiv_2501_15342/EvolutionAndKernel.lean` | Fundamental-form evolution `intrinsic_evolution_eq_extrinsicToIntrinsic`, closure invariance `periodJump_angle_eq_two_pi_and_deriv_integral_eq_zero`, rigid-motion kernel `extrinsicToIntrinsic_periodic_eq_zero_iff` and `finrank_ker_extrinsicToIntrinsic`, constant-speed reparameterization `existsUnique_constSpeedReparam`, Lemma 4 `reparam_variation_eq_extrinsicToIntrinsic` |
| §§3.1–3.2 (Proposition 3) | `Papers/arxiv_2501_15342/ConstraintVariations.lean`, `Papers/arxiv_2501_15342/LagrangeAndTangentSpace.lean` | Constraint gradients $\Psi_1,\Psi_2,\Psi_3$, repaired self-adjoint constraint Hessians `constraintHessianVec` and `constraintHessian₃`, Lagrange-multiplier characterization `forall_admissibleTangentSpace_ortho_iff_exists_lagrangeMultiplier`, second-variation elimination `surfacePairInner_lagrangeLinearComb_elim`, Proposition 3 `admissibleTangentSpace_eq_range_extrinsicToIntrinsic` |
| §3.3 (First variation & operator perturbations) | `Papers/arxiv_2501_15342/LocalEnergyVariations.lean` | Perturbations `surfaceLaplacianVar₁`, `surfaceLaplacianVar₂`, `curvGradVar₁`, `curvGradVar₂` ($H_{k1}, H_{k2}$), second-order local intrinsic energy `localIntrinsicEnergy`, and first variation `hasDerivAt_localIntrinsicEnergy` (`localIntrinsicGrad`) |
| §3.3 (Second variation), §3.4, Appendix §6.2 (Lemma 5) | `Papers/arxiv_2501_15342/LocalEnergyAndFlow.lean` | Exact second variation `hasDerivAt_deriv_localIntrinsicEnergy` (`localSecondVarQuad`), constant-ratio reduction `localSecondVarQuad_eq_paper_of_const_ratio`, admissible oval `admissibleClosedPair_oval`, Lemma 5 first integral `surfaceGrad_mul_partial_g_eq` and `extrinsicGrad_snd_eq_zero`, $L^2(\mathbb{S})$ gradient flow `localGradFlow_energy_dissipation`, scaled arc-length gauge `scaledArcLength_tangential_sub_zero` |
| §3.5 | `Papers/arxiv_2501_15342/FirstOrderEnergy.lean` | First-order energy `firstOrderEnergy`, Canham–Helfrich Willmore velocity `firstOrderNormalVelocity_canhamHelfrich`, self-adjoint equilibrium Hessian `firstOrderHessian` (`surfacePairInner_firstOrderHessian_symm`), non-negative mobility `intrinsicMobilityOp` (`surfacePairInner_intrinsicMobilityOp_nonneg`), translational kernel `firstOrderHessian_surfaceGrad_eq_zero` |
| §4, §4.1 | `Papers/arxiv_2501_15342/FacetingEnergy.lean`, `Papers/arxiv_2501_15342/FacetingSplicing.lean`, `Papers/arxiv_2501_15342/FacetingSymmetricClosure.lean` | Faceting energy `facetingEnergy`, gradient `facetingIntrinsicGrad`, normal velocity `facetingNormalVelocity`, phase-plane first integral `exists_facetingFirstIntegral`, $2N$-front spliced profiles `splicedFrontCurv`, collar residual bounds, $N$-fold symmetric closure `admissibleClosedPair_periodicSplicedFrontCurv_symmetric`, and `allenCahn_symmetric_quasiEquilibrium` |
| §5.1 | `Papers/arxiv_2501_15342/TwoPointEnergy.lean` | Bounded two-point energy `twoPointEnergy`, force `twoPointForce`, scalar density `twoPointScalarDensity` ($\nabla_s\mathrm{B} = \langle\mathbb{A},\tau\rangle$), extrinsic variation `hasDerivAt_twoPointEnergy`, rigid-motion invariance and $\ker\mathcal{M}$-orthogonality `surfacePairInner_twoPointExtrinsicGrad_eq_zero_of_extrinsicToIntrinsic_eq_zero`, gradient-flow dissipation `hasDerivAt_twoPointEnergy_gradFlow` |
| §§5.2–5.3 | `Papers/arxiv_2501_15342/TwoPointAdhesion.lean` | Canham–Helfrich adhesion–repulsion energy `chaEnergy` and variation `hasDerivAt_chaEnergy`, Lennard–Jones kernel `ljKernel` and unique minimum `ljKernel_ljMinDist_lt`, turning-radius bound `turning_radius_planarCurve_arclength`, Gaussian moments `gaussianHalfMoment`, opposing-line force `integral_opposingLineForce`, equilibrium scaled separation `ljEquilibriumScaledSep`, parallel-line density `integral_parallelLineDensity` |
| Appendix §6.3 (Lemma 6 & Remark 2) | `Papers/arxiv_2501_15342/TwoPointCoarea.lean`, `Papers/arxiv_2501_15342/TwoPointInvariants.lean` | Level-set decomposition `paramSquare_eq_biUnion_twoPointLevelSet` and diagonal `twoPointLevelSet_zero_eq_diagonal`, double-integral invariants `doubleIntegral_twoPointRot_eq_zero` and `doubleIntegral_twoPointTrans_eq_zero`, coarea Jacobian `normDet_adjoint_fderiv_twoPointDist` and disintegration `coarea_twoPointRot_eq_zero`, fiber-integral vanishing `setIntegral_twoPointRotFiberIntegrand_hausdorffMeasure_eq_zero` and `setIntegral_twoPointTransFiberIntegrand_hausdorffMeasure_eq_zero`, regular-fiber integrability, and Remark 2 level-set ODE `exists_hasDerivAt_twoPointLevelSet_param` |

## Formalization Notes

This document records mathematical sign, coefficient, and Sobolev-regularity discrepancies
encountered while formalizing *Quasisteady Patterns in Interfaces: Folding and Faceting*
(`arXiv:2501.15342v1`, compiled from `IA.tex` and `Cal_mbb_mr.tex`) by Vinh Nguyen, Keith
Promislow, and Brian Wetton. Each entry cites the exact compiled source location in
`arXiv:2501.15342v1`, provides an explicit counterexample on a smooth admissible closed curve, and
identifies the corresponding repaired Lean 4 statement.

---

### 1. Sign of $-\|\nabla_s \tau\|$ in the Curvature Definition (`IA.tex:165–167`, `\eqref{e:curv-def}`)

- **Source statement (`arXiv:2501.15342v1`, Section 2, `\eqref{e:curv-def}`, `IA.tex:165–167`)**:
  Defines $\kappa := -\nabla_s \tau \cdot n = -|\nabla_s \tau|$ and notes immediately afterward
  that under these definitions a circle admits a positive constant curvature.
- **Discrepancy**: Because $|\nabla_s \tau| \ge 0$, the quantity $-|\nabla_s \tau|$ is non-positive
  everywhere and strictly negative on any circle. On the counterclockwise unit-perimeter circle
  `unitPerimeterCircle`, $-\langle \nabla_s \tau, n \rangle = 2\pi > 0$ whereas
  $-\|\nabla_s \tau\| = -2\pi < 0$.
- **Lean counterexample & repaired statements (`Papers/arxiv_2501_15342/Defs.lean`)**:
  - Counterexample: `neg_norm_surfaceGrad_tangent_ne_curv_unitPerimeterCircle`.
  - Repaired identities: `planarCurveCurv_eq_neg_inner_surfaceGrad_tangent`
    ($\kappa = -\langle \nabla_s \tau, n \rangle$) and `norm_surfaceGrad_planarCurveTangent_eq_abs`
    ($\|\nabla_s \tau\| = |\kappa|$).

---

### 2. Second-Order Tangent-Angle Perturbation $\theta_2$ (`IA.tex:409, 428–429`, `\eqref{e:theta-exp}`)

- **Source statement (`arXiv:2501.15342v1`, Section 3.2, `IA.tex:409` and `\eqref{e:theta-exp}` at
  `IA.tex:428–429`)**: Writes the $\delta^2/2$ term of $\nabla_s^\delta \theta(\delta)$ with
  $-\frac{g_1}{g}\nabla_s \theta_1$ instead of $-2\frac{g_1}{g}\nabla_s \theta_1$, and after
  substituting $\nabla_s \theta_1 = \kappa_1 + g_1\frac{\kappa}{g}$ writes
  $\theta_2(s) = \mathrm{D}\bigl(\kappa_2 + g_2\frac{\kappa}{g} - 2 g_1^2\frac{\kappa}{g^2} +
  g_1\kappa_1\frac{1}{g}\bigr)$.
- **Discrepancy**: In the product $\nabla_s^\delta \theta(\delta)$, the cross term
  $\bigl(-\delta\frac{g_1}{g}\nabla_s\bigr)(\delta\theta_1) = -\delta^2\frac{g_1}{g}\nabla_s\theta_1$
  contributes $-2\frac{g_1}{g}\nabla_s\theta_1$ inside $\frac{\delta^2}{2}(\cdots)$. Isolating
  $\nabla_s \theta_2 = \kappa_2$ therefore adds $+2\frac{g_1}{g}\bigl(\kappa_1 + g_1\frac{\kappa}{g}\bigr)$,
  cancelling the $-2 g_1^2\frac{\kappa}{g^2}$ term and yielding
  $\theta_2 = \mathrm{D}\bigl(\kappa_2 + g_2\frac{\kappa}{g} + 2\frac{g_1\kappa_1}{g}\bigr)$. On
  the admissible scaled-circle family $\kappa_\circ(\delta) = \frac{2\pi}{1+\delta}$,
  $g_\circ(\delta) = 1 + \delta$ (`admissibleClosedPair_circleScale`), $\theta(\delta, s) = 2\pi s$
  is independent of $\delta$ so $\partial_\delta^2\theta(0, 1/2) = 0$, whereas the printed formula
  gives $-\pi$.
- **Lean counterexample & repaired statement (`Papers/arxiv_2501_15342/ConstraintVariations.lean`)**:
  - Counterexample: `paperTheta₂_circleScale_ne_deriv_deriv`.
  - Repaired expansion: `hasDerivAt_deriv_reconstructedAngle_quadPerturb`.

---

### 3. Closure-Constraint Hessians $[\nabla_{\mathrm{I}}^2 \mathcal{C}]_{1,2,3}$ (`IA.tex:439, 446, 478–501, 511, 522–527`)

- **Source statement (`arXiv:2501.15342v1`, Section 3.2, `\eqref{e:FC2a}`, `\eqref{e:cC-Hessian}`,
  and `\eqref{e:cC-Hessian3}`)**: Expands $\int_{\mathbb{S}} \tau^\delta\,\mathrm{d}\sigma^\delta$
  and $\int_{\mathbb{S}} \kappa(\delta)\,\mathrm{d}\sigma^\delta$ at order $\delta^2/2$ with cross
  terms $\frac{g_1\theta_1}{g}\tau'$ and $\frac{\kappa_1 g_1}{g}$ (omitting factors of $2$), writes
  $\langle U_2, \Psi_k\rangle = +\langle [\nabla_{\mathrm{I}}^2 \mathcal{C}]_k U_1, U_1\rangle$
  instead of $-\langle [\nabla_{\mathrm{I}}^2 \mathcal{C}]_k U_1, U_1\rangle$ from `\eqref{e:AbsC2}`,
  and uses the unadjusted $\theta_2$ expression from item 2 in `\eqref{e:cC-Hessian}` and
  `\eqref{e:cC-Hessian3}`.
- **Discrepancy**: Along any admissible path $\mathcal{C}(\phi(\delta)) \equiv 0$, differentiating
  twice at $\delta = 0$ gives
  $\langle U_2, \Psi_k\rangle_{L^2(\mathbb{S})} + \langle [\nabla_{\mathrm{I}}^2 \mathcal{C}]_k U_1,
  U_1\rangle_{L^2(\mathbb{S})} = 0$. On the admissible scaled-circle family
  $(\kappa_\circ(\delta), g_\circ(\delta))$ at $\delta = 0$ ($U_1 = (-2\pi, 1)$,
  $U_2 = (4\pi, 0)$), $\langle U_2, \Psi_1\rangle = 2$ and $\langle U_2, \Psi_3\rangle = 4\pi$, so
  the quadratic Hessian pairings must equal $-2$ and $-4\pi$; the printed matrices in
  `\eqref{e:cC-Hessian}` and `\eqref{e:cC-Hessian3}` evaluate to $+3$ and $+2\pi$, respectively.
- **Lean counterexample & repaired statements (`Papers/arxiv_2501_15342/ConstraintVariations.lean`)**:
  - Counterexample: `constraintHessian_circleScale_errata`.
  - Repaired self-adjoint operators and Taylor expansions: `constraintHessianVec`,
    `constraintHessian₃`, `surfacePairInner_constraintHessianVec_symm`,
    `surfacePairInner_constraintHessian₃_symm`, `hasDerivAt_deriv_closureConstraint_fst`, and
    `hasDerivAt_deriv_closureConstraint_snd`.

---

### 4. Sobolev Regularity in Proposition 3 (`IA.tex:530–536`, `\eqref{e:cA'-def}`)

- **Source statement (`arXiv:2501.15342v1`, Section 3.2, Proposition 3, `\eqref{e:cA'-def}`,
  `IA.tex:530–536`)**: States that for $U = (\kappa, g)^t \in \mathcal{A}$, the tangent space
  $\mathcal{A}'(U) = \{U_1 \in H^2(\mathbb{S})^2 \mid U_1 \perp \{\Psi_1, \Psi_2, \Psi_3\}\}$
  (`IA.tex:337`) equals $\{\mathcal{M}(U)(\mathbb{V}^n, \mathbb{V}^\tau)^t \mid \mathbb{V} \in
  H^4(\mathbb{S})^2\}$.
- **Discrepancy**: Because the second row $[\mathcal{M}(U)\mathbb{V}]_2 = g\kappa\mathbb{V}^n +
  g\nabla_s\mathbb{V}^\tau$ differentiates $\mathbb{V}^\tau$ only once while the first row
  $[\mathcal{M}(U)\mathbb{V}]_1 = \mathrm{G}\mathbb{V}^n + (\nabla_s\kappa)\mathbb{V}^\tau$
  differentiates $\mathbb{V}^n$ twice, requiring $\mathbb{V} \in H^4(\mathbb{S})^2$ forces
  $[\mathcal{M}(U)\mathbb{V}]_2 \in H^3(\mathbb{S}) \subsetneq H^2(\mathbb{S})$. On
  `unitPerimeterCircle`, choosing $g_1 \in H^2(\mathbb{S}) \setminus H^3(\mathbb{S})$ with zero
  mean yields $(0, g_1) \in \mathcal{A}'(2\pi, 1)$ outside $\mathcal{M}(2\pi, 1)(H^4(\mathbb{S})^2)$.
- **Lean counterexample & repaired statements (`Papers/arxiv_2501_15342/LagrangeAndTangentSpace.lean`)**:
  - Counterexample: `range_extrinsicToIntrinsic_sobolevFour_ne_admissibleTangentSpace`.
  - Repaired Sobolev and smooth characterizations:
    `admissibleTangentSpace_eq_range_extrinsicToIntrinsic` and `admissibleTangentSpace_smooth_eq`.

---

### 5. Missing Factor of $2$ in $\Delta_{s,2}(\tilde{g})$ (`IA.tex:553–554`)

- **Source statement (`arXiv:2501.15342v1`, Section 3.3, `IA.tex:553–554`)**: Defines the
  second-order metric variation of the surface Laplacian as
  $\Delta_{s,2}(\tilde{g}) := \frac{2\tilde{g}^2}{g^2}\Delta_s +
  \nabla_s\bigl(\frac{2\tilde{g}^2}{g^2}\nabla_s\bullet\bigr) +
  \frac{\tilde{g}}{g}\nabla_s\bigl(\frac{\tilde{g}}{g}\nabla_s\bullet\bigr)$.
- **Discrepancy**: Composing $\nabla_s^\delta = \nabla_s + \delta\nabla_{s,1}(g_1) +
  \frac{\delta^2}{2}(\nabla_{s,2}(g_1) + \nabla_{s,1}(g_2)) + O(\delta^3)$ with itself produces the
  quadratic cross term $\delta^2\nabla_{s,1}(g_1)^2 = \delta^2\frac{g_1}{g}\nabla_s\bigl(\frac{g_1}{g}
  \nabla_s\bullet\bigr) = \frac{\delta^2}{2}\Bigl(2\frac{g_1}{g}\nabla_s\bigl(\frac{g_1}{g}
  \nabla_s\bullet\bigr)\Bigr)$, so the third summand in $\Delta_{s,2}(\tilde{g})$ carries a factor
  of $2$. On `unitPerimeterCircle` ($g \equiv 1$) with $\tilde{g} \equiv 1$ and
  $f(s) = \sin(2\pi s)$ at $s = 1/4$, the second derivative of $\Delta_s^\delta f$ at $\delta = 0$
  differs from the printed operator by $-4\pi^2$.
- **Lean counterexample & repaired statements (`Papers/arxiv_2501_15342/LocalEnergyVariations.lean`)**:
  - Counterexample: `deriv_deriv_surfaceLaplacian_ne_paperSurfaceLaplacianVar₂`.
  - Repaired operator and expansion: `surfaceLaplacianVar₂` and
    `hasDerivAt_deriv_surfaceLaplacian_quadPerturb`.

---

### 6. Non-Constant $\frac{g_1}{g}$ Commutator in `\eqref{e:2var-2}` (`IA.tex:611–615`)

- **Source statement (`arXiv:2501.15342v1`, Section 3.3, `\eqref{e:2var-2}`, `IA.tex:611–615`)**:
  Rewrites the middle sum $\sum_{i=0}^2 \int_{\mathbb{S}} 2 F_i H_{i1}\,\mathrm{d}\sigma_1(g_1)$ of
  `\eqref{e:2var-1}` as $2\int_{\mathbb{S}} \bigl(\nabla_{\mathrm{I}}\mathcal{E}\cdot U_1 -
  F\frac{g_1}{g}\bigr)\frac{g_1}{g}\,\mathrm{d}\sigma$.
- **Discrepancy**: While $\int_{\mathbb{S}} \sum_{i=0}^2 F_i H_{i1}\,\mathrm{d}\sigma =
  \int_{\mathbb{S}} \bigl(\nabla_{\mathrm{I}}\mathcal{E}\cdot U_1 - F\frac{g_1}{g}\bigr)\,
  \mathrm{d}\sigma$ holds after integrating by parts over $\mathbb{S}$, the integrand identity fails
  pointwise up to a surface divergence; multiplying inside the integral by a spatially varying
  factor $\frac{g_1}{g}$ introduces additional $\nabla_s\bigl(\frac{g_1}{g}\bigr)$ terms. On the
  admissible closed oval $\kappa_{\mathrm{oval}}(s) = 2\pi + \cos(4\pi s)$, $g \equiv 1$
  (`admissibleClosedPair_oval`) with $F(q, p, \kappa) = \frac{1}{2}p^2$ and
  $U_1 = \mathcal{M}(0, \sin(4\pi s))$, `\eqref{e:2var-1}` and `\eqref{e:2var-2}` differ by
  $192\pi^4$. When $\frac{g_1}{g}$ is spatially constant, the two formulas coincide.
- **Lean counterexample & repaired statements (`Papers/arxiv_2501_15342/LocalEnergyAndFlow.lean`)**:
  - Counterexample: `localSecondVarQuad_ne_paperLocalSecondVarQuad_oval` (on
    `admissibleClosedPair_oval`).
  - Exact second variation and constant-ratio reduction: `hasDerivAt_deriv_localIntrinsicEnergy`
    (`localSecondVarQuad`) and `localSecondVarQuad_eq_paper_of_const_ratio`.

---

### 7. Lower-Right Entry of the Mobility Operator $\mathcal{M}\mathcal{M}^\dagger$ (`IA.tex:772–773`)

- **Source statement (`arXiv:2501.15342v1`, Section 3.5, `IA.tex:772–773`)**: Gives the $(2, 2)$
  entry of $\mathcal{M}\mathcal{M}^\dagger(U)$ as $g^2\kappa^2 - g\nabla_s(\bullet\,\nabla_s g)$.
- **Discrepancy**: From $\mathcal{M} = \begin{pmatrix} \mathrm{G} & \nabla_s\kappa \\ g\kappa &
  g\nabla_s \end{pmatrix}$ and $\mathcal{M}^\dagger = \begin{pmatrix} \mathrm{G} & g\kappa \\
  \nabla_s\kappa & -\nabla_s(g\,\bullet) \end{pmatrix}$, multiplying the second row of
  $\mathcal{M}$ by the second column of $\mathcal{M}^\dagger$ yields
  $(g\kappa)(g\kappa\,\bullet) + g\nabla_s\bigl(-\nabla_s(g\,\bullet)\bigr) = g^2\kappa^2\,\bullet -
  g\Delta_s(g\,\bullet)$. On `unitPerimeterCircle` ($\kappa \equiv 2\pi$, $g \equiv 1$, so
  $\nabla_s g \equiv 0$) applied to $W = (0, \sin(2\pi s))$ at $s = 1/4$,
  $[\mathcal{M}\mathcal{M}^\dagger W]_2(1/4) = 8\pi^2$ whereas $g^2\kappa^2 W_2 -
  g\nabla_s(W_2\nabla_s g)$ gives $4\pi^2$.
- **Lean counterexample & repaired statements (`Papers/arxiv_2501_15342/FirstOrderEnergy.lean`)**:
  - Counterexample: `intrinsicMobilityOp_snd_ne_paperMobilityEntry22`.
  - Repaired block formula: `intrinsicMobilityOp_eq`.

---

### 8. Faceting Equilibrium Arc-Length Variation and Normal Velocity (`IA.tex:821, 824`)

- **Source statement (`arXiv:2501.15342v1`, Section 4.1, `IA.tex:821` and `IA.tex:824`)**: For a
  solution $\psi$ of $\alpha^2\Delta_s\psi - W'(\psi) = \nu_1$ (`\eqref{e:Facet-CP}`) with first
  integral $\frac{\alpha^2}{2}|\nabla_s\psi|^2 - W(\psi) = \nu_1\psi + \nu_2$ (`IA.tex:819`), writes
  $g\partial_g\mathcal{E}_{\mathrm{Fc}}(\psi) = \nu_1\psi + \nu_2 + \beta(|\Gamma| - L_*)$ and
  reduces `\eqref{e:Facet-NV}` to $\mathbb{V}^n_{\mathrm{Fc}}(\psi) = -\mathrm{G}\nu_1 -
  \psi\bigl(\nu_1\psi + \nu_2 + \beta(|\Gamma| - L_*)\bigr) = -\nu_2 - \beta(|\Gamma| - L_*)$.
- **Discrepancy**: From `IA.tex:803`, $g\partial_g\mathcal{E}_{\mathrm{Fc}}(\psi) =
  -\frac{\alpha^2}{2}|\nabla_s\psi|^2 + W(\psi) + \beta(|\Gamma| - L_*) = -(\nu_1\psi + \nu_2) +
  \beta(|\Gamma| - L_*)$. Substituting $-\alpha^2\Delta_s\psi + W'(\psi) = -\nu_1$ and
  $-\mathrm{G}(-\nu_1) = -\nu_1\psi^2$ into `\eqref{e:Facet-NV}` cancels the $\nu_1\psi^2$ terms and
  leaves $\mathbb{V}^n_{\mathrm{Fc}}(\psi) = \psi\bigl(\nu_2 - \beta(|\Gamma| - L_*)\bigr)$,
  retaining the curvature prefactor $\psi(s)$. On `unitPerimeterCircle` ($\psi \equiv 2\pi$,
  $g \equiv 1$) with smooth double-well potential $W(\kappa) = \kappa^2(\kappa - 2\pi)^2 + 1$
  ($\nu_1 = 0$, $\nu_2 = -1$, $\beta = 1$, $L_* = 0$), $g\partial_g\mathcal{E}_{\mathrm{Fc}}(\psi)
  = 2 \ne 0$ and $\mathbb{V}^n_{\mathrm{Fc}}(\psi) = -4\pi \ne 0$.
- **Lean counterexample & repaired statements (`Papers/arxiv_2501_15342/FacetingEnergy.lean`)**:
  - Counterexample: `facetingCircleEquilibrium_ne_paper`.
  - Repaired identities: `facetingMetricVar_eq_of_firstIntegral`,
    `facetingNormalVelocity_eq_of_critical_firstIntegral`, and
    `facetingNormalVelocity_eq_zero_of_length_tuned`.
