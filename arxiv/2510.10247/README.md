# Formalization of *The rolling tangent space, a forgotten vision on parallel transport and geodesics* (`arXiv:2510.10247v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies identified in the compiled LaTeX source
`RollingTanSpace260520_arXiv.tex` (`2026-05-20` revision,
`arXiv:2510.10247v2`) of Constant Pinteaux and Gijs M. Tuynman, *The rolling tangent space, a
forgotten vision on parallel transport and geodesics*, together with the corresponding Lean 4
counterexamples and amended theorems proved under standard Lean axioms.

---

### 1. Codomain of the Homogeneous Coefficient Matrix $B(t)$ in 7.5. Definition

- **Source location**: `RollingTanSpace260520_arXiv.tex`, Section 7, 7.5. *Some
  definitions useful for existence* (`IngredientsUtilesPourExistenceEnCoordonnees`,
  eq. (7.7) `DefMatriceGrandB`, lines 2417–2426), `arXiv:2510.10247v2`.
- **Note**: Line 2417 writes that in the coordinate linear differential equation
  $\lambda'(t) = B(t)\cdot\lambda(t) + b(t)$, the matrix $B_{ik}(t) = -\sum_{j=1}^n
  \widehat{\mathbf{g}}_{ij}(t)\cdot \Gamma_{jk}(t)$ (with $\Gamma_{ij}(t) = \langle e_i(t),
  e_j'(t)\rangle$) satisfies $B(t) \in \mathrm{GL}(n, \mathbb{R})$. In general, $B(t)$ takes values
  in the full matrix space $\mathrm{M}(n \times n, \mathbb{R})$ (as subsequently assumed in
  7.8. Theorem, line 2438) and need not
  be invertible. In particular, along any parallel moving frame ($e_j'(t) \perp T_{\gamma(t)} M$),
  one has $\Gamma(t) = 0$ and hence $B(t) = 0 \notin \mathrm{GL}(n, \mathbb{R})$ for $n \ge 1$.
- **Lean counterexample on genuine carriers**:
  `Papers.arxiv_2510_10247.counterexample_rollingMatrix_not_isUnit`
  (`Papers/arxiv_2510_10247/MovingFrames.lean`), taking $\nu = 3$, $n = 2$, the unit sphere
  $M = S^2 \subset \mathbb{R}^3$ (`Metric.sphere 0 1`), $I = \mathbb{R}$, the smooth unit-speed
  equator curve $\gamma(t) = (\cos t, \sin t, 0)$ (`equatorS2`), and the smooth orthonormal moving
  frame $e_0(t) = (-\sin t, \cos t, 0)$, $e_1(t) = (0, 0, 1)$ (`equatorFrameS2`), satisfying all
  standing assumptions of Section 3 and 7.5. Definition while
  `rollingMatrix Set.univ equatorFrameS2 t = 0` and
  `¬ IsUnit (rollingMatrix Set.univ equatorFrameS2 t)` for all $t \in \mathbb{R}$.
- **Amended formalization**: `Papers.arxiv_2510_10247.rollingMatrix`
  (`Papers/arxiv_2510_10247/Defs.lean`) has codomain `Matrix (Fin n) (Fin n) ℝ`, and
  `Papers.arxiv_2510_10247.isRollingCurve_coord_iff` (`Papers/arxiv_2510_10247/Defs.lean`) and
  `Papers.arxiv_2510_10247.exists_fundamentalMatrix_and_unique_inhomogeneous_isOpen`
  (`Papers/arxiv_2510_10247/LinearODE.lean`) establish the coordinate equivalence and global
  fundamental-matrix solution for arbitrary $C^k$ maps $B : J \to \mathrm{M}(n \times n, \mathbb{R})$.

*(Note: A minor typographical slip in 7.4. Lemma,
line 2373, writes the ambient codomain of a moving frame as $e_i : J \to \mathbb{R}^n$ rather than
$e_i : J \to \mathbb{R}^\nu$ as stated immediately afterwards in the unnumbered Remark on
line 2385; `IsMovingFrame` uses the ambient Euclidean space `EuclideanSpace ℝ (Fin ν)`.)*

---

### 2. Target Subspace of the Orthogonal Projection $\pi$ in 7.11. Lemma

- **Source location**: `RollingTanSpace260520_arXiv.tex`, Section 7, 7.11. Lemma
  (`DeriverEspTanBasstfsDonneTransportParallelPartieParallele`, lines 2520–2523),
  `arXiv:2510.10247v2`.
- **Note**: For fixed $s \in I$, a $C^1$ map $f : I \to H_s$, and
  $g(t) = \mathrm{RTS}(t, s)(f(t))$, line 2522 states
  $\mathrm{PT}(t, s)(f'(t)) = \pi(g'(t))$ followed by the parenthetical remark
  `"(with \pi the orthogonal projection on T_{\gamma(s)}M)"`. Since
  $\mathrm{PT}(t, s) : T_{\gamma(s)} M \to T_{\gamma(t)} M$ takes values in $T_{\gamma(t)} M$, the
  projection $\pi$ in this identity is the orthogonal projection $\pi_t$ onto $T_{\gamma(t)} M$
  (matching the standing definition of $\pi$ on line 1595, the proof of 7.11. Lemma on line 2559,
  and 7.12. Proposition), rather than onto $T_{\gamma(s)} M$.
- **Lean counterexample on genuine carriers**:
  `Papers.arxiv_2510_10247.counterexample_rollingTangentMap_deriv_proj_at_base`
  (`Papers/arxiv_2510_10247/TraceCalculus.lean`), taking $\nu = 2$, $n = 1$, the unit circle
  $M = S^1 \subset \mathbb{R}^2$ (`Metric.sphere 0 1`), $I = \mathbb{R}$, the smooth regular curve
  $\gamma(t) = (\cos t, \sin t)$ (`unitCircleS1`), $s = 0$, $t = \pi / 2$, and the smooth affine-line
  curve $f(\tau) = (1, \tau) \in H_0$ (`circleTangentLineCurve`), for which
  $\mathrm{PT}(\pi / 2, 0)(f'(\pi / 2)) = (-1, 0) \in T_{\gamma(\pi / 2)} S^1$ while the orthogonal
  projection of $g'(\pi / 2)$ onto $T_{\gamma(0)} S^1 = \mathbb{R}\cdot(0, 1)$ lies in
  $\mathbb{R}\cdot(0, 1)$, so the two vectors are unequal.
- **Amended formalization**:
  `Papers.arxiv_2510_10247.parallelTransportVec_derivWithin_eq_tangentProj` and
  `Papers.arxiv_2510_10247.parallelTransportVec_deriv_eq_tangentProj_isOpen`
  (`Papers/arxiv_2510_10247/TraceCalculus.lean`) prove
  $\mathrm{PT}(t, s)(f'(t)) = \pi_t(g'(t))$ (`tangentProj M γ t`) for all $t \in I$.

---

### 3. Missing Coordinate-Velocity Factor $c_j'(t)$ in the Connoisseurs' Remark, Equation (7.13)

- **Source location**: `RollingTanSpace260520_arXiv.tex`, Section 7, unnumbered
  *Remark for the connoisseurs* (line 2616), Equation (7.13)
  (`ExpressionEquationsGeodesiquesCoordonneesLocales`, lines 2618–2627),
  `arXiv:2510.10247v2`.
- **Note**: Equation (7.13) writes the local-coordinate form of the
  reparametrization-invariant geodesic equation (5.1),
  $\frac{D(\gamma'/\|\gamma'\|)}{dt}(t) = 0$, as
  $$c_j''(t) + \sum_{k,\ell=1}^n \Gamma^j{}_{\ell k}(c(t))\,c_\ell'(t)\,c_k'(t) =
    \frac{\sum_{i,j=1}^n c_i'(t)\,\mathbf{g}_{ij}(c(t))\,\bigl(c_j''(t) + \sum_{k,\ell=1}^n
      \Gamma^j{}_{\ell k}(c(t))\,c_\ell'(t)\,c_k'(t)\bigr)}{\sum_{i,j=1}^n c_i'(t)\,
      \mathbf{g}_{ij}(c(t))\,c_j'(t)}.$$
  Here the index $j$ is simultaneously free on the left-hand side and summed over in the right-hand
  numerator and denominator, and the right-hand side omits the coordinate-velocity factor
  $c_j'(t)$ multiplying the scalar projection ratio $\langle \gamma', \frac{D\gamma'}{dt}\rangle /
  \langle \gamma', \gamma'\rangle$. Without the factor $c_j'(t)$, any non-constant-speed geodesic
  whose velocity has a vanishing coordinate component $c_j'(t) = 0$ and zero covariant acceleration
  component in direction $j$ yields $0$ on the left-hand side and a nonzero scalar on the right-hand
  side.
- **Lean counterexample on genuine carriers**:
  `Papers.arxiv_2510_10247.counterexample_printed_geodesic_coord_eq`
  (`Papers/arxiv_2510_10247/GeodesicCoords.lean`), taking $\nu = 3$, $n = 2$, the unit sphere
  $M = S^2 \subset \mathbb{R}^3$ with standard spherical coordinates
  $\psi(\varphi, \theta) = (\cos\theta\cos\varphi, \cos\theta\sin\varphi, \sin\theta)$ on
  $U = (0, 2\pi) \times (-\pi/2, \pi/2)$ and the smooth regular reparametrized equator geodesic
  $c(t) = (e^t, 0)$ on $I = (-\ln 2, \ln 2)$. At $t = 0$ and coordinate index $j = 1$ ($\theta$),
  $\gamma = \psi \circ c$ satisfies $\frac{D(\gamma'/\|\gamma'\|)}{dt} = 0$ (`IsGeodesicAlong`), yet
  the left-hand side equals $0$ while the printed unmultiplied right-hand side equals $1$.
- **Amended formalization**: `Papers.arxiv_2510_10247.isGeodesicAlong_coord_iff`
  (`Papers/arxiv_2510_10247/GeodesicCoords.lean`) proves that for any regular $C^2$ curve
  $\gamma = \psi \circ c$ in local coordinates on $M$, $\gamma$ satisfies `IsGeodesicAlong M I γ`
  if and only if for all $t \in I$ and $j \in \{1, \dots, n\}$,
  $$c_j''(t) + \sum_{k,\ell=1}^n \Gamma^j{}_{\ell k}(c(t))\,c_\ell'(t)\,c_k'(t) =
    \frac{\sum_{i,m=1}^n c_i'(t)\,\mathbf{g}_{im}(c(t))\,\bigl(c_m''(t) + \sum_{k,\ell=1}^n
      \Gamma^m{}_{\ell k}(c(t))\,c_\ell'(t)\,c_k'(t)\bigr)}{\sum_{i,m=1}^n c_i'(t)\,
      \mathbf{g}_{im}(c(t))\,c_m'(t)} \cdot c_j'(t).$$

## Source & Attribution

- **Title**: *The rolling tangent space, a forgotten vision on parallel transport and geodesics*
- **Author(s)**: Constant Pinteaux, Gijs M. Tuynman
- **Copyright**: Copyright © 2026 Constant Pinteaux, Gijs M. Tuynman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.10247 (`arXiv:2510.10247v2`, `2026-05-20` revision `RollingTanSpace260520_arXiv.tex`); arXiv math.DG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope & Foundations

This directory formalizes the mathematical definitions, constructions, intermediate lemmas,
propositions, theorems, corollaries, concrete geometric examples, and local-coordinate remarks of
Constant Pinteaux and Gijs M. Tuynman, *The rolling tangent space, a forgotten vision on parallel
transport and geodesics* (`arXiv:2510.10247v2`, compiled source
`RollingTanSpace260520_arXiv.tex`), verified under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or external
megatheorems.

Sections 1 and 6 and the introductory physical analogies of Section 2 are expository and historical
prose (with all three concrete rolling examples of Section 2 — a sphere rolled along a great
circle, a sphere rolled along a small circle, and a circular cone rolled along a circle around its
tip — formalized in `LeviCivitaSurface.lean` and `ConeExample.lean`), and the closing literature
remark at Section 5 line 2197 contrasting reparametrization-invariant geodesics with standard
Cauchy initial-value uniqueness for constant-speed geodesics is background prose rather than a
proved proposition of the paper.

All declarations live in `namespace Papers.arxiv_2510_10247` and are formulated on canonical
shared mathematical carriers:

- Ambient Euclidean space $\mathbb{R}^\nu$: `EuclideanSpace ℝ (Fin ν)`
- Embedded $C^2$ $n$-dimensional submanifolds $M \subset \mathbb{R}^\nu$ and intrinsic tangent
  spaces $T_p M$: `Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, EuclideanSpace ℝ (Fin ν)) 2 n M` and
  `Manifold.submanifoldTangentSubspace 𝓘(ℝ, EuclideanSpace ℝ (Fin ν)) M p`
- Orthogonal projection $\pi_t : \mathbb{R}^\nu \to T_{\gamma(t)} M$ and affine tangent spaces
  $H_t = \gamma(t) + T_{\gamma(t)} M$: `Submodule.starProjection` and `AffineSubspace.mk'`
- Affine and linear isometries: `AffineIsometryEquiv` (`≃ᵃⁱ[ℝ]`) and `LinearIsometryEquiv`
  (`≃ₗᵢ[ℝ]`)
- Time-dependent linear differential equations and matrix groups:
  `Matrix.GeneralLinearGroup (Fin n) ℝ` and `TauCeti.linearPropagator`
- Ambient $\mathbb{R}^3$ cross and scalar triple products: `EuclideanSpace.cross` and
  `EuclideanSpace.tripleProd`
- Intrinsic Christoffel symbols of the second kind: `TauCeti.Manifold.christoffelSecondKind`

---

## Section-to-Module Mapping

| Paper Section / Result (`RollingTanSpace260520_arXiv.tex`) | Lean Module | Key Declarations (`Papers.arxiv_2510_10247`) |
|:--- |:--- |:--- |
| §2 Sphere rolling examples (lines 508–510: equator straight-line trace & small-circle circular trace) | `LeviCivitaSurface.lean` | `traceCurve_equatorS2`, `smallCircleS2`, `traceCurve_smallCircleS2_eq`, `dist_traceCurve_smallCircleS2_center` |
| §2 Circular-cone ("Chinese hat") rolling example (lines 511–513 & Figs. on lines 517–870, 881–1385: rotation around tip & circular trace) | `ConeExample.lean` | `puncturedCone`, `coneCircle`, `isEmbeddedSubmanifold_puncturedCone`, `self_mem_tangentSubspace_puncturedCone`, `ambientRollingEquiv_puncturedCone_zero`, `ambientRollingEquiv_puncturedCone_is_rotation`, `traceCurve_coneCircle_eq`, `dist_traceCurve_coneCircle_zero` |
| §3 Rolling conditions `(RTS1)`–`(RTS2)` & covariant derivative eq. (3.5) | `Defs.lean` | `tangentSubspace`, `tangentProj`, `affineTangentSpace`, `IsRollingCurve`, `IsTangentFieldAlong`, `covariantDerivAlong`, `IsCovariantParallelAlong`, `isCovariantParallelAlong_iff_derivWithin_orthogonal` |
| §3 Movement $\mathrm{RTS}(t, s)$, groupoid law eq. (3.1), parallel transport eqs. (3.2)–(3.3), trace curve & trace field eq. (3.4) | `RollingSpace.lean` | `rollingCurve`, `rollingTangentMap`, `rollingTangentMap_comp`, `parallelTransportVec`, `parallelTransportEquiv`, `rollingTangentEquiv`, `traceCurve`, `traceField` |
| §3 Covariant-derivative trace identities eqs. (3.6)–(3.7) & parallel vector field equivalences | `TraceCalculus.lean` | `traceField_covariantDerivAlong_eq_derivWithin_traceField`, `isCovariantParallelAlong_iff_traceField_const`, `isCovariantParallelAlong_iff_derivWithin_traceField_eq_zero` |
| §4 Persico–Levi-Civita surface rolling in $\mathbb{R}^3$: positive isometry $\widetilde{\mathrm{RTS}}(s, t)$, rolling surfaces $M_t$, unit normal fields, developable ruled surface eq. (4.1) & ambient rolling ODE eq. (4.2) | `LeviCivitaSurface.lean` | `existsUnique_ambientRollingEquiv`, `ambientRollingEquiv`, `rollingSurface`, `isEmbeddedSubmanifold_rollingSurface`, `affineTangentSpace_rollingSurface_at_traceCurve`, `exists_contDiffOn_unitNormalAlong`, `eq_or_eq_neg_of_continuousOn_unitNormalAlong`, `ruledSurfaceParam`, `span_deriv_ruledSurfaceParam_eq_tangentSubspace`, `ambientRollingEquiv_trajectory_ode_unique`, `derivWithin_parallelTransportVec_eq_cross` |
| §5 Arc length, normalized speed, Euclidean straight lines, first variation, variational geodesic characterization eq. (5.1), reparametrization invariance & constant-speed geodesics | `VariationalGeodesics.lean` | `curveArcLength`, `norm_sub_le_curveArcLength`, `normalizedSpeed`, `euclideanCurvatureVec`, `IsStraightLineCurve`, `isStraightLineCurve_iff_normalizedSpeed_const`, `isStraightLineCurve_iff_curveArcLength_eq_norm_sub`, `IsGeodesicAlong`, `IsFixedEndpointVariation`, `isGeodesicAlong_Icc_iff_stationary_length`, `isGeodesicAlong_comp_of_derivWithin_ne_zero`, `covariantDerivAlong_deriv_eq_zero_iff` |
| §5 Trace normalized-speed identities & Main Geodesic Trace Theorem | `TraceCalculus.lean` | `traceField_normalizedSpeed_eq`, `traceField_covariantDerivAlong_normalizedSpeed_eq`, `isGeodesicAlong_iff_isStraightLineCurve_traceCurve`, `isGeodesicAlong_iff_isStraightLineCurve_traceCurve_isOpen` |
| §7 7.1. Lemma (`ETBetTPEstIsometrie`), 7.2. Corollary (`AppIsometrieDoncAffine`) & eq. (7.3) (`EspTanBasPreserveProduitScalaire`) | `Defs.lean`, `RollingSpace.lean` | `norm_sub_eq_of_isRollingCurve`, `eqOn_of_isRollingCurve`, `norm_rollingTangentMap_sub_eq`, `inner_rollingTangentMap_sub_eq`, `rollingTangentMap_eq_add_parallelTransportVec`, `rollingTangentEquiv` |
| §7 7.4. Lemma (`ExistenceLocaleReperesMobiles`), unnumbered Remark (line 2384), 7.5. Definition (`IngredientsUtilesPourExistenceEnCoordonnees`) & eqs. (7.6)–(7.7) | `MovingFrames.lean`, `Defs.lean` | `exists_localParametrization_of_isEmbeddedSubmanifold`, `exists_local_movingFrame`, `exists_open_movingFrame`, `IsMovingFrame`, `frameMetric`, `invFrameMetric`, `frameGamma`, `rollingMatrix`, `rollingVector`, `isRollingCurve_coord_iff` |
| §7 7.8. Theorem (`EquaDiffLinSOLglobalesPourGeodesiquesBasculants`) & eq. (7.9) (`EquationDifferentielleLineaireInhomogeneGenerique`) | `LinearODE.lean` | `odeTransitionMatrix`, `odeParticularTerm`, `odeInhomSolution`, `exists_fundamentalMatrix_and_unique_inhomogeneous`, `exists_fundamentalMatrix_and_unique_inhomogeneous_isOpen` |
| §7 7.10. Corollary (`ExpressionExpliciteBasulementTangentEtTransportParallel`) & unnumbered Remark (`RemarqueExpressionLineaireMouvEspTanBasc`) | `RollingSpace.lean` | `exists_isRollingCurve`, `exists_unique_isRollingCurve`, `exists_isRollingCurve_isOpen`, `rollingTangentMap_frame_eq`, `parallelTransportVec_frame_eq` |
| §7 7.11. Lemma (`DeriverEspTanBasstfsDonneTransportParallelPartieParallele`) & 7.12. Proposition (`TransportparalleleDeGammahpEtGammahsec`) | `TraceCalculus.lean` | `parallelTransportVec_derivWithin_eq_tangentProj`, `parallelTransportVec_deriv_eq_tangentProj_isOpen`, `derivWithin_traceCurve_eq_traceField_derivWithin`, `parallelTransportVec_derivWithin_traceField_eq_tangentProj`, `proposition_traceCurve_and_traceField_isOpen` |
| §7 Unnumbered *Remark for the connoisseurs* (line 2616) & eq. (7.13) (`ExpressionEquationsGeodesiquesCoordonneesLocales`) | `GeodesicCoords.lean` | `coordMetric`, `coordChristoffel`, `coordChristoffel_eq_christoffelSecondKind`, `coordCovariantAccel`, `covariantDerivAlong_deriv_coord_eq`, `isGeodesicAlong_coord_iff` |

---

## Source Formalization Notes

Three statement discrepancies in `RollingTanSpace260520_arXiv.tex` (`arXiv:2510.10247v2`) are
documented in `## Formalization Notes` along with compiling counterexamples on $S^2 \subset
\mathbb{R}^3$ and $S^1 \subset \mathbb{R}^2$ and amended theorems:

1. **7.5. Definition (`IngredientsUtilesPourExistenceEnCoordonnees`, eq. (7.7), line 2417)**:
   $B(t)$ takes values in $\mathrm{M}(n \times n, \mathbb{R})$ rather than
   $\mathrm{GL}(n, \mathbb{R})$ (`counterexample_rollingMatrix_not_isUnit` in `MovingFrames.lean`).
2. **7.11. Lemma (`DeriverEspTanBasstfsDonneTransportParallelPartieParallele`, line 2522)**:
   the orthogonal projection $\pi$ in $\mathrm{PT}(t, s)(f'(t)) = \pi(g'(t))$ projects onto
   $T_{\gamma(t)} M$ rather than $T_{\gamma(s)} M$
   (`counterexample_rollingTangentMap_deriv_proj_at_base` in `TraceCalculus.lean`).
3. **Unnumbered *Remark for the connoisseurs*, eq. (7.13)
   (`ExpressionEquationsGeodesiquesCoordonneesLocales`, line 2624)**: the right-hand side requires
   multiplication by the coordinate velocity $c_j'(t)$ (`counterexample_printed_geodesic_coord_eq`
   and `isGeodesicAlong_coord_iff` in `GeodesicCoords.lean`).
